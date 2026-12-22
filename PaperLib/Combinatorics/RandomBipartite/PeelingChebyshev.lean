module

public import PaperLib.Combinatorics.RandomBipartite.PeelingMartingale
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic

/-!
# Stopped Peeling Martingale and Chebyshev Concentration

This module establishes the deterministic normalization product, exact negative-hypergeometric
first and second moments on finite permutations, martingale increment orthogonality, and a
finite-sample Chebyshev concentration inequality for the stopped peeling pointer process from
`PaperLib.Combinatorics.RandomBipartite.PeelingMartingale`, using standard Lean axioms.

## Main Definitions and Results

* `SimpleGraph.peelNorm`, `SimpleGraph.peelNorm_pos`, `SimpleGraph.peelNorm_le_one`,
  `SimpleGraph.peelNorm_anti`, `SimpleGraph.peelNorm_ge_div`,
  `SimpleGraph.abs_peelNorm_sub_rpow_le`: deterministic peeling normalization product and its
  asymptotic comparison with `((N - k * j) / N) ^ ((k - 1) / k)`.
* `SimpleGraph.card_filter_scanPos_eq`, `SimpleGraph.negHypergeom_sum_succ`,
  `SimpleGraph.negHypergeom_var_le`: exact fiber counts, mean, and variance bound for the
  negative-hypergeometric suffix length `M - scanPos π W r` on `Equiv.Perm (Fin M)`.
* `SimpleGraph.peelStoppedMartingale`, `SimpleGraph.peel_martingale_chebyshev_le`: stopped
  peeling martingale and Chebyshev deviation bound over uniform permutations.

## References

* Megha Khosla, Avishek Anand, *Revisiting the Auction Algorithm for Weighted Bipartite Perfect
  Matchings*, arXiv:2101.07155 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

open scoped BigOperators

/-! ### Part 1: Deterministic Normalization Product -/

/-- Deterministic normalization product `∏_{i < j} (N - k * i - (k - 1)) / (N - k * i)` for
the peeling pointer martingale. -/
noncomputable def peelNorm (N k j : ℕ) : ℝ :=
  ∏ i ∈ Finset.range j, ((N - k * i - (k - 1) : ℕ) : ℝ) / ((N - k * i : ℕ) : ℝ)

theorem peelNorm_def (N k j : ℕ) :
    peelNorm N k j =
      ∏ i ∈ Finset.range j, ((N - k * i - (k - 1) : ℕ) : ℝ) / ((N - k * i : ℕ) : ℝ) := by rfl

@[simp]
theorem peelNorm_zero (N k : ℕ) : peelNorm N k 0 = 1 := by
  simp [peelNorm_def]

@[simp]
theorem peelNorm_succ (N k j : ℕ) :
    peelNorm N k (j + 1) =
      peelNorm N k j * (((N - k * j - (k - 1) : ℕ) : ℝ) / ((N - k * j : ℕ) : ℝ)) := by
  rw [peelNorm_def, peelNorm_def, Finset.prod_range_succ]

theorem peelNorm_pos {N k j : ℕ} (hk : 1 ≤ k) (hj : k * j ≤ N) : 0 < peelNorm N k j := by
  rw [peelNorm_def]
  refine Finset.prod_pos fun i hi ↦ ?_
  have hmul : k * i + k ≤ N := by
    calc k * i + k = k * (i + 1) := by ring
    _ ≤ k * j := Nat.mul_le_mul_left k (Finset.mem_range.mp hi)
    _ ≤ N := hj
  exact div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))

theorem peelNorm_nonneg (N k j : ℕ) : 0 ≤ peelNorm N k j := by
  rw [peelNorm_def]
  exact Finset.prod_nonneg fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem peelNorm_anti {N k j₁ j₂ : ℕ} (h : j₁ ≤ j₂) : peelNorm N k j₂ ≤ peelNorm N k j₁ := by
  induction h with
  | refl => exact le_rfl
  | @step j _ ih =>
    rw [peelNorm_succ]
    have hfac : ((N - k * j - (k - 1) : ℕ) : ℝ) / ((N - k * j : ℕ) : ℝ) ≤ 1 := by
      by_cases h0 : N - k * j = 0
      · simp [h0]
      · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))).mpr
          (Nat.cast_le.mpr (Nat.sub_le _ _))
    exact le_trans (mul_le_of_le_one_right (peelNorm_nonneg N k j) hfac) ih

theorem peelNorm_le_one (N k j : ℕ) : peelNorm N k j ≤ 1 := by
  simpa using peelNorm_anti (N := N) (k := k) (Nat.zero_le j)

theorem peelNorm_ge_div {N k j : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) (hj : k * j ≤ N) :
    ((N - k * j : ℕ) : ℝ) / (N : ℝ) ≤ peelNorm N k j := by
  induction j with
  | zero =>
    simp only [Nat.mul_zero, Nat.sub_zero, peelNorm_zero]
    rw [div_self (Nat.cast_ne_zero.mpr (by omega))]
  | succ j ih =>
    have hkj : k * (j + 1) = k * j + k := by ring
    have hj' : k * j ≤ N := by omega
    have hpos_j : (0 : ℝ) < ((N - k * j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep_le : ((N - k * (j + 1) : ℕ) : ℝ) / ((N - k * j : ℕ) : ℝ) ≤
        ((N - k * j - (k - 1) : ℕ) : ℝ) / ((N - k * j : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (le_of_lt hpos_j)
    have htele : ((N - k * (j + 1) : ℕ) : ℝ) / (N : ℝ) =
        (((N - k * j : ℕ) : ℝ) / (N : ℝ)) *
          (((N - k * (j + 1) : ℕ) : ℝ) / ((N - k * j : ℕ) : ℝ)) := by
      have hne : ((N - k * j : ℕ) : ℝ) ≠ 0 := ne_of_gt hpos_j
      field_simp
    rw [peelNorm_succ, htele]
    exact mul_le_mul (ih hj') hstep_le
      (div_nonneg (Nat.cast_nonneg _) (le_of_lt hpos_j)) (peelNorm_nonneg N k j)

private theorem log_one_sub_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    -u - u ^ 2 ≤ Real.log (1 - u) ∧ Real.log (1 - u) ≤ -u := by
  have h1u : 0 < 1 - u := by linarith
  refine ⟨?_, by linarith [Real.log_le_sub_one_of_pos h1u]⟩
  have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ u + u ^ 2 by nlinarith) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
    div_one] at hsum
  have hpoly : 1 ≤ (1 - u) * (1 + (u + u ^ 2) + (u + u ^ 2) ^ 2 / 2) := by
    have hdiff : (1 - u) * (1 + (u + u ^ 2) + (u + u ^ 2) ^ 2 / 2) - 1 =
        u ^ 2 * (1 - u - u ^ 2 - u ^ 3) / 2 := by ring
    have h1 : 0 ≤ 1 - u - u ^ 2 - u ^ 3 := by nlinarith
    nlinarith
  have hexp : 1 ≤ (1 - u) * Real.exp (u + u ^ 2) :=
    le_trans hpoly (mul_le_mul_of_nonneg_left hsum (le_of_lt h1u))
  have hle : Real.exp (-u - u ^ 2) ≤ 1 - u := by
    rw [show -u - u ^ 2 = -(u + u ^ 2) by ring, Real.exp_neg]
    exact (inv_le_iff_one_le_mul₀' (Real.exp_pos _)).mpr (by linarith)
  calc -u - u ^ 2 = Real.log (Real.exp (-u - u ^ 2)) := (Real.log_exp _).symm
    _ ≤ Real.log (1 - u) := Real.log_le_log (Real.exp_pos _) hle

private theorem abs_exp_sub_exp_le_of_nonpos {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    |Real.exp a - Real.exp b| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (le_of_not_ge hab)
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hab)),
    abs_of_nonpos (sub_nonpos.mpr hab)]
  have h1 : 1 - Real.exp (a - b) ≤ b - a := by linarith [Real.add_one_le_exp (a - b)]
  have h2 : Real.exp b * (1 - Real.exp (a - b)) = Real.exp b - Real.exp a := by
    rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
  have h3 : Real.exp b ≤ 1 := Real.exp_le_one_iff.mpr hb
  have h4 : 0 ≤ 1 - Real.exp (a - b) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  nlinarith

theorem abs_peelNorm_sub_rpow_le {N k j : ℕ} (hk : 3 ≤ k) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hN : 2 * (k : ℝ) ≤ ε * (N : ℝ)) (hj : k * j ≤ N)
    (hrem : ε * (N : ℝ) ≤ ((N - k * j : ℕ) : ℝ)) :
    |peelNorm N k j - (((N - k * j : ℕ) : ℝ) / (N : ℝ)) ^ (((k : ℝ) - 1) / (k : ℝ))| ≤
      (k : ℝ) / (ε ^ 2 * (N : ℝ)) := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by nlinarith
  have hrempos : (0 : ℝ) < ((N - k * j : ℕ) : ℝ) := lt_of_lt_of_le (mul_pos hε hNpos) hrem
  have hrat_pos : 0 < ((N - k * j : ℕ) : ℝ) / (N : ℝ) := div_pos hrempos hNpos
  have hpn_pos : 0 < peelNorm N k j := peelNorm_pos (by omega) hj
  have htele : ((N - k * j : ℕ) : ℝ) / (N : ℝ) =
      ∏ i ∈ Finset.range j, ((N - k * (i + 1) : ℕ) : ℝ) / ((N - k * i : ℕ) : ℝ) := by
    clear hrem hrempos hrat_pos hpn_pos
    induction j with
    | zero => simp [ne_of_gt hNpos]
    | succ j ih =>
      have hkj : k * (j + 1) = k * j + k := by ring
      have hne : ((N - k * j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Finset.prod_range_succ, ← ih (by omega)]; field_simp
  have hmul_lt : ∀ i ∈ Finset.range j, k * i + k ≤ N := fun i hi ↦ by
    calc k * i + k = k * (i + 1) := by ring
    _ ≤ k * j := Nat.mul_le_mul_left k (Finset.mem_range.mp hi)
    _ ≤ N := hj
  have ha_eq : Real.log (peelNorm N k j) =
      ∑ i ∈ Finset.range j, Real.log (1 - ((k : ℝ) - 1) / ((N - k * i : ℕ) : ℝ)) := by
    rw [peelNorm_def, Real.log_prod]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hm := hmul_lt i hi
      have hne : ((N - k * i : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsub : ((N - k * i - (k - 1) : ℕ) : ℝ) = ((N - k * i : ℕ) : ℝ) - ((k : ℝ) - 1) := by
        rw [Nat.cast_sub (by omega : k - 1 ≤ N - k * i), Nat.cast_sub (by omega : 1 ≤ k),
          Nat.cast_one]
      rw [hsub, sub_div, div_self hne]
    · intro i hi; have hm := hmul_lt i hi
      exact ne_of_gt (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))
  have hb_eq : (((k : ℝ) - 1) / (k : ℝ)) * Real.log (((N - k * j : ℕ) : ℝ) / (N : ℝ)) =
      ∑ i ∈ Finset.range j,
        (((k : ℝ) - 1) / (k : ℝ)) * Real.log (1 - (k : ℝ) / ((N - k * i : ℕ) : ℝ)) := by
    rw [htele, Real.log_prod, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hm := hmul_lt i hi
      have hki : k * (i + 1) = k * i + k := by ring
      have hne : ((N - k * i : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsub : ((N - k * (i + 1) : ℕ) : ℝ) = ((N - k * i : ℕ) : ℝ) - (k : ℝ) := by
        rw [show N - k * (i + 1) = N - k * i - k by omega, Nat.cast_sub (by omega)]
      congr 2
      rw [hsub, sub_div, div_self hne]
    · intro i hi
      have hm := hmul_lt i hi
      have hki : k * (i + 1) ≤ k * j := Nat.mul_le_mul_left k (Finset.mem_range.mp hi)
      have hrem_nat : 0 < N - k * j := Nat.cast_pos.mp hrempos
      exact ne_of_gt (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))
  have ha_nonpos : Real.log (peelNorm N k j) ≤ 0 :=
    Real.log_nonpos (le_of_lt hpn_pos) (peelNorm_le_one N k j)
  have hb_nonpos : (((k : ℝ) - 1) / (k : ℝ)) * Real.log (((N - k * j : ℕ) : ℝ) / (N : ℝ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith) (le_of_lt hkpos))
      (Real.log_nonpos (le_of_lt hrat_pos)
        ((div_le_one hNpos).mpr (Nat.cast_le.mpr (Nat.sub_le _ _))))
  have hlog_diff :
      |Real.log (peelNorm N k j) -
        (((k : ℝ) - 1) / (k : ℝ)) * Real.log (((N - k * j : ℕ) : ℝ) / (N : ℝ))| ≤
      (k : ℝ) / (ε ^ 2 * (N : ℝ)) := by
    rw [ha_eq, hb_eq, ← Finset.sum_sub_distrib]
    have hterm : ∀ i ∈ Finset.range j,
        |Real.log (1 - ((k : ℝ) - 1) / ((N - k * i : ℕ) : ℝ)) -
          (((k : ℝ) - 1) / (k : ℝ)) * Real.log (1 - (k : ℝ) / ((N - k * i : ℕ) : ℝ))| ≤
          (k : ℝ) ^ 2 / (ε * (N : ℝ)) ^ 2 := fun i hi ↦ by
      set M : ℝ := ((N - k * i : ℕ) : ℝ)
      have hM_ge : ε * (N : ℝ) ≤ M := le_trans hrem (Nat.cast_le.mpr
        (Nat.sub_le_sub_left (Nat.mul_le_mul_left k (le_of_lt (Finset.mem_range.mp hi))) N))
      have hM_2k : 2 * (k : ℝ) ≤ M := le_trans hN hM_ge
      have hMpos : 0 < M := by linarith
      set u : ℝ := ((k : ℝ) - 1) / M; set v : ℝ := (k : ℝ) / M
      have hu0 : 0 ≤ u := div_nonneg (by linarith) (le_of_lt hMpos)
      have hv0 : 0 ≤ v := div_nonneg (le_of_lt hkpos) (le_of_lt hMpos)
      have huv : u ≤ v := div_le_div_of_nonneg_right (by linarith) (le_of_lt hMpos)
      have hv1 : v ≤ 1 / 2 := (div_le_iff₀ hMpos).mpr (by linarith)
      obtain ⟨hu_lo, hu_hi⟩ := log_one_sub_bounds hu0 (le_trans huv hv1)
      obtain ⟨hv_lo, hv_hi⟩ := log_one_sub_bounds hv0 hv1
      have hlin : (((k : ℝ) - 1) / (k : ℝ)) * v = u := by dsimp [u, v]; field_simp
      have hc0 : 0 ≤ ((k : ℝ) - 1) / (k : ℝ) := div_nonneg (by linarith) (le_of_lt hkpos)
      have hc1 : ((k : ℝ) - 1) / (k : ℝ) ≤ 1 := (div_le_one hkpos).mpr (by linarith)
      have h1 := mul_le_mul_of_nonneg_left hv_lo hc0
      have h2 := mul_le_mul_of_nonneg_left hv_hi hc0
      have h3 : (((k : ℝ) - 1) / (k : ℝ)) * v ^ 2 ≤ v ^ 2 := mul_le_of_le_one_left (sq_nonneg v) hc1
      have h4 : u ^ 2 ≤ v ^ 2 := by nlinarith
      have habs : |Real.log (1 - u) - (((k : ℝ) - 1) / (k : ℝ)) * Real.log (1 - v)| ≤ v ^ 2 :=
        abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      refine le_trans habs ?_
      rw [show v ^ 2 = (k : ℝ) ^ 2 / M ^ 2 by dsimp [v]; rw [div_pow]]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos (mul_pos hε hNpos))
        (pow_le_pow_left₀ (le_of_lt (mul_pos hε hNpos)) hM_ge 2)
    calc |∑ i ∈ Finset.range j,
            (Real.log (1 - ((k : ℝ) - 1) / ((N - k * i : ℕ) : ℝ)) -
              (((k : ℝ) - 1) / (k : ℝ)) * Real.log (1 - (k : ℝ) / ((N - k * i : ℕ) : ℝ)))|
        ≤ ∑ i ∈ Finset.range j,
            |Real.log (1 - ((k : ℝ) - 1) / ((N - k * i : ℕ) : ℝ)) -
              (((k : ℝ) - 1) / (k : ℝ)) * Real.log (1 - (k : ℝ) / ((N - k * i : ℕ) : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range j, (k : ℝ) ^ 2 / (ε * (N : ℝ)) ^ 2 := Finset.sum_le_sum hterm
      _ = (j : ℝ) * ((k : ℝ) ^ 2 / (ε * (N : ℝ)) ^ 2) := by simp
      _ ≤ (k : ℝ) / (ε ^ 2 * (N : ℝ)) := by
          have hjk : (j : ℝ) * (k : ℝ) ≤ (N : ℝ) := by
            have : (k : ℝ) * (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj
            linarith
          have hden : 0 < ε ^ 2 * (N : ℝ) ^ 2 := mul_pos (sq_pos_of_pos hε) (sq_pos_of_pos hNpos)
          have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
          rw [show (j : ℝ) * ((k : ℝ) ^ 2 / (ε * (N : ℝ)) ^ 2) =
              ((j : ℝ) * (k : ℝ)) * (k : ℝ) / (ε ^ 2 * (N : ℝ) ^ 2) by ring,
            show (k : ℝ) / (ε ^ 2 * (N : ℝ)) =
              (N : ℝ) * (k : ℝ) / (ε ^ 2 * (N : ℝ) ^ 2) by field_simp]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hjk (le_of_lt hkpos)) (le_of_lt hden)
  have hexp_eq :
      peelNorm N k j - (((N - k * j : ℕ) : ℝ) / (N : ℝ)) ^ (((k : ℝ) - 1) / (k : ℝ)) =
        Real.exp (Real.log (peelNorm N k j)) -
          Real.exp ((((k : ℝ) - 1) / (k : ℝ)) * Real.log (((N - k * j : ℕ) : ℝ) / (N : ℝ))) := by
    rw [Real.exp_log hpn_pos, Real.rpow_def_of_pos hrat_pos, mul_comm]
  rw [hexp_eq]
  exact le_trans (abs_exp_sub_exp_le_of_nonpos ha_nonpos hb_nonpos) hlog_diff

/-! ### Part 2: Exact Negative-Hypergeometric Mean and Variance on `Equiv.Perm (Fin M)` -/

private theorem card_perm_image_symm_eq {M : ℕ} (W I : Finset (Fin M)) (hcard : I.card = W.card) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin M) ↦ W.image π.symm = I).card =
      W.card.factorial * (M - W.card).factorial := by
  classical
  have hI_iff : ∀ π : Equiv.Perm (Fin M),
      W.image π.symm = I ↔ ∀ p : Fin M, π p ∈ W ↔ p ∈ I := fun π ↦ by
    constructor
    · intro heq p; rw [← heq, Finset.mem_image]
      exact ⟨fun hp ↦ ⟨π p, hp, π.symm_apply_apply p⟩,
        fun ⟨i, hiW, hip⟩ ↦ by rw [← hip, π.apply_symm_apply]; exact hiW⟩
    · intro hiff; ext p; rw [Finset.mem_image]
      exact ⟨fun ⟨i, hiW, hip⟩ ↦ (hiff p).mp (by rw [← hip, π.apply_symm_apply]; exact hiW),
        fun hpI ↦ ⟨π p, (hiff p).mpr hpI, π.symm_apply_apply p⟩⟩
  let toPair : {π : Equiv.Perm (Fin M) // W.image π.symm = I} →
      ({p : Fin M // p ∈ I} ≃ {i : Fin M // i ∈ W}) ×
        ({p : Fin M // p ∉ I} ≃ {i : Fin M // i ∉ W}) := fun ⟨π, hπ⟩ ↦
    have hiff := (hI_iff π).mp hπ
    (⟨fun p ↦ ⟨π p.val, (hiff p.val).mpr p.property⟩,
      fun i ↦ ⟨π.symm i.val, (hiff (π.symm i.val)).mp (by simp [i.property])⟩,
      fun p ↦ Subtype.ext (π.symm_apply_apply p.val),
      fun i ↦ Subtype.ext (π.apply_symm_apply i.val)⟩,
     ⟨fun p ↦ ⟨π p.val, fun hm ↦ p.property ((hiff p.val).mp hm)⟩,
      fun i ↦ ⟨π.symm i.val, fun hm ↦ i.property (by simpa using (hiff (π.symm i.val)).mpr hm)⟩,
      fun p ↦ Subtype.ext (π.symm_apply_apply p.val),
      fun i ↦ Subtype.ext (π.apply_symm_apply i.val)⟩)
  let fromPair : ({p : Fin M // p ∈ I} ≃ {i : Fin M // i ∈ W}) ×
      ({p : Fin M // p ∉ I} ≃ {i : Fin M // i ∉ W}) →
      {π : Equiv.Perm (Fin M) // W.image π.symm = I} := fun ⟨e₁, e₂⟩ ↦
    let π : Equiv.Perm (Fin M) :=
      { toFun := fun p ↦ if hp : p ∈ I then (e₁ ⟨p, hp⟩).val else (e₂ ⟨p, hp⟩).val
        invFun := fun i ↦ if hi : i ∈ W then (e₁.symm ⟨i, hi⟩).val else (e₂.symm ⟨i, hi⟩).val
        left_inv := fun p ↦ by
          by_cases hp : p ∈ I
          · simp [hp, (e₁ ⟨p, hp⟩).property]
          · simp [hp, (e₂ ⟨p, hp⟩).property]
        right_inv := fun i ↦ by
          by_cases hi : i ∈ W
          · simp [hi, (e₁.symm ⟨i, hi⟩).property]
          · simp [hi, (e₂.symm ⟨i, hi⟩).property] }
    ⟨π, (hI_iff π).mpr fun p ↦ by
      by_cases hp : p ∈ I
      · simp [π, hp, (e₁ ⟨p, hp⟩).property]
      · simp [π, hp, (e₂ ⟨p, hp⟩).property]⟩
  let e : {π : Equiv.Perm (Fin M) // W.image π.symm = I} ≃
      ({p : Fin M // p ∈ I} ≃ {i : Fin M // i ∈ W}) ×
        ({p : Fin M // p ∉ I} ≃ {i : Fin M // i ∉ W}) :=
    { toFun := toPair
      invFun := fromPair
      left_inv := fun ⟨π, hπ⟩ ↦ Subtype.ext (Equiv.ext fun p ↦ by
        dsimp [toPair, fromPair]; split_ifs <;> rfl)
      right_inv := fun ⟨e₁, e₂⟩ ↦ Prod.ext
        (Equiv.ext fun ⟨p, hp⟩ ↦ Subtype.ext (by dsimp [toPair, fromPair]; simp [hp]))
        (Equiv.ext fun ⟨p, hp⟩ ↦ Subtype.ext (by dsimp [toPair, fromPair]; simp [hp])) }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod]
  have h1 : Fintype.card ({p : Fin M // p ∈ I} ≃ {i : Fin M // i ∈ W}) = W.card.factorial := by
    have eIW : {p : Fin M // p ∈ I} ≃ {i : Fin M // i ∈ W} :=
      (Fintype.equivFinOfCardEq (n := W.card) (by simp [Fintype.card_coe, hcard])).trans
        (Fintype.equivFinOfCardEq (n := W.card) (by simp [Fintype.card_coe])).symm
    rw [Fintype.card_equiv eIW, Fintype.card_coe, hcard]
  have hcompl_card : ∀ S : Finset (Fin M), Fintype.card {p : Fin M // p ∉ S} = M - S.card :=
    fun S ↦ by rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
  have h2 : Fintype.card ({p : Fin M // p ∉ I} ≃ {i : Fin M // i ∉ W}) =
    (M - W.card).factorial := by
    have eIWc : {p : Fin M // p ∉ I} ≃ {i : Fin M // i ∉ W} :=
      (Fintype.equivFinOfCardEq (n := M - W.card) (by rw [hcompl_card, hcard])).trans
        (Fintype.equivFinOfCardEq (n := M - W.card) (by rw [hcompl_card])).symm
    rw [Fintype.card_equiv eIWc, hcompl_card, hcard]
  rw [h1, h2]

/-- Exact permutation count for the event `scanPos π W r = t`. -/
theorem card_filter_scanPos_eq {M : ℕ} (W : Finset (Fin M)) {r t : ℕ}
    (hr1 : 1 ≤ r) (hrW : r ≤ W.card) (hrt : r ≤ t) (htM : t ≤ M) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin M) ↦ scanPos π W r = t).card =
      (t - 1).choose (r - 1) * (M - t).choose (W.card - r) *
        W.card.factorial * (M - W.card).factorial := by
  classical
  let p₀ : Fin M := ⟨t - 1, by omega⟩
  let Good : Finset (Finset (Fin M)) :=
    Finset.univ.filter fun I : Finset (Fin M) ↦
      I.card = W.card ∧ (I.filter fun p : Fin M ↦ p.val < t).card = r ∧ p₀ ∈ I
  have hiff : ∀ π : Equiv.Perm (Fin M), scanPos π W r = t ↔ W.image π.symm ∈ Good := fun π ↦ by
    rw [scanPos_eq_iff π W hr1 hrW]
    simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.card_image_of_injective W π.symm.injective, Finset.mem_image]
    have hfilt : (W.image π.symm).filter (fun p : Fin M ↦ p.val < t) =
        (W.filter fun i ↦ (π.symm i).val < t).image π.symm := by
      ext p; simp only [Finset.mem_filter, Finset.mem_image]
      exact ⟨fun ⟨⟨i, hiW, hip⟩, hpt⟩ ↦ ⟨i, ⟨hiW, hip.symm ▸ hpt⟩, hip⟩,
        fun ⟨i, ⟨hiW, hilt⟩, hip⟩ ↦ ⟨⟨i, hiW, hip⟩, hip ▸ hilt⟩⟩
    rw [hfilt, Finset.card_image_of_injective _ π.symm.injective]
    refine and_congr_right fun _ ↦ exists_congr fun h ↦ and_congr_right fun _ ↦
      ⟨fun h1 ↦ Fin.ext (by dsimp [p₀]; omega),
       fun h1 ↦ by have := congrArg Fin.val h1; dsimp [p₀] at this; omega⟩
  have hpart : (Finset.univ.filter fun π : Equiv.Perm (Fin M) ↦ scanPos π W r = t) =
      Good.biUnion fun I ↦ Finset.univ.filter fun π : Equiv.Perm (Fin M) ↦ W.image π.symm = I := by
    ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, hiff]
    exact ⟨fun h ↦ ⟨W.image π.symm, h, rfl⟩, fun ⟨I, hI, heq⟩ ↦ heq ▸ hI⟩
  rw [hpart, Finset.card_biUnion fun _ _ _ _ hne ↦
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2),
    Finset.sum_congr rfl fun I hI ↦ card_perm_image_symm_eq W I (Finset.mem_filter.mp hI).2.1,
    Finset.sum_const, smul_eq_mul]
  let L : Finset (Fin M) := Finset.univ.filter fun p : Fin M ↦ p.val < t - 1
  let R : Finset (Fin M) := Finset.univ.filter fun p : Fin M ↦ t ≤ p.val
  have hLcard : L.card = t - 1 := by
    have hL : L = (Finset.range (t - 1)).attach.image
        fun x ↦ ⟨x.val, by have := Finset.mem_range.mp x.property; omega⟩ := by
      ext p; simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      exact ⟨fun hp ↦ ⟨p.val, hp, Fin.ext rfl⟩, fun ⟨_, ha, hq⟩ ↦ hq ▸ ha⟩
    rw [hL, Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (congrArg Fin.val h))]; simp
  have hRcard : R.card = M - t := by
    have hR : R = (Finset.range (M - t)).attach.image
        fun x ↦ ⟨t + x.val, by have := Finset.mem_range.mp x.property; omega⟩ := by
      ext p; simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      exact ⟨fun hp ↦ ⟨p.val - t, by omega, Fin.ext (by dsimp; omega)⟩,
        fun ⟨_, _, hq⟩ ↦ by have := congrArg Fin.val hq; dsimp at this; omega⟩
    rw [hR, Finset.card_image_of_injective _ fun _ _ h ↦
      Subtype.ext (by have := congrArg Fin.val h; dsimp at this; omega)]; simp
  have hGood_card : Good.card = (t - 1).choose (r - 1) * (M - t).choose (W.card - r) := by
    have hbij : Good.card = ((L.powersetCard (r - 1)) ×ˢ (R.powersetCard (W.card - r))).card := by
      refine Finset.card_bij
        (fun I _ ↦ (I.filter fun p ↦ p.val < t - 1, I.filter fun p ↦ t ≤ p.val))
        (fun I hI ↦ ?_) (fun I₁ hI₁ I₂ hI₂ heq ↦ ?_) (fun ⟨I₁, I₂⟩ hmem ↦ ?_)
      · obtain ⟨hIc, hIlt, hp₀I⟩ := (Finset.mem_filter.mp hI).2
        have hlt_eq :
            I.filter (fun p ↦ p.val < t) = insert p₀ (I.filter fun p ↦ p.val < t - 1) := by
          ext p; simp only [Finset.mem_filter, Finset.mem_insert]
          refine ⟨fun ⟨hpI, hpt⟩ ↦ ?_, fun h ↦ ?_⟩
          · by_cases heqp : p = p₀
            · exact Or.inl heqp
            · exact Or.inr ⟨hpI, by have : p.val ≠ t - 1 := fun h ↦ heqp (Fin.ext h); omega⟩
          · rcases h with rfl | ⟨hpI, hpt⟩
            · exact ⟨hp₀I, by dsimp [p₀]; omega⟩
            · exact ⟨hpI, by omega⟩
        have h1c : (I.filter fun p ↦ p.val < t - 1).card = r - 1 := by
          rw [hlt_eq, Finset.card_insert_of_notMem (by simp [p₀])] at hIlt; omega
        have hdisj : Disjoint (I.filter fun p ↦ p.val < t) (I.filter fun p ↦ t ≤ p.val) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
        have hunion : (I.filter fun p ↦ p.val < t) ∪ (I.filter fun p ↦ t ≤ p.val) = I := by
          ext p; simp only [Finset.mem_union, Finset.mem_filter]
          exact ⟨fun h ↦ h.elim And.left And.left,
            fun hp ↦ (lt_or_ge p.val t).elim (fun h ↦ Or.inl ⟨hp, h⟩) (fun h ↦ Or.inr ⟨hp, h⟩)⟩
        have h2c : (I.filter fun p ↦ t ≤ p.val).card = W.card - r := by
          have := Finset.card_union_of_disjoint hdisj; rw [hunion, hIc, hIlt] at this; omega
        exact Finset.mem_product.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨fun _ hp ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, h1c⟩,
           Finset.mem_powersetCard.mpr ⟨fun _ hp ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, h2c⟩⟩
      · obtain ⟨_, _, hp₀1⟩ := (Finset.mem_filter.mp hI₁).2
        obtain ⟨_, _, hp₀2⟩ := (Finset.mem_filter.mp hI₂).2
        have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
        ext p
        rcases lt_trichotomy p.val (t - 1) with hlt | heqp | hgt
        · simpa [Finset.mem_filter, hlt] using Finset.ext_iff.mp h1 p
        · have : p = p₀ := Fin.ext heqp; subst this; exact ⟨fun _ ↦ hp₀2, fun _ ↦ hp₀1⟩
        · have hge : t ≤ p.val := by omega
          simpa [Finset.mem_filter, hge] using Finset.ext_iff.mp h2 p
      · obtain ⟨h1, h2⟩ := Finset.mem_product.mp hmem
        obtain ⟨h1L, h1c⟩ := Finset.mem_powersetCard.mp h1
        obtain ⟨h2R, h2c⟩ := Finset.mem_powersetCard.mp h2
        have h1lt : ∀ p ∈ I₁, p.val < t - 1 := fun p hp ↦ (Finset.mem_filter.mp (h1L hp)).2
        have h2ge : ∀ p ∈ I₂, t ≤ p.val := fun p hp ↦ (Finset.mem_filter.mp (h2R hp)).2
        refine ⟨insert p₀ (I₁ ∪ I₂), ?_, ?_⟩
        · have hdisj : Disjoint I₁ I₂ := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
            have := h1lt p hp1; have := h2ge p hp2; omega
          have hp₀_not : p₀ ∉ I₁ ∪ I₂ := fun hm ↦
            (Finset.mem_union.mp hm).elim
              (fun h ↦ by have := h1lt p₀ h; dsimp [p₀] at this; omega)
              (fun h ↦ by have := h2ge p₀ h; dsimp [p₀] at this; omega)
          have hcardI : (insert p₀ (I₁ ∪ I₂)).card = W.card := by
            rw [Finset.card_insert_of_notMem hp₀_not, Finset.card_union_of_disjoint hdisj,
              h1c, h2c]; omega
          have hfilt_lt : (insert p₀ (I₁ ∪ I₂)).filter (fun p ↦ p.val < t) = insert p₀ I₁ := by
            ext p; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
            refine ⟨fun ⟨h, _⟩ ↦ h.elim Or.inl (fun h' ↦ h'.elim Or.inr
                (fun hp2 ↦ by have := h2ge p hp2; omega)),
              fun h ↦ h.elim (fun heq ↦ ⟨Or.inl heq, by subst heq; dsimp [p₀]; omega⟩)
                (fun hp1 ↦ ⟨Or.inr (Or.inl hp1), by have := h1lt p hp1; omega⟩)⟩
          have hp₀_not1 : p₀ ∉ I₁ := fun hm ↦ by have := h1lt p₀ hm; dsimp [p₀] at this; omega
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcardI, ?_, Finset.mem_insert_self _ _⟩
          rw [hfilt_lt, Finset.card_insert_of_notMem hp₀_not1, h1c]; omega
        · refine Prod.ext ?_ ?_
          · ext p; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
            exact ⟨fun ⟨h, hpt⟩ ↦ h.elim (fun heq ↦ by subst heq; dsimp [p₀] at hpt; omega)
                (fun h' ↦ h'.elim id (fun hp2 ↦ by have := h2ge p hp2; omega)),
              fun hp1 ↦ ⟨Or.inr (Or.inl hp1), h1lt p hp1⟩⟩
          · ext p; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
            exact ⟨fun ⟨h, hpt⟩ ↦ h.elim (fun heq ↦ by subst heq; dsimp [p₀] at hpt; omega)
                (fun h' ↦ h'.elim (fun hp1 ↦ by have := h1lt p hp1; omega) id),
              fun hp2 ↦ ⟨Or.inr (Or.inr hp2), h2ge p hp2⟩⟩
    rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
      hLcard, hRcard]
  rw [hGood_card]; ring

private theorem sum_choose_mul_choose (a : ℕ) :
    ∀ n b : ℕ,
      ∑ i ∈ Finset.range (n + 1), (a + i).choose a * (n - i).choose b =
        (a + n + 1).choose (a + b + 1)
  | 0, 0 => by simp
  | 0, b + 1 => by simp [Nat.choose_eq_zero_of_lt (show a + 1 < a + (b + 1) + 1 by omega)]
  | n + 1, 0 => by
    rw [Finset.sum_range_succ]
    simp only [Nat.choose_zero_right, mul_one]
    have hih := sum_choose_mul_choose a n 0
    simp only [Nat.choose_zero_right, mul_one] at hih
    rw [hih, show a + (n + 1) = a + n + 1 by omega, show a + 0 + 1 = a + 1 by omega,
      Nat.choose_succ_succ (a + n + 1) a, add_comm]
  | n + 1, b + 1 => by
    rw [Finset.sum_range_succ, Nat.sub_self, Nat.choose_zero_succ, mul_zero, add_zero]
    have hstep : ∀ i ∈ Finset.range (n + 1),
        (a + i).choose a * (n + 1 - i).choose (b + 1) =
          (a + i).choose a * (n - i).choose b + (a + i).choose a * (n - i).choose (b + 1) :=
      fun i hi ↦ by
        have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        rw [show n + 1 - i = (n - i) + 1 by omega, Nat.choose_succ_succ, mul_add]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib,
      sum_choose_mul_choose a n b, sum_choose_mul_choose a n (b + 1),
      show a + (n + 1) + 1 = (a + n + 1) + 1 by omega,
      show a + (b + 1) + 1 = (a + b + 1) + 1 by omega,
      Nat.choose_succ_succ (a + n + 1) (a + b + 1)]

private theorem sum_Icc_choose_mul_choose {M A r : ℕ} (hr1 : 1 ≤ r) (hrA : r ≤ A) (hAM : A ≤ M) :
    ∑ t ∈ Finset.Icc r M, (t - 1).choose (r - 1) * (M - t).choose (A - r) = M.choose A := by
  have hbij : ∑ t ∈ Finset.Icc r M, (t - 1).choose (r - 1) * (M - t).choose (A - r) =
      ∑ i ∈ Finset.range (M - r + 1), (r - 1 + i).choose (r - 1) * (M - r - i).choose (A - r) :=
    Finset.sum_bij (fun t _ ↦ t - r)
      (fun t ht ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at ht; omega))
      (fun t₁ ht₁ t₂ ht₂ h ↦ by rw [Finset.mem_Icc] at ht₁ ht₂; omega)
      (fun i hi ↦ ⟨r + i, Finset.mem_Icc.mpr ⟨by omega, by
        have := Finset.mem_range.mp hi; omega⟩, by omega⟩)
      (fun t ht ↦ by
        rw [Finset.mem_Icc] at ht
        rw [show r - 1 + (t - r) = t - 1 by omega, show M - r - (t - r) = M - t by omega])
  rw [hbij, sum_choose_mul_choose (r - 1) (M - r) (A - r)]
  congr 1 <;> omega

private theorem scanPos_mem_Icc {M : ℕ} (π : Equiv.Perm (Fin M)) (W : Finset (Fin M)) {r : ℕ}
    (hr1 : 1 ≤ r) (hrW : r ≤ W.card) : scanPos π W r ∈ Finset.Icc r M := by
  refine Finset.mem_Icc.mpr ⟨?_, scanPos_le π W r⟩
  have hsub : (scanTake π W r).image (fun i ↦ (π.symm i).val) ⊆ Finset.range (scanPos π W r) := by
    intro a ha; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    rw [scanTake_def, Finset.mem_filter] at hi; exact Finset.mem_range.mpr hi.2
  have hle := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injective _ (fun _ _ h ↦ π.symm.injective (Fin.ext h)),
    card_scanTake π W hr1 hrW, Finset.card_range] at hle

private theorem sum_perm_scanPos_fn {M : ℕ} (W : Finset (Fin M)) {r : ℕ}
    (hr1 : 1 ≤ r) (hrW : r ≤ W.card) (f : ℕ → ℝ) :
    ∑ π : Equiv.Perm (Fin M), f (scanPos π W r) =
      ∑ t ∈ Finset.Icc r M,
        (((t - 1).choose (r - 1) * (M - t).choose (W.card - r) *
          W.card.factorial * (M - W.card).factorial : ℕ) : ℝ) * f t := by
  classical
  have hpart : (Finset.univ : Finset (Equiv.Perm (Fin M))) =
      (Finset.Icc r M).biUnion fun t ↦
        Finset.univ.filter fun π : Equiv.Perm (Fin M) ↦ scanPos π W r = t := by
    ext π; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
    exact ⟨scanPos π W r, scanPos_mem_Icc π W hr1 hrW, rfl⟩
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion fun _ _ _ _ hne ↦
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [Finset.sum_congr rfl fun π hπ ↦ by rw [(Finset.mem_filter.mp hπ).2], Finset.sum_const,
    nsmul_eq_mul,
      card_filter_scanPos_eq W hr1 hrW (Finset.mem_Icc.mp ht).1 (Finset.mem_Icc.mp ht).2]

private theorem succ_mul_choose_eq (n k : ℕ) :
    (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt (show 1 < k + 1 + 1 by omega)]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      rw [Nat.choose_succ_succ (n + 1) (k + 1)]
      calc (n + 1 + 1) * (n + 1).choose (k + 1)
          = (n + 1) * (n.choose k + n.choose (k + 1)) + (n + 1).choose (k + 1) := by
            rw [add_mul, one_mul]; rfl
        _ = (n + 1) * n.choose k + (n + 1) * n.choose (k + 1) + (n + 1).choose (k + 1) := by ring
        _ = (n + 1).choose (k + 1) * (k + 1) + (n + 1).choose (k + 1 + 1) * (k + 1 + 1) +
              (n + 1).choose (k + 1) := by rw [h1, h2]
        _ = ((n + 1).choose (k + 1) + (n + 1).choose (k + 1 + 1)) * (k + 1 + 1) := by ring

private theorem sum_Icc_moment1 {M A r : ℕ} (hr1 : 1 ≤ r) (hrA : r ≤ A) (hAM : A ≤ M) :
    ∑ t ∈ Finset.Icc r M,
        (M - t + 1) * ((t - 1).choose (r - 1) * (M - t).choose (A - r)) =
      (A - r + 1) * (M + 1).choose (A + 1) := by
  have h1 : ∀ t ∈ Finset.Icc r M,
      (M - t + 1) * ((t - 1).choose (r - 1) * (M - t).choose (A - r)) =
        (A - r + 1) * ((t - 1).choose (r - 1) * (M + 1 - t).choose (A + 1 - r)) := fun t ht ↦ by
    have htM : t ≤ M := (Finset.mem_Icc.mp ht).2
    have hch := succ_mul_choose_eq (M - t) (A - r)
    rw [show M + 1 - t = (M - t) + 1 by omega, show A + 1 - r = (A - r) + 1 by omega]
    calc (M - t + 1) * ((t - 1).choose (r - 1) * (M - t).choose (A - r))
        = (t - 1).choose (r - 1) * ((M - t + 1) * (M - t).choose (A - r)) := by ring
      _ = (t - 1).choose (r - 1) * ((M - t + 1).choose (A - r + 1) * (A - r + 1)) := by rw [hch]
      _ = (A - r + 1) * ((t - 1).choose (r - 1) * (M - t + 1).choose (A - r + 1)) := by ring
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  have hext : Finset.Icc r (M + 1) = insert (M + 1) (Finset.Icc r M) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hzero : (M + 1 - 1).choose (r - 1) * (M + 1 - (M + 1)).choose (A + 1 - r) = 0 := by
    rw [Nat.sub_self, Nat.choose_eq_zero_of_lt (by omega : 0 < A + 1 - r), mul_zero]
  have hsum := sum_Icc_choose_mul_choose (M := M + 1) (A := A + 1) (r :=
    r) hr1 (by omega) (by omega)
  rw [hext, Finset.sum_insert (by simp), hzero, zero_add] at hsum; rw [hsum]

private theorem sum_Icc_moment2 {M A r : ℕ} (hr1 : 1 ≤ r) (hrA : r ≤ A) (hAM : A ≤ M) :
    ∑ t ∈ Finset.Icc r M,
        (M - t + 1) * (M - t + 2) * ((t - 1).choose (r - 1) * (M - t).choose (A - r)) =
      (A - r + 1) * (A - r + 2) * (M + 2).choose (A + 2) := by
  have h1 : ∀ t ∈ Finset.Icc r M,
      (M - t + 1) * (M - t + 2) * ((t - 1).choose (r - 1) * (M - t).choose (A - r)) =
        (A - r + 1) * (A - r + 2) *
          ((t - 1).choose (r - 1) * (M + 2 - t).choose (A + 2 - r)) := fun t ht ↦ by
    have htM : t ≤ M := (Finset.mem_Icc.mp ht).2
    have hch1 := succ_mul_choose_eq (M - t) (A - r)
    have hch2 := succ_mul_choose_eq (M - t + 1) (A - r + 1)
    rw [show M + 2 - t = (M - t + 1) + 1 by omega, show A + 2 - r = (A - r + 1) + 1 by omega]
    calc (M - t + 1) * (M - t + 2) * ((t - 1).choose (r - 1) * (M - t).choose (A - r))
        = (t - 1).choose (r - 1) * (M - t + 2) * ((M - t + 1) * (M - t).choose (A - r)) := by ring
      _ = (t - 1).choose (r - 1) * (M - t + 2) *
            ((M - t + 1).choose (A - r + 1) * (A - r + 1)) := by rw [hch1]
      _ = (t - 1).choose (r - 1) * (A - r + 1) *
            (((M - t + 1) + 1) * (M - t + 1).choose (A - r + 1)) := by ring
      _ = (t - 1).choose (r - 1) * (A - r + 1) *
            ((M - t + 1 + 1).choose (A - r + 1 + 1) * (A - r + 1 + 1)) := by rw [hch2]
      _ = (A - r + 1) * (A - r + 2) *
            ((t - 1).choose (r - 1) * (M - t + 1 + 1).choose (A - r + 1 + 1)) := by ring
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  have hext1 : Finset.Icc r (M + 2) = insert (M + 2) (Finset.Icc r (M + 1)) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hext2 : Finset.Icc r (M + 1) = insert (M + 1) (Finset.Icc r M) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hz2 : (M + 2 - 1).choose (r - 1) * (M + 2 - (M + 2)).choose (A + 2 - r) = 0 := by
    rw [Nat.sub_self, Nat.choose_eq_zero_of_lt (by omega : 0 < A + 2 - r), mul_zero]
  have hz1 : (M + 1 - 1).choose (r - 1) * (M + 2 - (M + 1)).choose (A + 2 - r) = 0 := by
    rw [show M + 2 - (M + 1) = 1 by omega,
      Nat.choose_eq_zero_of_lt (by omega : 1 < A + 2 - r), mul_zero]
  have hsum := sum_Icc_choose_mul_choose (M := M + 2) (A := A + 2) (r :=
    r) hr1 (by omega) (by omega)
  rw [hext1, Finset.sum_insert (by simp), hz2, zero_add,
    hext2, Finset.sum_insert (by simp), hz1, zero_add] at hsum; rw [hsum]

/-- Exact sum of `M - scanPos π W r + 1` over all permutations `π : Equiv.Perm (Fin M)`. -/
theorem negHypergeom_sum_succ {M : ℕ} (W : Finset (Fin M)) {r : ℕ}
    (hr1 : 1 ≤ r) (hrW : r ≤ W.card) :
    ∑ π : Equiv.Perm (Fin M), ((M - scanPos π W r + 1 : ℕ) : ℝ) =
      (M.factorial : ℝ) * (((W.card - r + 1 : ℕ) : ℝ) / ((W.card + 1 : ℕ) : ℝ)) *
        ((M + 1 : ℕ) : ℝ) := by
  set A := W.card
  have hAM : A ≤ M := by simpa using Finset.card_le_univ W
  rw [sum_perm_scanPos_fn W hr1 hrW fun t ↦ ((M - t + 1 : ℕ) : ℝ)]
  have hcast : ∑ t ∈ Finset.Icc r M,
      (((t - 1).choose (r - 1) * (M - t).choose (A - r) *
        A.factorial * (M - A).factorial : ℕ) : ℝ) * ((M - t + 1 : ℕ) : ℝ) =
      ((A.factorial * (M - A).factorial : ℕ) : ℝ) *
        ((∑ t ∈ Finset.Icc r M,
          (M - t + 1) * ((t - 1).choose (r - 1) * (M - t).choose (A - r)) : ℕ) : ℝ) := by
    rw [Nat.cast_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_; push_cast; ring
  rw [hcast, sum_Icc_moment1 hr1 hrW hAM]
  have hch_nat : (M + 1).choose (A + 1) * (A.factorial * (M - A).factorial) * (A + 1) =
      M.factorial * (M + 1) := by
    calc (M + 1).choose (A + 1) * (A.factorial * (M - A).factorial) * (A + 1)
        = ((M + 1).choose (A + 1) * (A + 1)) * (A.factorial * (M - A).factorial) := by ring
      _ = ((M + 1) * M.choose A) * (A.factorial * (M - A).factorial) := by
          rw [succ_mul_choose_eq]
      _ = (M.choose A * A.factorial * (M - A).factorial) * (M + 1) := by ring
      _ = M.factorial * (M + 1) := by rw [Nat.choose_mul_factorial_mul_factorial hAM]
  have hch_real : (((M + 1).choose (A + 1) : ℕ) : ℝ) * (A.factorial : ℝ) *
      ((M - A).factorial : ℝ) * ((A + 1 : ℕ) : ℝ) = (M.factorial : ℝ) * ((M + 1 : ℕ) : ℝ) := by
    have : (((M + 1).choose (A + 1) * (A.factorial * (M - A).factorial) * (A + 1) : ℕ) : ℝ) =
        ((M.factorial * (M + 1) : ℕ) : ℝ) := by exact_mod_cast hch_nat
    simpa [Nat.cast_mul, mul_assoc] using this
  have hA1 : ((A + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero A)
  rw [Nat.cast_mul, Nat.cast_mul]
  field_simp
  linear_combination hch_real

/-- Exact variance upper bound for `M - scanPos π W r + 1` over `Equiv.Perm (Fin M)`. -/
theorem negHypergeom_var_le {M : ℕ} (W : Finset (Fin M)) {r : ℕ}
    (hr1 : 1 ≤ r) (hrW : r ≤ W.card) :
    ∑ π : Equiv.Perm (Fin M),
        (((M - scanPos π W r + 1 : ℕ) : ℝ) -
          (((W.card - r + 1 : ℕ) : ℝ) / ((W.card + 1 : ℕ) : ℝ)) * ((M + 1 : ℕ) : ℝ)) ^ 2 ≤
      (M.factorial : ℝ) * (r : ℝ) * (((M + 1 : ℕ) : ℝ) ^ 2) / (((W.card + 1 : ℕ) : ℝ) ^ 2) := by
  set A := W.card
  have hAM : A ≤ M := by simpa using Finset.card_le_univ W
  set μ : ℝ := (((A - r + 1 : ℕ) : ℝ) / ((A + 1 : ℕ) : ℝ)) * ((M + 1 : ℕ) : ℝ)
  have hsum1 : ∑ π : Equiv.Perm (Fin M), ((M - scanPos π W r + 1 : ℕ) : ℝ) =
      (M.factorial : ℝ) * μ := by simpa [A, μ, mul_assoc] using negHypergeom_sum_succ W hr1 hrW
  have hsum2 : ∑ π : Equiv.Perm (Fin M),
      ((M - scanPos π W r + 1 : ℕ) : ℝ) * (((M - scanPos π W r + 1 : ℕ) : ℝ) + 1) =
      (M.factorial : ℝ) *
        ((((A - r + 1 : ℕ) : ℝ) * ((A - r + 2 : ℕ) : ℝ)) /
          (((A + 1 : ℕ) : ℝ) * ((A + 2 : ℕ) : ℝ))) *
        (((M + 1 : ℕ) : ℝ) * ((M + 2 : ℕ) : ℝ)) := by
    rw [sum_perm_scanPos_fn W hr1 hrW fun t ↦
      ((M - t + 1 : ℕ) : ℝ) * (((M - t + 1 : ℕ) : ℝ) + 1)]
    have hcast : ∑ t ∈ Finset.Icc r M,
        (((t - 1).choose (r - 1) * (M - t).choose (A - r) *
          A.factorial * (M - A).factorial : ℕ) : ℝ) *
          (((M - t + 1 : ℕ) : ℝ) * (((M - t + 1 : ℕ) : ℝ) + 1)) =
        ((A.factorial * (M - A).factorial : ℕ) : ℝ) *
          ((∑ t ∈ Finset.Icc r M,
            (M - t + 1) * (M - t + 2) *
              ((t - 1).choose (r - 1) * (M - t).choose (A - r)) : ℕ) : ℝ) := by
      rw [Nat.cast_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_; push_cast; ring
    rw [hcast, sum_Icc_moment2 hr1 hrW hAM]
    have hch_nat : (M + 2).choose (A + 2) * (A.factorial * (M - A).factorial) *
        ((A + 1) * (A + 2)) = M.factorial * ((M + 1) * (M + 2)) := by
      calc (M + 2).choose (A + 2) * (A.factorial * (M - A).factorial) * ((A + 1) * (A + 2))
          = ((M + 2).choose (A + 2) * (A + 2)) * (A + 1) * (A.factorial * (M - A).factorial) := by
            ring
        _ = ((M + 2) * (M + 1).choose (A + 1)) * (A + 1) *
              (A.factorial * (M - A).factorial) := by rw [succ_mul_choose_eq (M + 1) (A + 1)]
        _ = (M + 2) * ((M + 1).choose (A + 1) * (A + 1)) *
              (A.factorial * (M - A).factorial) := by ring
        _ = (M + 2) * ((M + 1) * M.choose A) * (A.factorial * (M - A).factorial) := by
            rw [succ_mul_choose_eq M A]
        _ = (M.choose A * A.factorial * (M - A).factorial) * ((M + 1) * (M + 2)) := by ring
        _ = M.factorial * ((M + 1) * (M + 2)) := by rw [Nat.choose_mul_factorial_mul_factorial hAM]
    have hch_real : (((M + 2).choose (A + 2) : ℕ) : ℝ) * (A.factorial : ℝ) *
        ((M - A).factorial : ℝ) * ((A + 1 : ℕ) : ℝ) * ((A + 2 : ℕ) : ℝ) =
        (M.factorial : ℝ) * ((M + 1 : ℕ) : ℝ) * ((M + 2 : ℕ) : ℝ) := by
      have : (((M + 2).choose (A + 2) * (A.factorial * (M - A).factorial) *
          ((A + 1) * (A + 2)) : ℕ) : ℝ) = ((M.factorial * ((M + 1) * (M + 2)) : ℕ) : ℝ) := by
        exact_mod_cast hch_nat
      simpa [Nat.cast_mul, mul_assoc] using this
    have hA1 : ((A + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero A)
    have hA2 : ((A + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
    field_simp
    linear_combination hch_real
  have hexpand : ∑ π : Equiv.Perm (Fin M), (((M - scanPos π W r + 1 : ℕ) : ℝ) - μ) ^ 2 =
      (∑ π : Equiv.Perm (Fin M),
        ((M - scanPos π W r + 1 : ℕ) : ℝ) * (((M - scanPos π W r + 1 : ℕ) : ℝ) + 1)) -
      (2 * μ + 1) * (∑ π : Equiv.Perm (Fin M), ((M - scanPos π W r + 1 : ℕ) : ℝ)) +
      (M.factorial : ℝ) * μ ^ 2 := by
    have hterm : ∀ π : Equiv.Perm (Fin M),
        (((M - scanPos π W r + 1 : ℕ) : ℝ) - μ) ^ 2 =
          ((M - scanPos π W r + 1 : ℕ) : ℝ) * (((M - scanPos π W r + 1 : ℕ) : ℝ) + 1) -
            (2 * μ + 1) * ((M - scanPos π W r + 1 : ℕ) : ℝ) + μ ^ 2 := fun _ ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [hexpand, hsum2, hsum1]
  have hAr : ((A - r : ℕ) : ℝ) = (A : ℝ) - (r : ℝ) := Nat.cast_sub hrW
  have hA1 : (0 : ℝ) < (A : ℝ) + 1 := by positivity
  have hA2 : (0 : ℝ) < (A : ℝ) + 2 := by positivity
  have hvar_eq :
      (M.factorial : ℝ) *
        ((((A - r + 1 : ℕ) : ℝ) * ((A - r + 2 : ℕ) : ℝ)) /
          (((A + 1 : ℕ) : ℝ) * ((A + 2 : ℕ) : ℝ))) *
        (((M + 1 : ℕ) : ℝ) * ((M + 2 : ℕ) : ℝ)) -
      (2 * μ + 1) * ((M.factorial : ℝ) * μ) + (M.factorial : ℝ) * μ ^ 2 =
      (M.factorial : ℝ) *
        ((((A : ℝ) - (r : ℝ) + 1) * (r : ℝ) * ((M : ℝ) - (A : ℝ)) * ((M : ℝ) + 1)) /
          (((A : ℝ) + 1) ^ 2 * ((A : ℝ) + 2))) := by
    dsimp [μ]; simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, hAr]
    have hA1ne : (A : ℝ) + 1 ≠ 0 := ne_of_gt hA1
    have hA2ne : (A : ℝ) + 2 ≠ 0 := ne_of_gt hA2
    field_simp; ring
  rw [hvar_eq]; simp only [Nat.cast_add, Nat.cast_one]
  have hr1' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hrA' : (r : ℝ) ≤ (A : ℝ) := by exact_mod_cast hrW
  have hAM' : (A : ℝ) ≤ (M : ℝ) := by exact_mod_cast hAM
  have hA0 : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg A
  have hnum_le :
      ((A : ℝ) - (r : ℝ) + 1) * (r : ℝ) * ((M : ℝ) - (A : ℝ)) * ((M : ℝ) + 1) ≤
        ((A : ℝ) + 2) * (r : ℝ) * ((M : ℝ) + 1) ^ 2 := by
    have h1 : ((A : ℝ) - (r : ℝ) + 1) * (r : ℝ) ≤ ((A : ℝ) + 2) * (r : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg r)
    have h2 : ((M : ℝ) - (A : ℝ)) * ((M : ℝ) + 1) ≤ ((M : ℝ) + 1) ^ 2 := by nlinarith
    calc ((A : ℝ) - (r : ℝ) + 1) * (r : ℝ) * ((M : ℝ) - (A : ℝ)) * ((M : ℝ) + 1)
        = (((A : ℝ) - (r : ℝ) + 1) * (r : ℝ)) * (((M : ℝ) - (A : ℝ)) * ((M : ℝ) + 1)) := by ring
      _ ≤ (((A : ℝ) + 2) * (r : ℝ)) * ((M : ℝ) + 1) ^ 2 :=
          mul_le_mul h1 h2 (by nlinarith) (by positivity)
      _ = ((A : ℝ) + 2) * (r : ℝ) * ((M : ℝ) + 1) ^ 2 := by ring
  have hfrac :
      (((A : ℝ) - (r : ℝ) + 1) * (r : ℝ) * ((M : ℝ) - (A : ℝ)) * ((M : ℝ) + 1)) /
          (((A : ℝ) + 1) ^ 2 * ((A : ℝ) + 2)) ≤
        (r : ℝ) * ((M : ℝ) + 1) ^ 2 / ((A : ℝ) + 1) ^ 2 := by
    have hA2ne : (A : ℝ) + 2 ≠ 0 := ne_of_gt hA2
    rw [show (r : ℝ) * ((M : ℝ) + 1) ^ 2 / ((A : ℝ) + 1) ^ 2 =
        (((A : ℝ) + 2) * (r : ℝ) * ((M : ℝ) + 1) ^ 2) /
          (((A : ℝ) + 1) ^ 2 * ((A : ℝ) + 2)) by field_simp]
    exact div_le_div_of_nonneg_right hnum_le (le_of_lt (mul_pos (sq_pos_of_pos hA1) hA2))
  calc (M.factorial : ℝ) *
          ((((A : ℝ) - (r : ℝ) + 1) * (r : ℝ) * ((M : ℝ) - (A : ℝ)) * ((M : ℝ) + 1)) /
            (((A : ℝ) + 1) ^ 2 * ((A : ℝ) + 2)))
      ≤ (M.factorial : ℝ) * ((r : ℝ) * ((M : ℝ) + 1) ^ 2 / ((A : ℝ) + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg _)
    _ = (M.factorial : ℝ) * (r : ℝ) * ((M : ℝ) + 1) ^ 2 / ((A : ℝ) + 1) ^ 2 := by ring

/-! ### Part 3: Stopped Martingale, Orthogonality, and Chebyshev Bound -/

/-- The stopped peeling martingale
`(k * m - peelPtr x π (min j (peelStopTime x π)) +
  1) / peelNorm (k * m) k (min j (peelStopTime x π))`. -/
noncomputable def peelStoppedMartingale {m n k : ℕ} (x : Fin (k * m) → Fin n)
    (π : Equiv.Perm (Fin (k * m))) (j : ℕ) : ℝ :=
  ((k * m - peelPtr x π (min j (peelStopTime x π)) + 1 : ℕ) : ℝ) /
    peelNorm (k * m) k (min j (peelStopTime x π))

theorem peelStoppedMartingale_def {m n k : ℕ} (x : Fin (k * m) → Fin n)
    (π : Equiv.Perm (Fin (k * m))) (j : ℕ) :
    peelStoppedMartingale x π j =
      ((k * m - peelPtr x π (min j (peelStopTime x π)) + 1 : ℕ) : ℝ) /
        peelNorm (k * m) k (min j (peelStopTime x π)) := by rfl

@[simp]
theorem peelStoppedMartingale_zero {m n k : ℕ} (x : Fin (k * m) → Fin n)
    (π : Equiv.Perm (Fin (k * m))) :
    peelStoppedMartingale x π 0 = ((k * m + 1 : ℕ) : ℝ) := by
  simp [peelStoppedMartingale_def, peelPtr_zero, peelNorm_zero]

private def peelHist {m n k : ℕ} (x : Fin (k * m) → Fin n) (j : ℕ)
    (π : Equiv.Perm (Fin (k * m))) : ℕ × (Fin (k * m) → Option (Fin (k * m))) :=
  (peelPtr x π j, fun a ↦ if a.val < peelPtr x π j then some (π a) else none)

private theorem peel_congr_prefix {m n k : ℕ} (hk : 2 ≤ k) (x : Fin (k * m) → Fin n)
    {π₁ π₂ : Equiv.Perm (Fin (k * m))} {j : ℕ} (hj : j ≤ m)
    (hpre : ∀ a : Fin (k * m), a.val < peelPtr x π₁ j → π₁ a = π₂ a) :
    ∀ i ≤ j, peelAlive x π₂ i = peelAlive x π₁ i ∧ peelPtr x π₂ i = peelPtr x π₁ i := by
  intro i
  induction i with
  | zero => intro _; simp [peelAlive_zero, peelPtr_zero]
  | succ i ih =>
    intro hij
    have him : i < m := by omega
    obtain ⟨hA, _⟩ := ih (Nat.le_of_lt hij)
    have hmul : k * i + k ≤ k * m := by
      calc k * i + k = k * (i + 1) := by ring
      _ ≤ k * m := Nat.mul_le_mul_left k him
    have hcard1 : (peelAlive x π₁ i).card = k * m - k * i :=
      peelAlive_card hk x π₁ (Nat.le_of_lt him)
    have hge1 : k ≤ (peelAlive x π₁ i).card := by omega
    have hge2 : k ≤ (peelAlive x π₂ i).card := by rw [hA]; exact hge1
    rw [peelAlive_succ_of_le hk x π₁ i hge1, peelAlive_succ_of_le hk x π₂ i hge2,
      peelPtr_succ_of_le hk x π₁ i hge1, peelPtr_succ_of_le hk x π₂ i hge2]
    have hne1 : (peelAlive x π₁ i).Nonempty := Finset.card_pos.mp (by omega)
    set h₀ := peelAnchor x (peelAlive x π₁ i) hne1
    have hh₀ : h₀ ∈ peelAlive x π₁ i := peelAnchor_mem x _ hne1
    have hptr_le : scanPos π₁ ((peelAlive x π₁ i).erase h₀) (k - 1) ≤ peelPtr x π₁ j := by
      rw [← peelPtr_succ_of_le hk x π₁ i hge1]; exact peelPtr_mono hk x π₁ hij hj
    have hsc := scanPos_congr_prefix (π₁ := π₁) (π₂ := π₂) ((peelAlive x π₁ i).erase h₀)
      (r := k - 1) (by omega) (by rw [Finset.card_erase_of_mem hh₀]; omega)
      (fun a ha ↦ hpre a (lt_of_lt_of_le ha hptr_le))
    have hanc : peelAnchor x (peelAlive x π₂ i) (Finset.card_pos.mp (by omega)) = h₀ := by
      congr 1
    rw [hanc, hA, hsc.1, hsc.2]; exact ⟨rfl, rfl⟩

private theorem peelHist_eq_iff_prefix {m n k : ℕ} (hk : 2 ≤ k) (x : Fin (k * m) → Fin n)
    {j : ℕ} (hj : j ≤ m) (π₀ π : Equiv.Perm (Fin (k * m))) :
    peelHist x j π = peelHist x j π₀ ↔
      ∀ a : Fin (k * m), a.val < peelPtr x π₀ j → π a = π₀ a := by
  constructor
  · intro heq a ha
    have ht : peelPtr x π j = peelPtr x π₀ j := congrArg Prod.fst heq
    have hf := congrFun (congrArg Prod.snd heq) a
    dsimp [peelHist] at hf; simp only [ht, ha, ↓reduceIte] at hf
    exact Option.some.inj hf
  · intro hpre
    have hcongr := peel_congr_prefix hk x hj (fun a ha ↦ (hpre a ha).symm) j le_rfl
    refine Prod.ext hcongr.2 (funext fun a ↦ ?_)
    dsimp [peelHist]; rw [hcongr.2]
    split_ifs with ha
    · rw [hpre a ha]
    · rfl

private theorem stopTime_congr_of_alive {m n k : ℕ} (hk : 2 ≤ k) (x : Fin (k * m) → Fin n)
    {π₁ π₂ : Equiv.Perm (Fin (k * m))} {j : ℕ}
    (halive : ∀ i ≤ j, peelAlive x π₁ i = peelAlive x π₂ i) :
    min j (peelStopTime x π₁) = min j (peelStopTime x π₂) ∧
      (j < peelStopTime x π₁ ↔ j < peelStopTime x π₂) := by
  have hle : ∀ {p q : Equiv.Perm (Fin (k * m))},
      (∀ i ≤ j, peelAlive x p i = peelAlive x q i) →
      peelStopTime x p ≤ j → peelStopTime x q ≤ peelStopTime x p := by
    intro p q hA hsp
    by_contra hlt; push Not at hlt
    have hne := lightHalfEdges_nonempty_of_lt_stop x q hlt
    rw [← hA _ hsp, lightHalfEdges_peelAlive_stop hk x p] at hne
    exact Finset.not_nonempty_empty hne
  by_cases h1 : peelStopTime x π₁ ≤ j
  · have h21 := hle halive h1
    have h12 := hle (fun i hi ↦ (halive i hi).symm) (le_trans h21 h1)
    have heq : peelStopTime x π₁ = peelStopTime x π₂ := le_antisymm h12 h21
    exact ⟨by rw [heq], by rw [heq]⟩
  · have h2 : ¬ peelStopTime x π₂ ≤ j := fun h2 ↦ by
      have := hle (fun i hi ↦ (halive i hi).symm) h2; omega
    exact ⟨by omega, by omega⟩

private def shiftPerm {N t : ℕ} (ht : t ≤ N) (σ : Equiv.Perm (Fin (N - t))) :
    Equiv.Perm (Fin N) where
  toFun a :=
    if h : a.val < t then a
    else ⟨t + (σ ⟨a.val - t, by omega⟩).val, by have := (σ ⟨a.val - t, by omega⟩).isLt; omega⟩
  invFun a :=
    if h : a.val < t then a
    else ⟨t + (σ.symm ⟨a.val - t, by omega⟩).val,
      by have := (σ.symm ⟨a.val - t, by omega⟩).isLt; omega⟩
  left_inv a := by
    by_cases h : a.val < t
    · simp [h]
    · simp only [dite_eq_right_of_eq_false (eq_false h)]
      have hge : ¬ t + (σ ⟨a.val - t, by omega⟩).val < t := by omega
      simp only [dite_eq_right_of_eq_false (eq_false hge)]
      apply Fin.ext; dsimp
      have hq : (⟨t + (σ ⟨a.val - t, by omega⟩).val - t, by omega⟩ : Fin (N - t)) =
          σ ⟨a.val - t, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hq, σ.symm_apply_apply]; dsimp; omega
  right_inv a := by
    by_cases h : a.val < t
    · simp [h]
    · simp only [dite_eq_right_of_eq_false (eq_false h)]
      have hge : ¬ t + (σ.symm ⟨a.val - t, by omega⟩).val < t := by omega
      simp only [dite_eq_right_of_eq_false (eq_false hge)]
      apply Fin.ext; dsimp
      have hq : (⟨t + (σ.symm ⟨a.val - t, by omega⟩).val - t, by omega⟩ : Fin (N - t)) =
          σ.symm ⟨a.val - t, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hq, σ.apply_symm_apply]; dsimp; omega

private theorem scanPos_shiftPerm {N t : ℕ} (ht : t ≤ N) (π₀ : Equiv.Perm (Fin N))
    (σ : Equiv.Perm (Fin (N - t))) (S : Finset (Fin N)) {r : ℕ}
    (hr1 : 1 ≤ r) (hrS : r ≤ S.card) (hsub : S ⊆ suffixSet π₀ t) :
    let W : Finset (Fin (N - t)) :=
      Finset.univ.filter fun q : Fin (N - t) ↦ π₀ ⟨t + q.val, by omega⟩ ∈ S
    W.card = S.card ∧ scanPos ((shiftPerm ht σ).trans π₀) S r = t + scanPos σ W r := by
  intro W
  let emb : Fin (N - t) → Fin N := fun q ↦ π₀ ⟨t + q.val, by omega⟩
  have hemb_inj : Function.Injective emb := fun _ _ h ↦
    Fin.ext (by have := congrArg Fin.val (π₀.injective h); dsimp at this; omega)
  have hW_img : W.image emb = S := by
    ext i; simp only [W, emb, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨_, hqS, h⟩ ↦ h ▸ hqS, fun hiS ↦ ?_⟩
    have hge := (mem_suffixSet π₀ t i).mp (hsub hiS)
    have hfin : (⟨t + ((π₀.symm i).val - t), by omega⟩ : Fin N) = π₀.symm i :=
      Fin.ext (by dsimp; omega)
    exact ⟨⟨(π₀.symm i).val -
      t, by omega⟩, by simpa [hfin] using hiS, by rw [hfin, π₀.apply_symm_apply]⟩
  have hWcard : W.card = S.card := by rw [← hW_img, Finset.card_image_of_injective W hemb_inj]
  refine ⟨hWcard, ?_⟩
  have hsymm_emb : ∀ q : Fin (N - t),
      (((shiftPerm ht σ).trans π₀).symm (emb q)).val = t + (σ.symm q).val := fun q ↦ by
    simp only [emb, Equiv.symm_trans_apply, π₀.symm_apply_apply, shiftPerm, Equiv.coe_fn_symm_mk]
    have hnot : ¬ t + q.val < t := by omega
    rw [dite_eq_right_of_eq_false (eq_false hnot)]
    exact congrArg (fun a ↦ t + (σ.symm a).val) (Fin.ext (by dsimp; omega))
  rw [scanPos_eq_iff _ S hr1 hrS]
  obtain ⟨hcardW, q₀, hq₀W, hq₀eq⟩ := scanPos_spec σ W hr1 (hWcard ▸ hrS)
  refine ⟨?_, ⟨emb q₀, (Finset.mem_filter.mp hq₀W).2, by rw [hsymm_emb q₀]; omega⟩⟩
  have hfilt : S.filter (fun i ↦ (((shiftPerm ht σ).trans π₀).symm i).val < t + scanPos σ W r) =
      (scanTake σ W r).image emb := by
    ext i; simp only [Finset.mem_filter, Finset.mem_image, scanTake_def]
    constructor
    · rintro ⟨hiS, hilt⟩
      have hge := (mem_suffixSet π₀ t i).mp (hsub hiS)
      let q : Fin (N - t) := ⟨(π₀.symm i).val - t, by omega⟩
      have hembq : emb q = i := by
        dsimp [emb, q]
        have hfin : (⟨t + ((π₀.symm i).val - t), by omega⟩ : Fin N) = π₀.symm i :=
          Fin.ext (by dsimp; omega)
        rw [hfin, π₀.apply_symm_apply]
      rw [← hembq, hsymm_emb q] at hilt
      refine ⟨q, ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by omega⟩, hembq⟩
      change emb q ∈ S; rwa [hembq]
    · rintro ⟨q, ⟨hqW, hqlt⟩, rfl⟩
      exact ⟨(Finset.mem_filter.mp hqW).2, by rw [hsymm_emb q]; omega⟩
  rw [hfilt, Finset.card_image_of_injective _ hemb_inj, hcardW]

private theorem peel_fiber_step {m n k : ℕ} (hk : 3 ≤ k) (x : Fin (k * m) → Fin n)
    {j : ℕ} (hjm : j < m) (π₀ : Equiv.Perm (Fin (k * m)))
    (C : Finset (Equiv.Perm (Fin (k * m))))
    (hC : C = Finset.univ.filter fun π ↦ peelHist x j π = peelHist x j π₀) :
    (∑ π ∈ C, (peelStoppedMartingale x π (j + 1) - peelStoppedMartingale x π j) = 0) ∧
    (∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      2 * (k : ℝ) ≤ ε * ((k * m : ℕ) : ℝ) →
      ε * ((k * m : ℕ) : ℝ) ≤ ((k * m - k * (j + 1) : ℕ) : ℝ) →
      ∑ π ∈ C, (peelStoppedMartingale x π (j + 1) - peelStoppedMartingale x π j) ^ 2 ≤
        (C.card : ℝ) * (4 * (k : ℝ) / ε ^ 4)) := by
  have hk2 : 2 ≤ k := by omega
  have hjle : j ≤ m := Nat.le_of_lt hjm
  by_cases hstop : j < peelStopTime x π₀
  · set t := peelPtr x π₀ j
    have ht : t ≤ k * m := peelPtr_le x π₀ j
    set M := k * m - t
    have hM_def : M = k * m - t := rfl
    set A := peelAlive x π₀ j
    have hAcard : A.card = k * m - k * j := peelAlive_card hk2 x π₀ hjle
    have hmul : k * j + k ≤ k * m := by
      calc k * j + k = k * (j + 1) := by ring
      _ ≤ k * m := Nat.mul_le_mul_left k hjm
    have hge : k ≤ A.card := by omega
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    set h₀ := peelAnchor x A hAne
    have hh₀A : h₀ ∈ A := peelAnchor_mem x A hAne
    set S := A.erase h₀
    have hScard : S.card = k * m - k * j - 1 := by rw [Finset.card_erase_of_mem hh₀A, hAcard]
    have hSsub : S ⊆ suffixSet π₀ t :=
      (Finset.erase_subset h₀ A).trans (peelAlive_subset_suffixSet hk2 x π₀ hjle)
    let W : Finset (Fin M) :=
      Finset.univ.filter fun q : Fin M ↦ π₀ ⟨t + q.val, by omega⟩ ∈ S
    have hWcard : W.card = k * m - k * j - 1 := by
      have := (scanPos_shiftPerm ht π₀ (Equiv.refl (Fin M)) S (r := k - 1) (by omega)
        (by omega) hSsub).1
      simpa [W, hScard] using this
    let embed : Equiv.Perm (Fin M) → Equiv.Perm (Fin (k * m)) := fun σ ↦ (shiftPerm ht σ).trans π₀
    have hembed_mem : ∀ σ : Equiv.Perm (Fin M), embed σ ∈ C := fun σ ↦ by
      rw [hC, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, (peelHist_eq_iff_prefix hk2 x hjle π₀ (embed σ)).mpr fun a ha ↦ ?_⟩
      change π₀ (if h : a.val < t then a else _) = π₀ a
      rw [dite_eq_left_of_eq_true (eq_true ha)]
    have hembed_inj : Function.Injective embed := fun σ₁ σ₂ heq ↦ by
      ext q
      have h1 := π₀.injective (congrArg (fun τ ↦ τ ⟨t + q.val, by omega⟩) heq)
      simp only [shiftPerm] at h1
      have hnot : ¬ t + q.val < t := by omega
      rw [dite_eq_right_of_eq_false (eq_false hnot),
        dite_eq_right_of_eq_false (eq_false hnot)] at h1
      have hv := congrArg Fin.val h1; dsimp at hv
      have hq : (⟨t + q.val - t, by omega⟩ : Fin M) = q := Fin.ext (by dsimp; omega)
      rw [hq] at hv; omega
    have hembed_surj : ∀ π ∈ C, ∃ σ : Equiv.Perm (Fin M), embed σ = π := fun π hπ ↦ by
      rw [hC, Finset.mem_filter] at hπ
      have hpre := (peelHist_eq_iff_prefix hk2 x hjle π₀ π).mp hπ.2
      let τ : Equiv.Perm (Fin (k * m)) := π.trans π₀.symm
      have hτ_lt : ∀ a : Fin (k * m), a.val < t → τ a = a := fun a ha ↦ by simp [τ, hpre a ha]
      have hτ_ge : ∀ q : Fin M, t ≤ (τ ⟨t + q.val, by omega⟩).val := fun q ↦ by
        by_contra hlt; push Not at hlt
        have := congrArg Fin.val (τ.injective (hτ_lt _ hlt)); dsimp at this; omega
      have hτinv_ge : ∀ q : Fin M, t ≤ (τ.symm ⟨t + q.val, by omega⟩).val := fun q ↦ by
        by_contra hlt; push Not at hlt
        have h1 := hτ_lt (τ.symm ⟨t + q.val, by omega⟩) hlt
        rw [τ.apply_symm_apply] at h1
        have := congrArg Fin.val h1; dsimp at this; omega
      let σ : Equiv.Perm (Fin M) :=
        { toFun := fun q ↦ ⟨(τ ⟨t + q.val, by omega⟩).val - t, by
            have := (τ ⟨t + q.val, by omega⟩).isLt; have := hτ_ge q; omega⟩
          invFun := fun q ↦ ⟨(τ.symm ⟨t + q.val, by omega⟩).val - t, by
            have := (τ.symm ⟨t + q.val, by omega⟩).isLt; have := hτinv_ge q; omega⟩
          left_inv := fun q ↦ Fin.ext (by
            dsimp; have := hτ_ge q
            have hfin : (⟨t + ((τ ⟨t + q.val, by omega⟩).val - t), by omega⟩ : Fin (k * m)) =
                τ ⟨t + q.val, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hfin, τ.symm_apply_apply]; dsimp; omega)
          right_inv := fun q ↦ Fin.ext (by
            dsimp; have := hτinv_ge q
            have hfin : (⟨t + ((τ.symm ⟨t + q.val, by omega⟩).val - t), by omega⟩ : Fin (k * m)) =
                τ.symm ⟨t + q.val, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hfin, τ.apply_symm_apply]; dsimp; omega) }
      refine ⟨σ, Equiv.ext fun a ↦ ?_⟩
      change π₀ (shiftPerm ht σ a) = π a
      by_cases ha : a.val < t
      · simp only [shiftPerm, Equiv.coe_fn_mk, dite_eq_left_of_eq_true (eq_true ha), hpre a ha]
      · simp only [shiftPerm, Equiv.coe_fn_mk, dite_eq_right_of_eq_false (eq_false ha)]
        have ha' : (⟨t + (a.val - t), by omega⟩ : Fin (k * m)) = a := Fin.ext (by dsimp; omega)
        have hgeτ : t ≤ (τ a).val := by simpa [ha'] using hτ_ge ⟨a.val - t, by omega⟩
        have hfin : (⟨t + (σ ⟨a.val - t, by omega⟩).val, by
            have := (σ ⟨a.val - t, by omega⟩).isLt; omega⟩ : Fin (k * m)) = τ a :=
          Fin.ext (by dsimp [σ]; rw [ha']; omega)
        rw [hfin]; simp [τ]
    have hCcard : C.card = M.factorial := by
      have hbij := (Finset.card_bij (fun σ _ ↦ embed σ) (fun σ _ ↦ hembed_mem σ)
        (fun _ _ _ _ h ↦ hembed_inj h) (fun π hπ ↦ by
          obtain ⟨σ, rfl⟩ := hembed_surj π hπ; exact ⟨σ, Finset.mem_univ _, rfl⟩)).symm
      rw [hbij, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    have hval : ∀ σ : Equiv.Perm (Fin M),
        peelStoppedMartingale x (embed σ) (j + 1) - peelStoppedMartingale x (embed σ) j =
          (((M - scanPos σ W (k - 1) + 1 : ℕ) : ℝ) -
            (((W.card - (k - 1) + 1 : ℕ) : ℝ) / ((W.card + 1 : ℕ) : ℝ)) * ((M + 1 : ℕ) : ℝ)) /
            peelNorm (k * m) k (j + 1) := fun σ ↦ by
      have hmem : embed σ ∈ Finset.univ.filter fun π ↦ peelHist x j π = peelHist x j π₀ := by
        rw [← hC]; exact hembed_mem σ
      have hpre := (peelHist_eq_iff_prefix hk2 x hjle π₀ (embed σ)).mp (Finset.mem_filter.mp hmem).2
      have hcongr := peel_congr_prefix hk2 x hjle (fun a ha ↦ (hpre a ha).symm)
      have hst := stopTime_congr_of_alive hk2 x (fun i hi ↦ (hcongr i hi).1)
      have hstop_σ : j < peelStopTime x (embed σ) := hst.2.mpr hstop
      have hptr_j : peelPtr x (embed σ) j = t := (hcongr j le_rfl).2
      have hA_j : peelAlive x (embed σ) j = A := (hcongr j le_rfl).1
      have hptr_j1 : peelPtr x (embed σ) (j + 1) = t + scanPos σ W (k - 1) := by
        rw [peelPtr_succ_of_le hk2 x (embed σ) j (by rw [hA_j]; exact hge)]
        have hanc : peelAnchor x (peelAlive x (embed σ) j)
            (Finset.card_pos.mp (by rw [hA_j]; omega)) = h₀ := by congr 1
        rw [hanc, hA_j]
        exact (scanPos_shiftPerm ht π₀ σ S (r := k - 1) (by omega) (by omega) hSsub).2
      rw [peelStoppedMartingale_def, peelStoppedMartingale_def, Nat.min_eq_left hstop_σ,
        Nat.min_eq_left (Nat.le_of_lt hstop_σ), hptr_j1, hptr_j]
      have hsub_eq : k * m - (t + scanPos σ W (k - 1)) + 1 = M - scanPos σ W (k - 1) + 1 := by omega
      have hW1 : W.card + 1 = k * m - k * j := by omega
      have hW2 : W.card - (k - 1) + 1 = k * m - k * j - (k - 1) := by omega
      have hpn_ne : peelNorm (k * m) k j ≠ 0 := ne_of_gt (peelNorm_pos (by omega) (by omega))
      have hnum_ne : ((k * m - k * j - (k - 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hden_ne : ((k * m - k * j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hsub_eq, ← hM_def, hW1, hW2, peelNorm_succ]
      field_simp
    have hsum_eq : ∀ f : ℝ → ℝ,
        ∑ π ∈ C, f (peelStoppedMartingale x π (j + 1) - peelStoppedMartingale x π j) =
          ∑ σ : Equiv.Perm (Fin M),
            f ((((M - scanPos σ W (k - 1) + 1 : ℕ) : ℝ) -
              (((W.card - (k - 1) + 1 : ℕ) : ℝ) / ((W.card + 1 : ℕ) : ℝ)) * ((M + 1 : ℕ) : ℝ)) /
              peelNorm (k * m) k (j + 1)) := fun f ↦
      (Finset.sum_bij (fun σ _ ↦ embed σ) (fun σ _ ↦ hembed_mem σ)
        (fun _ _ _ _ h ↦ hembed_inj h)
        (fun π hπ ↦ by obtain ⟨σ, rfl⟩ := hembed_surj π hπ; exact ⟨σ, Finset.mem_univ _, rfl⟩)
        (fun σ _ ↦ by rw [hval σ])).symm
    refine ⟨?_, ?_⟩
    · have h0 := hsum_eq id
      simp only [id_eq] at h0
      rw [h0]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
      rw [Finset.sum_sub_distrib, negHypergeom_sum_succ W (r := k - 1) (by omega) (by omega),
        Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      simp_rw [div_eq_mul_inv]
      ring
    · intro ε hε hε1 hN hrem
      rw [hsum_eq (fun z ↦ z ^ 2)]
      simp_rw [div_pow, div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
      have hvar := negHypergeom_var_le W (r := k - 1) (by omega) (by omega)
      have hkj1 : k * (j + 1) = k * j + k := by ring
      have hmul1 : k * (j + 1) ≤ k * m := by omega
      have hNpos : (0 : ℝ) < ((k * m : ℕ) : ℝ) := by
        have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
        nlinarith
      have hpn1_ge : ε ≤ peelNorm (k * m) k (j + 1) :=
        le_trans ((le_div_iff₀ hNpos).mpr hrem)
          (peelNorm_ge_div (Nat.succ_le_of_lt (Nat.cast_pos.mp hNpos)) (by omega) hmul1)
      have hW1_ge : ε * ((k * m : ℕ) : ℝ) ≤ ((W.card + 1 : ℕ) : ℝ) :=
        le_trans hrem (Nat.cast_le.mpr (by omega))
      have hN1 : (1 : ℝ) ≤ ((k * m : ℕ) : ℝ) := by
        have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith
      have hM1_le : ((M + 1 : ℕ) : ℝ) ≤ 2 * ((k * m : ℕ) : ℝ) := by
        have : (M : ℝ) ≤ ((k * m : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
        rw [Nat.cast_add, Nat.cast_one]; linarith
      have hr_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.sub_le k 1)
      refine le_trans (div_le_div_of_nonneg_right hvar (sq_nonneg _)) ?_
      rw [hCcard, div_div]
      have hnum_le :
          (M.factorial : ℝ) * ((k - 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) ^ 2 ≤
            (M.factorial : ℝ) * (k : ℝ) * (4 * ((k * m : ℕ) : ℝ) ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hr_le (Nat.cast_nonneg _)) (by nlinarith)
          (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have hden_ge :
          (ε * ((k * m : ℕ) : ℝ)) ^ 2 * ε ^ 2 ≤
            ((W.card + 1 : ℕ) : ℝ) ^ 2 * peelNorm (k * m) k (j + 1) ^ 2 :=
        mul_le_mul (pow_le_pow_left₀ (le_of_lt (mul_pos hε hNpos)) hW1_ge 2)
          (pow_le_pow_left₀ (le_of_lt hε) hpn1_ge 2) (sq_nonneg _) (sq_nonneg _)
      calc (M.factorial : ℝ) * ((k - 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) ^ 2 /
              (((W.card + 1 : ℕ) : ℝ) ^ 2 * peelNorm (k * m) k (j + 1) ^ 2)
          ≤ (M.factorial : ℝ) * (k : ℝ) * (4 * ((k * m : ℕ) : ℝ) ^ 2) /
              ((ε * ((k * m : ℕ) : ℝ)) ^ 2 * ε ^ 2) :=
            div_le_div₀ (by positivity) hnum_le
              (mul_pos (sq_pos_of_pos (mul_pos hε hNpos)) (sq_pos_of_pos hε)) hden_ge
        _ = (M.factorial : ℝ) * (4 * (k : ℝ) / ε ^ 4) := by
            have hNne : ((k * m : ℕ) : ℝ) ≠ 0 := ne_of_gt hNpos
            have hεne : ε ≠ 0 := ne_of_gt hε
            field_simp
  · have hzero : ∀ π ∈ C,
        peelStoppedMartingale x π (j + 1) - peelStoppedMartingale x π j = 0 := fun π hπ ↦ by
      rw [hC, Finset.mem_filter] at hπ
      have hpre := (peelHist_eq_iff_prefix hk2 x hjle π₀ π).mp hπ.2
      have hcongr := peel_congr_prefix hk2 x hjle (fun a ha ↦ (hpre a ha).symm)
      have hst := stopTime_congr_of_alive hk2 x (fun i hi ↦ (hcongr i hi).1)
      have hge : peelStopTime x π ≤ j := by
        by_contra hlt; push Not at hlt; exact hstop (hst.2.mp hlt)
      rw [peelStoppedMartingale_def, peelStoppedMartingale_def,
        Nat.min_eq_right (le_trans hge (Nat.le_succ j)), Nat.min_eq_right hge, sub_self]
    refine ⟨by simp [Finset.sum_congr rfl hzero], fun hε _ _ _ ↦ ?_⟩
    rw [Finset.sum_eq_zero fun π hπ ↦ by rw [hzero π hπ]; simp]; positivity

private theorem peel_martingale_step_orthog {m n k : ℕ} (hk : 3 ≤ k) (x : Fin (k * m) → Fin n)
    {j : ℕ} (hjm : j < m) :
    ∑ π : Equiv.Perm (Fin (k * m)),
        (peelStoppedMartingale x π (j + 1) - ((k * m + 1 : ℕ) : ℝ)) ^ 2 =
      (∑ π : Equiv.Perm (Fin (k * m)),
        (peelStoppedMartingale x π j - ((k * m + 1 : ℕ) : ℝ)) ^ 2) +
      ∑ π : Equiv.Perm (Fin (k * m)),
        (peelStoppedMartingale x π (j + 1) - peelStoppedMartingale x π j) ^ 2 := by
  classical
  have hk2 : 2 ≤ k := by omega
  have hjle : j ≤ m := Nat.le_of_lt hjm
  have hcross : ∑ π : Equiv.Perm (Fin (k * m)),
      (peelStoppedMartingale x π j - ((k * m + 1 : ℕ) : ℝ)) *
        (peelStoppedMartingale x π (j + 1) - peelStoppedMartingale x π j) = 0 := by
    let H := (Finset.univ : Finset (Equiv.Perm (Fin (k * m)))).image (peelHist x j)
    have hpart : (Finset.univ : Finset (Equiv.Perm (Fin (k * m)))) =
        H.biUnion fun h ↦ Finset.univ.filter fun π ↦ peelHist x j π = h := by ext π; simp [H]
    conv_lhs => rw [hpart]
    rw [Finset.sum_biUnion fun _ _ _ _ hne ↦
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)]
    refine Finset.sum_eq_zero fun h hh ↦ ?_
    obtain ⟨π₀, _, rfl⟩ := Finset.mem_image.mp hh
    have hconst : ∀ π ∈ Finset.univ.filter fun π ↦ peelHist x j π = peelHist x j π₀,
        peelStoppedMartingale x π j = peelStoppedMartingale x π₀ j := fun π hπ ↦ by
      have hpre := (peelHist_eq_iff_prefix hk2 x hjle π₀ π).mp (Finset.mem_filter.mp hπ).2
      have hcongr := peel_congr_prefix hk2 x hjle (fun a ha ↦ (hpre a ha).symm)
      have hst := stopTime_congr_of_alive hk2 x (fun i hi ↦ (hcongr i hi).1)
      rw [peelStoppedMartingale_def, peelStoppedMartingale_def, hst.1,
        (hcongr _ (Nat.min_le_left _ _)).2]
    calc ∑ π ∈ Finset.univ.filter (fun π ↦ peelHist x j π = peelHist x j π₀),
            (peelStoppedMartingale x π j - ((k * m + 1 : ℕ) : ℝ)) *
              (peelStoppedMartingale x π (j + 1) - peelStoppedMartingale x π j)
        = ∑ π ∈ Finset.univ.filter (fun π ↦ peelHist x j π = peelHist x j π₀),
            (peelStoppedMartingale x π₀ j - ((k * m + 1 : ℕ) : ℝ)) *
              (peelStoppedMartingale x π (j + 1) - peelStoppedMartingale x π j) :=
          Finset.sum_congr rfl fun π hπ ↦ by rw [hconst π hπ]
      _ = (peelStoppedMartingale x π₀ j - ((k * m + 1 : ℕ) : ℝ)) *
            ∑ π ∈ Finset.univ.filter (fun π ↦ peelHist x j π = peelHist x j π₀),
              (peelStoppedMartingale x π (j + 1) - peelStoppedMartingale x π j) := by
          rw [← Finset.mul_sum]
      _ = 0 := by rw [(peel_fiber_step hk x hjm π₀ _ rfl).1, mul_zero]
  have hsq : ∀ π : Equiv.Perm (Fin (k * m)),
      (peelStoppedMartingale x π (j + 1) - ((k * m + 1 : ℕ) : ℝ)) ^ 2 =
        (peelStoppedMartingale x π j - ((k * m + 1 : ℕ) : ℝ)) ^ 2 +
          (peelStoppedMartingale x π (j + 1) - peelStoppedMartingale x π j) ^ 2 +
          2 * ((peelStoppedMartingale x π j - ((k * m + 1 : ℕ) : ℝ)) *
            (peelStoppedMartingale x π (j + 1) - peelStoppedMartingale x π j)) := fun _ ↦ by ring
  simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero]

private theorem peel_martingale_step_var_le {m n k : ℕ} (hk : 3 ≤ k) (x : Fin (k * m) → Fin n)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hN : 2 * (k : ℝ) ≤ ε * ((k * m : ℕ) : ℝ))
    {j : ℕ} (hjm : j < m) (hrem : ε * ((k * m : ℕ) : ℝ) ≤ ((k * m - k * (j + 1) : ℕ) : ℝ)) :
    ∑ π : Equiv.Perm (Fin (k * m)),
        (peelStoppedMartingale x π (j + 1) - peelStoppedMartingale x π j) ^ 2 ≤
      ((k * m).factorial : ℝ) * (4 * (k : ℝ) / ε ^ 4) := by
  classical
  let H := (Finset.univ : Finset (Equiv.Perm (Fin (k * m)))).image (peelHist x j)
  have hpart : (Finset.univ : Finset (Equiv.Perm (Fin (k * m)))) =
      H.biUnion fun h ↦ Finset.univ.filter fun π ↦ peelHist x j π = h := by ext π; simp [H]
  have hdisj : Set.PairwiseDisjoint (H : Set _)
      (fun h ↦ Finset.univ.filter fun π : Equiv.Perm (Fin (k * m)) ↦ peelHist x j π = h) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2)
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion hdisj]
  calc ∑ h ∈ H, ∑ π ∈ Finset.univ.filter (fun π ↦ peelHist x j π = h),
          (peelStoppedMartingale x π (j + 1) - peelStoppedMartingale x π j) ^ 2
      ≤ ∑ h ∈ H,
          ((Finset.univ.filter fun π ↦ peelHist x j π = h).card : ℝ) * (4 * (k : ℝ) / ε ^ 4) :=
        Finset.sum_le_sum fun h hh ↦ by
          obtain ⟨π₀, _, rfl⟩ := Finset.mem_image.mp hh
          exact (peel_fiber_step hk x hjm π₀ _ rfl).2 hε hε1 hN hrem
    _ = ((∑ h ∈ H, (Finset.univ.filter fun π ↦ peelHist x j π = h).card : ℕ) : ℝ) *
          (4 * (k : ℝ) / ε ^ 4) := by rw [← Finset.sum_mul, Nat.cast_sum]
    _ = ((k * m).factorial : ℝ) * (4 * (k : ℝ) / ε ^ 4) := by
        rw [← Finset.card_biUnion hdisj, ← hpart, Finset.card_univ, Fintype.card_perm,
          Fintype.card_fin]

/-- Chebyshev concentration inequality for the stopped peeling pointer martingale
`peelStoppedMartingale x π j` over uniform permutations `π : Equiv.Perm (Fin (k * m))`. -/
theorem peel_martingale_chebyshev_le {m n k : ℕ} (hk : 3 ≤ k) (x : Fin (k * m) → Fin n)
    {ε η : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η)
    (hN : 2 * (k : ℝ) ≤ ε * ((k * m : ℕ) : ℝ))
    {j : ℕ} (hj : k * j ≤ k * m) (hrem : ε * ((k * m : ℕ) : ℝ) ≤ ((k * m - k * j : ℕ) : ℝ)) :
    ((Finset.univ.filter fun π : Equiv.Perm (Fin (k * m)) ↦
      η * ((k * m : ℕ) : ℝ) ≤
        |peelStoppedMartingale x π j - ((k * m + 1 : ℕ) : ℝ)|).card : ℝ) /
      ((k * m).factorial : ℝ) ≤
      (4 * (k : ℝ) / (ε ^ 4 * η ^ 2)) / ((k * m : ℕ) : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hNpos : (0 : ℝ) < ((k * m : ℕ) : ℝ) := by nlinarith
  have hjm : j ≤ m := Nat.le_of_mul_le_mul_left hj (by omega)
  have hvar_j : ∑ π : Equiv.Perm (Fin (k * m)),
      (peelStoppedMartingale x π j - ((k * m + 1 : ℕ) : ℝ)) ^ 2 ≤
      (j : ℝ) * (((k * m).factorial : ℝ) * (4 * (k : ℝ) / ε ^ 4)) := by
    induction j with
    | zero => simp [peelStoppedMartingale_zero]
    | succ j ih =>
      have hj' : k * j ≤ k * m := le_trans (Nat.mul_le_mul_left k (Nat.le_succ j)) hj
      have hrem' : ε * ((k * m : ℕ) : ℝ) ≤ ((k * m - k * j : ℕ) : ℝ) :=
        le_trans hrem
          (Nat.cast_le.mpr (Nat.sub_le_sub_left (Nat.mul_le_mul_left k (Nat.le_succ j)) _))
      have hj1 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := Nat.cast_succ j
      rw [peel_martingale_step_orthog hk x hjm, hj1]
      have h1 := ih hj' hrem' (Nat.le_of_lt hjm)
      have h2 := peel_martingale_step_var_le hk x hε hε1 hN hjm hrem
      linarith
  have hvar_N : ∑ π : Equiv.Perm (Fin (k * m)),
      (peelStoppedMartingale x π j - ((k * m + 1 : ℕ) : ℝ)) ^ 2 ≤
      ((k * m).factorial : ℝ) * (4 * (k : ℝ) / ε ^ 4) * ((k * m : ℕ) : ℝ) := by
    have hjk : (j : ℝ) * (k : ℝ) ≤ ((k * m : ℕ) : ℝ) := by
      have : (k : ℝ) * (j : ℝ) ≤ ((k * m : ℕ) : ℝ) := by exact_mod_cast hj
      linarith
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    have hfac_nn : (0 : ℝ) ≤ ((k * m).factorial : ℝ) := Nat.cast_nonneg _
    have h4_nn : 0 ≤ 4 / ε ^ 4 := by positivity
    calc ∑ π : Equiv.Perm (Fin (k * m)),
            (peelStoppedMartingale x π j - ((k * m + 1 : ℕ) : ℝ)) ^ 2
        ≤ (j : ℝ) * (((k * m).factorial : ℝ) * (4 * (k : ℝ) / ε ^ 4)) := hvar_j
      _ = ((k * m).factorial : ℝ) * (4 / ε ^ 4) * ((j : ℝ) * (k : ℝ)) := by ring
      _ ≤ ((k * m).factorial : ℝ) * (4 / ε ^ 4) * ((k * m : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hjk (mul_nonneg hfac_nn h4_nn)
      _ ≤ ((k * m).factorial : ℝ) * (4 * (k : ℝ) / ε ^ 4) * ((k * m : ℕ) : ℝ) := by
          have : 4 / ε ^ 4 ≤ 4 * (k : ℝ) / ε ^ 4 := by
            rw [show 4 * (k : ℝ) / ε ^ 4 = (4 / ε ^ 4) * (k : ℝ) by ring]
            exact le_mul_of_one_le_right h4_nn hk1
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left this hfac_nn) (le_of_lt hNpos)
  set S := Finset.univ.filter fun π : Equiv.Perm (Fin (k * m)) ↦
    η * ((k * m : ℕ) : ℝ) ≤ |peelStoppedMartingale x π j - ((k * m + 1 : ℕ) : ℝ)|
  have hcheb : (S.card : ℝ) * (η * ((k * m : ℕ) : ℝ)) ^ 2 ≤
      ∑ π : Equiv.Perm (Fin (k * m)),
        (peelStoppedMartingale x π j - ((k * m + 1 : ℕ) : ℝ)) ^ 2 := by
    calc (S.card : ℝ) * (η * ((k * m : ℕ) : ℝ)) ^ 2
        = ∑ _π ∈ S, (η * ((k * m : ℕ) : ℝ)) ^ 2 := by simp
      _ ≤ ∑ π ∈ S, (peelStoppedMartingale x π j - ((k * m + 1 : ℕ) : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun π hπ ↦
            calc (η * ((k * m : ℕ) : ℝ)) ^ 2
                ≤ |peelStoppedMartingale x π j - ((k * m + 1 : ℕ) : ℝ)| ^ 2 :=
                  pow_le_pow_left₀ (le_of_lt (mul_pos hη hNpos)) (Finset.mem_filter.mp hπ).2 2
              _ = (peelStoppedMartingale x π j - ((k * m + 1 : ℕ) : ℝ)) ^ 2 := sq_abs _
      _ ≤ ∑ π : Equiv.Perm (Fin (k * m)),
            (peelStoppedMartingale x π j - ((k * m + 1 : ℕ) : ℝ)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ sq_nonneg _
  have hfac_pos : (0 : ℝ) < ((k * m).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hηN_pos : 0 < (η * ((k * m : ℕ) : ℝ)) ^ 2 := sq_pos_of_pos (mul_pos hη hNpos)
  rw [div_le_iff₀ hfac_pos]
  refine le_trans ((le_div_iff₀ hηN_pos).mpr (le_trans hcheb hvar_N)) (le_of_eq ?_)
  have hNne : ((k * m : ℕ) : ℝ) ≠ 0 := ne_of_gt hNpos
  have hηne : η ≠ 0 := ne_of_gt hη
  have hεne : ε ≠ 0 := ne_of_gt hε
  field_simp

end SimpleGraph
