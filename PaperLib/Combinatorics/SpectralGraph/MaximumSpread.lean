/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.SplitSpread

import PaperLib.Combinatorics.SpectralGraph.ExtremalSpread
import PaperLib.Analysis.Matrix.Interlacing
import PaperLib.Analysis.Matrix.TridiagonalSpectrum
import PaperLib.Analysis.Matrix.BhatiaDavis
import PaperLib.Combinatorics.SpectralGraph.CaoHong

/-!
# Breen–Riasanovsky–Tait–Urschel Maximum Spectral Spread Theorems

Formalization of the extremal spectral spread theorems of Breen, Riasanovsky, Tait, and Urschel
(2022) on symmetric entrywise nonnegative real matrices, finite undirected simple graphs, and
zero-diagonal symmetric entrywise nonnegative real matrices, all proved unconditionally under
standard Lean axioms via the stability and extremal-structure pipeline in
`PaperLib.Combinatorics.SpectralGraph.ExtremalSpread` and the `(0, 1)`-rigidity theorems of
`PaperLib.Combinatorics.SpectralGraph.SplitSpread`.

## Main declarations

- **Symmetric nonnegative maximum spread (`PaperLib.Matrix.IsSymm`)**:
  `breen_riasanovsky_tait_urschel_symm_spread`,
  `realSpectralSpread_le_two_mul_card_div_sqrt_three`,
  `maxEigenvalue_sub_minEigenvalue_le_two_mul_card_div_sqrt_three`,
  `realSpectralSpread_eq_two_mul_div_sqrt_three_kronecker_iff_of_norm_eq_one`,
  `realSpectralSpread_eq_two_mul_div_sqrt_three_kronecker_iff_of_ne_zero`,
  `realSpectralSpread_eq_two_mul_card_div_sqrt_three_iff_of_ne_zero`.
- **Undirected graph and zero-diagonal spread (`PaperLib.SimpleGraph`, `PaperLib.Matrix`)**:
  `PaperLib.SimpleGraph.breen_riasanovsky_tait_urschel_graph_spread`,
  `PaperLib.SimpleGraph.exists_forall_graphSpread_le_and_eq_iff`,
  `PaperLib.Matrix.exists_forall_isMaxOn_zeroDiagSymmUnitNonnegSet_iff`,
  `PaperLib.Matrix.exists_forall_zeroDiag_symm_realSpectralSpread_le`,
  `PaperLib.Matrix.exists_forall_card_zeroDiag_symm_realSpectralSpread_le`.

## References

* Susie Lu, John Urschel, *On the Maximum Spread of Non-Negative Matrices*, arXiv:2508.05760
  (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix Kronecker

/-! ### 1. Private Reindexing, Permutation, Algebraic, and Spectral Helpers -/

section AlgebraicHelpers

private lemma sqrt_three_bounds : (19 / 11 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 26 / 15 :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

private lemma two_div_sqrt_three_sq : (2 / Real.sqrt 3) ^ 2 = 4 / 3 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

private lemma fin_sum_split_first {n : ℕ} (hn : 3 ≤ n) (f : Fin n → ℝ) :
    ∑ k : Fin n, f k = f ⟨0, by omega⟩ + ∑ i : Fin (n - 2 + 1), f ⟨i.val + 1, by omega⟩ := by
  have hlen : n = (n - 2 + 1) + 1 := by omega
  rw [Fintype.sum_equiv (finCongr hlen) _ (fun k ↦ f (Fin.cast hlen.symm k)) (fun _ ↦ by simp),
    Fin.sum_univ_succ]; congr 1

private lemma fin_sum_split_last {m : ℕ} (hm : 1 ≤ m) (f : Fin m → ℝ) :
    ∑ i : Fin m, f i = (∑ i : Fin (m - 1), f ⟨i.val, by omega⟩) + f ⟨m - 1, by omega⟩ := by
  have hlen : m = (m - 1) + 1 := by omega
  rw [Fintype.sum_equiv (finCongr hlen) _ (fun i ↦ f (Fin.cast hlen.symm i)) (fun _ ↦ by simp),
    Fin.sum_univ_castSucc]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by congr 1) (by congr 1)

private lemma isSymm_max_min_eigenvaluesInc {n : ℕ} (hn : 1 ≤ n)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm) :
    let hXh := Matrix.isHermitian_iff_isSymm.mpr hX
    hX.maxEigenvalue = hXh.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm ⟨n - 1, by omega⟩) ∧
      hX.minEigenvalue = hXh.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm ⟨0, by omega⟩) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨?_, by rw [hX.minEigenvalue_eq_eigenvalues₀_last,
      Matrix.IsHermitian.eigenvaluesInc_def]; congr 1⟩
  rw [hX.maxEigenvalue_eq_eigenvalues₀_zero, Matrix.IsHermitian.eigenvaluesInc_def]
  congr 1; ext; simp; omega

private lemma alternating_sq_sum_ge :
    ∀ {m : ℕ} (d : Fin (m + 1) → ℝ) (e : Fin m → ℝ),
      (∀ i : Fin m, e i ≤ d i.castSucc ∧ d i.succ ≤ e i) →
      d (Fin.last m) ≤ (∑ i, d i) - (∑ i, e i) ∧ (∑ i, d i) - (∑ i, e i) ≤ d 0 ∧
        ((∑ i, d i) - (∑ i, e i)) ^ 2 ≤ (∑ i, (d i) ^ 2) + (∑ i, (e i) ^ 2)
  | 0, _, _, _ => by simp
  | m + 1, d, e, h => by
    have ht := alternating_sq_sum_ge (fun i : Fin (m + 1) ↦ d i.succ)
      (fun i : Fin m ↦ e i.succ) (fun i ↦ h i.succ)
    set z : ℝ := (∑ i : Fin (m + 1), d i.succ) - ∑ i : Fin m, e i.succ
    have hsum : (∑ i : Fin (m + 2), d i) - ∑ i : Fin (m + 1), e i = d 0 - e 0 + z := by
      rw [Fin.sum_univ_succ d, Fin.sum_univ_succ e]; simp only [z]; ring
    have hsq : (∑ i : Fin (m + 2), (d i) ^ 2) + ∑ i : Fin (m + 1), (e i) ^ 2 = (d 0) ^ 2 +
        (e 0) ^ 2 + ((∑ i : Fin (m + 1), (d i.succ) ^ 2) + ∑ i : Fin m, (e i.succ) ^ 2) := by
      rw [Fin.sum_univ_succ (fun i ↦ (d i) ^ 2), Fin.sum_univ_succ (fun i ↦ (e i) ^ 2)]; ring
    have h0 := h 0; rw [Fin.castSucc_zero] at h0
    have hxy : 0 ≤ (d 0 - e 0) * (e 0 - z) :=
      mul_nonneg (sub_nonneg.mpr h0.1) (sub_nonneg.mpr (ht.2.1.trans h0.2))
    rw [hsum, hsq, ← Fin.succ_last m]
    exact ⟨by linarith [ht.1, h0.1], by linarith [ht.2.1, h0.2],
      by nlinarith [ht.2.2, sq_nonneg (e 0)]⟩

private lemma brtu_subcase_3a {b₀ b₁ E s : ℝ} (hb : b₁ ≤ b₀) (hd : 3 / 20 ≤ 2 * b₁ - b₀ - E)
    (hs : s ^ 2 ≤ 2 * (1 - b₀ ^ 2 - (b₁ ^ 2 + (b₁ - E) ^ 2 / 2)) - (1 - b₀ - E) ^ 2) :
    s ^ 2 < 4 / 3 := by
  set d : ℝ := 2 * b₁ - b₀ - E; set t : ℝ := 2 * (b₀ - b₁)
  have hid :
      4 * (4 / 3 - (2 * (1 - b₀ ^ 2 - (b₁ ^ 2 + (b₁ - E) ^ 2 / 2)) - (1 - b₀ - E) ^ 2)) =
        8 * (2 * E + 3 / 2 * d + 5 / 4 * t - 1 / 2) ^ 2 + 6 * d ^ 2 + 6 * d * t +
          5 / 2 * t ^ 2 + 4 * d + 2 * t - 2 / 3 := by simp only [d, t]; ring
  nlinarith [sq_nonneg (2 * E + 3 / 2 * d + 5 / 4 * t - 1 / 2),
    mul_nonneg (by linarith : 0 ≤ d) (by linarith : 0 ≤ t)]

private noncomputable def brtuG (b₀ E : ℝ) : ℝ :=
  (-1 / 3 + 2 / 9 * Real.sqrt 3) * E ^ 2 + (-2 / 3 + 2 / 3 * Real.sqrt 3) * (b₀ - 1 / 3) ^ 2 +
    1 / 2 * E ^ 3 + 2 / 3 * Real.sqrt 3 * (b₀ - 1 / 3) * E ^ 2 + 1 / 2 * (b₀ - 1 / 3) ^ 2 * E +
    (-1 + 2 * Real.sqrt 3) * (b₀ - 1 / 3) ^ 3 - 1 / 16 * E ^ 4 + 3 / 4 * (b₀ - 1 / 3) * E ^ 3 +
    9 / 8 * (b₀ - 1 / 3) ^ 2 * E ^ 2 + 15 / 4 * (b₀ - 1 / 3) ^ 3 * E + 39 / 16 * (b₀ - 1 / 3) ^ 4

private lemma brtuG_pos {b₀ E : ℝ} (hE0 : 0 < E) (hE1 : E ≤ 1)
    (hb₀ : 2 / Real.sqrt 3 - 1 + E < b₀) : 0 < brtuG b₀ E := by
  unfold brtuG; obtain ⟨hs_lo, hs_hi⟩ := sqrt_three_bounds; set p : ℝ := b₀ - 1 / 3
  by_cases hp : 0 ≤ p
  · have hE2 : 0 < E ^ 2 := sq_pos_of_pos hE0
    have h1 : 0 < (-1 / 3 + 2 / 9 * Real.sqrt 3) * E ^ 2 := by nlinarith
    have h2 : 0 ≤ (-2 / 3 + 2 / 3 * Real.sqrt 3) * p ^ 2 := by nlinarith [sq_nonneg p]
    have h3 : 0 ≤ 1 / 2 * E ^ 3 - 1 / 16 * E ^ 4 := by
      have : 0 ≤ E ^ 3 * (1 / 2 - E / 16) := mul_nonneg (by positivity) (by linarith); linarith
    have h4 : 0 ≤ (-1 + 2 * Real.sqrt 3) * p ^ 3 := by nlinarith [pow_nonneg hp 3]
    have h5 : 0 ≤ 2 / 3 * Real.sqrt 3 * p * E ^ 2 + 1 / 2 * p ^ 2 * E + 3 / 4 * p * E ^ 3 +
        9 / 8 * p ^ 2 * E ^ 2 + 15 / 4 * p ^ 3 * E + 39 / 16 * p ^ 4 := by positivity
    linarith
  · push Not at hp; set t : ℝ := -p; have ht0 : 0 < t := by linarith
    have hc_gt : (2 / 13 : ℝ) < 2 / Real.sqrt 3 - 1 := by
      have := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2) (by positivity) hs_hi; linarith
    have htE : t + E ≤ 9 / 50 := by simp only [t, p]; linarith
    rw [show p = -t by linarith]
    have hE2 : 0 < E ^ 2 := sq_pos_of_pos hE0; have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht0
    have ht3 : 0 < t ^ 3 := pow_pos ht0 3; have htE2 : 0 < t * E ^ 2 := mul_pos ht0 hE2
    set Q : ℝ := (5 / 99 : ℝ) * E ^ 2 + 16 / 33 * t ^ 2 + 1 / 2 * E ^ 3 - 52 / 45 * t * E ^ 2 +
      1 / 2 * t ^ 2 * E - 37 / 15 * t ^ 3 - 1 / 16 * E ^ 4 - 3 / 4 * t * E ^ 3 +
      9 / 8 * t ^ 2 * E ^ 2 - 15 / 4 * t ^ 3 * E + 39 / 16 * t ^ 4
    have hrat : Q ≤ (-1 / 3 + 2 / 9 * Real.sqrt 3) * E ^ 2 +
        (-2 / 3 + 2 / 3 * Real.sqrt 3) * (-t) ^ 2 + 1 / 2 * E ^ 3 +
        2 / 3 * Real.sqrt 3 * (-t) * E ^ 2 + 1 / 2 * (-t) ^ 2 * E +
        (-1 + 2 * Real.sqrt 3) * (-t) ^ 3 - 1 / 16 * E ^ 4 + 3 / 4 * (-t) * E ^ 3 +
        9 / 8 * (-t) ^ 2 * E ^ 2 + 15 / 4 * (-t) ^ 3 * E + 39 / 16 * (-t) ^ 4 := by
      simp only [Q]; nlinarith
    have hdec : Q = 5 / 99 * E ^ 2 + 52 / 45 * E * (t - E / 2) ^ 2 + 9 / 8 * t ^ 2 * E ^ 2 +
        E ^ 3 * (19 / 90 - E / 16 - 3 / 4 * t) +
        t ^ 2 * (59 / 90 + 15 / 4 * t) * (9 / 50 - t - E) +
        t ^ 2 * (6053 / 16500 - 179 / 72 * t + 99 / 16 * t ^ 2) := by simp only [Q]; ring
    have hq : 0 ≤ t ^ 2 * (6053 / 16500 - 179 / 72 * t + 99 / 16 * t ^ 2) :=
      mul_nonneg ht2.le (by nlinarith [sq_nonneg (t - 179 / 891)])
    have h1 : 0 ≤ 52 / 45 * E * (t - E / 2) ^ 2 + 9 / 8 * t ^ 2 * E ^ 2 := by positivity
    have h2 : 0 ≤ E ^ 3 * (19 / 90 - E / 16 - 3 / 4 * t) := mul_nonneg (by positivity) (by linarith)
    have h3 : 0 ≤ t ^ 2 * (59 / 90 + 15 / 4 * t) * (9 / 50 - t - E) :=
      mul_nonneg (by positivity) (by linarith)
    linarith

private lemma brtu_subcase_3b {b₀ b₁ bₙ E c₀ x μ₀ : ℝ}
    (hE0 : 0 < E) (hEb₁ : E ≤ b₁) (hb₁μ : b₁ < μ₀) (hμb₀ : μ₀ < b₀)
    (hb₀c₀ : b₀ ≤ c₀) (hc₀1 : c₀ < 1) (hbₙb₁ : bₙ ≤ b₁)
    (hμ₀ : μ₀ = (2 / Real.sqrt 3 - 1 + b₀ + E) / 2)
    (hQ₁ : 4 / 3 ≤ 2 * (1 - b₀ ^ 2 - (b₁ ^ 2 + bₙ ^ 2 + (b₁ + bₙ - E) ^ 2)) - (1 - b₀ - E) ^ 2)
    (hQR : 4 / 3 ≤ 2 * (1 - b₀ + x) - (1 - b₀ - E) ^ 2)
    (hsec : c₀ / (b₀ - μ₀) ≤
      1 + ((1 - c₀) * (μ₀ - b₁ + b₀ - bₙ) - x) / ((μ₀ - bₙ) * (μ₀ - b₁))) : False := by
  have h1 : 0 < b₀ - μ₀ := by linarith
  have h2 : 0 < μ₀ - b₁ := by linarith
  have h3 : 0 < μ₀ - bₙ := by linarith
  have hμ₀_pos : 0 < μ₀ := by linarith
  set w : ℝ := 1 - c₀
  have hsec_mul : (1 - w) * ((μ₀ - bₙ) * (μ₀ - b₁)) ≤
      (b₀ - μ₀) * ((μ₀ - bₙ) * (μ₀ - b₁)) + (b₀ - μ₀) * (w * (μ₀ - b₁ + b₀ - bₙ) - x) := by
    have hm := mul_le_mul_of_nonneg_right hsec (mul_pos h1 (mul_pos h3 h2)).le
    have := h1.ne'; have := (mul_pos h3 h2).ne'
    have hlhs : c₀ / (b₀ - μ₀) * ((b₀ - μ₀) * ((μ₀ - bₙ) * (μ₀ - b₁))) =
        (1 - w) * ((μ₀ - bₙ) * (μ₀ - b₁)) := by simp only [w]; field_simp; ring
    have hrhs : (1 + ((1 - c₀) * (μ₀ - b₁ + b₀ - bₙ) - x) / ((μ₀ - bₙ) * (μ₀ - b₁))) *
        ((b₀ - μ₀) * ((μ₀ - bₙ) * (μ₀ - b₁))) = (b₀ - μ₀) * ((μ₀ - bₙ) * (μ₀ - b₁)) +
          (b₀ - μ₀) * (w * (μ₀ - b₁ + b₀ - bₙ) - x) := by simp only [w]; field_simp
    linarith
  set xₘ : ℝ := (4 / 3 + (1 - b₀ - E) ^ 2) / 2 - (1 - b₀)
  set P : ℝ := (1 - b₀) * (μ₀ - b₁ + b₀ - bₙ) * (b₀ - μ₀) -
    μ₀ * (μ₀ - bₙ) * (μ₀ - b₁) - xₘ * (b₀ - μ₀)
  have hP_nn : 0 ≤ P := by
    have := mul_le_mul_of_nonneg_right (by linarith : w ≤ 1 - b₀)
      (by nlinarith : 0 ≤ (μ₀ - bₙ) * (μ₀ - b₁) + (b₀ - μ₀) * (μ₀ - b₁ + b₀ - bₙ))
    have := mul_le_mul_of_nonneg_left (by simp only [xₘ]; linarith : xₘ ≤ x) h1.le
    simp only [P]; linarith
  set Q₁ : ℝ := 2 * (1 - b₀ ^ 2 - (b₁ ^ 2 + bₙ ^ 2 + (b₁ + bₙ - E) ^ 2)) - (1 - b₀ - E) ^ 2 - 4 / 3
  have hQ₁_nn : 0 ≤ Q₁ := by simp only [Q₁]; linarith
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hμ₀' : μ₀ = (2 / 3 * Real.sqrt 3 - 1 + b₀ + E) / 2 := by
    have : Real.sqrt 3 ≠ 0 := by positivity
    rw [hμ₀, show 2 / Real.sqrt 3 = 2 / 3 * Real.sqrt 3 by field_simp; linarith]
  have hmaster : 4 * μ₀ * (P + μ₀ / 4 * Q₁) +
      (2 * μ₀ * (b₁ + bₙ) - (μ₀ ^ 2 + μ₀ * E - (1 - b₀) * (b₀ - μ₀))) ^ 2 + brtuG b₀ E = 0 := by
    simp only [P, Q₁, brtuG, xₘ, hμ₀']
    linear_combination (-7 / 54 + 1 / 3 * E - 1 / 6 * E ^ 2 + 1 / 9 * b₀ - 1 / 3 * b₀ * E +
      1 / 18 * b₀ ^ 2 + 4 / 27 * Real.sqrt 3 - 4 / 27 * Real.sqrt 3 * E -
      4 / 27 * Real.sqrt 3 * b₀ - 1 / 27 * Real.sqrt 3 ^ 2) * hsq3
  have : 0 < brtuG b₀ E := brtuG_pos hE0 (by linarith) (by linarith)
  have : 0 ≤ 4 * μ₀ * (P + μ₀ / 4 * Q₁) := by positivity
  linarith [sq_nonneg (2 * μ₀ * (b₁ + bₙ) - (μ₀ ^ 2 + μ₀ * E - (1 - b₀) * (b₀ - μ₀)))]

end AlgebraicHelpers

section RankOneSubDiagHelpers

private abbrev r1d {n : ℕ} (v b : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun k l ↦ v k * v l) - Matrix.diagonal b

private lemma rankOneSubDiag_isSymm {n : ℕ} (v b : Fin n → ℝ) : (r1d v b).IsSymm := by
  ext i j; simp only [r1d, Matrix.transpose_apply, Matrix.sub_apply, Matrix.of_apply,
    Matrix.diagonal_apply]; by_cases h : i = j <;> simp [h, eq_comm, mul_comm]

private lemma rankOneSubDiag_trace {n : ℕ} (v b : Fin n → ℝ) (hv : ∑ k, (v k) ^ 2 = 1) :
    (r1d v b).trace = 1 - ∑ k, b k := by
  simp only [r1d, Matrix.trace, Matrix.diag_apply, Matrix.sub_apply, Matrix.of_apply,
    Matrix.diagonal_apply_eq, Finset.sum_sub_distrib]
  rw [show ∑ k : Fin n, v k * v k = 1 by simpa only [sq] using hv]

private lemma rankOneSubDiag_trace_sq {n : ℕ} (v b : Fin n → ℝ) (hv : ∑ k, (v k) ^ 2 = 1) :
    (r1d v b * r1d v b).trace = 1 - 2 * ∑ k, (v k) ^ 2 * b k + ∑ k, (b k) ^ 2 := by
  set M := r1d v b
  have htr : (M * M).trace = ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [(show M.IsSymm from rankOneSubDiag_isSymm v b).apply j i, sq]
  have hexp : ∀ i : Fin n, ∑ j, (M i j) ^ 2 = (v i) ^ 2 - 2 * ((v i) ^ 2 * b i) + (b i) ^ 2 := by
    intro i
    have hsp : ∑ j : Fin n, (M i j) ^ 2 = ∑ j : Fin n,
        ((v i * v j) ^ 2 - (if i = j then 2 * (v i) ^ 2 * b i - (b i) ^ 2 else 0)) :=
      Finset.sum_congr rfl fun j _ ↦ by
        simp only [M, r1d, Matrix.sub_apply, Matrix.of_apply, Matrix.diagonal_apply]
        split_ifs with h <;> [subst h; skip] <;> ring
    rw [hsp, Finset.sum_sub_distrib, Finset.sum_ite_eq]; simp only [Finset.mem_univ, ite_true]
    rw [show ∑ j, (v i * v j) ^ 2 = (v i) ^ 2 * ∑ j, (v j) ^ 2 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring, hv]; ring
  rw [htr, Finset.sum_congr rfl fun i _ ↦ hexp i]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hv]

private lemma r1d_mulVec {n : ℕ} (v b x : Fin n → ℝ) (i : Fin n) :
    (r1d v b *ᵥ x) i = v i * dotProduct v x - b i * x i := by
  simp only [r1d, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.of_apply,
    Matrix.diagonal_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.mul_sum]
  exact congrArg (· - b i * x i) (Finset.sum_congr rfl fun j _ ↦ by ring)

private lemma rankOneSubDiag_interlacing {n : ℕ} (hn : 2 ≤ n) (v b : Fin n → ℝ)
    (hv : ∑ k, (v k) ^ 2 = 1) (hb : Antitone b) :
    let hM : (r1d v b).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (rankOneSubDiag_isSymm v b)
    let a : Fin n → ℝ := fun j ↦ -hM.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm j)
    (∀ j : Fin n, a j ≤ b j) ∧
      (∀ j : Fin (n - 1), b ⟨j.val + 1, by omega⟩ ≤ a ⟨j.val, by omega⟩) := by
  intro hM a; set M := r1d v b; set D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun k ↦ -b k
  have hD : D.IsHermitian := Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext k; simp)
  have hD_eigs : ∀ j : Fin (Fintype.card (Fin n)),
      hD.eigenvaluesInc j = -b (Fin.cast (Fintype.card_fin n) j) := fun j ↦
    Matrix.IsHermitian.eigenvaluesInc_diagonal (𝕜 := ℝ) (d := fun k ↦ -b k)
      (fun _ _ hij ↦ neg_le_neg (hb hij)) hD j
  have hray_le : ∀ x : Fin n → ℝ, Matrix.rayleighQuotient D x ≤ Matrix.rayleighQuotient M x := by
    intro x; by_cases hx : x = 0
    · subst hx; simp [Matrix.rayleighQuotient_zero]
    · obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
      have hden : 0 < dotProduct x x := Finset.sum_pos' (fun k _ ↦ mul_self_nonneg _)
        ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
      rw [Matrix.rayleighQuotient_def, Matrix.rayleighQuotient_def]
      refine div_le_div_of_nonneg_right ?_ hden.le
      have hdiff : dotProduct x (M *ᵥ x) - dotProduct x (D *ᵥ x) = (dotProduct v x) ^ 2 := by
        simp only [dotProduct, M, D, r1d_mulVec, Matrix.mulVec_diagonal, mul_sub,
          Finset.sum_sub_distrib, sq]
        rw [show ∑ i, x i * (v i * ∑ j, v j * x j) = (∑ i, v i * x i) * ∑ j, v j * x j by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring]
        rw [show ∑ i, x i * (-b i * x i) = -(∑ i, x i * (b i * x i)) by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring]; ring
      linarith [sq_nonneg (dotProduct v x)]
  constructor
  · intro j; set j' : Fin (Fintype.card (Fin n)) := Fin.cast (Fintype.card_fin n).symm j
    have hle : hD.eigenvaluesInc j' ≤ hM.eigenvaluesInc j' := by
      rw [hD.eigenvaluesInc_eq_maxMinFunctional, hM.eigenvaluesInc_eq_maxMinFunctional,
        ← Matrix.maxMinSubspaceFunctional_top, ← Matrix.maxMinSubspaceFunctional_top]
      exact Matrix.maxMinSubspaceFunctional_mono (⊤ : Submodule ℝ (Fin n → ℝ))
        (by have := j'.isLt; omega) (by simp [finrank_top])
        (fun x _ _ ↦ hray_le x) (hD.bddBelow_rayleighQuotient ⊤) (hM.bddAbove_rayleighQuotient ⊤)
    have hDj : hD.eigenvaluesInc j' = -b j := by simpa [j'] using hD_eigs j'
    change -hM.eigenvaluesInc j' ≤ b j; linarith
  · intro j; set vE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
    have hvE_ne : vE ≠ 0 := fun h0 ↦ by
      have hv0 : ∀ k, v k = 0 := fun k ↦ by
        simpa [vE] using congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp k) h0
      simp [hv0] at hv
    set W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (Submodule.span ℝ {vE})ᗮ
    have hW_dim : Module.finrank ℝ W = n - 1 := by
      have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {vE})
      rw [finrank_euclideanSpace_fin, finrank_span_singleton hvE_ne] at hsum
      change 1 + Module.finrank ℝ W = n at hsum; omega
    set eW : OrthonormalBasis (Fin (n - 1)) ℝ W :=
      (stdOrthonormalBasis ℝ W).reindex (finCongr hW_dim)
    set Q : Matrix (Fin n) (Fin (n - 1)) ℝ :=
      Matrix.of fun i r ↦ (eW r : EuclideanSpace ℝ (Fin n)).ofLp i
    have hQ_orth : Qᴴ * Q = 1 := by
      ext r s; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Q,
        Matrix.of_apply, Matrix.one_apply]
      have hi : inner ℝ (eW r : EuclideanSpace ℝ (Fin n)) (eW s : EuclideanSpace ℝ (Fin n)) =
          if r = s then 1 else 0 := by
        simpa [Submodule.coe_inner] using orthonormal_iff_ite.mp eW.orthonormal r s
      rw [← hi, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [RCLike.inner_apply, conj_trivial, mul_comm]
    have hQ_orth_v : ∀ r : Fin (n - 1), ∑ i : Fin n, v i * Q i r = 0 := fun r ↦ by
      have h0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (eW r).property
      rw [PiLp.inner_apply] at h0; simpa [vE, Q, mul_comm] using h0
    have hQMQ : Qᴴ * M * Q = Qᴴ * D * Q := by
      ext r s; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, M, r1d, D,
        Matrix.sub_apply, Matrix.of_apply, Matrix.diagonal_apply]
      refine Finset.sum_congr rfl fun k _ ↦ congrArg (· * Q k s) ?_
      have h1 : ∑ i : Fin n, Q i r * (v i * v k - if i = k then b i else 0) =
          (∑ i : Fin n, v i * Q i r) * v k - Q k r * b k := by
        simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true, Finset.sum_mul]
        exact congrArg (· - Q k r * b k) (Finset.sum_congr rfl fun i _ ↦ by ring)
      rw [h1, hQ_orth_v r]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
    set j' : Fin (Fintype.card (Fin (n - 1))) := Fin.cast (Fintype.card_fin (n - 1)).symm j
    have hcongr := congrFun (Matrix.IsHermitian.eigenvaluesInc_congr hQMQ
      (Matrix.isHermitian_conjTranspose_mul_mul Q hM)
      (Matrix.isHermitian_conjTranspose_mul_mul Q hD)) j'
    have hle := ((Matrix.Interlaces.conjTranspose_mul_mul hM hQ_orth).le_eigenvaluesInc j').trans
      (hcongr ▸ (Matrix.Interlaces.conjTranspose_mul_mul hD hQ_orth).eigenvaluesInc_le j')
    rw [show Fin.castLE (by simp) j' = Fin.cast (Fintype.card_fin n).symm ⟨j.val, by omega⟩ by
        ext; simp [j'],
      show (⟨j'.val + (Fintype.card (Fin n) - Fintype.card (Fin (n - 1))),
          by simp [j']; omega⟩ : Fin (Fintype.card (Fin n))) =
        Fin.cast (Fintype.card_fin n).symm ⟨j.val + 1, by omega⟩ by ext; simp [j']; omega,
      hD_eigs] at hle
    have : hM.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm ⟨j.val, by omega⟩) ≤
        -b ⟨j.val + 1, by omega⟩ := by simpa using hle
    change b ⟨j.val + 1, by omega⟩ ≤
      -hM.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm ⟨j.val, by omega⟩); linarith

private lemma rankOneSubDiag_secular {n : ℕ} (hn : 3 ≤ n) (v b : Fin n → ℝ) (hb : Antitone b)
    (μ : ℝ) (hb₁μ : b ⟨1, by omega⟩ < μ) (hμb₀ : μ ≤ b ⟨0, by omega⟩)
    (hb₀_pos : 0 < b ⟨0, by omega⟩) (hb₀v : b ⟨0, by omega⟩ ≤ (v ⟨0, by omega⟩) ^ 2)
    (heig : ∃ y : Fin n → ℝ, y ≠ 0 ∧ r1d v b *ᵥ y = (-μ) • y) :
    μ < b ⟨0, by omega⟩ ∧ (v ⟨0, by omega⟩) ^ 2 / (b ⟨0, by omega⟩ - μ) =
      1 + ∑ k ∈ Finset.univ.erase ⟨0, by omega⟩, (v k) ^ 2 / (μ - b k) := by
  obtain ⟨y, hy0, hMy⟩ := heig
  have hv0_ne : v ⟨0, by omega⟩ ≠ 0 := fun h0 ↦ by rw [h0] at hb₀v; norm_num at hb₀v; linarith
  have hrow : ∀ k : Fin n, (μ - b k) * y k = -(dotProduct v y) * v k := fun k ↦ by
    have hk := congrFun hMy k; rw [r1d_mulVec] at hk; simp only [Pi.smul_apply, smul_eq_mul] at hk
    linarith
  have hbk_lt : ∀ k : Fin n, k ≠ ⟨0, by omega⟩ → b k < μ := fun k hk ↦
    (hb (show (⟨1, by omega⟩ : Fin n) ≤ k by
      rw [Fin.le_def]; exact Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hk (Fin.ext h0))).trans_lt hb₁μ
  have hμ_lt : μ < b ⟨0, by omega⟩ := lt_of_le_of_ne hμb₀ fun heq ↦ hy0 <| by
    have h0 := hrow ⟨0, by omega⟩; rw [heq, sub_self, zero_mul] at h0
    have hvy : dotProduct v y = 0 := by
      rcases mul_eq_zero.mp h0.symm with h | h <;> [linarith; exact absurd h hv0_ne]
    have hyk : ∀ k : Fin n, k ≠ ⟨0, by omega⟩ → y k = 0 := fun k hk ↦ by
      have hrk := hrow k; rw [hvy, neg_zero, zero_mul] at hrk
      exact (mul_eq_zero.mp hrk).resolve_left (sub_ne_zero.mpr (hbk_lt k hk).ne')
    have hy0' : y ⟨0, by omega⟩ = 0 := by
      have hsum : dotProduct v y = v ⟨0, by omega⟩ * y ⟨0, by omega⟩ :=
        Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)
          (fun k _ hk ↦ by rw [hyk k hk, mul_zero]) (fun hm ↦ absurd (Finset.mem_univ _) hm)
      rw [hsum] at hvy; exact (mul_eq_zero.mp hvy).resolve_left hv0_ne
    ext k; by_cases hk : k = ⟨0, by omega⟩ <;> [subst hk; skip] <;> [exact hy0'; exact hyk k hk]
  refine ⟨hμ_lt, ?_⟩
  have hμ_ne : ∀ k : Fin n, μ - b k ≠ 0 := fun k ↦ by
    by_cases hk : k = ⟨0, by omega⟩ <;> [subst hk; skip]
    · linarith
    · exact sub_ne_zero.mpr (hbk_lt k hk).ne'
  have hvy_ne : dotProduct v y ≠ 0 := fun hvy ↦ hy0 <| by
    ext k; have hrk := hrow k; rw [hvy, neg_zero, zero_mul] at hrk
    exact (mul_eq_zero.mp hrk).resolve_left (hμ_ne k)
  have hyk_eq : ∀ k : Fin n, y k = -(dotProduct v y) * v k / (μ - b k) := fun k ↦ by
    have := hμ_ne k; have := hrow k; field_simp; linarith
  have hsum_eq : dotProduct v y = -(dotProduct v y) * ∑ k : Fin n, (v k) ^ 2 / (μ - b k) := by
    simp only [dotProduct] at hyk_eq ⊢; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hyk_eq k]; ring
  have hsec_all : 1 + ∑ k : Fin n, (v k) ^ 2 / (μ - b k) = 0 :=
    (mul_eq_zero.mp (by linarith :
      dotProduct v y * (1 + ∑ k : Fin n, (v k) ^ 2 / (μ - b k)) = 0)).resolve_left hvy_ne
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n))] at hsec_all
  have h0_neg : (v ⟨0, by omega⟩) ^ 2 / (μ - b ⟨0, by omega⟩) =
      -((v ⟨0, by omega⟩) ^ 2 / (b ⟨0, by omega⟩ - μ)) := by rw [← div_neg]; congr 1; ring
  linarith

private lemma rankOneSubDiag_spread_le_two (v b : Fin 2 → ℝ) (hv : ∑ k, (v k) ^ 2 = 1)
    (hb : Antitone b) (hb₀_nn : 0 ≤ b 0) (hb₀_le : b 0 ≤ (v 0) ^ 2)
    (hH2 : ∑ k, (b k) ^ 2 ≤ ∑ k, (v k) ^ 2 * b k) (M : Matrix (Fin 2) (Fin 2) ℝ) (a : Fin 2 → ℝ)
    (hsp_eq : M.realSpectralSpread = a 0 - a 1)
    (hsum_a : ∑ j : Fin 2, a j = (∑ k : Fin 2, b k) - 1)
    (hsum_a_sq : ∑ j : Fin 2, (a j) ^ 2 = 1 - 2 * ∑ k, (v k) ^ 2 * b k + ∑ k, (b k) ^ 2) :
    M.realSpectralSpread ≤ 2 / Real.sqrt 3 ∧ (M.realSpectralSpread = 2 / Real.sqrt 3 →
      (v 0) ^ 2 = 1 / 3 ∧ b 0 = 1 / 3 ∧ (∀ k : Fin 2, k ≠ 0 → b k = 0) ∧
        ∑ k, (b k) ^ 2 = ∑ k, (v k) ^ 2 * b k) := by
  have hsp_nn := Matrix.realSpectralSpread_nonneg M; have h2p : 0 < 2 / Real.sqrt 3 := by positivity
  have h2s := two_div_sqrt_three_sq; have hb2 : b 1 ≤ b 0 := hb (by decide)
  have hv2 : (v 0) ^ 2 + (v 1) ^ 2 = 1 := by simpa [Fin.sum_univ_two] using hv
  have hH2' : (b 0) ^ 2 + (b 1) ^ 2 ≤ (v 0) ^ 2 * b 0 + (v 1) ^ 2 * b 1 := by
    simpa [Fin.sum_univ_two] using hH2
  have hs_sq : M.realSpectralSpread ^ 2 =
      2 * (1 - 2 * ((v 0) ^ 2 * b 0 + (v 1) ^ 2 * b 1) + (b 0) ^ 2 + (b 1) ^ 2) -
        (1 - b 0 - b 1) ^ 2 := by
    have hsum2 : a 0 + a 1 = b 0 + b 1 - 1 := by simpa [Fin.sum_univ_two] using hsum_a
    have hsq2 : (a 0) ^ 2 + (a 1) ^ 2 =
        1 - 2 * ((v 0) ^ 2 * b 0 + (v 1) ^ 2 * b 1) + (b 0) ^ 2 + (b 1) ^ 2 := by
      simpa [Fin.sum_univ_two, add_assoc] using hsum_a_sq
    rw [hsp_eq, show (a 0 - a 1) ^ 2 = 2 * ((a 0) ^ 2 + (a 1) ^ 2) - (a 0 + a 1) ^ 2 by ring,
      hsq2, hsum2]; ring
  by_cases hb1 : b 1 ≤ 0
  · have hle_sq : M.realSpectralSpread ^ 2 ≤ 4 / 3 := by
      nlinarith only [hs_sq, hH2', hb₀_nn, hb1, sq_nonneg (b 0 + b 1 - 1 / 3)]
    refine ⟨by nlinarith only [hle_sq, h2s, hsp_nn, h2p], fun heq ↦ ?_⟩
    have heq_sq : M.realSpectralSpread ^ 2 = 4 / 3 := by rw [heq, h2s]
    have hprod0 : b 0 * b 1 = 0 := by
      nlinarith only [hs_sq, heq_sq, hH2', hb₀_nn, hb1, sq_nonneg (b 0 + b 1 - 1 / 3)]
    have hsum_third : b 0 + b 1 = 1 / 3 := by
      nlinarith only [hs_sq, heq_sq, hH2', hprod0, sq_nonneg (b 0 + b 1 - 1 / 3)]
    have hb1_eq : b 1 = 0 := (mul_eq_zero.mp hprod0).elim (fun h0 ↦ by linarith) id
    have hb0_eq : b 0 = 1 / 3 := by linarith
    have hH2_eq : (b 0) ^ 2 + (b 1) ^ 2 = (v 0) ^ 2 * b 0 + (v 1) ^ 2 * b 1 := by
      nlinarith only [hs_sq, heq_sq, hb0_eq, hb1_eq]
    exact ⟨by rw [hb0_eq, hb1_eq] at hH2_eq; linarith, hb0_eq,
      fun k hk ↦ by fin_cases k <;> simp_all, by simpa [Fin.sum_univ_two] using hH2_eq⟩
  · push Not at hb1
    have hcb : b 1 + b 0 * (b 0 - b 1) ≤ (v 0) ^ 2 * b 0 + (v 1) ^ 2 * b 1 := by
      rw [show (v 0) ^ 2 * b 0 + (v 1) ^ 2 * b 1 = b 1 + (v 0) ^ 2 * (b 0 - b 1) by
        linear_combination b 1 * hv2]; nlinarith only [hb₀_le, hb2]
    have hstep : M.realSpectralSpread ^ 2 ≤
        4 / 3 - 3 * (b 0 - b 1 - 1 / 3) ^ 2 - 4 * b 1 * (b 0 - b 1) := by
      nlinarith only [hs_sq, hcb]
    have hlt_sq : M.realSpectralSpread ^ 2 < 4 / 3 := by
      by_cases hdiff : b 0 = b 1
      · rw [hdiff] at hstep; linarith
      · have hp : 0 < b 0 - b 1 := lt_of_le_of_ne (by linarith) (sub_ne_zero.mpr hdiff).symm
        nlinarith only [hstep, hb1, hp, sq_nonneg (b 0 - b 1 - 1 / 3)]
    have hlt : M.realSpectralSpread < 2 / Real.sqrt 3 := by
      nlinarith only [hlt_sq, h2s, hsp_nn, h2p]
    exact ⟨hlt.le, fun heq ↦ absurd heq hlt.ne⟩

private lemma rankOneSubDiag_spread_le_three_pos {n : ℕ} (hn3 : 3 ≤ n) (v b : Fin n → ℝ)
    (hv : ∑ k, (v k) ^ 2 = 1) (hb : Antitone b) (hc₀_lt1 : (v ⟨0, by omega⟩) ^ 2 < 1)
    (hb₀_le : b ⟨0, by omega⟩ ≤ (v ⟨0, by omega⟩) ^ 2) (a : Fin n → ℝ) (E S : ℝ)
    (hE : 0 < E) (hE_le_b1 : E ≤ b ⟨1, by omega⟩)
    (hS_ge_quad : (b ⟨1, by omega⟩) ^ 2 + (b ⟨n - 1, by omega⟩) ^ 2 +
      (b ⟨1, by omega⟩ + b ⟨n - 1, by omega⟩ - E) ^ 2 ≤ S)
    (ha0_le : a ⟨0, by omega⟩ ≤ b ⟨0, by omega⟩)
    (hsp_eq : (r1d v b).realSpectralSpread = a ⟨0, by omega⟩ - a ⟨n - 1, by omega⟩)
    (ha_sum_end : a ⟨0, by omega⟩ + a ⟨n - 1, by omega⟩ = b ⟨0, by omega⟩ + E - 1)
    (hB1 : (r1d v b).realSpectralSpread ^ 2 ≤
      2 * (1 - (b ⟨0, by omega⟩) ^ 2 - S) - (1 - b ⟨0, by omega⟩ - E) ^ 2)
    (hB1R : (r1d v b).realSpectralSpread ^ 2 ≤
      2 * (1 - ∑ k : Fin n, (v k) ^ 2 * b k) - (1 - b ⟨0, by omega⟩ - E) ^ 2)
    (heig_min : ∃ y : Fin n → ℝ, y ≠ 0 ∧ r1d v b *ᵥ y = (-a ⟨0, by omega⟩) • y) :
    (r1d v b).realSpectralSpread < 2 / Real.sqrt 3 := by
  set M := r1d v b; set b₀ : ℝ := b ⟨0, by omega⟩
  set b₁ : ℝ := b ⟨1, by omega⟩; set bₙ : ℝ := b ⟨n - 1, by omega⟩
  by_contra hge; push Not at hge
  have hge_sq : 4 / 3 ≤ M.realSpectralSpread ^ 2 :=
    two_div_sqrt_three_sq ▸ pow_le_pow_left₀ (by positivity) hge 2
  set μ : ℝ := a ⟨0, by omega⟩; set μ₀ : ℝ := (2 / Real.sqrt 3 - 1 + b₀ + E) / 2
  have hμ₀_le_μ : μ₀ ≤ μ := by simp only [μ₀, μ]; linarith [hsp_eq, ha_sum_end]
  have hb₁_le_b₀ : b₁ ≤ b₀ := hb (by simp)
  have hbₙ_le_b₁ : bₙ ≤ b₁ := hb (by simp [Fin.le_def]; omega)
  by_cases hμ₀_le_b₁ : μ₀ ≤ b₁
  · have hd : 3 / 20 ≤ 2 * b₁ - b₀ - E := by
      have := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2) (by positivity) sqrt_three_bounds.2
      simp only [μ₀] at hμ₀_le_b₁; linarith
    have : b₁ ^ 2 + (b₁ - E) ^ 2 / 2 ≤ S := by
      nlinarith only [hS_ge_quad, sq_nonneg (bₙ + (b₁ - E) / 2)]
    exact absurd (brtu_subcase_3a hb₁_le_b₀ hd (by linarith)) (not_lt.mpr hge_sq)
  · push Not at hμ₀_le_b₁
    obtain ⟨hμ_lt_b₀, hsec_eq⟩ := rankOneSubDiag_secular hn3 v b hb μ
      (lt_of_lt_of_le hμ₀_le_b₁ hμ₀_le_μ) ha0_le (lt_of_lt_of_le hE (hE_le_b1.trans hb₁_le_b₀))
      hb₀_le heig_min
    have hμ₀_lt_b₀ : μ₀ < b₀ := lt_of_le_of_lt hμ₀_le_μ hμ_lt_b₀
    have hbk_le : ∀ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), b k ≤ b₁ := fun k hk ↦ hb (by
      rw [Fin.le_def]
      exact Nat.one_le_iff_ne_zero.mpr fun h0 ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h0))
    have hsec_μ₀ : (v ⟨0, by omega⟩) ^ 2 / (b₀ - μ₀) ≤
        1 + ∑ k ∈ Finset.univ.erase ⟨0, by omega⟩, (v k) ^ 2 / (μ₀ - b k) := by
      have h1 := div_le_div_of_nonneg_left (sq_nonneg (v ⟨0, by omega⟩))
        (by linarith : 0 < b₀ - μ) (by linarith : b₀ - μ ≤ b₀ - μ₀)
      have h2 : ∑ k ∈ Finset.univ.erase ⟨0, by omega⟩, (v k) ^ 2 / (μ - b k) ≤
          ∑ k ∈ Finset.univ.erase ⟨0, by omega⟩, (v k) ^ 2 / (μ₀ - b k) :=
        Finset.sum_le_sum fun k hk ↦
          div_le_div_of_nonneg_left (sq_nonneg (v k)) (by linarith [hbk_le k hk]) (by linarith)
      linarith
    set x : ℝ := b₀ - ∑ k : Fin n, (v k) ^ 2 * b k
    have hsum_c : ∑ k ∈ Finset.univ.erase ⟨0, by omega⟩, (v k) ^ 2 = 1 - (v ⟨0, by omega⟩) ^ 2 := by
      linarith [Finset.add_sum_erase Finset.univ (fun k ↦ (v k) ^ 2)
        (Finset.mem_univ (⟨0, by omega⟩ : Fin n))]
    have hsum_cb : ∑ k ∈ Finset.univ.erase ⟨0, by omega⟩, (v k) ^ 2 * b k =
        (1 - (v ⟨0, by omega⟩) ^ 2) * b₀ - x := by
      have := Finset.add_sum_erase Finset.univ (fun k ↦ (v k) ^ 2 * b k)
        (Finset.mem_univ (⟨0, by omega⟩ : Fin n)); simp only [x]; linarith
    have hchord : ∑ k ∈ Finset.univ.erase ⟨0, by omega⟩, (v k) ^ 2 / (μ₀ - b k) ≤
        ((1 - (v ⟨0, by omega⟩) ^ 2) * (μ₀ - b₁ + b₀ - bₙ) - x) / ((μ₀ - bₙ) * (μ₀ - b₁)) := by
      have hpt : ∀ k ∈ Finset.univ.erase ⟨0, by omega⟩, (v k) ^ 2 / (μ₀ - b k) ≤
          (v k) ^ 2 * (μ₀ - b₁ + b k - bₙ) / ((μ₀ - bₙ) * (μ₀ - b₁)) := fun k hk ↦ by
        have hbk := hbk_le k hk; have hbn : bₙ ≤ b k := hb (by simp only [Fin.le_def]; omega)
        have hd1 : 0 < μ₀ - b k := by linarith
        have hd2 : 0 < μ₀ - bₙ := by linarith
        have hd3 : 0 < μ₀ - b₁ := by linarith
        have hdiff : (μ₀ - b₁ + b k - bₙ) / ((μ₀ - bₙ) * (μ₀ - b₁)) - 1 / (μ₀ - b k) =
            (b₁ - b k) * (b k - bₙ) / ((μ₀ - bₙ) * (μ₀ - b₁) * (μ₀ - b k)) := by
          have := hd1.ne'; have := hd2.ne'; have := hd3.ne'; field_simp; ring
        have : 0 ≤ (b₁ - b k) * (b k - bₙ) / ((μ₀ - bₙ) * (μ₀ - b₁) * (μ₀ - b k)) :=
          div_nonneg (mul_nonneg (sub_nonneg.mpr hbk) (sub_nonneg.mpr hbn)) (by positivity)
        simpa only [← mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left
          (by linarith : 1 / (μ₀ - b k) ≤ (μ₀ - b₁ + b k - bₙ) / ((μ₀ - bₙ) * (μ₀ - b₁)))
          (sq_nonneg (v k))
      refine (Finset.sum_le_sum hpt).trans_eq ?_
      rw [← Finset.sum_div]; congr 1
      have hlin : ∑ k ∈ Finset.univ.erase ⟨0, by omega⟩, (v k) ^ 2 * (μ₀ - b₁ + b k - bₙ) =
          (∑ k ∈ Finset.univ.erase ⟨0, by omega⟩, (v k) ^ 2) * (μ₀ - b₁ - bₙ) +
            ∑ k ∈ Finset.univ.erase ⟨0, by omega⟩, (v k) ^ 2 * b k := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hlin, hsum_c, hsum_cb]; ring
    exact brtu_subcase_3b (x := x) hE hE_le_b1 hμ₀_le_b₁ hμ₀_lt_b₀ hb₀_le hc₀_lt1 hbₙ_le_b₁ rfl
      (by linarith [hB1, hS_ge_quad])
      (by linarith [hB1R, show x = b₀ - ∑ k : Fin n, (v k) ^ 2 * b k from rfl]) (by linarith)

private lemma rankOneSubDiag_spread_le {n : ℕ} (hn : 2 ≤ n) (v b : Fin n → ℝ)
    (hv : ∑ k, (v k) ^ 2 = 1) (hb : Antitone b) (hb₀_nn : 0 ≤ b ⟨0, by omega⟩)
    (hb₀_le : b ⟨0, by omega⟩ ≤ (v ⟨0, by omega⟩) ^ 2)
    (hH2 : ∑ k, (b k) ^ 2 ≤ ∑ k, (v k) ^ 2 * b k) :
    (r1d v b).realSpectralSpread ≤ 2 / Real.sqrt 3 ∧
      ((r1d v b).realSpectralSpread = 2 / Real.sqrt 3 →
        (v ⟨0, by omega⟩) ^ 2 = 1 / 3 ∧ b ⟨0, by omega⟩ = 1 / 3 ∧
          (∀ k : Fin n, k ≠ ⟨0, by omega⟩ → b k = 0) ∧
            ∑ k, (b k) ^ 2 = ∑ k, (v k) ^ 2 * b k) := by
  set M := r1d v b; have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hM_symm : M.IsSymm := rankOneSubDiag_isSymm v b
  have hM_herm : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM_symm
  have hsp_nn := Matrix.realSpectralSpread_nonneg M; have h2p : 0 < 2 / Real.sqrt 3 := by positivity
  have h2s := two_div_sqrt_three_sq
  have h1_lt : (1 : ℝ) < 2 / Real.sqrt 3 := by
    have := sqrt_three_bounds.2; rw [lt_div_iff₀ (by positivity)]; linarith
  have hc₀_le1 : (v ⟨0, by omega⟩) ^ 2 ≤ 1 :=
    hv ▸ Finset.single_le_sum (f := fun k ↦ (v k) ^ 2) (fun k _ ↦ sq_nonneg _) (Finset.mem_univ _)
  by_cases hc₀_eq1 : (v ⟨0, by omega⟩) ^ 2 = 1
  · have hvk0 : ∀ k : Fin n, k ≠ ⟨0, by omega⟩ → v k = 0 := fun k hk ↦ by
      have hsp := Finset.add_sum_erase Finset.univ (fun j ↦ (v j) ^ 2)
        (Finset.mem_univ (⟨0, by omega⟩ : Fin n))
      have hle := Finset.single_le_sum (f := fun j ↦ (v j) ^ 2) (fun j _ ↦ sq_nonneg _)
        (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
      exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    set d : Fin n → ℝ := fun k ↦ if k = ⟨0, by omega⟩ then 1 - b k else -b k
    have hMd : ∀ x i, (M *ᵥ x) i = d i * x i := fun x i ↦ by
      rw [r1d_mulVec, dotProduct, Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)
        (fun k _ hk ↦ by rw [hvk0 k hk, zero_mul]) (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      by_cases hi : i = ⟨0, by omega⟩
      · subst hi; simp only [d, ite_true]; rw [← mul_assoc, ← sq, hc₀_eq1]; ring
      · simp only [d, hi, ite_false, hvk0 i hi]; ring
    have hbk_abs : ∀ k : Fin n, k ≠ ⟨0, by omega⟩ →
        -(1 / 2 : ℝ) ≤ b k ∧ b k ≤ 1 / 2 := fun k hk ↦ by
      have hsum_cb : ∑ j : Fin n, (v j) ^ 2 * b j = b ⟨0, by omega⟩ := by
        rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n) (fun j _ hj ↦ by rw [hvk0 j hj]; ring)
          (fun hm ↦ absurd (Finset.mem_univ _) hm), hc₀_eq1, one_mul]
      have hsp := Finset.add_sum_erase Finset.univ (fun j ↦ (b j) ^ 2)
        (Finset.mem_univ (⟨0, by omega⟩ : Fin n))
      have hsingle := Finset.single_le_sum (f := fun j ↦ (b j) ^ 2) (fun j _ ↦ sq_nonneg _)
        (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
      have : (b k) ^ 2 ≤ (1 / 2) ^ 2 := by nlinarith [sq_nonneg (b ⟨0, by omega⟩ - 1 / 2)]
      exact ⟨by nlinarith, by nlinarith⟩
    have hsp_le1 : M.realSpectralSpread ≤ 1 := by
      have heig_d : ∀ (μ : ℝ) (x : Fin n → ℝ), dotProduct x x = 1 → M *ᵥ x = μ • x →
          ∃ i, μ = d i := fun μ x hx1 hMx ↦ by
        obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp fun h0 ↦ by rw [h0] at hx1; simp at hx1
        have h := congrFun hMx i; rw [hMd] at h
        exact ⟨i, (mul_right_cancel₀ hi (by simpa [Pi.smul_apply, smul_eq_mul] using h)).symm⟩
      rw [hM_symm.realSpectralSpread_eq_maxEigenvalue_sub_minEigenvalue]
      obtain ⟨u, hu1, hMu⟩ := hM_symm.exists_unit_eigenvector_maxEigenvalue
      obtain ⟨w, hw1, hMw⟩ := hM_symm.exists_unit_eigenvector_minEigenvalue
      obtain ⟨i, hmax⟩ := heig_d _ u hu1 hMu; obtain ⟨j, hmin⟩ := heig_d _ w hw1 hMw
      rw [hmax, hmin]; simp only [d]
      by_cases hi0 : i = ⟨0, by omega⟩ <;> by_cases hj0 : j = ⟨0, by omega⟩
      · subst hi0; subst hj0; simp
      · subst hi0; simp only [ite_true, hj0, ite_false]
        have := hb (show (⟨0, by omega⟩ : Fin n) ≤ j by rw [Fin.le_def]; exact Nat.zero_le j.val)
        linarith
      · subst hj0; simp only [hi0, ite_false, ite_true]; linarith [(hbk_abs i hi0).1]
      · simp only [hi0, hj0, ite_false]; linarith [(hbk_abs i hi0).1, (hbk_abs j hj0).2]
    exact ⟨hsp_le1.trans h1_lt.le, fun heq ↦ absurd (heq ▸ hsp_le1) (not_le.mpr h1_lt)⟩
  have hc₀_lt1 : (v ⟨0, by omega⟩) ^ 2 < 1 := lt_of_le_of_ne hc₀_le1 hc₀_eq1
  set a : Fin n → ℝ := fun j ↦ -hM_herm.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm j)
  obtain ⟨hmax_eq, hmin_eq⟩ := isSymm_max_min_eigenvaluesInc (by omega) hM_symm
  have hsp_eq : M.realSpectralSpread = a ⟨0, by omega⟩ - a ⟨n - 1, by omega⟩ := by
    rw [hM_symm.realSpectralSpread_eq_maxEigenvalue_sub_minEigenvalue, hmax_eq, hmin_eq]
    simp only [a]; ring
  have hsum_a : ∑ j : Fin n, a j = (∑ k : Fin n, b k) - 1 := by
    have htr := hM_herm.sum_eigenvaluesInc_eq_re_trace
    rw [RCLike.re_to_real, rankOneSubDiag_trace v b hv] at htr
    rw [show ∑ j : Fin n, a j = -(∑ k, hM_herm.eigenvaluesInc k) by
      rw [← Finset.sum_neg_distrib]
      exact Fintype.sum_equiv (finCongr (Fintype.card_fin n).symm) _ _ fun _ ↦ rfl, htr]; ring
  have hsum_a_sq : ∑ j : Fin n, (a j) ^ 2 = 1 - 2 * ∑ k, (v k) ^ 2 * b k + ∑ k, (b k) ^ 2 := by
    have htr2 := hM_herm.trace_mul_self_eq_sum_sq_eigenvalues₀
    rw [rankOneSubDiag_trace_sq v b hv] at htr2
    rw [Fintype.sum_equiv ((finCongr (Fintype.card_fin n).symm).trans Fin.revPerm) _
      (fun k ↦ (hM_herm.eigenvalues₀ k) ^ 2)
      (fun j ↦ by simp [a, Matrix.IsHermitian.eigenvaluesInc_def]), ← htr2]
  by_cases hn2 : n = 2
  · subst hn2
    exact rankOneSubDiag_spread_le_two v b hv hb hb₀_nn hb₀_le hH2 M a hsp_eq hsum_a hsum_a_sq
  have hn3 : 3 ≤ n := by omega
  obtain ⟨ha_le_b, hb_le_a⟩ := rankOneSubDiag_interlacing hn v b hv hb
  change ∀ j : Fin n, a j ≤ b j at ha_le_b
  change ∀ j : Fin (n - 1), b ⟨j.val + 1, by omega⟩ ≤ a ⟨j.val, by omega⟩ at hb_le_a
  set b₀ : ℝ := b ⟨0, by omega⟩; set b₁ : ℝ := b ⟨1, by omega⟩; set bₙ : ℝ := b ⟨n - 1, by omega⟩
  set e₁ : Fin (n - 2) → ℝ := fun i ↦ a ⟨i.val + 1, by omega⟩
  have halt₁ := alternating_sq_sum_ge (m := n - 2)
    (fun i : Fin (n - 2 + 1) ↦ b ⟨i.val + 1, by omega⟩) e₁
    (fun i ↦ ⟨ha_le_b ⟨i.val + 1, by omega⟩, by simpa [e₁] using hb_le_a ⟨i.val + 1, by omega⟩⟩)
  set E : ℝ := (∑ i : Fin (n - 2 + 1), b ⟨i.val + 1, by omega⟩) - ∑ i : Fin (n - 2), e₁ i
  set S : ℝ := (∑ i : Fin (n - 2 + 1), (b ⟨i.val + 1, by omega⟩) ^ 2) +
      ∑ i : Fin (n - 2), (e₁ i) ^ 2
  have hE_le_b1 : E ≤ b₁ := by simpa [E, b₁] using halt₁.2.1
  have hE_sq_le_S : E ^ 2 ≤ S := halt₁.2.2
  have hS_ge_quad : b₁ ^ 2 + bₙ ^ 2 + (b₁ + bₙ - E) ^ 2 ≤ S := by
    set d₂ : Fin (n - 3 + 1) → ℝ := fun i ↦ a ⟨i.val + 1, by omega⟩
    set e₂ : Fin (n - 3) → ℝ := fun i ↦ b ⟨i.val + 2, by omega⟩
    have halt₂ := alternating_sq_sum_ge d₂ e₂ (fun i ↦
      ⟨by simpa [d₂, e₂] using hb_le_a ⟨i.val + 1, by omega⟩,
       by simpa [d₂, e₂] using ha_le_b ⟨i.val + 2, by omega⟩⟩)
    have hsplit_b : ∀ g : ℝ → ℝ, ∑ i : Fin (n - 2 + 1), g (b ⟨i.val + 1, by omega⟩) =
        g b₁ + (∑ i : Fin (n - 3), g (e₂ i)) + g bₙ := fun g ↦ by
      rw [Fin.sum_univ_succ, fin_sum_split_last (by omega)]
      have h0 : (⟨(0 : Fin (n - 2 + 1)).val + 1, by omega⟩ : Fin n) = ⟨1, by omega⟩ := by ext; simp
      have hlast : (⟨(⟨n - 2 - 1, by omega⟩ : Fin (n - 2)).succ.val + 1, by omega⟩ : Fin n) =
          ⟨n - 1, by omega⟩ := by ext; simp; omega
      have hmid : ∑ i : Fin (n - 2 - 1),
          g (b ⟨(⟨i.val, by omega⟩ : Fin (n - 2)).succ.val + 1, by omega⟩) = ∑ i, g (e₂ i) :=
        Finset.sum_equiv (finCongr (by omega)) (fun _ ↦ by simp) (fun i _ ↦ by simp [e₂])
      rw [h0, hlast, hmid]; ring
    have hsum_e₁ : ∀ g : ℝ → ℝ, ∑ i : Fin (n - 2), g (e₁ i) = ∑ i : Fin (n - 3 + 1), g (d₂ i) :=
      fun g ↦ Finset.sum_equiv (finCongr (by omega)) (fun _ ↦ by simp) (fun i _ ↦ by simp [e₁, d₂])
    have hdiff_eq : (∑ i : Fin (n - 3 + 1), d₂ i) - ∑ i : Fin (n - 3), e₂ i = b₁ + bₙ - E := by
      have hb1 := hsplit_b id; have he1 := hsum_e₁ id; simp only [id] at hb1 he1
      simp only [E]; rw [hb1, he1]; ring
    have h2 := halt₂.2.2; rw [hdiff_eq] at h2
    simp only [S]; linarith [hsplit_b (· ^ 2), hsum_e₁ (· ^ 2)]
  have hsum_a_gen : ∀ g : ℝ → ℝ, ∑ k : Fin n, g (a k) =
      g (a ⟨0, by omega⟩) + (∑ i : Fin (n - 2), g (e₁ i)) + g (a ⟨n - 1, by omega⟩) := fun g ↦ by
    rw [fin_sum_split_first hn3 (fun k ↦ g (a k)), Fin.sum_univ_castSucc,
      show (⟨(Fin.last (n - 2)).val + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ by ext; simp; omega]
    simp only [e₁, Fin.val_castSucc]; ring
  have hsum_a_sq_split := hsum_a_gen (· ^ 2)
  have ha_sum_end : a ⟨0, by omega⟩ + a ⟨n - 1, by omega⟩ = b₀ + E - 1 := by
    have h1 := hsum_a_gen id; simp only [id] at h1
    linarith [hsum_a, fin_sum_split_first hn3 b, h1]
  have hs_id : M.realSpectralSpread ^ 2 =
      2 * ((a ⟨0, by omega⟩) ^ 2 + (a ⟨n - 1, by omega⟩) ^ 2) - (1 - b₀ - E) ^ 2 := by
    rw [hsp_eq, show a ⟨0, by omega⟩ = b₀ + E - 1 - a ⟨n - 1, by omega⟩ by linarith]; ring
  have hB1 : M.realSpectralSpread ^ 2 ≤ 2 * (1 - b₀ ^ 2 - S) - (1 - b₀ - E) ^ 2 := by
    linarith [hs_id, hsum_a_sq, fin_sum_split_first hn3 (fun k ↦ (b k) ^ 2), hsum_a_sq_split, hH2]
  have hB1R : M.realSpectralSpread ^ 2 ≤
      2 * (1 - ∑ k : Fin n, (v k) ^ 2 * b k) - (1 - b₀ - E) ^ 2 := by
    have : 0 ≤ ∑ i : Fin (n - 2), (e₁ i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    linarith [hs_id, hsum_a_sq, hsum_a_sq_split, hH2]
  by_cases hE : E ≤ 0
  · have hle_sq : M.realSpectralSpread ^ 2 ≤ 4 / 3 := by
      nlinarith only [hB1, hE_sq_le_S, hb₀_nn, hE, sq_nonneg (b₀ + E - 1 / 3)]
    refine ⟨by nlinarith only [hle_sq, h2s, hsp_nn, h2p], fun heq ↦ ?_⟩
    have heq_sq : M.realSpectralSpread ^ 2 = 4 / 3 := by rw [heq, h2s]
    have hprod0 : b₀ * E = 0 := by
      nlinarith only [hB1, heq_sq, hE_sq_le_S, hb₀_nn, hE, sq_nonneg (b₀ + E - 1 / 3)]
    have hsum_third : b₀ + E = 1 / 3 := by
      nlinarith only [hB1, heq_sq, hE_sq_le_S, hprod0, sq_nonneg (b₀ + E - 1 / 3)]
    have hE0 : E = 0 := (mul_eq_zero.mp hprod0).elim (fun h0 ↦ by linarith) id
    have hb0_eq : b₀ = 1 / 3 := by linarith
    have hS0 : S = 0 := by nlinarith only [hB1, heq_sq, hE_sq_le_S, hE0, hb0_eq]
    have hb_rest0 : ∀ k : Fin n, k ≠ ⟨0, by omega⟩ → b k = 0 := fun k hk ↦ by
      have hk1 : 1 ≤ k.val := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hk (Fin.ext h0)
      have hnn1 : 0 ≤ ∑ i : Fin (n - 2), (e₁ i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      have hle0 := Finset.single_le_sum (f :=
          fun i : Fin (n - 2 + 1) ↦ (b ⟨i.val + 1, by omega⟩) ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ (⟨k.val - 1, by omega⟩ : Fin (n - 2 + 1)))
      rw [show (⟨(⟨k.val - 1, by omega⟩ : Fin (n - 2 + 1)).val + 1, by omega⟩ : Fin n) = k by
        ext; simp; omega] at hle0
      exact sq_eq_zero_iff.mp (le_antisymm (by linarith [hS0, hnn1, hle0]) (sq_nonneg _))
    have hH2_eq : ∑ k, (b k) ^ 2 = ∑ k, (v k) ^ 2 * b k := by
      have h1 : (a ⟨0, by omega⟩) ^ 2 + (a ⟨n - 1, by omega⟩) ^ 2 = 8 / 9 := by
        rw [heq_sq, hb0_eq, hE0] at hs_id; linarith
      have h2 : ∑ i : Fin (n - 2 + 1), (b ⟨i.val + 1, by omega⟩) ^ 2 = 0 := Finset.sum_eq_zero
        fun i _ ↦ by rw [hb_rest0 _ (fun h ↦ by have := congrArg Fin.val h; simp at this)]; ring
      have h3 : ∑ i : Fin (n - 2), (e₁ i) ^ 2 = 0 := by linarith [hS0, h2]
      have h4 : ∑ k : Fin n, (b k) ^ 2 = 1 / 9 := by
        rw [fin_sum_split_first hn3 (fun k ↦ (b k) ^ 2), h2]
        change b₀ ^ 2 + 0 = _; rw [hb0_eq]; norm_num
      linarith [hsum_a_sq, hsum_a_sq_split, h1, h3, h4]
    have hc0_eq : (v ⟨0, by omega⟩) ^ 2 = 1 / 3 := by
      have h1 : ∑ k : Fin n, (b k) ^ 2 = (1 / 3 : ℝ) ^ 2 := by
        rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n) (fun k _ hk ↦ by rw [hb_rest0 k hk]; ring)
          (fun hm ↦ absurd (Finset.mem_univ _) hm)]; change b₀ ^ 2 = _; rw [hb0_eq]
      have h2 : ∑ k : Fin n, (v k) ^ 2 * b k = (v ⟨0, by omega⟩) ^ 2 * (1 / 3) := by
        rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n) (fun k _ hk ↦ by rw [hb_rest0 k hk]; ring)
          (fun hm ↦ absurd (Finset.mem_univ _) hm)]
        change (v ⟨0, by omega⟩) ^ 2 * b₀ = _; rw [hb0_eq]
      linarith
    exact ⟨hc0_eq, hb0_eq, hb_rest0, hH2_eq⟩
  · push Not at hE
    have heig_min : ∃ y : Fin n → ℝ, y ≠ 0 ∧ M *ᵥ y = (-a ⟨0, by omega⟩) • y := by
      obtain ⟨y, hy1, hMy⟩ := hM_symm.exists_unit_eigenvector_minEigenvalue
      exact ⟨y, fun h0 ↦ by rw [h0] at hy1; simp at hy1, by simpa [hmin_eq, a] using hMy⟩
    have hlt := rankOneSubDiag_spread_le_three_pos hn3 v b hv hb hc₀_lt1 hb₀_le a E S hE hE_le_b1
      hS_ge_quad (ha_le_b ⟨0, by omega⟩) hsp_eq ha_sum_end hB1 hB1R heig_min
    exact ⟨hlt.le, fun heq ↦ absurd heq hlt.ne⟩

end RankOneSubDiagHelpers

section PrivateMatrixHelpers

open scoped Matrix.Norms.Elementwise

private lemma norm_reindex_self {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (M : Matrix α α ℝ) : ‖Matrix.reindex e e M‖ = ‖M‖ :=
  le_antisymm
    (Matrix.norm_le_iff (norm_nonneg M) |>.mpr fun i j ↦
      Matrix.norm_apply_le_norm M (i := e.symm i) (j := e.symm j))
    (Matrix.norm_le_iff (norm_nonneg _) |>.mpr fun i j ↦ by
      simpa using Matrix.norm_apply_le_norm (Matrix.reindex e e M) (i := e i) (j := e j))

private lemma permMatrix_conj_eq_submatrix {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (M : Matrix α α ℝ) :
    σ.permMatrix ℝ * M * (σ.permMatrix ℝ)ᵀ = M.submatrix σ σ := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ j)
    (fun k _ hk ↦ by simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Ne.symm hk])
    (fun hm ↦ absurd (Finset.mem_univ _) hm), Matrix.mul_apply, Finset.sum_eq_single (σ i)
    (fun k _ hk ↦ by simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Ne.symm hk])
    (fun hm ↦ absurd (Finset.mem_univ _) hm)]
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

end PrivateMatrixHelpers

section SymmSpreadHelpers

private lemma exists_nonneg_orth_eigenbasis_top {n : ℕ} (hn : 1 ≤ n)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) (hBnn : ∀ i j, 0 ≤ B i j) :
    ∃ (U : Matrix (Fin n) (Fin n) ℝ) (β : Fin n → ℝ), Uᵀ * U = 1 ∧
      Uᵀ * B * U = Matrix.diagonal β ∧ Antitone β ∧ ∀ i : Fin n, 0 ≤ U i ⟨0, hn⟩ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set β₀ : ℝ := hB.maxEigenvalue; obtain ⟨u, hu1, hBu⟩ := hB.exists_unit_eigenvector_maxEigenvalue
  set u₀ : Fin n → ℝ := fun i ↦ |u i|
  have hu₀_norm : dotProduct u₀ u₀ = 1 :=
    (Finset.sum_congr rfl fun i _ ↦ by rw [← sq, sq_abs, sq]).trans hu1
  have hu₀_ray_eq : dotProduct u₀ (B *ᵥ u₀) = β₀ := by
    refine le_antisymm (by simpa [hu₀_norm] using hB.dotProduct_mulVec_le_maxEigenvalue_mul u₀) ?_
    rw [show β₀ = dotProduct u (B *ᵥ u) by rw [hBu, dotProduct_smul, hu1, smul_eq_mul, mul_one]]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    rw [show u i * (B i j * u j) = B i j * (u i * u j) by ring,
      show |u i| * (B i j * |u j|) = B i j * (|u i| * |u j|) by ring]
    exact mul_le_mul_of_nonneg_left (by rw [← abs_mul]; exact le_abs_self _) (hBnn i j)
  have hBh : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hB
  set T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := B.toEuclideanLin
  have hT_symm : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hBh
  set u₀E : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 u₀
  have hu₀E_norm_sq : ‖u₀E‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simpa [u₀E, dotProduct, sq] using hu₀_norm
  have hu₀E_ne : u₀E ≠ 0 := fun h ↦ by rw [h, norm_zero] at hu₀E_norm_sq; norm_num at hu₀E_norm_sq
  have hT_u₀ : T u₀E = β₀ • u₀E := by
    set eb := hBh.eigenvectorBasis
    have hsum_c : ∑ k : Fin n, (inner ℝ (eb k) u₀E) ^ 2 = 1 := by
      simpa [Real.norm_eq_abs, sq_abs, hu₀E_norm_sq] using eb.sum_sq_norm_inner_right u₀E
    have hT_eb : ∀ k, T (eb k) = hBh.eigenvalues k • eb k := fun k ↦ WithLp.ofLp_injective 2 (by
      simpa [T, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hBh.mulVec_eigenvectorBasis k)
    have hT_eq : inner ℝ u₀E (T u₀E) = ∑ k, hBh.eigenvalues k * (inner ℝ (eb k) u₀E) ^ 2 := by
      rw [show inner ℝ u₀E (T u₀E) = inner ℝ (∑ k, inner ℝ (eb k) u₀E • eb k) (T u₀E) by
        rw [eb.sum_repr' u₀E], sum_inner]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_smul_left, conj_trivial, ← hT_symm (eb k) u₀E, hT_eb k, inner_smul_left,
        conj_trivial]; ring
    have hrayE : inner ℝ u₀E (T u₀E) = β₀ := by
      rw [PiLp.inner_apply]
      simpa [T, u₀E, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, mul_comm] using
        hu₀_ray_eq
    have heig_le : ∀ k : Fin n, hBh.eigenvalues k ≤ β₀ := fun k ↦
      (hB.eigenvalue_mem_Icc_of_mulVec_eq_smul
        ((WithLp.ofLp_eq_zero 2).ne.mpr (eb.orthonormal.ne_zero k))
        (hBh.mulVec_eigenvectorBasis k)).2
    have hcz : ∀ k : Fin n, (β₀ - hBh.eigenvalues k) * (inner ℝ (eb k) u₀E) ^ 2 = 0 := by
      have hsum0 : ∑ k : Fin n, (β₀ - hBh.eigenvalues k) * (inner ℝ (eb k) u₀E) ^ 2 = 0 := by
        simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_c, mul_one]; linarith
      exact fun k ↦ (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (sub_nonneg.mpr (heig_le j)) (sq_nonneg _)).mp hsum0 k (Finset.mem_univ k)
    conv_lhs => rw [← eb.sum_repr' u₀E]
    conv_rhs => rw [← eb.sum_repr' u₀E]
    rw [map_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [LinearMap.map_smul, hT_eb k, smul_smul, smul_smul]
    rcases mul_eq_zero.mp (hcz k) with h1 | h2
    · rw [show hBh.eigenvalues k = β₀ by linarith, mul_comm]
    · rw [sq_eq_zero_iff.mp h2, zero_mul, mul_zero]
  set W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (Submodule.span ℝ {u₀E})ᗮ
  have hW_inv : ∀ x ∈ W, T x ∈ W := fun x hx ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hx ⊢
    rw [← hT_symm u₀E x, hT_u₀, inner_smul_left, conj_trivial, hx, mul_zero]
  set TW : W →ₗ[ℝ] W := T.restrict hW_inv
  have hTW_symm : TW.IsSymmetric := fun x y ↦ hT_symm x.val y.val
  have hW_dim : Module.finrank ℝ W = n - 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {u₀E})
    rw [finrank_euclideanSpace_fin, finrank_span_singleton hu₀E_ne] at hsum
    change 1 + Module.finrank ℝ W = n at hsum; omega
  set eW : OrthonormalBasis (Fin (n - 1)) ℝ W := hTW_symm.eigenvectorBasis hW_dim
  set μW : Fin (n - 1) → ℝ := hTW_symm.eigenvalues hW_dim
  have hμW_le : ∀ k : Fin (n - 1), μW k ≤ β₀ := fun k ↦ by
    have h1 : T (eW k : EuclideanSpace ℝ (Fin n)) = μW k • (eW k : EuclideanSpace ℝ (Fin n)) :=
      congrArg Subtype.val (hTW_symm.apply_eigenvectorBasis hW_dim k)
    have hTe : B *ᵥ (eW k : EuclideanSpace ℝ (Fin n)).ofLp =
        μW k • (eW k : EuclideanSpace ℝ (Fin n)).ofLp := by
      simpa only [T, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_smul] using
        congrArg (WithLp.ofLp (p := 2)) h1
    have hne : (eW k : EuclideanSpace ℝ (Fin n)).ofLp ≠ 0 := fun h0 ↦
      eW.orthonormal.ne_zero k (Subtype.ext (WithLp.ofLp_injective 2 (by simpa using h0)))
    exact (hB.eigenvalue_mem_Icc_of_mulVec_eq_smul hne hTe).2
  set col : Fin n → EuclideanSpace ℝ (Fin n) := fun k ↦
    if hk : k.val = 0 then u₀E else (eW ⟨k.val - 1, by omega⟩ : EuclideanSpace ℝ (Fin n))
  set β : Fin n → ℝ := fun k ↦ if hk : k.val = 0 then β₀ else μW ⟨k.val - 1, by omega⟩
  set U : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i k ↦ (col k).ofLp i
  have hcol_inner : ∀ k l : Fin n, inner ℝ (col k) (col l) = if k = l then 1 else 0 := fun k l ↦ by
    by_cases hk : k.val = 0 <;> by_cases hl : l.val = 0
    · simp only [col, hl, dite_true, show k = l from Fin.ext (by omega), ite_true,
        real_inner_self_eq_norm_sq, hu₀E_norm_sq]
    · simp only [col, hk, hl, dite_true, dite_false, show k ≠ l from fun h ↦ hl (h ▸ hk), ite_false]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (eW ⟨l.val -
          1, by omega⟩).property
    · simp only [col, hk, hl, dite_true, dite_false, show k ≠ l from fun h ↦ hk (h.symm ▸ hl),
        ite_false]; rw [real_inner_comm]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (eW ⟨k.val -
          1, by omega⟩).property
    · simp only [col, hk, hl, dite_false]
      have hiff : (⟨k.val - 1, by omega⟩ : Fin (n - 1)) = ⟨l.val - 1, by omega⟩ ↔ k = l :=
        ⟨fun h ↦ Fin.ext (by simp [Fin.ext_iff] at h; omega), fun h ↦ by subst h; rfl⟩
      simpa [Submodule.coe_inner, hiff] using
        orthonormal_iff_ite.mp eW.orthonormal ⟨k.val - 1, by omega⟩ ⟨l.val - 1, by omega⟩
  have hcol_eig : ∀ k : Fin n, T (col k) = β k • col k := fun k ↦ by
    by_cases hk : k.val = 0 <;> simp only [col, β, hk, dite_true, dite_false]
    · exact hT_u₀
    · exact congrArg Subtype.val (hTW_symm.apply_eigenvectorBasis hW_dim ⟨k.val - 1, by omega⟩)
  refine ⟨U, β, ?_, ?_, ?_, fun i ↦ abs_nonneg (u i)⟩
  · ext k l; simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply,
      Matrix.one_apply]
    have h1 := hcol_inner k l; rw [PiLp.inner_apply] at h1; rw [← h1]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [RCLike.inner_apply, conj_trivial, mul_comm]
  · ext k l; simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply,
      Matrix.diagonal_apply]
    have hinner : inner ℝ (col k) (T (col l)) = if k = l then β k else 0 := by
      rw [hcol_eig l, inner_smul_right, hcol_inner k l]
      split_ifs with hkl <;> [subst hkl; skip] <;> ring
    rw [← hinner, PiLp.inner_apply]
    simp only [T, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      RCLike.inner_apply, conj_trivial, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  · intro k l hkl; by_cases hk : k.val = 0 <;> by_cases hl : l.val = 0
    · simp only [β, hk, hl, dite_true, le_rfl]
    · simp only [β, hk, hl, dite_true, dite_false]; exact hμW_le _
    · exfalso; have : k.val ≤ l.val := hkl; omega
    · simp only [β, hk, hl, dite_false]
      exact hTW_symm.eigenvalues_antitone hW_dim
        (by rw [Fin.le_def]; dsimp; have : k.val ≤ l.val := hkl; omega)

private lemma symm_spread_of_mem_Icc {n : ℕ} (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (h0 : ∀ i j, 0 ≤ A i j) (h1 : ∀ i j, A i j ≤ 1) :
    A.realSpectralSpread ≤ 2 * (n : ℝ) / Real.sqrt 3 ∧
      (A.realSpectralSpread = 2 * (n : ℝ) / Real.sqrt 3 → ∃ k : ℕ, n = 3 * k ∧
        ∃ σ : Equiv.Perm (Fin n),
          A = σ.permMatrix ℝ * Matrix.loopedSplitMatrix n (2 * k) * (σ.permMatrix ℝ)ᵀ) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ 1; set B := J - A
  have hB_symm : B.IsSymm := by ext i j; simp [B, J, hA.apply]
  have hB0 : ∀ i j, 0 ≤ B i j := fun i j ↦ by simp [B, J]; linarith [h1 i j]
  have hB1 : ∀ i j, B i j ≤ 1 := fun i j ↦ by simp [B, J]; linarith [h0 i j]
  obtain ⟨U, β, hUtU, hUtBU, hβ_anti, hU0_nn⟩ := exists_nonneg_orth_eigenbasis_top hn1 hB_symm hB0
  have hUUt : U * Uᵀ = 1 := mul_eq_one_comm.mp hUtU
  have hB_diag : B = U * Matrix.diagonal β * Uᵀ := by
    rw [← hUtBU, show U * (Uᵀ * B * U) * Uᵀ = U * Uᵀ * B * (U * Uᵀ) by simp [Matrix.mul_assoc],
      hUUt, Matrix.one_mul, Matrix.mul_one]
  set v : Fin n → ℝ := fun k ↦ (∑ i : Fin n, U i k) / Real.sqrt (n : ℝ)
  set b : Fin n → ℝ := fun k ↦ β k / (n : ℝ); set M := r1d v b
  have hM_eq : Uᵀ * ((1 / (n : ℝ)) • A) * U = M := by
    have hUtJU : Uᵀ * J * U = Matrix.of fun k l ↦ (∑ i, U i k) * (∑ j, U j l) := by
      ext k l; simp only [Matrix.mul_apply, Matrix.transpose_apply, J, Matrix.of_apply, mul_one]
      rw [← Finset.mul_sum]
    rw [show A = J - B by ext i j; simp [B], Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
      Matrix.sub_mul, hUtJU, hUtBU]
    ext k l; simp only [M, r1d, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.diagonal_apply, v, b]
    have h1 : 1 / (n : ℝ) * ((∑ i, U i k) * (∑ j, U j l)) =
        (∑ i, U i k) / Real.sqrt (n : ℝ) * ((∑ j, U j l) / Real.sqrt (n : ℝ)) := by
      have : Real.sqrt (n : ℝ) ≠ 0 := by positivity
      have hsq := Real.sq_sqrt hn_pos.le; field_simp; rw [hsq]; ring
    rw [mul_sub, h1, show 1 / (n : ℝ) * (if k = l then β k else 0) =
      if k = l then β k / (n : ℝ) else 0 by split_ifs <;> ring]
  have hv_sum : ∑ k : Fin n, (v k) ^ 2 = 1 := by
    have hsum_sq : ∑ k : Fin n, (∑ i : Fin n, U i k) ^ 2 = (n : ℝ) := by
      calc ∑ k, (∑ i, U i k) ^ 2 = ∑ k, ∑ i, ∑ j, U i k * U j k := Finset.sum_congr rfl fun k _ ↦ by
            rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
        _ = ∑ i, ∑ j, (U * Uᵀ) i j := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = (n : ℝ) := by rw [hUUt]; simp [Matrix.one_apply]
    rw [show ∑ k : Fin n, (v k) ^ 2 = (∑ k, (∑ i, U i k) ^ 2) / (n : ℝ) by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by
        simp only [v, div_pow, Real.sq_sqrt hn_pos.le], hsum_sq, div_self hn_pos.ne']
  have hb_anti : Antitone b := fun k l hkl ↦ div_le_div_of_nonneg_right (hβ_anti hkl) hn_pos.le
  have hβ0_eq : β ⟨0, hn1⟩ = ∑ i : Fin n, ∑ j : Fin n, U i ⟨0, hn1⟩ * B i j * U j ⟨0, hn1⟩ := by
    have h0 := congrFun (congrFun hUtBU ⟨0, hn1⟩) ⟨0, hn1⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply_eq] at h0
    rw [← h0]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  have hb₀_nn : 0 ≤ b ⟨0, by omega⟩ := div_nonneg (hβ0_eq ▸ Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (hU0_nn i) (hB0 i j)) (hU0_nn j)) hn_pos.le
  have hb₀_le : b ⟨0, by omega⟩ ≤ (v ⟨0, by omega⟩) ^ 2 := by
    have hle : β ⟨0, hn1⟩ ≤ (∑ i : Fin n, U i ⟨0, hn1⟩) ^ 2 := by
      rw [hβ0_eq, sq, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [show U i ⟨0, hn1⟩ * B i j * U j ⟨0, hn1⟩ = B i j * (U i ⟨0, hn1⟩ * U j ⟨0, hn1⟩)
          by ring]
        exact mul_le_of_le_one_left (mul_nonneg (hU0_nn i) (hU0_nn j)) (hB1 i j)
    rw [show (v ⟨0, hn1⟩) ^ 2 = (∑ i, U i ⟨0, hn1⟩) ^ 2 / (n : ℝ) by
      simp only [v, div_pow, Real.sq_sqrt hn_pos.le]]
    exact div_le_div_of_nonneg_right hle hn_pos.le
  have hsum_β_sq : ∑ k : Fin n, (β k) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, (B i j) ^ 2 := by
    have h1 : ((Uᵀ * B * U) * (Uᵀ * B * U)).trace = ∑ k, (β k) ^ 2 := by
      rw [hUtBU, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
      exact Finset.sum_congr rfl fun k _ ↦ (sq _).symm
    have h2 : ((Uᵀ * B * U) * (Uᵀ * B * U)).trace = (B * B).trace := by
      rw [show (Uᵀ * B * U) * (Uᵀ * B * U) = Uᵀ * (B * (U * Uᵀ) * B) * U by
          simp only [Matrix.mul_assoc], hUUt, Matrix.mul_one, Matrix.trace_mul_cycle, hUUt,
        Matrix.one_mul]
    have h3 : (B * B).trace = ∑ i, ∑ j, (B i j) ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [hB_symm.apply j i, sq]
    linarith
  have hsum_cb_eq : (n : ℝ) * ∑ k : Fin n, (v k) ^ 2 * β k = ∑ i : Fin n, ∑ j : Fin n, B i j := by
    have hBij : ∀ i j, B i j = ∑ k, U i k * β k * U j k := fun i j ↦ by
      rw [hB_diag]; simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have h1 : ∑ i, ∑ j, B i j = ∑ k, (∑ i, U i k) ^ 2 * β k := by
      simp_rw [hBij]
      rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm, Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [sq, Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [v, div_pow, Real.sq_sqrt hn_pos.le]; have := hn_pos.ne'; field_simp
  have hsum_b_sq : ∑ k, (b k) ^ 2 = (∑ i, ∑ j, (B i j) ^ 2) / (n : ℝ) ^ 2 := by
    rw [← hsum_β_sq, Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by simp [b, div_pow]
  have hsum_vb : ∑ k, (v k) ^ 2 * b k = (∑ i, ∑ j, B i j) / (n : ℝ) ^ 2 := by
    rw [← hsum_cb_eq, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [b]; have := hn_pos.ne'; field_simp
  have hH2 : ∑ k : Fin n, (b k) ^ 2 ≤ ∑ k : Fin n, (v k) ^ 2 * b k := by
    rw [hsum_b_sq, hsum_vb]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
      nlinarith only [hB0 i j, hB1 i j]) (sq_nonneg _)
  have hsp_M : M.realSpectralSpread = A.realSpectralSpread / (n : ℝ) := by
    have hA'_s := hA.smul (1 / (n : ℝ)); have hM_s := rankOneSubDiag_isSymm v b
    have hA'_h := Matrix.isHermitian_iff_isSymm.mpr hA'_s
    have hM_h := Matrix.isHermitian_iff_isSymm.mpr hM_s
    have hUh : Uᴴ * U = 1 := by rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact hUtU
    have heq : ∀ j, hM_h.eigenvaluesInc j = hA'_h.eigenvaluesInc j := fun j ↦
      (congrFun (Matrix.IsHermitian.eigenvaluesInc_congr hM_eq
        (Matrix.isHermitian_conjTranspose_mul_mul U hA'_h) hM_h) j).symm.trans
        (Matrix.IsHermitian.eigenvaluesInc_conjTranspose_mul_mul_of_unitary hA'_h hUh j)
    obtain ⟨hM1, hM2⟩ := isSymm_max_min_eigenvaluesInc hn1 hM_s
    obtain ⟨hA1, hA2⟩ := isSymm_max_min_eigenvaluesInc hn1 hA'_s
    rw [hM_s.realSpectralSpread_eq_maxEigenvalue_sub_minEigenvalue, hM1, hM2, heq, heq, ← hA1,
      ← hA2, ← hA'_s.realSpectralSpread_eq_maxEigenvalue_sub_minEigenvalue,
      Matrix.realSpectralSpread_smul, abs_of_pos (one_div_pos.mpr hn_pos), one_div, inv_mul_eq_div]
  obtain ⟨hM_le, hM_eq_imp⟩ := rankOneSubDiag_spread_le hn v b hv_sum hb_anti hb₀_nn hb₀_le hH2
  refine ⟨?_, fun hA_eq ↦ ?_⟩
  · have := (div_le_iff₀ hn_pos).mp (hsp_M ▸ hM_le)
    linarith [show 2 / Real.sqrt 3 * (n : ℝ) = 2 * (n : ℝ) / Real.sqrt 3 by ring]
  · obtain ⟨_, hb0_eq, hb_rest0, hH2_eq⟩ := hM_eq_imp (by rw [hsp_M, hA_eq]; field_simp)
    have hB_01 : ∀ i j : Fin n, B i j = 0 ∨ B i j = 1 := fun i j ↦ by
      rw [hsum_b_sq, hsum_vb] at hH2_eq
      have hnum := (div_left_inj₀ (pow_ne_zero 2 hn_pos.ne')).mp hH2_eq
      have hsum0 : ∑ a, ∑ c, (B a c - (B a c) ^ 2) = 0 := by
        simp only [Finset.sum_sub_distrib]; linarith
      have : B i j - (B i j) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦ by nlinarith only [hB0 i c, hB1 i c]).mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ Finset.sum_nonneg fun c _ ↦ by
            nlinarith only [hB0 a c, hB1 a c]).mp hsum0 i (Finset.mem_univ i)) j (Finset.mem_univ j)
      exact (mul_eq_zero.mp (by linarith : B i j * (1 - B i j) = 0)).imp id fun h ↦ by linarith
    have hβ0_val : β ⟨0, hn1⟩ = (n : ℝ) / 3 := by
      have hb0' : β ⟨0, hn1⟩ / (n : ℝ) = 1 / 3 := hb0_eq
      rw [div_eq_iff hn_pos.ne'] at hb0'; linarith
    have hβ_rest0 : ∀ k : Fin n, k ≠ ⟨0, hn1⟩ → β k = 0 := fun k hk ↦
      (div_eq_zero_iff.mp (hb_rest0 k hk)).resolve_right hn_pos.ne'
    have hB_rank1 : ∀ i j : Fin n, B i j = β ⟨0, hn1⟩ * U i ⟨0, hn1⟩ * U j ⟨0, hn1⟩ := fun i j ↦ by
      rw [hB_diag]; simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [Finset.sum_eq_single (⟨0, hn1⟩ : Fin n) (fun k _ hk ↦ by rw [hβ_rest0 k hk]; ring)
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]; ring
    set S : Finset (Fin n) := Finset.univ.filter fun i ↦ 0 < U i ⟨0, hn1⟩
    have hU_sq_on_S : ∀ i ∈ S, (U i ⟨0, hn1⟩) ^ 2 = 3 / (n : ℝ) := fun i hi ↦ by
      have hui := (Finset.mem_filter.mp hi).2
      have hBii : B i i = 1 :=
        (hB_01 i i).resolve_left (by rw [hB_rank1 i i, hβ0_val]; positivity : 0 < B i i).ne'
      rw [hB_rank1 i i, hβ0_val] at hBii; have := hn_pos.ne'; field_simp at hBii ⊢; nlinarith
    have hU_zero_off_S : ∀ i ∉ S, U i ⟨0, hn1⟩ = 0 := fun i hi ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      exact le_antisymm hi (hU0_nn i)
    have hn_eq_3S : n = 3 * S.card := by
      have hcol : ∑ i : Fin n, (U i ⟨0, hn1⟩) ^ 2 = 1 := by
        have h0 := congrFun (congrFun hUtU ⟨0, hn1⟩) ⟨0, hn1⟩
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h0
        simpa [sq] using h0
      have hS_card : (S.card : ℝ) * (3 / (n : ℝ)) = 1 := by
        rw [← nsmul_eq_mul, ← Finset.sum_const,
          Finset.sum_congr rfl fun i hi ↦ (hU_sq_on_S i hi).symm,
          Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by rw [hU_zero_off_S i hi]; ring,
          hcol]
      exact_mod_cast (by have := hn_pos.ne'; field_simp at hS_card; linarith :
        (n : ℝ) = 3 * (S.card : ℝ))
    have hB_mem : ∀ i j : Fin n, B i j = if i ∈ S ∧ j ∈ S then 1 else 0 := fun i j ↦ by
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
      · simp only [hi, hj, and_self, ite_true]
        have hui := (Finset.mem_filter.mp hi).2; have huj := (Finset.mem_filter.mp hj).2
        exact (hB_01 i j).resolve_left (by rw [hB_rank1 i j, hβ0_val]; positivity : 0 < B i j).ne'
      · simp [hi, hj, hB_rank1 i j, hU_zero_off_S j hj]
      · simp [hi, hj, hB_rank1 i j, hU_zero_off_S i hi]
      · simp [hi, hj, hB_rank1 i j, hU_zero_off_S i hi]
    set k : ℕ := S.card; set T : Finset (Fin n) := Finset.univ.filter fun i ↦ 2 * k ≤ i.val
    have hT_card : T.card = k := by
      simpa using Finset.card_bij (s := T) (t := (Finset.univ : Finset (Fin k)))
        (fun i _ ↦ ⟨i.val - 2 * k, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun a ha b hb hab ↦ Fin.ext (by
          have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
          have := congrArg Fin.val hab; simp at this; omega))
        (fun b _ ↦ ⟨⟨2 * k + b.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by simp)⟩)
    have hcard_S : Fintype.card {i : Fin n // i ∈ S} = Fintype.card {i : Fin n // i ∈ T} := by
      simp [Fintype.card_coe, hT_card, k]
    have hcard_Sc : Fintype.card {i : Fin n // i ∉ S} = Fintype.card {i : Fin n // i ∉ T} := by
      simp only [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hT_card, k]
    set σ : Equiv.Perm (Fin n) := (Equiv.sumCompl (· ∈ S)).symm.trans
      ((Equiv.sumCongr (Fintype.equivOfCardEq hcard_S) (Fintype.equivOfCardEq hcard_Sc)).trans
        (Equiv.sumCompl (· ∈ T)))
    have hσ_mem : ∀ i : Fin n, (σ i).val < 2 * k ↔ i ∉ S := fun i ↦ by
      by_cases hi : i ∈ S
      · have hmem : σ i ∈ T := by simp [σ, Equiv.sumCompl_symm_apply_of_pos hi]
        simp [hi, not_lt.mpr (Finset.mem_filter.mp hmem).2]
      · have hnot : σ i ∉ T := by
          simpa [σ, Equiv.sumCompl_symm_apply_of_neg hi] using
            ((Fintype.equivOfCardEq hcard_Sc) ⟨i, hi⟩).property
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot; simp [hi, hnot]
    refine ⟨k, hn_eq_3S, σ, ?_⟩
    rw [permMatrix_conj_eq_submatrix]; ext i j
    rw [show A i j = 1 - B i j by simp [B, J], hB_mem i j]
    simp only [Matrix.submatrix_apply, Matrix.loopedSplitMatrix_apply, hσ_mem]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]

end SymmSpreadHelpers

section PrivateHelpers

open scoped Matrix.Norms.Elementwise

private lemma reindex_breenKroneckerEquiv_finCongr_eq_loopedSplitMatrix {n : ℕ} (h3 : 3 ∣ n) :
    Matrix.reindex
      ((Matrix.breenKroneckerEquiv (n / 3)).trans (finCongr (Nat.mul_div_cancel' h3)))
      ((Matrix.breenKroneckerEquiv (n / 3)).trans (finCongr (Nat.mul_div_cancel' h3)))
      (Matrix.breenBlockThree ⊗ₖ Matrix.of (fun _ _ : Fin (n / 3) ↦ (1 : ℝ))) =
    Matrix.loopedSplitMatrix n (2 * (n / 3)) := by
  have hstep := Matrix.reindex_breenKroneckerEquiv_breenBlockThree_kronecker (n / 3)
  ext i j
  have hi : ((finCongr (Nat.mul_div_cancel' h3)).symm i : Fin (3 * (n / 3))) =
      ⟨i.val, (Nat.mul_div_cancel' h3).symm ▸ i.isLt⟩ := rfl
  have hj : ((finCongr (Nat.mul_div_cancel' h3)).symm j : Fin (3 * (n / 3))) =
      ⟨j.val, (Nat.mul_div_cancel' h3).symm ▸ j.isLt⟩ := rfl
  simpa only [Matrix.reindex_apply, Equiv.symm_trans_apply, Matrix.submatrix_apply, hi, hj,
    Matrix.loopedSplitMatrix_apply] using congrFun (congrFun hstep
      ((finCongr (Nat.mul_div_cancel' h3)).symm i)) ((finCongr (Nat.mul_div_cancel' h3)).symm j)

private lemma nonempty_iso_iff_exists_permMatrix_conj_adjMatrix {n : ℕ}
    (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    Nonempty (G ≃g H) ↔
      ∃ σ : Equiv.Perm (Fin n),
        G.adjMatrix ℝ = σ.permMatrix ℝ * H.adjMatrix ℝ * (σ.permMatrix ℝ)ᵀ := by
  refine ⟨fun ⟨φ⟩ ↦ ⟨φ.toEquiv, ?_⟩, fun ⟨σ, hA⟩ ↦ ?_⟩
  · rw [permMatrix_conj_eq_submatrix]; ext i j
    simp only [SimpleGraph.adjMatrix_apply, Matrix.submatrix_apply]
    by_cases h : G.Adj i j <;> [simp [h, φ.map_rel_iff.mpr h];
      simp [h, show ¬ H.Adj (φ i) (φ j) from fun hc ↦ h (φ.map_rel_iff.mp hc)]]
  · rw [permMatrix_conj_eq_submatrix] at hA
    refine ⟨{ toEquiv := σ, map_rel_iff' := fun {i j} ↦ ?_ }⟩
    have hij := congrFun (congrFun hA i) j
    simp only [SimpleGraph.adjMatrix_apply, Matrix.submatrix_apply] at hij
    by_cases hg : G.Adj i j <;> by_cases hh : H.Adj (σ i) (σ j) <;> simp_all

private lemma permMatrix_conj_adjMatrix_splitCliqueIndepJoin_mem {n : ℕ} (hn : 2 ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    σ.permMatrix ℝ * (SimpleGraph.splitCliqueIndepJoin n).adjMatrix ℝ * (σ.permMatrix ℝ)ᵀ ∈
      Matrix.zeroDiagSymmUnitNonnegSet (Fin n) := by
  rw [permMatrix_conj_eq_submatrix, Matrix.mem_zeroDiagSymmUnitNonnegSet_iff]
  refine ⟨by ext i j; simp [SimpleGraph.adjMatrix_apply, SimpleGraph.adj_comm],
    fun i ↦ by simp, fun i j ↦ ?_, ?_⟩
  · simp only [Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
  · change ‖Matrix.reindex σ.symm σ.symm ((SimpleGraph.splitCliqueIndepJoin n).adjMatrix ℝ)‖ = 1
    rw [norm_reindex_self, SimpleGraph.norm_adjMatrix_splitCliqueIndepJoin hn]

end PrivateHelpers

/-! ### 2. Symmetric Nonnegative Maximum Spread -/

namespace PaperLib.Matrix

open _root_.Matrix

section SymmetricMaximumSpread

open scoped Matrix.Norms.Elementwise

/-- **Breen–Riasanovsky–Tait–Urschel symmetric nonnegative maximum spread theorem**
(Breen, Riasanovsky, Tait, and Urschel, 2022, Theorem 1.3): for every symmetric entrywise
nonnegative real matrix `A : Matrix (Fin n) (Fin n) ℝ`, `A.realSpectralSpread ≤ 2 * n / √3 * ‖A‖`
under the entrywise supremum norm `‖A‖`. Moreover, when `1 ≤ n` and `‖A‖ = 1`, equality holds if
and only if `n = 3 * k` for some `k : ℕ` and `A` is permutation-conjugate to
`loopedSplitMatrix n (2 * k)`. -/
theorem IsSymm.breen_riasanovsky_tait_urschel_symm_spread
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (hnn : ∀ i j : Fin n, 0 ≤ A i j) :
    A.realSpectralSpread ≤ 2 * (n : ℝ) / Real.sqrt 3 * ‖A‖ ∧
      (1 ≤ n → ‖A‖ = 1 →
        (A.realSpectralSpread = 2 * (n : ℝ) / Real.sqrt 3 ↔
          ∃ k : ℕ, n = 3 * k ∧ ∃ σ : Equiv.Perm (Fin n),
              A = σ.permMatrix ℝ * loopedSplitMatrix n (2 * k) * (σ.permMatrix ℝ)ᵀ)) := by
  by_cases hn0 : n = 0
  · subst hn0; exact ⟨by rw [realSpectralSpread_of_isEmpty]; simp, fun h1 _ ↦ absurd h1 (by omega)⟩
  by_cases hn1 : n = 1
  · subst hn1; refine ⟨by rw [realSpectralSpread_of_subsingleton]; positivity, fun _ _ ↦ ?_⟩
    rw [realSpectralSpread_of_subsingleton, Nat.cast_one]
    exact ⟨fun h ↦ absurd h (by positivity : (0 : ℝ) < 2 * (1 : ℝ) / Real.sqrt 3).ne,
      fun ⟨_, hk, _⟩ ↦ by omega⟩
  have hn2 : 2 ≤ n := by omega
  have hle_norm : ∀ i j, A i j ≤ ‖A‖ := fun i j ↦ by
    simpa [Real.norm_eq_abs, abs_of_nonneg (hnn i j)] using
      Matrix.norm_apply_le_norm A (i := i) (j := j)
  refine ⟨?_, fun _ hnorm ↦ ⟨(symm_spread_of_mem_Icc hn2 hA hnn (fun i j ↦ hnorm ▸ hle_norm i j)).2,
    fun ⟨k, hk, σ, hA_eq⟩ ↦ by
      rw [hA_eq, realSpectralSpread_permMatrix_conj, hk,
        realSpectralSpread_loopedSplitMatrix_three_mul (by omega)]; push_cast; ring⟩⟩
  by_cases hA0 : A = 0
  · subst hA0; simp
  · have hpos : 0 < ‖A‖ := norm_pos_iff.mpr hA0
    let B : Matrix (Fin n) (Fin n) ℝ := ‖A‖⁻¹ • A
    have hB1 : ∀ i j, B i j ≤ 1 := fun i j ↦ by
      have := mul_le_mul_of_nonneg_left (hle_norm i j) (inv_nonneg.mpr hpos.le)
      rwa [inv_mul_cancel₀ hpos.ne'] at this
    have hB_le := (symm_spread_of_mem_Icc hn2 (hA.smul ‖A‖⁻¹)
      (fun i j ↦ mul_nonneg (inv_nonneg.mpr hpos.le) (hnn i j)) hB1).1
    have hA_sp : A.realSpectralSpread = ‖A‖ * B.realSpectralSpread := by
      conv_lhs => rw [show A = ‖A‖ • B by rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]]
      rw [realSpectralSpread_smul, abs_of_pos hpos]
    rw [hA_sp, mul_comm (2 * (n : ℝ) / Real.sqrt 3) ‖A‖]
    exact mul_le_mul_of_nonneg_left hB_le hpos.le

/-- **Symmetric nonnegative spectral spread bound on a finite index type**: for every finite index
type `V` and every symmetric entrywise nonnegative matrix `A : Matrix V V ℝ`,
`A.realSpectralSpread ≤ 2 * Fintype.card V / √3 * ‖A‖`. -/
theorem IsSymm.realSpectralSpread_le_two_mul_card_div_sqrt_three
    {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsSymm)
    (hnn : ∀ i j : V, 0 ≤ A i j) :
    A.realSpectralSpread ≤ 2 * (Fintype.card V : ℝ) / Real.sqrt 3 * ‖A‖ := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let B : Matrix (Fin (Fintype.card V)) (Fin (Fintype.card V)) ℝ := Matrix.reindex e e A
  have hB_symm : B.IsSymm := by ext i j; simp [B, hA.apply]
  have hB_nn : ∀ i j : Fin (Fintype.card V), 0 ≤ B i j := fun i j ↦ hnn (e.symm i) (e.symm j)
  have hbd := (IsSymm.breen_riasanovsky_tait_urschel_symm_spread hB_symm hB_nn).1
  rwa [realSpectralSpread_reindex e A, norm_reindex_self e A] at hbd

/-- **Extremal eigenvalue difference bound for symmetric nonnegative matrices**: for every finite
index type `V` and every symmetric entrywise nonnegative matrix `A : Matrix V V ℝ`,
`hA.maxEigenvalue - hA.minEigenvalue ≤ 2 * Fintype.card V / √3 * ‖A‖`. -/
theorem IsSymm.maxEigenvalue_sub_minEigenvalue_le_two_mul_card_div_sqrt_three
    {V : Type*} [Fintype V] {A : Matrix V V ℝ} (hA : A.IsSymm)
    (hnn : ∀ i j : V, 0 ≤ A i j) :
    hA.maxEigenvalue - hA.minEigenvalue ≤ 2 * (Fintype.card V : ℝ) / Real.sqrt 3 * ‖A‖ := by
  classical
  rw [← hA.realSpectralSpread_eq_maxEigenvalue_sub_minEigenvalue]
  exact IsSymm.realSpectralSpread_le_two_mul_card_div_sqrt_three hA hnn

/-- **Unit-norm Kronecker blowup equality characterization**: for `1 ≤ n` and a symmetric
entrywise nonnegative matrix `A : Matrix (Fin n) (Fin n) ℝ` with `‖A‖ = 1`,
`A.realSpectralSpread = 2 * n / √3` holds if and only if `3 ∣ n` and `A` is permutation-conjugate
to `breenBlockThree ⊗ₖ J_{n/3}` reindexed along `breenKroneckerEquiv (n / 3)`. -/
theorem IsSymm.realSpectralSpread_eq_two_mul_div_sqrt_three_kronecker_iff_of_norm_eq_one
    {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (hnn : ∀ i j, 0 ≤ A i j) (hnorm : ‖A‖ = 1) :
    A.realSpectralSpread = 2 * (n : ℝ) / Real.sqrt 3 ↔
      ∃ (h3 : 3 ∣ n) (σ : Equiv.Perm (Fin n)),
        A = σ.permMatrix ℝ *
          Matrix.reindex
            ((breenKroneckerEquiv (n / 3)).trans (finCongr (Nat.mul_div_cancel' h3)))
            ((breenKroneckerEquiv (n / 3)).trans (finCongr (Nat.mul_div_cancel' h3)))
            (breenBlockThree ⊗ₖ Matrix.of (fun _ _ : Fin (n / 3) ↦ (1 : ℝ))) *
          (σ.permMatrix ℝ)ᵀ := by
  rw [(IsSymm.breen_riasanovsky_tait_urschel_symm_spread hA hnn).2 hn hnorm]
  refine ⟨fun ⟨k, hk, σ, hA_eq⟩ ↦ ?_, fun ⟨h3, σ, hA_eq⟩ ↦
    ⟨n / 3, (Nat.mul_div_cancel' h3).symm, σ, by
      rwa [reindex_breenKroneckerEquiv_finCongr_eq_loopedSplitMatrix h3] at hA_eq⟩⟩
  have h3 : 3 ∣ n := ⟨k, hk⟩
  have hk_eq : n / 3 = k := by rw [hk, Nat.mul_div_right k (by norm_num)]
  exact ⟨h3, σ, by
    rw [reindex_breenKroneckerEquiv_finCongr_eq_loopedSplitMatrix h3, hk_eq, hA_eq]⟩

/-- **Scale-homogeneous Kronecker blowup equality characterization**: for any nonzero symmetric
entrywise nonnegative matrix `A : Matrix (Fin n) (Fin n) ℝ`, equality
`A.realSpectralSpread = 2 * n / √3 * ‖A‖` holds if and only if `3 ∣ n` and `A` equals `‖A‖` times
a permutation conjugate of `breenBlockThree ⊗ₖ J_{n/3}` reindexed along
`breenKroneckerEquiv (n / 3)`. -/
theorem IsSymm.realSpectralSpread_eq_two_mul_div_sqrt_three_kronecker_iff_of_ne_zero
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (hnn : ∀ i j, 0 ≤ A i j) (hA0 : A ≠ 0) :
    A.realSpectralSpread = 2 * (n : ℝ) / Real.sqrt 3 * ‖A‖ ↔
      ∃ (h3 : 3 ∣ n) (σ : Equiv.Perm (Fin n)),
        A = ‖A‖ • (σ.permMatrix ℝ *
          Matrix.reindex
            ((breenKroneckerEquiv (n / 3)).trans (finCongr (Nat.mul_div_cancel' h3)))
            ((breenKroneckerEquiv (n / 3)).trans (finCongr (Nat.mul_div_cancel' h3)))
            (breenBlockThree ⊗ₖ Matrix.of (fun _ _ : Fin (n / 3) ↦ (1 : ℝ))) *
          (σ.permMatrix ℝ)ᵀ) := by
  have hn : 1 ≤ n := by
    by_contra hlt; have hn0 : n = 0 := by omega
    subst hn0; exact hA0 (by ext i; exact i.elim0)
  have hnorm_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA0
  let B : Matrix (Fin n) (Fin n) ℝ := ‖A‖⁻¹ • A
  have hB_symm : B.IsSymm := hA.smul ‖A‖⁻¹
  have hB_nn : ∀ i j, 0 ≤ B i j := fun i j ↦ mul_nonneg (inv_nonneg.mpr hnorm_pos.le) (hnn i j)
  have hB_norm : ‖B‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hnorm_pos, inv_mul_cancel₀ hnorm_pos.ne']
  have hA_scale : A.realSpectralSpread = ‖A‖ * B.realSpectralSpread := by
    conv_lhs => rw [show A = ‖A‖ • B by rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]]
    rw [realSpectralSpread_smul, abs_of_pos hnorm_pos]
  rw [hA_scale, mul_comm (2 * (n : ℝ) / Real.sqrt 3) ‖A‖, mul_right_inj' hnorm_pos.ne',
    IsSymm.realSpectralSpread_eq_two_mul_div_sqrt_three_kronecker_iff_of_norm_eq_one
      hn hB_symm hB_nn hB_norm]
  refine exists_congr fun h3 ↦ exists_congr fun σ ↦ ⟨fun hB_eq ↦ ?_, fun hA_eq ↦
    (congrArg (‖A‖⁻¹ • ·) hA_eq).trans (inv_smul_smul₀ hnorm_pos.ne' _)⟩
  rw [← hB_eq, smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]

/-- **Arbitrary finite index-type Kronecker blowup equality characterization**: for any finite
index type `V` and any nonzero symmetric entrywise nonnegative matrix `A : Matrix V V ℝ`, equality
`A.realSpectralSpread = 2 * Fintype.card V / √3 * ‖A‖` holds if and only if `3 ∣ Fintype.card V`
and `A` equals `‖A‖` times `breenBlockThree ⊗ₖ J_{card V / 3}` reindexed along a bijection
`Fin 3 × Fin (Fintype.card V / 3) ≃ V`. -/
theorem IsSymm.realSpectralSpread_eq_two_mul_card_div_sqrt_three_iff_of_ne_zero
    {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsSymm)
    (hnn : ∀ i j : V, 0 ≤ A i j) (hA0 : A ≠ 0) :
    A.realSpectralSpread = 2 * (Fintype.card V : ℝ) / Real.sqrt 3 * ‖A‖ ↔
      3 ∣ Fintype.card V ∧ ∃ e : Fin 3 × Fin (Fintype.card V / 3) ≃ V,
        A = ‖A‖ • Matrix.reindex e e
          (breenBlockThree ⊗ₖ Matrix.of (fun _ _ : Fin (Fintype.card V / 3) ↦ (1 : ℝ))) := by
  let m := Fintype.card V; let e₀ : V ≃ Fin m := Fintype.equivFin V
  let B : Matrix (Fin m) (Fin m) ℝ := Matrix.reindex e₀ e₀ A
  have hB_symm : B.IsSymm := by ext i j; simp [B, hA.apply]
  have hB_nn : ∀ i j, 0 ≤ B i j := fun i j ↦ hnn (e₀.symm i) (e₀.symm j)
  have hB0 : B ≠ 0 := fun h0 ↦ hA0 <| by
    ext i j; simpa [B] using congrFun (congrFun h0 (e₀ i)) (e₀ j)
  refine ⟨fun hsp ↦ ?_, fun ⟨h3, e, hA_eq⟩ ↦ ?_⟩
  · rw [← realSpectralSpread_reindex e₀ A, ← norm_reindex_self e₀ A] at hsp
    obtain ⟨h3, σ, hB_eq⟩ :=
      (IsSymm.realSpectralSpread_eq_two_mul_div_sqrt_three_kronecker_iff_of_ne_zero
        hB_symm hB_nn hB0).mp hsp
    rw [permMatrix_conj_eq_submatrix, norm_reindex_self e₀ A] at hB_eq
    let φ := (breenKroneckerEquiv (m / 3)).trans (finCongr (Nat.mul_div_cancel' h3))
    refine ⟨h3, (φ.trans σ.symm).trans e₀.symm, ?_⟩
    ext i j; simpa [B, φ, Matrix.reindex_apply, Matrix.submatrix_apply] using
      congrFun (congrFun hB_eq (e₀ i)) (e₀ j)
  · have hm_pos : 1 ≤ m := by
      by_contra hlt; have : IsEmpty V := Fintype.card_eq_zero_iff.mp (by omega)
      exact hA0 (by ext i; exact IsEmpty.elim this i)
    have hk_pos : 1 ≤ m / 3 := by have := Nat.mul_div_cancel' h3; omega
    have hnorm_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA0
    conv_lhs => rw [hA_eq]
    rw [realSpectralSpread_smul, abs_of_pos hnorm_pos, realSpectralSpread_reindex,
      realSpectralSpread_breenBlockThree_kronecker hk_pos,
      show (3 * (m / 3 : ℕ) : ℝ) = (m : ℝ) by exact_mod_cast Nat.mul_div_cancel' h3]
    change ‖A‖ * (2 * (m : ℝ) / Real.sqrt 3) = 2 * (m : ℝ) / Real.sqrt 3 * ‖A‖; ring

end SymmetricMaximumSpread

end PaperLib.Matrix

/-! ### 3. Undirected Graph and Zero-Diagonal Spread -/

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-- **Breen–Riasanovsky–Tait–Urschel undirected graph maximum spread theorem**
(Breen, Riasanovsky, Tait, and Urschel, 2022, Theorem 1.1): there exists an integer threshold
`N₀ : ℕ` such that for every `n ≥ N₀` and every simple graph `G` on `Fin n`,
`G.graphSpread ≤ (splitCliqueIndepJoin n).graphSpread`, with equality if and only if `G` is
isomorphic to the canonical split graph `splitCliqueIndepJoin n` (`K_{⌊2n/3⌋} ∨ K̄_{⌈n/3⌉}`). -/
theorem breen_riasanovsky_tait_urschel_graph_spread :
    ∃ N₀ : ℕ, ∀ ⦃n : ℕ⦄, N₀ ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.graphSpread ≤ (splitCliqueIndepJoin n).graphSpread ∧
          (G.graphSpread = (splitCliqueIndepJoin n).graphSpread ↔
            Nonempty (G ≃g splitCliqueIndepJoin n)) := by
  obtain ⟨N₀, _, hN₀⟩ := PaperLib.exists_forall_isMax_graphSpread_iso_splitCliqueIndepJoin
  refine ⟨N₀, fun {n} hn G _ ↦ ?_⟩
  classical
  have : Nonempty (SimpleGraph (Fin n)) := ⟨⊥⟩
  obtain ⟨M, hM_max⟩ := Finite.exists_max (fun H : SimpleGraph (Fin n) ↦ H.graphSpread)
  have hM_all : ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      H.graphSpread ≤ M.graphSpread := fun H inst ↦ by
    have heq : inst = Classical.decRel H.Adj := Subsingleton.elim _ _
    subst heq; exact hM_max H
  obtain ⟨eM⟩ := hN₀ hn M hM_all
  have hM_eq : M.graphSpread = (splitCliqueIndepJoin n).graphSpread := eM.graphSpread_eq
  refine ⟨hM_eq ▸ hM_all G, ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ e.graphSpread_eq⟩⟩
  exact hN₀ hn G fun H _ ↦ (hM_eq ▸ hM_all H).trans_eq heq.symm

/-- **Arbitrary finite vertex-type undirected graph maximum spread theorem**: there exists an
integer threshold `N₀ : ℕ` such that for every finite vertex type `V` with `N₀ ≤ Fintype.card V`
and every simple graph `G` on `V`,
`G.graphSpread ≤ (splitCliqueIndepJoin (Fintype.card V)).graphSpread`, with equality if and only if
`G` is isomorphic to `splitCliqueIndepJoin (Fintype.card V)`. -/
theorem exists_forall_graphSpread_le_and_eq_iff :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
        G.graphSpread ≤ (splitCliqueIndepJoin (Fintype.card V)).graphSpread ∧
          (G.graphSpread = (splitCliqueIndepJoin (Fintype.card V)).graphSpread ↔
            Nonempty (G ≃g splitCliqueIndepJoin (Fintype.card V))) := by
  obtain ⟨N₀, hN₀⟩ := breen_riasanovsky_tait_urschel_graph_spread
  refine ⟨N₀, fun {V} _ _ hcard G _ ↦ ?_⟩
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  let iso : G ≃g G' := { toEquiv := e, map_rel_iff' := fun {a b} ↦ by simp [G'] }
  obtain ⟨hle, heq_iff⟩ := hN₀ hcard G'
  rw [← iso.graphSpread_eq] at hle heq_iff
  exact ⟨hle, heq_iff.trans ⟨fun ⟨φ⟩ ↦ ⟨iso.trans φ⟩, fun ⟨ψ⟩ ↦ ⟨iso.symm.trans ψ⟩⟩⟩

end PaperLib.SimpleGraph

namespace PaperLib.Matrix

open _root_.Matrix

section ZeroDiagonalMaximumSpread

open scoped Matrix.Norms.Elementwise

/-- **Breen–Riasanovsky–Tait–Urschel zero-diagonal maximizer characterization**
(Breen, Riasanovsky, Tait, and Urschel, 2022, Corollary 1.4): there exists an integer threshold
`N₀ ≥ 2` such that for every `n ≥ N₀` and every `A : Matrix (Fin n) (Fin n) ℝ`, `A` belongs to
`zeroDiagSymmUnitNonnegSet (Fin n)` and maximizes `realSpectralSpread` on
`zeroDiagSymmUnitNonnegSet (Fin n)` if and only if `A` is permutation-conjugate to the real
adjacency matrix of `SimpleGraph.splitCliqueIndepJoin n`. -/
theorem exists_forall_isMaxOn_zeroDiagSymmUnitNonnegSet_iff :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ ⦃n : ℕ⦄, N₀ ≤ n → ∀ {A : Matrix (Fin n) (Fin n) ℝ},
      (A ∈ zeroDiagSymmUnitNonnegSet (Fin n) ∧
        IsMaxOn realSpectralSpread (zeroDiagSymmUnitNonnegSet (Fin n)) A) ↔
      ∃ σ : Equiv.Perm (Fin n),
        A = σ.permMatrix ℝ * (SimpleGraph.splitCliqueIndepJoin n).adjMatrix ℝ *
          (σ.permMatrix ℝ)ᵀ := by
  obtain ⟨N₁, hN₁⟩ := PaperLib.SimpleGraph.breen_riasanovsky_tait_urschel_graph_spread
  refine ⟨max N₁ 2, le_max_right N₁ 2, fun {n} hn {A} ↦ ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left N₁ 2).trans hn
  have hn2 : 2 ≤ n := (le_max_right N₁ 2).trans hn
  have hS_mem : (SimpleGraph.splitCliqueIndepJoin n).adjMatrix ℝ ∈
      zeroDiagSymmUnitNonnegSet (Fin n) := by
    simpa using permMatrix_conj_adjMatrix_splitCliqueIndepJoin_mem hn2 1
  have hmax_spread : ∀ {M : Matrix (Fin n) (Fin n) ℝ},
      M ∈ zeroDiagSymmUnitNonnegSet (Fin n) →
      IsMaxOn realSpectralSpread (zeroDiagSymmUnitNonnegSet (Fin n)) M →
      M.realSpectralSpread = (SimpleGraph.splitCliqueIndepJoin n).graphSpread ∧
        ∃ σ : Equiv.Perm (Fin n),
          M = σ.permMatrix ℝ * (SimpleGraph.splitCliqueIndepJoin n).adjMatrix ℝ *
            (σ.permMatrix ℝ)ᵀ := by
    intro M hM_mem hM_max; classical
    obtain ⟨G, hG_eq⟩ :=
      exists_simpleGraph_adjMatrix_eq_of_isMaxOn_zeroDiagSymmUnitNonnegSet hM_mem hM_max
    have hMG : M = G.adjMatrix ℝ := hG_eq
    have hge : (SimpleGraph.splitCliqueIndepJoin n).graphSpread ≤ G.graphSpread := by
      rw [SimpleGraph.graphSpread_def, SimpleGraph.graphSpread_def, ← hMG]; exact hM_max hS_mem
    obtain ⟨hle, hiso_iff⟩ := hN₁ hn1 G
    have hsp_eq := le_antisymm hle hge
    obtain ⟨σ, hσ⟩ := (nonempty_iso_iff_exists_permMatrix_conj_adjMatrix G
      (SimpleGraph.splitCliqueIndepJoin n)).mp (hiso_iff.mp hsp_eq)
    exact ⟨by rw [hMG, ← SimpleGraph.graphSpread_def, hsp_eq], σ, hMG.trans hσ⟩
  refine ⟨fun ⟨hA_mem, hA_max⟩ ↦ (hmax_spread hA_mem hA_max).2, ?_⟩
  rintro ⟨σ, rfl⟩
  refine ⟨permMatrix_conj_adjMatrix_splitCliqueIndepJoin_mem hn2 σ, fun B hB ↦ ?_⟩
  have : Nontrivial (Fin n) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h ↦ by
    have := congrArg Fin.val h; norm_num at this⟩
  obtain ⟨M₀, hM₀_mem, hM₀_max⟩ := exists_isMaxOn_zeroDiagSymmUnitNonnegSet (Fin n)
  calc B.realSpectralSpread ≤ M₀.realSpectralSpread := hM₀_max hB
    _ = (SimpleGraph.splitCliqueIndepJoin n).graphSpread := (hmax_spread hM₀_mem hM₀_max).1
    _ = (σ.permMatrix ℝ * (SimpleGraph.splitCliqueIndepJoin n).adjMatrix ℝ *
          (σ.permMatrix ℝ)ᵀ).realSpectralSpread := by
        rw [realSpectralSpread_permMatrix_conj, SimpleGraph.graphSpread_def]

/-- **Asymptotic upper bound and equality characterization for zero-diagonal symmetric nonnegative
matrices** (Breen, Riasanovsky, Tait, and Urschel, 2022, Corollary 1.4): there exists an integer
threshold `N₀ ≥ 2` such that for every `n ≥ N₀` and every symmetric zero-diagonal entrywise
nonnegative matrix `A : Matrix (Fin n) (Fin n) ℝ`,
`A.realSpectralSpread ≤ (SimpleGraph.splitCliqueIndepJoin n).graphSpread * ‖A‖`, with equality
when `‖A‖ = 1` if and only if `A` is permutation-conjugate to
`(SimpleGraph.splitCliqueIndepJoin n).adjMatrix ℝ`. -/
theorem exists_forall_zeroDiag_symm_realSpectralSpread_le :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ ⦃n : ℕ⦄, N₀ ≤ n → ∀ {A : Matrix (Fin n) (Fin n) ℝ},
      A.IsSymm → (∀ i, A i i = 0) → (∀ i j, 0 ≤ A i j) →
        A.realSpectralSpread ≤ (SimpleGraph.splitCliqueIndepJoin n).graphSpread * ‖A‖ ∧
          (‖A‖ = 1 →
            (A.realSpectralSpread = (SimpleGraph.splitCliqueIndepJoin n).graphSpread ↔
              ∃ σ : Equiv.Perm (Fin n),
                A = σ.permMatrix ℝ * (SimpleGraph.splitCliqueIndepJoin n).adjMatrix ℝ *
                  (σ.permMatrix ℝ)ᵀ)) := by
  obtain ⟨N₀, hN2, hmax_iff⟩ := exists_forall_isMaxOn_zeroDiagSymmUnitNonnegSet_iff
  refine ⟨N₀, hN2, fun {n} hn {A} hA hdiag hnn ↦ ?_⟩
  have hS_max : IsMaxOn realSpectralSpread (zeroDiagSymmUnitNonnegSet (Fin n))
      ((SimpleGraph.splitCliqueIndepJoin n).adjMatrix ℝ) := ((hmax_iff hn).mpr ⟨1, by simp⟩).2
  have hunit_le : ∀ {B : Matrix (Fin n) (Fin n) ℝ},
      B ∈ zeroDiagSymmUnitNonnegSet (Fin n) →
      B.realSpectralSpread ≤ (SimpleGraph.splitCliqueIndepJoin n).graphSpread := fun hB ↦ by
    rw [SimpleGraph.graphSpread_def]; exact hS_max hB
  refine ⟨?_, fun hnorm ↦ ?_⟩
  · by_cases hA0 : A = 0
    · subst hA0; simp
    · have hnorm_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA0
      let B : Matrix (Fin n) (Fin n) ℝ := ‖A‖⁻¹ • A
      have hB_mem : B ∈ zeroDiagSymmUnitNonnegSet (Fin n) :=
        ⟨hA.smul ‖A‖⁻¹, fun i ↦ by simp [B, hdiag i],
         fun i j ↦ mul_nonneg (inv_nonneg.mpr hnorm_pos.le) (hnn i j), by
           rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hnorm_pos,
             inv_mul_cancel₀ hnorm_pos.ne']⟩
      calc A.realSpectralSpread
          = (‖A‖ • B).realSpectralSpread := by
              rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
        _ = ‖A‖ * B.realSpectralSpread := by rw [realSpectralSpread_smul, abs_of_pos hnorm_pos]
        _ ≤ ‖A‖ * (SimpleGraph.splitCliqueIndepJoin n).graphSpread :=
              mul_le_mul_of_nonneg_left (hunit_le hB_mem) hnorm_pos.le
        _ = (SimpleGraph.splitCliqueIndepJoin n).graphSpread * ‖A‖ := mul_comm _ _
  · have hA_mem : A ∈ zeroDiagSymmUnitNonnegSet (Fin n) := ⟨hA, hdiag, hnn, hnorm⟩
    rw [← hmax_iff hn]
    refine ⟨fun hsp ↦ ⟨hA_mem, fun B hB ↦ (hunit_le hB).trans_eq hsp.symm⟩, fun ⟨_, hA_max⟩ ↦
      le_antisymm (hunit_le hA_mem) ?_⟩
    rw [SimpleGraph.graphSpread_def]; exact hA_max ((hmax_iff hn).mpr ⟨1, by simp⟩).1

/-- **Arbitrary finite index-type zero-diagonal symmetric nonnegative maximum spread bound**: there
exists an integer threshold `N₀ ≥ 2` such that for every finite index type `V` with
`N₀ ≤ Fintype.card V` and every symmetric zero-diagonal entrywise nonnegative matrix
`A : Matrix V V ℝ`,
`A.realSpectralSpread ≤ (SimpleGraph.splitCliqueIndepJoin (Fintype.card V)).graphSpread * ‖A‖`,
with equality when `‖A‖ = 1` if and only if `A` is obtained by reindexing
`(SimpleGraph.splitCliqueIndepJoin (Fintype.card V)).adjMatrix ℝ` along a bijection
`Fin (Fintype.card V) ≃ V`. -/
theorem exists_forall_card_zeroDiag_symm_realSpectralSpread_le :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V],
      N₀ ≤ Fintype.card V → ∀ {A : Matrix V V ℝ},
        A.IsSymm → (∀ i, A i i = 0) → (∀ i j, 0 ≤ A i j) →
          A.realSpectralSpread ≤
            (SimpleGraph.splitCliqueIndepJoin (Fintype.card V)).graphSpread * ‖A‖ ∧
            (‖A‖ = 1 →
              (A.realSpectralSpread =
                (SimpleGraph.splitCliqueIndepJoin (Fintype.card V)).graphSpread ↔
                ∃ e : Fin (Fintype.card V) ≃ V,
                  A = Matrix.reindex e e
                    ((SimpleGraph.splitCliqueIndepJoin (Fintype.card V)).adjMatrix ℝ))) := by
  obtain ⟨N₀, hN2, hN₀⟩ := exists_forall_zeroDiag_symm_realSpectralSpread_le
  refine ⟨N₀, hN2, fun {V} _ _ hcard {A} hA hdiag hnn ↦ ?_⟩
  let m := Fintype.card V; let e₀ : V ≃ Fin m := Fintype.equivFin V
  let B : Matrix (Fin m) (Fin m) ℝ := Matrix.reindex e₀ e₀ A
  have hB_symm : B.IsSymm := by ext i j; simp [B, hA.apply]
  have hB_diag : ∀ i, B i i = 0 := fun i ↦ hdiag (e₀.symm i)
  have hB_nn : ∀ i j, 0 ≤ B i j := fun i j ↦ hnn (e₀.symm i) (e₀.symm j)
  obtain ⟨hle, heq_iff⟩ := hN₀ hcard hB_symm hB_diag hB_nn
  rw [realSpectralSpread_reindex e₀ A, norm_reindex_self e₀ A] at hle heq_iff
  refine ⟨hle, fun hnorm ↦ (heq_iff hnorm).trans ⟨?_, ?_⟩⟩
  · rintro ⟨σ, hB_eq⟩; rw [permMatrix_conj_eq_submatrix] at hB_eq
    refine ⟨σ.symm.trans e₀.symm, ?_⟩
    ext i j; simpa [B, Matrix.reindex_apply, Matrix.submatrix_apply] using
      congrFun (congrFun hB_eq (e₀ i)) (e₀ j)
  · rintro ⟨e, rfl⟩; refine ⟨(e.trans e₀).symm, ?_⟩
    rw [permMatrix_conj_eq_submatrix]
    ext i j; simp [B, Matrix.reindex_apply, Matrix.submatrix_apply]

end ZeroDiagonalMaximumSpread

end PaperLib.Matrix
