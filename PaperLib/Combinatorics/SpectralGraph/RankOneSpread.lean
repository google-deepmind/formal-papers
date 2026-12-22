/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.SpectralSpread

import PaperLib.Analysis.Matrix.Interlacing
import PaperLib.Analysis.Matrix.TridiagonalSpectrum
import PaperLib.Analysis.Matrix.BhatiaDavis
import PaperLib.Combinatorics.SpectralGraph.CaoHong

/-!
# Rank-One-Minus-Diagonal Spectral Spread Bounds and Quantitative Stability

Establishes the rank-one-minus-diagonal spectral spread analysis underlying the
Breen–Riasanovsky–Tait–Urschel (2022) maximum spectral spread theory, proved entirely under
standard Lean axioms:

1. existence of an antitone orthonormal eigenbasis for any real symmetric entrywise nonnegative
   matrix whose top eigenvector is entrywise nonnegative;
2. the sharp upper bound `2 / √3` and equality characterization for the spectral spread of
   rank-one-minus-diagonal matrices `v vᵀ - diag(b)` under the trace-moment condition
   `∑ b_k² ≤ ∑ v_k² b_k`;
3. quantitative stability showing that whenever the spectral spread exceeds `2 / √3 - δ`
   (for `0 < δ ≤ 1 / 2000`), the leading diagonal entry `b₀` lies within `100 √δ` of `1 / 3` and
   the tail sum `∑_{k ≠ 0} b_k²` is at most `300 √δ`.

## Main results

- `PaperLib.exists_nonneg_orth_eigenbasis_maxEigenvalue`
- `PaperLib.rankOneSubDiag_spread_le`
- `PaperLib.rankOneSubDiag_spread_stability`

## References

- J. Breen, A. W. N. Riasanovsky, M. Tait, and J. Urschel,
  *Maximum spread of graphs and bipartite graphs*,
  Communications of the American Mathematical Society 2 (2022), no. 11, 417–480,
  DOI: `10.1090/cams/14`.
- A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2011,
  DOI: `10.1007/978-1-4614-1939-6`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  DOI: `10.1017/cbo9781139020411`.
* Susie Lu, John Urschel, *On the Maximum Spread of Non-Negative Matrices*, arXiv:2508.05760
  (2025) (source licensed under CC BY 4.0).

## Tags

spectral spread, rank-one perturbation, Cauchy interlacing, secular equation, stability
-/

public section

open scoped Matrix

namespace PaperLib

/-! ### 1. Algebraic, Polynomial, and Interlacing Helpers -/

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
    have ⟨h0_le, h0_ge⟩ := h 0
    rw [Fin.castSucc_zero] at h0_le
    have ⟨ht_lo, ht_hi, ht_sq⟩ := ht
    have hxy : 0 ≤ (d 0 - e 0) * (e 0 - z) :=
      mul_nonneg (sub_nonneg.mpr h0_le) (sub_nonneg.mpr (ht_hi.trans h0_ge))
    rw [hsum, hsq, ← Fin.succ_last m]
    exact ⟨by linarith, by linarith, by nlinarith [sq_nonneg (e 0)]⟩

private lemma brtu_subcase_3a_margin {b₀ b₁ E s : ℝ} (hb : b₁ ≤ b₀) (hd : 3 / 20 ≤ 2 * b₁ - b₀ - E)
    (hs : s ^ 2 ≤ 2 * (1 - b₀ ^ 2 - (b₁ ^ 2 + (b₁ - E) ^ 2 / 2)) - (1 - b₀ - E) ^ 2) :
    s ^ 2 ≤ 4 / 3 - 41 / 2400 := by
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

private lemma brtuG_ge_quad {b₀ E δ : ℝ} (hE0 : 0 < E) (hE1 : E ≤ 1)
    (hδ : δ ≤ 1 / 2000) (hb₀ : 2 / Real.sqrt 3 - 1 + E - δ < b₀) :
    5 / 99 * (E ^ 2 + (b₀ - 1 / 3) ^ 2) ≤ brtuG b₀ E := by
  unfold brtuG; obtain ⟨hs_lo, hs_hi⟩ := sqrt_three_bounds; set p : ℝ := b₀ - 1 / 3
  by_cases hp : 0 ≤ p
  · have h1 : (5 / 99 : ℝ) * E ^ 2 ≤ (-1 / 3 + 2 / 9 * Real.sqrt 3) * E ^ 2 := by
      nlinarith [sq_nonneg E]
    have h2 : (5 / 99 : ℝ) * p ^ 2 ≤ (-2 / 3 + 2 / 3 * Real.sqrt 3) * p ^ 2 := by
      nlinarith [sq_nonneg p]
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
    have hdec : Q = 5 / 99 * (E ^ 2 + t ^ 2) + 52 / 45 * E * (t - E / 2) ^ 2 +
        9 / 8 * t ^ 2 * E ^ 2 + E ^ 3 * (19 / 90 - E / 16 - 3 / 4 * t) +
        t ^ 2 * (59 / 90 + 15 / 4 * t) * (9 / 50 - t - E) +
        t ^ 2 * (15659 / 49500 - 179 / 72 * t + 99 / 16 * t ^ 2) := by simp only [Q]; ring
    have hq : 0 ≤ t ^ 2 * (15659 / 49500 - 179 / 72 * t + 99 / 16 * t ^ 2) :=
      mul_nonneg ht2.le (by nlinarith [sq_nonneg (t - 179 / 891)])
    have h1 : 0 ≤ 52 / 45 * E * (t - E / 2) ^ 2 + 9 / 8 * t ^ 2 * E ^ 2 := by positivity
    have h2 : 0 ≤ E ^ 3 * (19 / 90 - E / 16 - 3 / 4 * t) := mul_nonneg (by positivity) (by linarith)
    have h3 : 0 ≤ t ^ 2 * (59 / 90 + 15 / 4 * t) * (9 / 50 - t - E) :=
      mul_nonneg (by positivity) (by linarith)
    have hsq_eq : (-t) ^ 2 = t ^ 2 := by ring
    linarith

private lemma brtu_subcase_3b_master {b₀ b₁ bₙ E μ₀ : ℝ}
    (hμ₀ : μ₀ = (2 / Real.sqrt 3 - 1 + b₀ + E) / 2) :
    let xₘ : ℝ := (4 / 3 + (1 - b₀ - E) ^ 2) / 2 - (1 - b₀)
    let P : ℝ := (1 - b₀) * (μ₀ - b₁ + b₀ - bₙ) * (b₀ - μ₀) -
      μ₀ * (μ₀ - bₙ) * (μ₀ - b₁) - xₘ * (b₀ - μ₀)
    let Q₁ : ℝ := 2 * (1 - b₀ ^ 2 - (b₁ ^ 2 + bₙ ^ 2 + (b₁ + bₙ - E) ^ 2)) -
      (1 - b₀ - E) ^ 2 - 4 / 3
    4 * μ₀ * (P + μ₀ / 4 * Q₁) +
      (2 * μ₀ * (b₁ + bₙ) - (μ₀ ^ 2 + μ₀ * E - (1 - b₀) * (b₀ - μ₀))) ^ 2 + brtuG b₀ E = 0 := by
  intro xₘ P Q₁
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hμ₀' : μ₀ = (2 / 3 * Real.sqrt 3 - 1 + b₀ + E) / 2 := by
    have : Real.sqrt 3 ≠ 0 := by positivity
    rw [hμ₀, show 2 / Real.sqrt 3 = 2 / 3 * Real.sqrt 3 by field_simp; linarith]
  simp only [P, Q₁, brtuG, xₘ, hμ₀']
  linear_combination (-7 / 54 + 1 / 3 * E - 1 / 6 * E ^ 2 + 1 / 9 * b₀ - 1 / 3 * b₀ * E +
    1 / 18 * b₀ ^ 2 + 4 / 27 * Real.sqrt 3 - 4 / 27 * Real.sqrt 3 * E -
    4 / 27 * Real.sqrt 3 * b₀ - 1 / 27 * Real.sqrt 3 ^ 2) * hsq3

private lemma brtu_secular_clear_denom {b₀ b₁ bₙ E c₀ x μ₀' eps : ℝ}
    (hb₁μ : b₁ < μ₀') (hμb₀ : μ₀' < b₀) (hb₀c₀ : b₀ ≤ c₀) (hbₙb₁ : bₙ ≤ b₁)
    (hQR : 4 / 3 - eps ≤ 2 * (1 - b₀ + x) - (1 - b₀ - E) ^ 2)
    (hsec : c₀ / (b₀ - μ₀') ≤
      1 + ((1 - c₀) * (μ₀' - b₁ + b₀ - bₙ) - x) / ((μ₀' - bₙ) * (μ₀' - b₁))) :
    let xₘ : ℝ := (4 / 3 + (1 - b₀ - E) ^ 2) / 2 - (1 - b₀)
    0 ≤ (1 - b₀) * (μ₀' - b₁ + b₀ - bₙ) * (b₀ - μ₀') -
      μ₀' * (μ₀' - bₙ) * (μ₀' - b₁) - (xₘ - eps / 2) * (b₀ - μ₀') := by
  intro xₘ
  have h1 : 0 < b₀ - μ₀' := by linarith
  have h2 : 0 < μ₀' - b₁ := by linarith
  have h3 : 0 < μ₀' - bₙ := by linarith
  set w : ℝ := 1 - c₀
  have hsec_mul : (1 - w) * ((μ₀' - bₙ) * (μ₀' - b₁)) ≤
      (b₀ - μ₀') * ((μ₀' - bₙ) * (μ₀' - b₁)) +
        (b₀ - μ₀') * (w * (μ₀' - b₁ + b₀ - bₙ) - x) := by
    have hm := mul_le_mul_of_nonneg_right hsec (mul_pos h1 (mul_pos h3 h2)).le
    have := h1.ne'; have := (mul_pos h3 h2).ne'
    have hlhs : c₀ / (b₀ - μ₀') * ((b₀ - μ₀') * ((μ₀' - bₙ) * (μ₀' - b₁))) =
        (1 - w) * ((μ₀' - bₙ) * (μ₀' - b₁)) := by simp only [w]; field_simp; ring
    have hrhs : (1 + ((1 - c₀) * (μ₀' - b₁ + b₀ - bₙ) - x) / ((μ₀' - bₙ) * (μ₀' - b₁))) *
        ((b₀ - μ₀') * ((μ₀' - bₙ) * (μ₀' - b₁))) = (b₀ - μ₀') * ((μ₀' - bₙ) * (μ₀' - b₁)) +
          (b₀ - μ₀') * (w * (μ₀' - b₁ + b₀ - bₙ) - x) := by simp only [w]; field_simp
    linarith
  have hw_mul := mul_le_mul_of_nonneg_right (by linarith : w ≤ 1 - b₀)
    (by nlinarith : 0 ≤ (μ₀' - bₙ) * (μ₀' - b₁) + (b₀ - μ₀') * (μ₀' - b₁ + b₀ - bₙ))
  have hx_mul := mul_le_mul_of_nonneg_left (by simp only [xₘ]; linarith : xₘ - eps / 2 ≤ x) h1.le
  linarith

private lemma brtu_subcase_3b {b₀ b₁ bₙ E c₀ x μ₀ : ℝ}
    (hE0 : 0 < E) (hEb₁ : E ≤ b₁) (hb₁μ : b₁ < μ₀) (hμb₀ : μ₀ < b₀)
    (hb₀c₀ : b₀ ≤ c₀) (hc₀1 : c₀ < 1) (hbₙb₁ : bₙ ≤ b₁)
    (hμ₀ : μ₀ = (2 / Real.sqrt 3 - 1 + b₀ + E) / 2)
    (hQ₁ : 4 / 3 ≤ 2 * (1 - b₀ ^ 2 - (b₁ ^ 2 + bₙ ^ 2 + (b₁ + bₙ - E) ^ 2)) - (1 - b₀ - E) ^ 2)
    (hQR : 4 / 3 ≤ 2 * (1 - b₀ + x) - (1 - b₀ - E) ^ 2)
    (hsec : c₀ / (b₀ - μ₀) ≤
      1 + ((1 - c₀) * (μ₀ - b₁ + b₀ - bₙ) - x) / ((μ₀ - bₙ) * (μ₀ - b₁))) : False := by
  have hμ₀_pos : 0 < μ₀ := by linarith
  have hP_nn := brtu_secular_clear_denom (E := E) (eps := 0) hb₁μ hμb₀ hb₀c₀ hbₙb₁
    (by linarith) hsec
  simp only [zero_div, sub_zero] at hP_nn
  have hmaster := brtu_subcase_3b_master (b₁ := b₁) (bₙ := bₙ) hμ₀
  have hG_pos : 0 < brtuG b₀ E := by
    have hge := brtuG_ge_quad (b₀ := b₀) (δ := 0) hE0 (by linarith) (by norm_num) (by linarith)
    nlinarith [sq_pos_of_pos hE0, sq_nonneg (b₀ - 1 / 3)]
  have hQ₁_nn : 0 ≤ 2 * (1 - b₀ ^ 2 - (b₁ ^ 2 + bₙ ^ 2 + (b₁ + bₙ - E) ^ 2)) -
      (1 - b₀ - E) ^ 2 - 4 / 3 := by linarith
  have hpos1 : 0 ≤ 4 * μ₀ * (((1 - b₀) * (μ₀ - b₁ + b₀ - bₙ) * (b₀ - μ₀) -
      μ₀ * (μ₀ - bₙ) * (μ₀ - b₁) - ((4 / 3 + (1 - b₀ - E) ^ 2) / 2 - (1 - b₀)) * (b₀ - μ₀)) +
      μ₀ / 4 * (2 * (1 - b₀ ^ 2 - (b₁ ^ 2 + bₙ ^ 2 + (b₁ + bₙ - E) ^ 2)) -
        (1 - b₀ - E) ^ 2 - 4 / 3)) := by positivity
  linarith [sq_nonneg (2 * μ₀ * (b₁ + bₙ) - (μ₀ ^ 2 + μ₀ * E - (1 - b₀) * (b₀ - μ₀)))]

private lemma brtu_subcase_3b_stab {b₀ b₁ bₙ E c₀ x μ₀ δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2000)
    (hE0 : 0 < E) (hEb₁ : E ≤ b₁) (hb₁μ : b₁ < μ₀ - δ / 2) (hμb₀ : μ₀ - δ / 2 < b₀)
    (hb₀c₀ : b₀ ≤ c₀) (hc₀1 : c₀ < 1) (hbₙ_lo : -1 ≤ bₙ) (hbₙb₁ : bₙ ≤ b₁)
    (hμ₀ : μ₀ = (2 / Real.sqrt 3 - 1 + b₀ + E) / 2)
    (hQ₁ : 4 / 3 - 3 * δ ≤
      2 * (1 - b₀ ^ 2 - (b₁ ^ 2 + bₙ ^ 2 + (b₁ + bₙ - E) ^ 2)) - (1 - b₀ - E) ^ 2)
    (hQR : 4 / 3 - 3 * δ ≤ 2 * (1 - b₀ + x) - (1 - b₀ - E) ^ 2)
    (hsec : c₀ / (b₀ - (μ₀ - δ / 2)) ≤
      1 + ((1 - c₀) * ((μ₀ - δ / 2) - b₁ + b₀ - bₙ) - x) /
        (((μ₀ - δ / 2) - bₙ) * ((μ₀ - δ / 2) - b₁))) :
    E ^ 2 + (b₀ - 1 / 3) ^ 2 ≤ 2500 * δ := by
  set μ₀' : ℝ := μ₀ - δ / 2
  have hμ₀'_def : μ₀' = μ₀ - δ / 2 := rfl
  have hb₀1 : b₀ ≤ 1 := by linarith only [hb₀c₀, hc₀1]
  have hb₁1 : b₁ ≤ 1 := by linarith only [hb₁μ, hμb₀, hb₀1]
  have hE1 : E ≤ 1 := by linarith only [hEb₁, hb₁1]
  have hμ₀'_pos : 0 < μ₀' := by linarith only [hE0, hEb₁, hb₁μ]
  have hμ₀_pos : 0 < μ₀ := by linarith only [hμ₀'_pos, hμ₀'_def, hδ0]
  have hμ₀_le : μ₀ ≤ 2 := by linarith only [hμb₀, hμ₀'_def, hb₀1, hδ]
  have hμ₀_le11 : μ₀ ≤ 11 / 10 := by linarith only [hμb₀, hμ₀'_def, hb₀1, hδ]
  set xₘ : ℝ := (4 / 3 + (1 - b₀ - E) ^ 2) / 2 - (1 - b₀)
  have hxₘ_lo : -1 ≤ xₘ := by
    simp only [xₘ]; nlinarith only [hb₀1, hE0, hEb₁, hb₁μ, hμb₀, sq_nonneg (1 - b₀ - E)]
  have hP'_nn := brtu_secular_clear_denom (E := E) (eps := 3 * δ) hb₁μ hμb₀ hb₀c₀ hbₙb₁ hQR hsec
  set P : ℝ := (1 - b₀) * (μ₀ - b₁ + b₀ - bₙ) * (b₀ - μ₀) -
    μ₀ * (μ₀ - bₙ) * (μ₀ - b₁) - xₘ * (b₀ - μ₀)
  set P' : ℝ := (1 - b₀) * (μ₀' - b₁ + b₀ - bₙ) * (b₀ - μ₀') -
    μ₀' * (μ₀' - bₙ) * (μ₀' - b₁) - xₘ * (b₀ - μ₀')
  have hP'_ge : -2 * δ ≤ P' := by
    have hP'_nn' : 0 ≤ P' + (3 * δ / 2) * (b₀ - μ₀') := by
      simp only [P', xₘ]; linarith only [hP'_nn]
    nlinarith only [hP'_nn', hδ0, hμb₀, hb₀1, hμ₀'_pos]
  have hdiff_id : P - P' = (δ / 2) * ((1 - b₀) * (b₁ + bₙ - (μ₀ + μ₀')) -
      (μ₀ ^ 2 + μ₀ * μ₀' + μ₀' ^ 2 - (b₁ + bₙ) * (μ₀ + μ₀') + b₁ * bₙ) + xₘ) := by
    simp only [P, P', μ₀']; ring
  have hterm1 : -(5 : ℝ) ≤ (1 - b₀) * (b₁ + bₙ - (μ₀ + μ₀')) := by
    have h1 : -(5 : ℝ) ≤ b₁ + bₙ - (μ₀ + μ₀') := by
      linarith only [hE0, hEb₁, hbₙ_lo, hμ₀_le, hμb₀, hb₀1]
    nlinarith only [hb₀1, h1, hμb₀, hμ₀'_pos]
  have hterm2 : μ₀ ^ 2 + μ₀ * μ₀' + μ₀' ^ 2 - (b₁ + bₙ) * (μ₀ + μ₀') + b₁ * bₙ ≤ 14 := by
    have ha1 : μ₀ ^ 2 + μ₀ * μ₀' + μ₀' ^ 2 ≤ 4 := by
      nlinarith only [hμ₀_pos, hμ₀_le11, hμ₀'_pos, hμb₀, hb₀1]
    have ha2 : -(b₁ + bₙ) * (μ₀ + μ₀') ≤ 4 := by
      have : -(1 : ℝ) ≤ b₁ + bₙ := by linarith only [hE0, hEb₁, hbₙ_lo]
      nlinarith only [this, hμ₀_pos, hμ₀_le, hμ₀'_pos, hμb₀, hb₀1]
    have ha3 : b₁ * bₙ ≤ 1 := by nlinarith only [hE0, hEb₁, hb₁1, hbₙb₁]
    linarith only [ha1, ha2, ha3]
  have hP_ge : -13 * δ ≤ P := by nlinarith only [hdiff_id, hterm1, hterm2, hxₘ_lo, hP'_ge, hδ0]
  set Q₁ : ℝ := 2 * (1 - b₀ ^ 2 - (b₁ ^ 2 + bₙ ^ 2 + (b₁ + bₙ - E) ^ 2)) -
    (1 - b₀ - E) ^ 2 - 4 / 3
  have hQ₁_ge : -3 * δ ≤ Q₁ := by simp only [Q₁]; linarith only [hQ₁]
  have hmaster : 4 * μ₀ * (P + μ₀ / 4 * Q₁) +
      (2 * μ₀ * (b₁ + bₙ) - (μ₀ ^ 2 + μ₀ * E - (1 - b₀) * (b₀ - μ₀))) ^ 2 + brtuG b₀ E = 0 :=
    brtu_subcase_3b_master (b₁ := b₁) (bₙ := bₙ) hμ₀
  have hG_le : brtuG b₀ E ≤ 116 * δ := by
    have h1 : -104 * δ ≤ 4 * μ₀ * P := by nlinarith only [hP_ge, hμ₀_pos, hμ₀_le, hδ0]
    have hμ₀_sq : μ₀ ^ 2 ≤ 4 := by nlinarith only [hμ₀_pos, hμ₀_le]
    have h2 : -12 * δ ≤ μ₀ ^ 2 * Q₁ := by nlinarith only [hQ₁_ge, hμ₀_sq, sq_nonneg μ₀, hδ0]
    have h3 : 4 * μ₀ * (P + μ₀ / 4 * Q₁) = 4 * μ₀ * P + μ₀ ^ 2 * Q₁ := by ring
    linarith only [hmaster, h1, h2, h3,
      sq_nonneg (2 * μ₀ * (b₁ + bₙ) - (μ₀ ^ 2 + μ₀ * E - (1 - b₀) * (b₀ - μ₀)))]
  have hG_ge : 5 / 99 * (E ^ 2 + (b₀ - 1 / 3) ^ 2) ≤ brtuG b₀ E :=
    brtuG_ge_quad hE0 hE1 hδ (by linarith only [hμb₀, hμ₀'_def, hμ₀])
  linarith only [hG_le, hG_ge, hδ0]

end AlgebraicHelpers

/-! ### 2. Rank-One-Minus-Diagonal Matrix Helpers and Interlacing -/

section RankOneSubDiagCore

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

private lemma rankOneSubDiag_secular_chord {n : ℕ} (hn3 : 3 ≤ n) (v b : Fin n → ℝ)
    (hv : ∑ k, (v k) ^ 2 = 1) (hb : Antitone b) (μ₀' μ : ℝ)
    (hb₁μ : b ⟨1, by omega⟩ < μ₀') (hμ₀'μ : μ₀' ≤ μ) (hμb₀ : μ < b ⟨0, by omega⟩)
    (hsec_eq : (v ⟨0, by omega⟩) ^ 2 / (b ⟨0, by omega⟩ - μ) =
      1 + ∑ k ∈ Finset.univ.erase ⟨0, by omega⟩, (v k) ^ 2 / (μ - b k)) :
    let b₀ : ℝ := b ⟨0, by omega⟩
    let b₁ : ℝ := b ⟨1, by omega⟩
    let bₙ : ℝ := b ⟨n - 1, by omega⟩
    let x : ℝ := b₀ - ∑ k : Fin n, (v k) ^ 2 * b k
    (v ⟨0, by omega⟩) ^ 2 / (b₀ - μ₀') ≤
      1 + ((1 - (v ⟨0, by omega⟩) ^ 2) * (μ₀' - b₁ + b₀ - bₙ) - x) /
        ((μ₀' - bₙ) * (μ₀' - b₁)) := by
  intro b₀ b₁ bₙ x
  have hbk_le : ∀ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), b k ≤ b₁ := fun k hk ↦ hb (by
    rw [Fin.le_def]
    exact Nat.one_le_iff_ne_zero.mpr fun h0 ↦ (Finset.mem_erase.mp hk).left (Fin.ext h0))
  have hsec_μ₀ : (v ⟨0, by omega⟩) ^ 2 / (b₀ - μ₀') ≤
      1 + ∑ k ∈ Finset.univ.erase ⟨0, by omega⟩, (v k) ^ 2 / (μ₀' - b k) := by
    have h1 := div_le_div_of_nonneg_left (sq_nonneg (v ⟨0, by omega⟩))
      (by linarith : 0 < b₀ - μ) (by linarith : b₀ - μ ≤ b₀ - μ₀')
    have h2 : ∑ k ∈ Finset.univ.erase ⟨0, by omega⟩, (v k) ^ 2 / (μ - b k) ≤
        ∑ k ∈ Finset.univ.erase ⟨0, by omega⟩, (v k) ^ 2 / (μ₀' - b k) :=
      Finset.sum_le_sum fun k hk ↦
        div_le_div_of_nonneg_left (sq_nonneg (v k)) (by linarith [hbk_le k hk]) (by linarith)
    linarith
  have hsum_c : ∑ k ∈ Finset.univ.erase ⟨0, by omega⟩, (v k) ^ 2 = 1 - (v ⟨0, by omega⟩) ^ 2 := by
    linarith [Finset.add_sum_erase Finset.univ (fun k ↦ (v k) ^ 2)
      (Finset.mem_univ (⟨0, by omega⟩ : Fin n))]
  have hsum_cb : ∑ k ∈ Finset.univ.erase ⟨0, by omega⟩, (v k) ^ 2 * b k =
      (1 - (v ⟨0, by omega⟩) ^ 2) * b₀ - x := by
    have := Finset.add_sum_erase Finset.univ (fun k ↦ (v k) ^ 2 * b k)
      (Finset.mem_univ (⟨0, by omega⟩ : Fin n)); simp only [x]; linarith
  have hchord : ∑ k ∈ Finset.univ.erase ⟨0, by omega⟩, (v k) ^ 2 / (μ₀' - b k) ≤
      ((1 - (v ⟨0, by omega⟩) ^ 2) * (μ₀' - b₁ + b₀ - bₙ) - x) /
        ((μ₀' - bₙ) * (μ₀' - b₁)) := by
    have hpt : ∀ k ∈ Finset.univ.erase ⟨0, by omega⟩, (v k) ^ 2 / (μ₀' - b k) ≤
        (v k) ^ 2 * (μ₀' - b₁ + b k - bₙ) / ((μ₀' - bₙ) * (μ₀' - b₁)) := fun k hk ↦ by
      have hbk := hbk_le k hk; have hbn : bₙ ≤ b k := hb (by simp only [Fin.le_def]; omega)
      have hd1 : 0 < μ₀' - b k := by linarith
      have hd2 : 0 < μ₀' - bₙ := by linarith
      have hd3 : 0 < μ₀' - b₁ := by linarith
      have hdiff : (μ₀' - b₁ + b k - bₙ) / ((μ₀' - bₙ) * (μ₀' - b₁)) - 1 / (μ₀' - b k) =
          (b₁ - b k) * (b k - bₙ) / ((μ₀' - bₙ) * (μ₀' - b₁) * (μ₀' - b k)) := by
        have := hd1.ne'; have := hd2.ne'; have := hd3.ne'; field_simp; ring
      have : 0 ≤ (b₁ - b k) * (b k - bₙ) / ((μ₀' - bₙ) * (μ₀' - b₁) * (μ₀' - b k)) :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr hbk) (sub_nonneg.mpr hbn)) (by positivity)
      simpa only [← mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left
        (by linarith : 1 / (μ₀' - b k) ≤ (μ₀' - b₁ + b k - bₙ) / ((μ₀' - bₙ) * (μ₀' - b₁)))
        (sq_nonneg (v k))
    refine (Finset.sum_le_sum hpt).trans_eq ?_
    rw [← Finset.sum_div]; congr 1
    have hlin : ∑ k ∈ Finset.univ.erase ⟨0, by omega⟩, (v k) ^ 2 * (μ₀' - b₁ + b k - bₙ) =
        (∑ k ∈ Finset.univ.erase ⟨0, by omega⟩, (v k) ^ 2) * (μ₀' - b₁ - bₙ) +
          ∑ k ∈ Finset.univ.erase ⟨0, by omega⟩, (v k) ^ 2 * b k := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hlin, hsum_c, hsum_cb]; ring
  linarith

private lemma rankOneSubDiag_spread_le_one_of_v0_sq_eq_one {n : ℕ} (hn : 2 ≤ n) (v b : Fin n → ℝ)
    (hv : ∑ k, (v k) ^ 2 = 1) (hb : Antitone b)
    (hH2 : ∑ k, (b k) ^ 2 ≤ ∑ k, (v k) ^ 2 * b k) (hc₀_eq1 : (v ⟨0, by omega⟩) ^ 2 = 1) :
    (r1d v b).realSpectralSpread ≤ 1 := by
  set M := r1d v b; have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hM_symm : M.IsSymm := rankOneSubDiag_isSymm v b
  have hvk0 : ∀ k : Fin n, k ≠ ⟨0, by omega⟩ → v k = 0 := fun k hk ↦ by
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
  have hsum_cb : ∑ j : Fin n, (v j) ^ 2 * b j = b ⟨0, by omega⟩ := by
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n) (fun j _ hj ↦ by rw [hvk0 j hj]; ring)
      (fun hm ↦ absurd (Finset.mem_univ _) hm), hc₀_eq1, one_mul]
  have hb₀_le1 : b ⟨0, by omega⟩ ≤ 1 := by
    have hsingle := Finset.single_le_sum (f := fun j ↦ (b j) ^ 2) (fun j _ ↦ sq_nonneg _)
      (Finset.mem_univ (⟨0, by omega⟩ : Fin n))
    nlinarith only [hH2, hsum_cb, hsingle]
  have hbk_abs : ∀ k : Fin n, k ≠ ⟨0, by omega⟩ →
      -(1 / 2 : ℝ) ≤ b k ∧ b k ≤ 1 / 2 := fun k hk ↦ by
    have hsp := Finset.add_sum_erase Finset.univ (fun j ↦ (b j) ^ 2)
      (Finset.mem_univ (⟨0, by omega⟩ : Fin n))
    have hsingle := Finset.single_le_sum (f := fun j ↦ (b j) ^ 2) (fun j _ ↦ sq_nonneg _)
      (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
    have : (b k) ^ 2 ≤ (1 / 2) ^ 2 := by nlinarith [sq_nonneg (b ⟨0, by omega⟩ - 1 / 2)]
    exact ⟨by nlinarith, by nlinarith⟩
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
  · subst hj0; simp only [hi0, ite_false, ite_true]; linarith [(hbk_abs i hi0).left, hb₀_le1]
  · simp only [hi0, hj0, ite_false]; linarith [(hbk_abs i hi0).left, (hbk_abs j hj0).right]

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

private structure RankOneThreeData {n : ℕ} (hn3 : 3 ≤ n) (v b : Fin n → ℝ) where
  a : Fin n → ℝ
  E : ℝ
  S : ℝ
  hE_le_b1 : E ≤ b ⟨1, by omega⟩
  hE_sq_le_S : E ^ 2 ≤ S
  hS_ge_quad : (b ⟨1, by omega⟩) ^ 2 + (b ⟨n - 1, by omega⟩) ^ 2 +
    (b ⟨1, by omega⟩ + b ⟨n - 1, by omega⟩ - E) ^ 2 ≤ S
  hS_ge_tail : ∑ k ∈ Finset.univ.erase ⟨0, by omega⟩, (b k) ^ 2 ≤ S
  ha0_le : a ⟨0, by omega⟩ ≤ b ⟨0, by omega⟩
  hsp_eq : (r1d v b).realSpectralSpread = a ⟨0, by omega⟩ - a ⟨n - 1, by omega⟩
  ha_sum_end : a ⟨0, by omega⟩ + a ⟨n - 1, by omega⟩ = b ⟨0, by omega⟩ + E - 1
  hs_id : (r1d v b).realSpectralSpread ^ 2 =
    2 * ((a ⟨0, by omega⟩) ^ 2 + (a ⟨n - 1, by omega⟩) ^ 2) - (1 - b ⟨0, by omega⟩ - E) ^ 2
  hB1 : (r1d v b).realSpectralSpread ^ 2 ≤
    2 * (1 - (b ⟨0, by omega⟩) ^ 2 - S) - (1 - b ⟨0, by omega⟩ - E) ^ 2
  hB1R : (r1d v b).realSpectralSpread ^ 2 ≤
    2 * (1 - ∑ k : Fin n, (v k) ^ 2 * b k) - (1 - b ⟨0, by omega⟩ - E) ^ 2
  hsum_a_sq : ∑ j : Fin n, (a j) ^ 2 = 1 - 2 * ∑ k, (v k) ^ 2 * b k + ∑ k, (b k) ^ 2
  hsum_a_sq_split : ∑ j : Fin n, (a j) ^ 2 =
    (a ⟨0, by omega⟩) ^ 2 + (∑ i : Fin (n - 2), (a ⟨i.val + 1, by omega⟩) ^ 2) +
      (a ⟨n - 1, by omega⟩) ^ 2
  hS_def : S = (∑ i : Fin (n - 2 + 1), (b ⟨i.val + 1, by omega⟩) ^ 2) +
    ∑ i : Fin (n - 2), (a ⟨i.val + 1, by omega⟩) ^ 2
  heig_min : ∃ y : Fin n → ℝ, y ≠ 0 ∧ r1d v b *ᵥ y = (-a ⟨0, by omega⟩) • y

private noncomputable def mkRankOneThreeData {n : ℕ} (hn3 : 3 ≤ n) (v b : Fin n → ℝ)
    (hv : ∑ k, (v k) ^ 2 = 1) (hb : Antitone b)
    (hH2 : ∑ k, (b k) ^ 2 ≤ ∑ k, (v k) ^ 2 * b k) : RankOneThreeData hn3 v b := by
  set M := r1d v b; have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hM_symm : M.IsSymm := rankOneSubDiag_isSymm v b
  have hM_herm : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM_symm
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
  obtain ⟨ha_le_b, hb_le_a⟩ := rankOneSubDiag_interlacing (by omega) v b hv hb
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
    have h2 := halt₂.right.right; rw [hdiff_eq] at h2
    simp only [S]; linarith [hsplit_b (· ^ 2), hsum_e₁ (· ^ 2)]
  have hS_ge_tail : ∑ k ∈ Finset.univ.erase ⟨0, by omega⟩, (b k) ^ 2 ≤ S := by
    have hsum_eq : ∑ k ∈ Finset.univ.erase ⟨0, by omega⟩, (b k) ^ 2 =
        ∑ i : Fin (n - 2 + 1), (b ⟨i.val + 1, by omega⟩) ^ 2 := by
      have h1 := fin_sum_split_first hn3 (fun k ↦ (b k) ^ 2)
      have h2 := Finset.add_sum_erase Finset.univ (fun k ↦ (b k) ^ 2)
        (Finset.mem_univ (⟨0, by omega⟩ : Fin n))
      linarith
    rw [hsum_eq]; simp only [S]
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (e₁ i)]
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
  have heig_min : ∃ y : Fin n → ℝ, y ≠ 0 ∧ M *ᵥ y = (-a ⟨0, by omega⟩) • y := by
    obtain ⟨y, hy1, hMy⟩ := hM_symm.exists_unit_eigenvector_minEigenvalue
    exact ⟨y, fun h0 ↦ by rw [h0] at hy1; simp at hy1, by simpa [hmin_eq, a] using hMy⟩
  exact ⟨a, E, S, by simpa [E, b₁] using halt₁.right.left, halt₁.right.right, hS_ge_quad,
    hS_ge_tail, ha_le_b ⟨0, by omega⟩, hsp_eq, ha_sum_end, hs_id, hB1, hB1R, hsum_a_sq,
    hsum_a_sq_split, rfl, heig_min⟩

end RankOneSubDiagCore

/-! ### 3. Public Nonnegative Eigenbasis, Exact Bound, and Quantitative Stability -/

/-- **Nonnegative top-eigenvector orthonormal eigenbasis**: every real symmetric entrywise
nonnegative `n × n` matrix `B` (for `1 ≤ n`) admits an orthogonal eigenbasis `U` with antitone
eigenvalues `β` such that the leading column `U · 0` is entrywise nonnegative. -/
theorem exists_nonneg_orth_eigenbasis_maxEigenvalue {n : ℕ} (hn : 1 ≤ n)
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
        (hBh.mulVec_eigenvectorBasis k)).right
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
    exact (hB.eigenvalue_mem_Icc_of_mulVec_eq_smul hne hTe).right
  set col : Fin n → EuclideanSpace ℝ (Fin n) := fun k ↦
    if hk : k.val = 0 then u₀E else (eW ⟨k.val - 1, by omega⟩ : EuclideanSpace ℝ (Fin n))
  set β : Fin n → ℝ := fun k ↦ if hk : k.val = 0 then β₀ else μW ⟨k.val - 1, by omega⟩
  set U : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i k ↦ (col k).ofLp i
  have hcol_inner : ∀ k l : Fin n, inner ℝ (col k) (col l) = if k = l then 1 else 0 := fun k l ↦ by
    by_cases hk : k.val = 0 <;> by_cases hl : l.val = 0
    · simp only [col, hl, dite_true, show k = l from Fin.ext (by omega), ite_true,
        real_inner_self_eq_norm_sq, hu₀E_norm_sq]
    · simp only [col, hk, hl, dite_true, dite_false, show k ≠ l from fun h ↦ hl (h ▸ hk), ite_false]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp
        (eW ⟨l.val - 1, by omega⟩).property
    · simp only [col, hk, hl, dite_true, dite_false, show k ≠ l from fun h ↦ hk (h.symm ▸ hl),
        ite_false]; rw [real_inner_comm]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp
        (eW ⟨k.val - 1, by omega⟩).property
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

/-- **Sharp rank-one-minus-diagonal spectral spread bound and equality characterization**:
for `n ≥ 2`, a unit vector `v : Fin n → ℝ`, and an antitone sequence `b : Fin n → ℝ` satisfying
`0 ≤ b₀ ≤ v₀²` and `∑ b_k² ≤ ∑ v_k² b_k`, the real spectral spread of `v vᵀ - diag(b)` is at most
`2 / √3`, with equality forcing `v₀² = b₀ = 1 / 3`, `b_k = 0` for all `k ≠ 0`, and
`∑ b_k² = ∑ v_k² b_k`. -/
theorem rankOneSubDiag_spread_le {n : ℕ} (hn : 2 ≤ n) (v b : Fin n → ℝ)
    (hv : ∑ k, (v k) ^ 2 = 1) (hb : Antitone b) (hb₀_nn : 0 ≤ b ⟨0, by omega⟩)
    (hb₀_le : b ⟨0, by omega⟩ ≤ (v ⟨0, by omega⟩) ^ 2)
    (hH2 : ∑ k, (b k) ^ 2 ≤ ∑ k, (v k) ^ 2 * b k) :
    (Matrix.of (fun k l ↦ v k * v l) - Matrix.diagonal b).realSpectralSpread ≤ 2 / Real.sqrt 3 ∧
      ((Matrix.of (fun k l ↦ v k * v l) - Matrix.diagonal b).realSpectralSpread = 2 / Real.sqrt 3 →
        (v ⟨0, by omega⟩) ^ 2 = 1 / 3 ∧ b ⟨0, by omega⟩ = 1 / 3 ∧
          (∀ k : Fin n, k ≠ ⟨0, by omega⟩ → b k = 0) ∧
            ∑ k, (b k) ^ 2 = ∑ k, (v k) ^ 2 * b k) := by
  change (r1d v b).realSpectralSpread ≤ 2 / Real.sqrt 3 ∧ _
  set M := r1d v b; have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hsp_nn := Matrix.realSpectralSpread_nonneg M; have h2p : 0 < 2 / Real.sqrt 3 := by positivity
  have h2s := two_div_sqrt_three_sq
  have h1_lt : (1 : ℝ) < 2 / Real.sqrt 3 := by
    have := sqrt_three_bounds.right; rw [lt_div_iff₀ (by positivity)]; linarith
  have hc₀_le1 : (v ⟨0, by omega⟩) ^ 2 ≤ 1 :=
    hv ▸ Finset.single_le_sum (f := fun k ↦ (v k) ^ 2) (fun k _ ↦ sq_nonneg _) (Finset.mem_univ _)
  by_cases hc₀_eq1 : (v ⟨0, by omega⟩) ^ 2 = 1
  · have hsp_le1 := rankOneSubDiag_spread_le_one_of_v0_sq_eq_one hn v b hv hb hH2 hc₀_eq1
    exact ⟨hsp_le1.trans h1_lt.le, fun heq ↦ absurd (heq ▸ hsp_le1) (not_le.mpr h1_lt)⟩
  have hc₀_lt1 : (v ⟨0, by omega⟩) ^ 2 < 1 := lt_of_le_of_ne hc₀_le1 hc₀_eq1
  by_cases hn2 : n = 2
  · subst hn2
    have hM_symm : M.IsSymm := rankOneSubDiag_isSymm v b
    have hM_herm : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM_symm
    set a : Fin 2 → ℝ := fun j ↦ -hM_herm.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm j)
    obtain ⟨hmax_eq, hmin_eq⟩ := isSymm_max_min_eigenvaluesInc (by omega) hM_symm
    have hsp_eq : M.realSpectralSpread = a 0 - a 1 := by
      rw [hM_symm.realSpectralSpread_eq_maxEigenvalue_sub_minEigenvalue, hmax_eq, hmin_eq]
      simp only [a]
      change hM_herm.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm 1) -
        hM_herm.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm 0) = _
      ring
    have hsum_a : ∑ j : Fin 2, a j = (∑ k : Fin 2, b k) - 1 := by
      have htr := hM_herm.sum_eigenvaluesInc_eq_re_trace
      rw [RCLike.re_to_real, rankOneSubDiag_trace v b hv] at htr
      rw [show ∑ j : Fin 2, a j = -(∑ k, hM_herm.eigenvaluesInc k) by
        rw [← Finset.sum_neg_distrib]
        exact Fintype.sum_equiv (finCongr (Fintype.card_fin 2).symm) _ _ fun _ ↦ rfl, htr]; ring
    have hsum_a_sq : ∑ j : Fin 2, (a j) ^ 2 = 1 - 2 * ∑ k, (v k) ^ 2 * b k + ∑ k, (b k) ^ 2 := by
      have htr2 := hM_herm.trace_mul_self_eq_sum_sq_eigenvalues₀
      rw [rankOneSubDiag_trace_sq v b hv] at htr2
      rw [Fintype.sum_equiv ((finCongr (Fintype.card_fin 2).symm).trans Fin.revPerm) _
        (fun k ↦ (hM_herm.eigenvalues₀ k) ^ 2)
        (fun j ↦ by simp [a, Matrix.IsHermitian.eigenvaluesInc_def]), ← htr2]
    exact rankOneSubDiag_spread_le_two v b hv hb hb₀_nn hb₀_le hH2 M a hsp_eq hsum_a hsum_a_sq
  have hn3 : 3 ≤ n := by omega
  let D := mkRankOneThreeData hn3 v b hv hb hH2
  set b₀ : ℝ := b ⟨0, by omega⟩; set b₁ : ℝ := b ⟨1, by omega⟩; set bₙ : ℝ := b ⟨n - 1, by omega⟩
  by_cases hE : D.E ≤ 0
  · have hle_sq : M.realSpectralSpread ^ 2 ≤ 4 / 3 := by
      nlinarith only [D.hB1, D.hE_sq_le_S, hb₀_nn, hE, sq_nonneg (b₀ + D.E - 1 / 3)]
    refine ⟨by nlinarith only [hle_sq, h2s, hsp_nn, h2p], fun heq ↦ ?_⟩
    have heq_sq : M.realSpectralSpread ^ 2 = 4 / 3 := by rw [heq, h2s]
    have hprod0 : b₀ * D.E = 0 := by
      nlinarith only [D.hB1, heq_sq, D.hE_sq_le_S, hb₀_nn, hE, sq_nonneg (b₀ + D.E - 1 / 3)]
    have hsum_third : b₀ + D.E = 1 / 3 := by
      nlinarith only [D.hB1, heq_sq, D.hE_sq_le_S, hprod0, sq_nonneg (b₀ + D.E - 1 / 3)]
    have hE0 : D.E = 0 := (mul_eq_zero.mp hprod0).elim (fun h0 ↦ by linarith) id
    have hb0_eq : b₀ = 1 / 3 := by linarith
    have hS0 : D.S = 0 := by nlinarith only [D.hB1, heq_sq, D.hE_sq_le_S, hE0, hb0_eq]
    have hb_rest0 : ∀ k : Fin n, k ≠ ⟨0, by omega⟩ → b k = 0 := fun k hk ↦ by
      have hle0 := Finset.single_le_sum (f := fun j ↦ (b j) ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
      exact sq_eq_zero_iff.mp (le_antisymm (by linarith [D.hS_ge_tail, hS0, hle0]) (sq_nonneg _))
    have hH2_eq : ∑ k, (b k) ^ 2 = ∑ k, (v k) ^ 2 * b k := by
      have h1 : (D.a ⟨0, by omega⟩) ^ 2 + (D.a ⟨n - 1, by omega⟩) ^ 2 = 8 / 9 := by
        have hsid := D.hs_id
        have hb0' : b ⟨0, by omega⟩ = 1 / 3 := hb0_eq
        rw [heq_sq, hb0', hE0] at hsid; linarith
      have h2 : ∑ i : Fin (n - 2 + 1), (b ⟨i.val + 1, by omega⟩) ^ 2 = 0 := Finset.sum_eq_zero
        fun i _ ↦ by rw [hb_rest0 _ (fun h ↦ by have := congrArg Fin.val h; simp at this)]; ring
      have h3 : ∑ i : Fin (n - 2), (D.a ⟨i.val + 1, by omega⟩) ^ 2 = 0 := by
        linarith [D.hS_def, hS0, h2]
      have h4 : ∑ k : Fin n, (b k) ^ 2 = 1 / 9 := by
        rw [fin_sum_split_first hn3 (fun k ↦ (b k) ^ 2), h2]
        change b₀ ^ 2 + 0 = _; rw [hb0_eq]; norm_num
      linarith [D.hsum_a_sq, D.hsum_a_sq_split, h1, h3, h4]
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
    have hlt : M.realSpectralSpread < 2 / Real.sqrt 3 := by
      by_contra hge; push Not at hge
      have hge_sq : 4 / 3 ≤ M.realSpectralSpread ^ 2 :=
        h2s ▸ pow_le_pow_left₀ (by positivity) hge 2
      set μ : ℝ := D.a ⟨0, by omega⟩; set μ₀ : ℝ := (2 / Real.sqrt 3 - 1 + b₀ + D.E) / 2
      have hμ₀_le_μ : μ₀ ≤ μ := by simp only [μ₀, μ]; linarith [D.hsp_eq, D.ha_sum_end]
      have hb₁_le_b₀ : b₁ ≤ b₀ := hb (by simp)
      have hbₙ_le_b₁ : bₙ ≤ b₁ := hb (by simp [Fin.le_def]; omega)
      by_cases hμ₀_le_b₁ : μ₀ ≤ b₁
      · have hd : 3 / 20 ≤ 2 * b₁ - b₀ - D.E := by
          have := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2) (by positivity)
            sqrt_three_bounds.right
          simp only [μ₀] at hμ₀_le_b₁; linarith
        have hS_bd : b₁ ^ 2 + (b₁ - D.E) ^ 2 / 2 ≤ D.S := by
          nlinarith only [D.hS_ge_quad, sq_nonneg (bₙ + (b₁ - D.E) / 2)]
        have := brtu_subcase_3a_margin (s := M.realSpectralSpread) hb₁_le_b₀ hd
          (by linarith [D.hB1])
        linarith
      · push Not at hμ₀_le_b₁
        obtain ⟨hμ_lt_b₀, hsec_eq⟩ := rankOneSubDiag_secular hn3 v b hb μ
          (lt_of_lt_of_le hμ₀_le_b₁ hμ₀_le_μ) D.ha0_le
          (lt_of_lt_of_le hE (D.hE_le_b1.trans hb₁_le_b₀)) hb₀_le D.heig_min
        have hchord := rankOneSubDiag_secular_chord hn3 v b hv hb μ₀ μ hμ₀_le_b₁ hμ₀_le_μ
          hμ_lt_b₀ hsec_eq
        exact brtu_subcase_3b hE D.hE_le_b1 hμ₀_le_b₁ (lt_of_le_of_lt hμ₀_le_μ hμ_lt_b₀)
          hb₀_le hc₀_lt1 hbₙ_le_b₁ rfl (by linarith [D.hB1, D.hS_ge_quad])
          (by linarith [D.hB1R]) hchord
    exact ⟨hlt.le, fun heq ↦ absurd heq hlt.ne⟩

/-- **Quantitative rank-one-minus-diagonal spectral spread stability**: for `n ≥ 3`, a unit vector
`v : Fin n → ℝ`, an antitone `b : Fin n → ℝ` with `0 ≤ b₀ ≤ v₀²`, `∑ b_k² ≤ ∑ v_k² b_k`, and
`∑ b_k² ≤ 1`, if `0 < δ ≤ 1 / 2000` and the spectral spread of `v vᵀ - diag(b)` exceeds
`2 / √3 - δ`, then `|b₀ - 1 / 3| ≤ 100 √δ` and `∑_{k ≠ 0} b_k² ≤ 300 √δ`. -/
theorem rankOneSubDiag_spread_stability {n : ℕ} (hn : 3 ≤ n) (v b : Fin n → ℝ)
    (hv : ∑ k, (v k) ^ 2 = 1) (hb : Antitone b) (hb₀_nn : 0 ≤ b ⟨0, by omega⟩)
    (hb₀_le : b ⟨0, by omega⟩ ≤ (v ⟨0, by omega⟩) ^ 2)
    (hH2 : ∑ k, (b k) ^ 2 ≤ ∑ k, (v k) ^ 2 * b k) (hb_sq_le : ∑ k, (b k) ^ 2 ≤ 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2000)
    (hsp : 2 / Real.sqrt 3 - δ <
      (Matrix.of (fun k l ↦ v k * v l) - Matrix.diagonal b).realSpectralSpread) :
    |b ⟨0, by omega⟩ - 1 / 3| ≤ 100 * Real.sqrt δ ∧
      ∑ k ∈ Finset.univ.erase ⟨0, by omega⟩, (b k) ^ 2 ≤ 300 * Real.sqrt δ := by
  change 2 / Real.sqrt 3 - δ < (r1d v b).realSpectralSpread at hsp
  set M := r1d v b
  have hs3 := sqrt_three_bounds
  have h2_gt : (15 / 13 : ℝ) < 2 / Real.sqrt 3 := by
    have := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2) (by positivity) hs3.right; linarith
  have h2_lt : 2 / Real.sqrt 3 < 22 / 19 := by
    have := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2) (by positivity) hs3.left; linarith
  have hsp_gt1 : (1 : ℝ) < M.realSpectralSpread := by linarith
  have hsp_sq : 4 / 3 - 3 * δ < M.realSpectralSpread ^ 2 := by
    have hpos : 0 < 2 / Real.sqrt 3 - δ := by linarith
    have hpow : (2 / Real.sqrt 3 - δ) ^ 2 < M.realSpectralSpread ^ 2 := by
      nlinarith only [hpos, hsp]
    have hsq := two_div_sqrt_three_sq
    nlinarith only [hpow, hsq, h2_lt, hδ0, hδ, sq_nonneg δ]
  have hsqrt_δ_le : Real.sqrt δ ≤ 1 / 44 := by
    rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith⟩
  have hsqrt_δ_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
  have hδ_eq : δ = Real.sqrt δ ^ 2 := (Real.sq_sqrt hδ0.le).symm
  have hc₀_le1 : (v ⟨0, by omega⟩) ^ 2 ≤ 1 :=
    hv ▸ Finset.single_le_sum (f := fun k ↦ (v k) ^ 2) (fun k _ ↦ sq_nonneg _) (Finset.mem_univ _)
  have hc₀_lt1 : (v ⟨0, by omega⟩) ^ 2 < 1 := lt_of_le_of_ne hc₀_le1 fun heq ↦ by
    have := rankOneSubDiag_spread_le_one_of_v0_sq_eq_one (by omega) v b hv hb hH2 heq; linarith
  let D := mkRankOneThreeData hn v b hv hb hH2
  set b₀ : ℝ := b ⟨0, by omega⟩; set b₁ : ℝ := b ⟨1, by omega⟩; set bₙ : ℝ := b ⟨n - 1, by omega⟩
  by_cases hE : D.E ≤ 0
  · have hmain : 3 * (b₀ + D.E - 1 / 3) ^ 2 + (-4 * b₀ * D.E) + 2 * (D.S - D.E ^ 2) < 3 * δ := by
      linarith only [D.hB1, hsp_sq]
    have hneg_prod : 0 ≤ -4 * b₀ * D.E := by nlinarith only [hb₀_nn, hE]
    have h1 : (b₀ + D.E - 1 / 3) ^ 2 < δ := by
      linarith only [hmain, D.hE_sq_le_S, hneg_prod]
    have h1_abs : |b₀ + D.E - 1 / 3| ≤ Real.sqrt δ := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h1.le
    have hb₀_ge : 1 / 4 ≤ b₀ := by
      have hlo := (abs_le.mp h1_abs).left
      linarith only [hlo, hE, hsqrt_δ_le]
    have hE_neg_bd : -D.E ≤ 3 * δ := by
      have h2 : -4 * b₀ * D.E < 3 * δ := by
        linarith only [hmain, D.hE_sq_le_S, sq_nonneg (b₀ + D.E - 1 / 3)]
      nlinarith only [h2, hb₀_ge, hE]
    have hb₀_abs : |b₀ - 1 / 3| ≤ 100 * Real.sqrt δ := by
      have ⟨hlo, hhi⟩ := abs_le.mp h1_abs
      rw [abs_le]
      constructor <;> nlinarith only [hlo, hhi, hE, hE_neg_bd, hδ_eq, hsqrt_δ_pos, hsqrt_δ_le]
    have hS_bd : D.S ≤ 300 * Real.sqrt δ := by
      have hS1 : 2 * (D.S - D.E ^ 2) < 3 * δ := by
        linarith only [hmain, sq_nonneg (b₀ + D.E - 1 / 3), hneg_prod]
      have hE_sq : D.E ^ 2 ≤ 9 * δ ^ 2 := by nlinarith only [hE, hE_neg_bd, hδ0]
      nlinarith only [hS1, hE_sq, hδ0, hδ, hδ_eq, hsqrt_δ_pos, hsqrt_δ_le]
    exact ⟨hb₀_abs, D.hS_ge_tail.trans hS_bd⟩
  · push Not at hE
    set μ : ℝ := D.a ⟨0, by omega⟩
    set μ₀ : ℝ := (2 / Real.sqrt 3 - 1 + b₀ + D.E) / 2
    set μ₀' : ℝ := μ₀ - δ / 2
    have hμ₀'_lt_μ : μ₀' < μ := by simp only [μ₀', μ₀, μ]; linarith [D.hsp_eq, D.ha_sum_end]
    have hb₁_le_b₀ : b₁ ≤ b₀ := hb (by simp)
    have hbₙ_le_b₁ : bₙ ≤ b₁ := hb (by simp [Fin.le_def]; omega)
    by_cases hμ₀'_le_b₁ : μ₀' ≤ b₁
    · have hd : 3 / 20 ≤ 2 * b₁ - b₀ - D.E := by
        simp only [μ₀', μ₀] at hμ₀'_le_b₁; linarith only [hμ₀'_le_b₁, h2_gt, hδ]
      have hS_bd : b₁ ^ 2 + (b₁ - D.E) ^ 2 / 2 ≤ D.S := by
        nlinarith only [D.hS_ge_quad, sq_nonneg (bₙ + (b₁ - D.E) / 2)]
      have h3a := brtu_subcase_3a_margin (s := M.realSpectralSpread) hb₁_le_b₀ hd
        (by linarith only [D.hB1, hS_bd])
      linarith only [h3a, hsp_sq, hδ]
    · push Not at hμ₀'_le_b₁
      obtain ⟨hμ_lt_b₀, hsec_eq⟩ := rankOneSubDiag_secular hn v b hb μ
        (hμ₀'_le_b₁.trans hμ₀'_lt_μ) D.ha0_le
        (lt_of_lt_of_le hE (D.hE_le_b1.trans hb₁_le_b₀)) hb₀_le D.heig_min
      have hchord := rankOneSubDiag_secular_chord hn v b hv hb μ₀' μ hμ₀'_le_b₁ hμ₀'_lt_μ.le
        hμ_lt_b₀ hsec_eq
      have hbₙ_lo : -1 ≤ bₙ := by
        have hsq : bₙ ^ 2 ≤ 1 := (Finset.single_le_sum (f := fun k ↦ (b k) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n))).trans hb_sq_le
        nlinarith only [hsq]
      have hquad := brtu_subcase_3b_stab hδ0 hδ hE D.hE_le_b1 hμ₀'_le_b₁
        (hμ₀'_lt_μ.trans hμ_lt_b₀) hb₀_le hc₀_lt1 hbₙ_lo hbₙ_le_b₁ rfl
        (by linarith only [D.hB1, D.hS_ge_quad, hsp_sq])
        (by linarith only [D.hB1R, hsp_sq]) hchord
      have hb₀_abs : |b₀ - 1 / 3| ≤ 100 * Real.sqrt δ := by
        rw [abs_le]
        constructor <;> nlinarith only [hquad, sq_nonneg D.E, hδ_eq, hsqrt_δ_pos]
      have hE_le : D.E ≤ 50 * Real.sqrt δ := by
        nlinarith only [hquad, sq_nonneg (b₀ - 1 / 3), hδ_eq, hsqrt_δ_pos]
      have hb₀_le1 : b₀ ≤ 1 := by linarith only [hb₀_le, hc₀_le1]
      have hS_bd : D.S ≤ 300 * Real.sqrt δ := by
        have hS1 : 2 * D.S < 3 * δ + 2 * D.E ^ 2 + 4 * b₀ * D.E := by
          linarith only [D.hB1, hsp_sq, sq_nonneg (b₀ + D.E - 1 / 3)]
        have hE_sq : D.E ^ 2 ≤ 2500 * δ := by linarith only [hquad, sq_nonneg (b₀ - 1 / 3)]
        nlinarith only [hS1, hE_sq, hE_le, hE, hb₀_nn, hb₀_le1, hδ_eq, hsqrt_δ_pos, hsqrt_δ_le]
      exact ⟨hb₀_abs, D.hS_ge_tail.trans hS_bd⟩

end PaperLib
