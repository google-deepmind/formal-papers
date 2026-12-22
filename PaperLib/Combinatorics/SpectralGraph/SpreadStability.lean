/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.SplitSpread

import PaperLib.Combinatorics.SpectralGraph.RankOneSpread

/-!
# Spectral Spread Stability and Extremal Eigenvector Approximation
Quantitative Frobenius stability and extremal eigenvalue/eigenvector approximation for sufficiently
large finite simple graphs whose adjacency spectral spread exceeds `(2 * n - 1) / √3`, following
the stability framework of Breen, Riasanovsky, Tait, and Urschel (2022).

## Main declarations

- `PaperLib.graphSpread_frobenius_stability`: for every `ε > 0`, every sufficiently large simple
  graph `G` on `Fin n` with `G.graphSpread > (2 * n - 1) / √3` admits a subset `T : Finset (Fin n)`
  of size within `ε * n` of `n / 3` whose complemented split indicator matrix approximates
  `G.adjMatrix ℝ` to within Frobenius error `ε * n`.
- `PaperLib.graphSpread_eigenvector_stability`: for every `ε > 0`, every sufficiently large simple
  graph `G` on `Fin n` with `G.graphSpread > (2 * n - 1) / √3` admits a subset `T : Finset (Fin n)`
  of size within `ε * n` of `n / 3` and unit top/bottom adjacency eigenvectors `u ≥ 0` and `v`
  whose eigenvalues and entries approximate those of the ideal `2/3 : 1/3` split graph to `O(ε)`.

## References

- J. Breen, A. W. N. Riasanovsky, M. Tait, and J. Urschel, *Maximum spread of graphs and bipartite
  graphs*, Communications of the American Mathematical Society **2** (2022), 417–480.
  DOI: `10.1090/cams/14`.
* Susie Lu, John Urschel, *On the Maximum Spread of Non-Negative Matrices*, arXiv:2508.05760
  (2025) (CC BY 4.0). -/

public section

open scoped Matrix

namespace PaperLib

/-! ### 1. Orthogonal Conjugation and Frobenius Stability -/

section FrobeniusStability

private lemma sqrt_three_bounds : (19 / 11 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 26 / 15 :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

private lemma realSpectralSpread_conj_orth {n : ℕ} (U A : Matrix (Fin n) (Fin n) ℝ)
    (hUtU : Uᵀ * U = 1) : (Uᵀ * A * U).realSpectralSpread = A.realSpectralSpread := by
  have hUc : U.map Complex.ofReal ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext i j
    have h0 := congrFun (congrFun hUtU i) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
      Matrix.one_apply, Complex.star_def, Complex.conj_ofReal]
    have h1 : (∑ k : Fin n, (U k i : ℂ) * (U k j : ℂ)) =
        ((∑ k : Fin n, U k i * U k j : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sum, Complex.ofReal_mul]
    rw [h1]
    by_cases hij : i = j <;>
      simpa [hij, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
        congrArg Complex.ofReal h0
  rw [Matrix.realSpectralSpread_def, Matrix.realSpectralSpread_def]
  have hm : (Uᵀ * A * U).map Complex.ofReal =
      star (U.map Complex.ofReal) * (A.map Complex.ofReal) * (U.map Complex.ofReal) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Matrix.transpose_apply, Complex.star_def, Complex.conj_ofReal,
      Complex.ofReal_sum, Complex.ofReal_mul]
  rw [hm, Matrix.spectralSpread_conj_unitary hUc]

private lemma sum_sq_sub_le_two {ι : Type*} (s : Finset ι) (f g h : ι → ℝ) :
    ∑ i ∈ s, (f i - h i) ^ 2 ≤
      2 * (∑ i ∈ s, (f i - g i) ^ 2) + 2 * (∑ i ∈ s, (g i - h i) ^ 2) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ by nlinarith only [sq_nonneg ((f i - g i) - (g i - h i))]

private lemma sum_mul_le_sqrt_mul_sqrt {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    |∑ i ∈ s, f i * g i| ≤
      Real.sqrt (∑ i ∈ s, (f i) ^ 2) * Real.sqrt (∑ i ∈ s, (g i) ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s f g
  have h1 : 0 ≤ ∑ i ∈ s, (f i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∑ i ∈ s, (g i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [← Real.sqrt_mul h1, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hcs

/-- **Quantitative Frobenius stability for high-spread graphs**: for every `ε > 0`, there exists
`N₀ ≥ 3` such that every simple graph `G` on `Fin n` (`n ≥ N₀`) with
`(2 * n - 1) / √3 < G.graphSpread` admits a vertex subset `T : Finset (Fin n)` with
`|(T.card : ℝ) - n / 3| ≤ ε * n` and Frobenius distance at most `ε * n` between `G.adjMatrix ℝ`
and the complemented split indicator `fun i j ↦ if i ∈ T ∧ j ∈ T then 0 else 1`. -/
theorem graphSpread_frobenius_stability :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ ⦃n : ℕ⦄, N₀ ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (2 * (n : ℝ) - 1) / Real.sqrt 3 < G.graphSpread →
        ∃ T : Finset (Fin n),
          |(T.card : ℝ) - (n : ℝ) / 3| ≤ ε * (n : ℝ) ∧
          ∑ i : Fin n, ∑ j : Fin n,
            (G.adjMatrix ℝ i j - if i ∈ T ∧ j ∈ T then 0 else 1) ^ 2 ≤
              ε ^ 2 * (n : ℝ) ^ 2 := by
  intro ε hε
  set τ : ℝ := min (1 / 65536 : ℝ) (ε ^ 4 / 100000)
  have hτ_pos : 0 < τ := lt_min (by norm_num) (by positivity)
  have hτ_le1 : τ ≤ 1 / 65536 := min_le_left _ _
  have hτ_le2 : τ ≤ ε ^ 4 / 100000 := min_le_right _ _
  obtain ⟨M, hM⟩ := exists_nat_gt ((300 / τ) ^ 2)
  refine ⟨max M 2000, by omega, fun {n} hn G _ hsp ↦ ?_⟩
  have hn3 : 3 ≤ n := by omega
  have hn2000 : 2000 ≤ n := le_trans (le_max_right M 2000) hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqn_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  set A : Matrix (Fin n) (Fin n) ℝ := G.adjMatrix ℝ
  set B : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun _ _ : Fin n ↦ (1 : ℝ)) - A
  have hB_symm : B.IsSymm := by
    ext i j; simp [B, A, SimpleGraph.adjMatrix_apply, SimpleGraph.adj_comm]
  have hB_01 : ∀ i j : Fin n, B i j = 0 ∨ B i j = 1 := fun i j ↦ by
    simp only [B, A, Matrix.sub_apply, Matrix.of_apply, SimpleGraph.adjMatrix_apply]
    split_ifs <;> simp
  have hB_nn : ∀ i j : Fin n, 0 ≤ B i j := fun i j ↦ by
    rcases hB_01 i j with h | h <;> simp [h]
  have hB_le1 : ∀ i j : Fin n, B i j ≤ 1 := fun i j ↦ by
    rcases hB_01 i j with h | h <;> simp [h]
  have hB_sq : ∀ i j : Fin n, (B i j) ^ 2 = B i j := fun i j ↦ by
    rcases hB_01 i j with h | h <;> simp [h]
  obtain ⟨U, β, hUtU, hdiag, hβ_anti, hU0_nn⟩ :=
    exists_nonneg_orth_eigenbasis_maxEigenvalue (by omega : 1 ≤ n) hB_symm hB_nn
  have hUUt : U * Uᵀ = 1 := mul_eq_one_comm.mp hUtU
  have hBU : B * U = U * Matrix.diagonal β := by
    calc B * U = (U * Uᵀ) * B * U := by rw [hUUt, Matrix.one_mul]
      _ = U * (Uᵀ * B * U) := by simp [Matrix.mul_assoc]
      _ = U * Matrix.diagonal β := by rw [hdiag]
  set w : Fin n → ℝ := fun k ↦ (∑ i : Fin n, U i k) / Real.sqrt n
  set b : Fin n → ℝ := fun k ↦ β k / (n : ℝ)
  have hw_sq : ∑ k : Fin n, (w k) ^ 2 = 1 := by
    have h1 : ∑ k : Fin n, (∑ i : Fin n, U i k) ^ 2 = (n : ℝ) := by
      have hmul : ∀ i j : Fin n, ∑ k : Fin n, U i k * U j k = if i = j then 1 else 0 :=
        fun i j ↦ by
          have := congrFun (congrFun hUUt i) j
          simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using this
      calc ∑ k : Fin n, (∑ i : Fin n, U i k) ^ 2
          = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, U i k * U j k := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum ..
        _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, U i k * U j k := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = ∑ i : Fin n, ∑ j : Fin n, (if i = j then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hmul i j
        _ = (n : ℝ) := by simp
    calc ∑ k : Fin n, (w k) ^ 2
        = (∑ k : Fin n, (∑ i : Fin n, U i k) ^ 2) / (Real.sqrt n ^ 2) := by
            simp only [w, div_pow, ← Finset.sum_div]
      _ = 1 := by rw [h1, hsqn_sq, div_self hn_pos.ne']
  have hb_anti : Antitone b := fun k l hkl ↦ div_le_div_of_nonneg_right (hβ_anti hkl) hn_pos.le
  have hcol0_unit : ∑ i : Fin n, (U i ⟨0, by omega⟩) ^ 2 = 1 := by
    have h0 := congrFun (congrFun hUtU ⟨0, by omega⟩) ⟨0, by omega⟩
    simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using h0
  have hβ0_eq : β ⟨0, by omega⟩ =
      ∑ i : Fin n, ∑ j : Fin n, B i j * (U i ⟨0, by omega⟩ * U j ⟨0, by omega⟩) := by
    have h0 := congrFun (congrFun hdiag ⟨0, by omega⟩) ⟨0, by omega⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply_eq,
      Finset.sum_mul] at h0
    rw [← h0, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hb0_nn : 0 ≤ b ⟨0, by omega⟩ := by
    refine div_nonneg ?_ hn_pos.le
    rw [hβ0_eq]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hB_nn i j) (mul_nonneg (hU0_nn i) (hU0_nn j))
  have hb0_le : b ⟨0, by omega⟩ ≤ (w ⟨0, by omega⟩) ^ 2 := by
    have hle : β ⟨0, by omega⟩ ≤ (∑ i : Fin n, U i ⟨0, by omega⟩) ^ 2 := by
      rw [hβ0_eq, sq, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ by
        nlinarith only [hB_le1 i j, mul_nonneg (hU0_nn i) (hU0_nn j)]
    rw [show (w ⟨0, by omega⟩) ^ 2 = (∑ i : Fin n, U i ⟨0, by omega⟩) ^ 2 / (n : ℝ) by
      simp only [w, div_pow, hsqn_sq]]
    exact div_le_div_of_nonneg_right hle hn_pos.le
  have hsum_β_sq : ∑ k : Fin n, (β k) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, (B i j) ^ 2 := by
    have h1 : (Matrix.diagonal β * Matrix.diagonal β).trace = (B * B).trace := by
      rw [← hdiag]
      calc (Uᵀ * B * U * (Uᵀ * B * U)).trace
          = (Uᵀ * B * (U * Uᵀ) * B * U).trace := by simp [Matrix.mul_assoc]
        _ = (Uᵀ * ((B * B) * U)).trace := by rw [hUUt]; simp [Matrix.mul_assoc]
        _ = ((B * B) * (U * Uᵀ)).trace := by
              rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
        _ = (B * B).trace := by rw [hUUt, Matrix.mul_one]
    have hlhs : (Matrix.diagonal β * Matrix.diagonal β).trace = ∑ k : Fin n, (β k) ^ 2 := by
      simp [Matrix.trace, Matrix.diagonal_mul_diagonal, sq]
    have hrhs : (B * B).trace = ∑ i : Fin n, ∑ j : Fin n, (B i j) ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hB_symm.apply j i, sq]
    linarith only [h1, hlhs, hrhs]
  have hsum_wβ : ∑ k : Fin n, (w k) ^ 2 * β k =
      (∑ i : Fin n, ∑ j : Fin n, B i j) / (n : ℝ) := by
    have hB_eq : B = U * Matrix.diagonal β * Uᵀ := by
      calc B = U * (Uᵀ * B * U) * Uᵀ := by
              simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U Uᵀ, hUUt, Matrix.one_mul,
                Matrix.mul_one]
        _ = U * Matrix.diagonal β * Uᵀ := by rw [hdiag]
    have hsumB : ∑ i : Fin n, ∑ j : Fin n, B i j =
        ∑ k : Fin n, (∑ i : Fin n, U i k) ^ 2 * β k := by
      have hentry : ∀ i j : Fin n, B i j = ∑ k : Fin n, U i k * β k * U j k := fun i j ↦ by
        conv_lhs => rw [hB_eq]
        simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
      calc ∑ i : Fin n, ∑ j : Fin n, B i j
          = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, U i k * β k * U j k :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hentry i j
        _ = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, U i k * β k * U j k :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, U i k * β k * U j k := Finset.sum_comm
        _ = ∑ k : Fin n, (∑ i : Fin n, U i k) ^ 2 * β k := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [sq, Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsumB, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [w, div_pow, hsqn_sq]; ring
  have hH2_eq : ∑ k : Fin n, (b k) ^ 2 = ∑ k : Fin n, (w k) ^ 2 * b k := by
    have h1 : ∑ k : Fin n, (b k) ^ 2 = (∑ i : Fin n, ∑ j : Fin n, B i j) / (n : ℝ) ^ 2 := by
      calc ∑ k : Fin n, (b k) ^ 2
          = (∑ k : Fin n, (β k) ^ 2) / (n : ℝ) ^ 2 := by simp only [b, div_pow, Finset.sum_div]
        _ = (∑ i : Fin n, ∑ j : Fin n, B i j) / (n : ℝ) ^ 2 := by
              rw [hsum_β_sq]; congr 1
              exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hB_sq i j
    have h2 : ∑ k : Fin n, (w k) ^ 2 * b k = (∑ k : Fin n, (w k) ^ 2 * β k) / (n : ℝ) := by
      simp only [b, mul_div_assoc, Finset.sum_div]
    rw [h1, h2, hsum_wβ, div_div, sq]
  have hb_sq_le1 : ∑ k : Fin n, (b k) ^ 2 ≤ 1 := by
    have hsum_le : ∑ i : Fin n, ∑ j : Fin n, B i j ≤ (n : ℝ) ^ 2 := by
      calc ∑ i : Fin n, ∑ j : Fin n, B i j
          ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hB_le1 i j
        _ = (n : ℝ) ^ 2 := by simp [sq]
    have h1 : ∑ k : Fin n, (b k) ^ 2 = (∑ i : Fin n, ∑ j : Fin n, B i j) / (n : ℝ) ^ 2 := by
      rw [hH2_eq]
      calc ∑ k : Fin n, (w k) ^ 2 * b k
          = (∑ k : Fin n, (w k) ^ 2 * β k) / (n : ℝ) := by
              simp only [b, mul_div_assoc, Finset.sum_div]
        _ = (∑ i : Fin n, ∑ j : Fin n, B i j) / (n : ℝ) ^ 2 := by rw [hsum_wβ, div_div, sq]
    rw [h1, div_le_one (sq_pos_of_pos hn_pos)]; exact hsum_le
  set r1 : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun k l ↦ w k * w l) - Matrix.diagonal b
  have hconj : Uᵀ * A * U = (n : ℝ) • r1 := by
    have hA_eq : A = Matrix.of (fun _ _ : Fin n ↦ (1 : ℝ)) - B := by
      ext i j; simp [B]
    rw [hA_eq, Matrix.mul_sub, Matrix.sub_mul, hdiag]
    ext k l
    simp only [r1, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.diagonal_apply, Matrix.mul_apply, Matrix.transpose_apply]
    have hJ : ∑ x : Fin n, (∑ i : Fin n, U i k * (1 : ℝ)) * U x l =
        (n : ℝ) * (w k * w l) := by
      simp only [mul_one, ← Finset.mul_sum, w]
      rw [div_mul_div_comm, ← sq, hsqn_sq, mul_div_cancel₀ _ hn_pos.ne']
    rw [hJ, mul_sub]
    split_ifs <;> simp [b, mul_div_cancel₀ _ hn_pos.ne']
  have hsp_r1 : 2 / Real.sqrt 3 - 1 / (n : ℝ) < r1.realSpectralSpread := by
    have hsp_eq : G.graphSpread = (n : ℝ) * r1.realSpectralSpread := by
      rw [SimpleGraph.graphSpread_def, ← realSpectralSpread_conj_orth U A hUtU, hconj,
        Matrix.realSpectralSpread_smul, abs_of_pos hn_pos]
    rw [hsp_eq] at hsp
    have hs3 : (1 : ℝ) < Real.sqrt 3 := by linarith only [sqrt_three_bounds.left]
    have h1 : (2 * (n : ℝ) - 1) / Real.sqrt 3 = (n : ℝ) * (2 / Real.sqrt 3 - 1 / ((n : ℝ) *
        Real.sqrt 3)) := by field_simp
    have h2 : 1 / ((n : ℝ) * Real.sqrt 3) < 1 / (n : ℝ) := by
      rw [one_div_lt_one_div (by positivity) hn_pos]; nlinarith only [hs3, hn_pos]
    nlinarith only [hsp, h1, h2, hn_pos]
  have hstab := rankOneSubDiag_spread_stability hn3 w b hw_sq hb_anti hb0_nn hb0_le hH2_eq.le
    hb_sq_le1 (δ := 1 / (n : ℝ)) (by positivity)
    (by gcongr; exact_mod_cast hn2000) hsp_r1
  set η : ℝ := 300 / Real.sqrt n
  have hη_pos : 0 < η := by positivity
  have hη_le_τ : η ≤ τ := by
    have hM_le : ((300 / τ) ^ 2) < (n : ℝ) := lt_of_lt_of_le hM (by
      exact_mod_cast le_trans (le_max_left M 2000) hn)
    have hsq_gt : 300 / τ < Real.sqrt n := by
      rw [Real.lt_sqrt (by positivity)]; exact hM_le
    rw [show η = 300 / Real.sqrt n from rfl, div_le_iff₀ hsqn_pos]
    have := (div_lt_iff₀ hτ_pos).mp hsq_gt
    linarith only [this]
  have hη_le1 : η ≤ 1 / 65536 := hη_le_τ.trans hτ_le1
  have hsqrtη_le : Real.sqrt η ≤ 1 / 256 := by
    rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith only [hη_le1]⟩
  have hsqrtη_pos : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη_pos
  have hη_eq_sq : η = Real.sqrt η ^ 2 := (Real.sq_sqrt hη_pos.le).symm
  have hsq_inv : Real.sqrt (1 / (n : ℝ)) = 1 / Real.sqrt n := by
    rw [one_div, Real.sqrt_inv, one_div]
  have hb0_close : |b ⟨0, by omega⟩ - 1 / 3| ≤ η / 3 := by
    have h1 := hstab.left; rw [hsq_inv] at h1
    have h2 : (100 : ℝ) * (1 / Real.sqrt n) = η / 3 := by simp only [η]; ring
    linarith only [h1, h2]
  have htail_le : ∑ k ∈ Finset.univ.erase ⟨0, by omega⟩, (b k) ^ 2 ≤ η := by
    have h1 := hstab.right; rw [hsq_inv] at h1
    simpa only [η, mul_one_div] using h1
  have hb0_ge : (1 / 4 : ℝ) ≤ b ⟨0, by omega⟩ := by
    have := (abs_le.mp hb0_close).left; linarith only [this, hη_le1]
  have hb0_pos : 0 < b ⟨0, by omega⟩ := by linarith only [hb0_ge]
  have hw0_gap : (w ⟨0, by omega⟩) ^ 2 - b ⟨0, by omega⟩ ≤ 8 * Real.sqrt η := by
    have hdiff : ((w ⟨0, by omega⟩) ^ 2 - b ⟨0, by omega⟩) * b ⟨0, by omega⟩ =
        (∑ k ∈ Finset.univ.erase ⟨0, by omega⟩, (b k) ^ 2) -
          ∑ k ∈ Finset.univ.erase ⟨0, by omega⟩, (w k) ^ 2 * b k := by
      have h1 := Finset.add_sum_erase Finset.univ (fun k ↦ (b k) ^ 2)
        (Finset.mem_univ (⟨0, by omega⟩ : Fin n))
      have h2 := Finset.add_sum_erase Finset.univ (fun k ↦ (w k) ^ 2 * b k)
        (Finset.mem_univ (⟨0, by omega⟩ : Fin n))
      linarith only [hH2_eq, h1, h2]
    have htail_wb : |∑ k ∈ Finset.univ.erase ⟨0, by omega⟩, (w k) ^ 2 * b k| ≤ Real.sqrt η := by
      calc |∑ k ∈ Finset.univ.erase ⟨0, by omega⟩, (w k) ^ 2 * b k|
          ≤ ∑ k ∈ Finset.univ.erase ⟨0, by omega⟩, |(w k) ^ 2 * b k| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.univ.erase ⟨0, by omega⟩, (w k) ^ 2 * Real.sqrt η := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
              have hbk_sq : (b k) ^ 2 ≤ η := (Finset.single_le_sum (f := fun j ↦ (b j) ^ 2)
                (fun _ _ ↦ sq_nonneg _) hk).trans htail_le
              have hbk_abs : |b k| ≤ Real.sqrt η := by
                rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hbk_sq
              exact mul_le_mul_of_nonneg_left hbk_abs (sq_nonneg _)
        _ = (∑ k ∈ Finset.univ.erase ⟨0, by omega⟩, (w k) ^ 2) * Real.sqrt η := by
              rw [← Finset.sum_mul]
        _ ≤ 1 * Real.sqrt η := by
              have hle1 : ∑ k ∈ Finset.univ.erase ⟨0, by omega⟩, (w k) ^ 2 ≤ 1 :=
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                  fun _ _ _ ↦ sq_nonneg _).trans hw_sq.le
              exact mul_le_mul_of_nonneg_right hle1 hsqrtη_pos.le
        _ = Real.sqrt η := one_mul _
    have hlo := (abs_le.mp htail_wb).left
    nlinarith only [hdiff, htail_le, hlo, hb0_ge, hη_eq_sq, hsqrtη_pos, hsqrtη_le]
  set β0 : ℝ := β ⟨0, by omega⟩
  have hβ0_eq_nb : β0 = (n : ℝ) * b ⟨0, by omega⟩ := by
    simp only [β0, b]; rw [mul_div_cancel₀ _ hn_pos.ne']
  have hβ0_pos : 0 < β0 := by rw [hβ0_eq_nb]; positivity
  set y : Fin n → ℝ := fun i ↦ U i ⟨0, by omega⟩
  set z : Fin n → ℝ := fun i ↦ Real.sqrt β0 * y i
  have hz_nn : ∀ i : Fin n, 0 ≤ z i := fun i ↦ mul_nonneg (Real.sqrt_nonneg _) (hU0_nn i)
  have hw0_nn : 0 ≤ w ⟨0, by omega⟩ := div_nonneg (Finset.sum_nonneg fun i _ ↦ hU0_nn i) hsqn_pos.le
  set M₀ : ℝ := w ⟨0, by omega⟩ / Real.sqrt (b ⟨0, by omega⟩)
  have hM₀_ge1 : 1 ≤ M₀ := by
    rw [show M₀ = w ⟨0, by omega⟩ / Real.sqrt (b ⟨0, by omega⟩) from rfl,
      one_le_div (Real.sqrt_pos.mpr hb0_pos)]
    have := Real.sqrt_le_sqrt hb0_le
    rwa [Real.sqrt_sq hw0_nn] at this
  have hM₀_le : M₀ - 1 ≤ 32 * Real.sqrt η := by
    have hsq : M₀ ^ 2 - 1 = ((w ⟨0, by omega⟩) ^ 2 - b ⟨0, by omega⟩) / b ⟨0, by omega⟩ := by
      simp only [M₀, div_pow, Real.sq_sqrt hb0_pos.le]
      field_simp [hb0_pos.ne']
    have h1 : M₀ ^ 2 - 1 ≤ 32 * Real.sqrt η := by
      rw [hsq, div_le_iff₀ hb0_pos]; nlinarith only [hw0_gap, hb0_ge, hsqrtη_pos]
    nlinarith only [h1, hM₀_ge1]
  have hz_le_M₀ : ∀ i : Fin n, z i ≤ M₀ := fun i ↦ by
    have hBy : (B *ᵥ y) i = β0 * y i := by
      have h0 := congrFun (congrFun hBU i) ⟨0, by omega⟩
      rw [Matrix.mul_diagonal] at h0
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, y, β0, mul_comm] using h0
    have hrow_le : β0 * y i ≤ ∑ j : Fin n, y j := by
      rw [← hBy]; simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_le_sum fun j _ ↦ by nlinarith only [hB_le1 i j, hU0_nn j]
    have hsum_y : ∑ j : Fin n, y j = Real.sqrt n * w ⟨0, by omega⟩ := by
      simp only [w, y]; rw [mul_div_cancel₀ _ hsqn_pos.ne']
    have hsq_β0 : Real.sqrt β0 = Real.sqrt n * Real.sqrt (b ⟨0, by omega⟩) := by
      rw [hβ0_eq_nb, Real.sqrt_mul hn_pos.le]
    have hsq_β0_pos : 0 < Real.sqrt β0 := Real.sqrt_pos.mpr hβ0_pos
    have h1 : Real.sqrt β0 * z i ≤ Real.sqrt β0 * M₀ := by
      calc Real.sqrt β0 * z i = β0 * y i := by
              simp only [z, ← mul_assoc, ← sq, Real.sq_sqrt hβ0_pos.le]
        _ ≤ Real.sqrt n * w ⟨0, by omega⟩ := hsum_y ▸ hrow_le
        _ = Real.sqrt β0 * M₀ := by
              rw [hsq_β0]; simp only [M₀]
              field_simp [(Real.sqrt_pos.mpr hb0_pos).ne']
    exact le_of_mul_le_mul_left h1 hsq_β0_pos
  have hz_sq_sum : ∑ i : Fin n, (z i) ^ 2 = (n : ℝ) * b ⟨0, by omega⟩ := by
    calc ∑ i : Fin n, (z i) ^ 2 = β0 * ∑ i : Fin n, (y i) ^ 2 := by
            simp only [z, mul_pow, Real.sq_sqrt hβ0_pos.le, ← Finset.mul_sum]
      _ = β0 := by rw [show ∑ i : Fin n, (y i) ^ 2 = 1 from hcol0_unit, mul_one]
      _ = (n : ℝ) * b ⟨0, by omega⟩ := hβ0_eq_nb
  have hM₀_sum_z : M₀ * ∑ i : Fin n, z i = (n : ℝ) * (w ⟨0, by omega⟩) ^ 2 := by
    have hsum_z : ∑ i : Fin n, z i =
        (n : ℝ) * Real.sqrt (b ⟨0, by omega⟩) * w ⟨0, by omega⟩ := by
      calc ∑ i : Fin n, z i = Real.sqrt β0 * ∑ i : Fin n, y i := by
              simp only [z, ← Finset.mul_sum]
        _ = (Real.sqrt n * Real.sqrt (b ⟨0, by omega⟩)) * (Real.sqrt n * w ⟨0, by omega⟩) := by
              rw [hβ0_eq_nb, Real.sqrt_mul hn_pos.le]
              simp only [w, y, mul_div_cancel₀ _ hsqn_pos.ne']
        _ = (n : ℝ) * Real.sqrt (b ⟨0, by omega⟩) * w ⟨0, by omega⟩ := by
              have : Real.sqrt n * Real.sqrt n = (n : ℝ) := by rw [← sq, hsqn_sq]
              linear_combination Real.sqrt (b ⟨0, by omega⟩) * w ⟨0, by omega⟩ * this
    rw [hsum_z]; simp only [M₀]
    field_simp [(Real.sqrt_pos.mpr hb0_pos).ne']
  set T : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ M₀ / 2 ≤ z i
  set χ : Fin n → ℝ := fun i ↦ if i ∈ T then 1 else 0
  have hz_chi_sq : ∑ i : Fin n, (z i - χ i) ^ 2 ≤ 25 * Real.sqrt η * (n : ℝ) := by
    have hstep1 : ∑ i : Fin n, (z i - M₀ * χ i) ^ 2 ≤ 8 * Real.sqrt η * (n : ℝ) := by
      calc ∑ i : Fin n, (z i - M₀ * χ i) ^ 2
          ≤ ∑ i : Fin n, z i * (M₀ - z i) := Finset.sum_le_sum fun i _ ↦ by
              by_cases hi : i ∈ T
              · have hge : M₀ / 2 ≤ z i := (Finset.mem_filter.mp hi).right
                simp only [χ, hi, ite_true, mul_one]
                nlinarith only [hge, hz_le_M₀ i]
              · have hlt : z i < M₀ / 2 := not_le.mp (by simpa [T] using hi)
                simp only [χ, hi, ite_false, mul_zero, sub_zero]
                nlinarith only [hlt, hz_nn i]
        _ = M₀ * (∑ i : Fin n, z i) - ∑ i : Fin n, (z i) ^ 2 := by
              simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sq]
              ring
        _ = ((w ⟨0, by omega⟩) ^ 2 - b ⟨0, by omega⟩) * (n : ℝ) := by
              rw [hM₀_sum_z, hz_sq_sum]; ring
        _ ≤ 8 * Real.sqrt η * (n : ℝ) := mul_le_mul_of_nonneg_right hw0_gap hn_pos.le
    have hstep2 : ∑ i : Fin n, (M₀ * χ i - χ i) ^ 2 ≤ (32 * Real.sqrt η) ^ 2 * (n : ℝ) := by
      calc ∑ i : Fin n, (M₀ * χ i - χ i) ^ 2
          ≤ ∑ _i : Fin n, (32 * Real.sqrt η) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              by_cases hi : i ∈ T <;> simp only [χ, hi, ite_true, ite_false, mul_one, mul_zero,
                sub_zero]
              · nlinarith only [hM₀_ge1, hM₀_le, hsqrtη_pos]
              · nlinarith only [sq_nonneg (32 * Real.sqrt η)]
        _ = (32 * Real.sqrt η) ^ 2 * (n : ℝ) := by simp [mul_comm]
    have hstep2' : ∑ i : Fin n, (M₀ * χ i - χ i) ^ 2 ≤ 4 * Real.sqrt η * (n : ℝ) := by
      have hcoef : (32 * Real.sqrt η) ^ 2 ≤ 4 * Real.sqrt η := by
        nlinarith only [hsqrtη_pos, hsqrtη_le]
      nlinarith only [hstep2, hcoef, hn_pos]
    have htri := sum_sq_sub_le_two Finset.univ z (fun i ↦ M₀ * χ i) χ
    nlinarith only [htri, hstep1, hstep2', hsqrtη_pos, hn_pos]
  have hT_card : |(T.card : ℝ) - (n : ℝ) / 3| ≤ ε * (n : ℝ) := by
    have hchi_sq_sum : ∑ i : Fin n, (χ i) ^ 2 = (T.card : ℝ) := by
      simp [χ]
    have hdiff_eq : (T.card : ℝ) - (n : ℝ) * b ⟨0, by omega⟩ =
        ∑ i : Fin n, (χ i - z i) * (χ i + z i) := by
      rw [← hchi_sq_sum, ← hz_sq_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hsum_add_sq : ∑ i : Fin n, (χ i + z i) ^ 2 ≤ 9 * (n : ℝ) := by
      calc ∑ i : Fin n, (χ i + z i) ^ 2
          ≤ ∑ _i : Fin n, (9 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
              have hchi_le : 0 ≤ χ i ∧ χ i ≤ 1 := by
                by_cases hi : i ∈ T <;> simp [χ, hi]
              have hM₀_le2 : M₀ ≤ 2 := by linarith only [hM₀_le, hsqrtη_le]
              nlinarith only [hchi_le.left, hchi_le.right, hz_nn i, hz_le_M₀ i, hM₀_le2]
        _ = 9 * (n : ℝ) := by simp [mul_comm]
    have hcs := sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ χ i - z i) (fun i ↦ χ i + z i)
    rw [← hdiff_eq] at hcs
    have hsq1 : ∑ i : Fin n, (χ i - z i) ^ 2 ≤ 25 * Real.sqrt η * (n : ℝ) := by
      calc ∑ i : Fin n, (χ i - z i) ^ 2
          = ∑ i : Fin n, (z i - χ i) ^ 2 := Finset.sum_congr rfl fun i _ ↦ by ring
        _ ≤ 25 * Real.sqrt η * (n : ℝ) := hz_chi_sq
    have hprod_le : Real.sqrt (∑ i : Fin n, (χ i - z i) ^ 2) *
        Real.sqrt (∑ i : Fin n, (χ i + z i) ^ 2) ≤
        15 * Real.sqrt (Real.sqrt η) * (n : ℝ) := by
      have ha := Real.sqrt_le_sqrt hsq1
      have hb := Real.sqrt_le_sqrt hsum_add_sq
      have h1 : Real.sqrt (25 * Real.sqrt η * (n : ℝ)) =
          5 * Real.sqrt (Real.sqrt η) * Real.sqrt n := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
          show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have h2 : Real.sqrt (9 * (n : ℝ)) = 3 * Real.sqrt n := by
        rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      calc Real.sqrt (∑ i : Fin n, (χ i - z i) ^ 2) * Real.sqrt (∑ i : Fin n, (χ i + z i) ^ 2)
          ≤ Real.sqrt (25 * Real.sqrt η * (n : ℝ)) * Real.sqrt (9 * (n : ℝ)) :=
              mul_le_mul ha hb (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = 15 * Real.sqrt (Real.sqrt η) * (Real.sqrt n ^ 2) := by rw [h1, h2]; ring
        _ = 15 * Real.sqrt (Real.sqrt η) * (n : ℝ) := by rw [hsqn_sq]
    have hT_nb : |(T.card : ℝ) - (n : ℝ) * b ⟨0, by omega⟩| ≤
        15 * Real.sqrt (Real.sqrt η) * (n : ℝ) := hcs.trans hprod_le
    have hη4_le : 16 * Real.sqrt (Real.sqrt η) ≤ ε := by
      have hpow : (16 * Real.sqrt (Real.sqrt η)) ^ 4 ≤ ε ^ 4 := by
        have hsq4 : (Real.sqrt (Real.sqrt η)) ^ 4 = η := by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hsqrtη_pos.le,
            Real.sq_sqrt hη_pos.le]
        have h16 : (16 : ℝ) ^ 4 = 65536 := by norm_num
        rw [mul_pow, hsq4, h16]
        linarith only [hη_le_τ, hτ_le2, hη_pos]
      have hle2 : (16 * Real.sqrt (Real.sqrt η)) ^ 2 ≤ ε ^ 2 := by
        nlinarith only [hpow, sq_nonneg (16 * Real.sqrt (Real.sqrt η)), sq_nonneg ε]
      nlinarith only [hle2, hε, Real.sqrt_nonneg (Real.sqrt η)]
    have hη_le_η4 : η ≤ Real.sqrt (Real.sqrt η) := by
      have h1 : Real.sqrt η ≤ 1 := by linarith only [hsqrtη_le]
      have h3 : Real.sqrt η ≤ Real.sqrt (Real.sqrt η) := by
        calc Real.sqrt η = Real.sqrt (Real.sqrt η ^ 2) := (Real.sqrt_sq hsqrtη_pos.le).symm
          _ ≤ Real.sqrt (Real.sqrt η) := Real.sqrt_le_sqrt (by nlinarith only [hsqrtη_pos, h1])
      nlinarith only [h3, hη_eq_sq, hsqrtη_pos, h1]
    have htri_abs : |(T.card : ℝ) - (n : ℝ) / 3| ≤
        |(T.card : ℝ) - (n : ℝ) * b ⟨0, by omega⟩| +
          (n : ℝ) * |b ⟨0, by omega⟩ - 1 / 3| := by
      have heq : (T.card : ℝ) - (n : ℝ) / 3 =
          ((T.card : ℝ) - (n : ℝ) * b ⟨0, by omega⟩) + (n : ℝ) * (b ⟨0, by omega⟩ - 1 / 3) := by
        ring
      rw [heq]
      calc _ ≤ |(T.card : ℝ) - (n : ℝ) * b ⟨0, by omega⟩| +
              |(n : ℝ) * (b ⟨0, by omega⟩ - 1 / 3)| := abs_add_le _ _
        _ = _ := by rw [abs_mul, abs_of_pos hn_pos]
    have hterm2 : (n : ℝ) * |b ⟨0, by omega⟩ - 1 / 3| ≤
        Real.sqrt (Real.sqrt η) * (n : ℝ) := by
      nlinarith only [hb0_close, hη_le_η4, hη_pos, hn_pos]
    nlinarith only [htri_abs, hT_nb, hterm2, hη4_le, hn_pos]
  have hfrob : ∑ i : Fin n, ∑ j : Fin n,
      (A i j - if i ∈ T ∧ j ∈ T then 0 else 1) ^ 2 ≤ ε ^ 2 * (n : ℝ) ^ 2 := by
    have hrew : ∀ i j : Fin n,
        (A i j - if i ∈ T ∧ j ∈ T then 0 else 1) ^ 2 = (B i j - χ i * χ j) ^ 2 := fun i j ↦ by
      have hAB : A i j = 1 - B i j := by simp [B]
      rw [hAB]; by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;> simp [χ, hi, hj]; ring
    simp_rw [hrew]
    have hstep1 : ∑ i : Fin n, ∑ j : Fin n, (B i j - z i * z j) ^ 2 ≤ η * (n : ℝ) ^ 2 := by
      have hquad : ∑ i : Fin n, ∑ j : Fin n, B i j * (z i * z j) = β0 ^ 2 := by
        calc ∑ i : Fin n, ∑ j : Fin n, B i j * (z i * z j)
            = β0 * ∑ i : Fin n, ∑ j : Fin n, B i j * (y i * y j) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
                simp only [z]
                have hsq := Real.sq_sqrt hβ0_pos.le
                linear_combination B i j * y i * y j * hsq
          _ = β0 ^ 2 := by rw [← hβ0_eq, sq]
      have hzz : ∑ i : Fin n, ∑ j : Fin n, (z i * z j) ^ 2 = β0 ^ 2 := by
        calc ∑ i : Fin n, ∑ j : Fin n, (z i * z j) ^ 2
            = (∑ i : Fin n, (z i) ^ 2) ^ 2 := by
                rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = β0 ^ 2 := by rw [hz_sq_sum, hβ0_eq_nb]
      have hexp : ∑ i : Fin n, ∑ j : Fin n, (B i j - z i * z j) ^ 2 =
          (∑ k : Fin n, (β k) ^ 2) - β0 ^ 2 := by
        calc ∑ i : Fin n, ∑ j : Fin n, (B i j - z i * z j) ^ 2
            = (∑ i : Fin n, ∑ j : Fin n, (B i j) ^ 2) -
                2 * (∑ i : Fin n, ∑ j : Fin n, B i j * (z i * z j)) +
                  ∑ i : Fin n, ∑ j : Fin n, (z i * z j) ^ 2 := by
                simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
                  Finset.mul_sum]; congr 2
                exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          _ = (∑ k : Fin n, (β k) ^ 2) - β0 ^ 2 := by rw [hsum_β_sq, hquad, hzz]; ring
      have htail_β : (∑ k : Fin n, (β k) ^ 2) - β0 ^ 2 =
          (n : ℝ) ^ 2 * ∑ k ∈ Finset.univ.erase ⟨0, by omega⟩, (b k) ^ 2 := by
        have h1 := Finset.add_sum_erase Finset.univ (fun k ↦ (β k) ^ 2)
          (Finset.mem_univ (⟨0, by omega⟩ : Fin n))
        rw [show (∑ k : Fin n, (β k) ^ 2) - β0 ^ 2 =
            ∑ k ∈ Finset.univ.erase ⟨0, by omega⟩, (β k) ^ 2 by linarith only [h1],
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [b, div_pow]; field_simp [hn_pos.ne']
      rw [hexp, htail_β]
      nlinarith only [htail_le, sq_nonneg (n : ℝ)]
    have hstep2 : ∑ i : Fin n, ∑ j : Fin n, (z i * z j - χ i * χ j) ^ 2 ≤
        100 * Real.sqrt η * (n : ℝ) ^ 2 := by
      have hpt : ∀ i j : Fin n, (z i * z j - χ i * χ j) ^ 2 ≤
          2 * (z i - χ i) ^ 2 * (z j) ^ 2 + 2 * (χ i) ^ 2 * (z j - χ j) ^ 2 := fun i j ↦ by
        have hid : z i * z j - χ i * χ j = (z i - χ i) * z j + χ i * (z j - χ j) := by ring
        rw [hid]
        nlinarith only [sq_nonneg ((z i - χ i) * z j - χ i * (z j - χ j))]
      have hsum_chi : ∑ i : Fin n, (χ i) ^ 2 ≤ (n : ℝ) := by
        calc ∑ i : Fin n, (χ i) ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ ↦ by by_cases hi : i ∈ T <;> simp [χ, hi]
          _ = (n : ℝ) := by simp
      have hz_sq_le : ∑ j : Fin n, (z j) ^ 2 ≤ (n : ℝ) := by
        rw [hz_sq_sum]
        have hb0_le1 : b ⟨0, by omega⟩ ≤ 1 := by
          have := (abs_le.mp hb0_close).right; linarith only [this, hη_le1]
        nlinarith only [hb0_le1, hn_pos]
      calc ∑ i : Fin n, ∑ j : Fin n, (z i * z j - χ i * χ j) ^ 2
          ≤ ∑ i : Fin n, ∑ j : Fin n,
              (2 * (z i - χ i) ^ 2 * (z j) ^ 2 + 2 * (χ i) ^ 2 * (z j - χ j) ^ 2) :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpt i j
        _ = 2 * (∑ i : Fin n, (z i - χ i) ^ 2) * (∑ j : Fin n, (z j) ^ 2) +
              2 * (∑ i : Fin n, (χ i) ^ 2) * (∑ j : Fin n, (z j - χ j) ^ 2) := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        _ ≤ 2 * (25 * Real.sqrt η * (n : ℝ)) * (n : ℝ) +
              2 * (n : ℝ) * (25 * Real.sqrt η * (n : ℝ)) := by
              have hnn1 : 0 ≤ ∑ i : Fin n, (z i - χ i) ^ 2 :=
                Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
              have hnn2 : 0 ≤ ∑ i : Fin n, (χ i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
              have hnn3 : 0 ≤ ∑ j : Fin n, (z j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
              nlinarith only [hz_chi_sq, hz_sq_le, hsum_chi, hnn1, hnn2, hnn3, hsqrtη_pos, hn_pos]
        _ = 100 * Real.sqrt η * (n : ℝ) ^ 2 := by ring
    have htri : ∑ i : Fin n, ∑ j : Fin n, (B i j - χ i * χ j) ^ 2 ≤
        2 * (∑ i : Fin n, ∑ j : Fin n, (B i j - z i * z j) ^ 2) +
          2 * (∑ i : Fin n, ∑ j : Fin n, (z i * z j - χ i * χ j) ^ 2) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
        nlinarith only [sq_nonneg ((B i j - z i * z j) - (z i * z j - χ i * χ j))]
    have h202 : 202 * Real.sqrt η ≤ ε ^ 2 := by
      have hsq : (202 * Real.sqrt η) ^ 2 ≤ (ε ^ 2) ^ 2 := by
        have h202_sq : (202 : ℝ) ^ 2 = 40804 := by norm_num
        have hε4 : (ε ^ 2) ^ 2 = ε ^ 4 := by ring
        rw [mul_pow, Real.sq_sqrt hη_pos.le, h202_sq, hε4]
        linarith only [hη_le_τ, hτ_le2, hη_pos]
      nlinarith only [hsq, hsqrtη_pos, sq_nonneg ε]
    have hη_le_sq : η ≤ Real.sqrt η := by nlinarith only [hη_eq_sq, hsqrtη_pos, hsqrtη_le]
    have hsum_le : ∑ i : Fin n, ∑ j : Fin n, (B i j - χ i * χ j) ^ 2 ≤
        202 * Real.sqrt η * (n : ℝ) ^ 2 := by
      nlinarith only [htri, hstep1, hstep2, hη_le_sq, sq_nonneg (n : ℝ)]
    exact hsum_le.trans (mul_le_mul_of_nonneg_right h202 (sq_nonneg (n : ℝ)))
  exact ⟨T, hT_card, hfrob⟩

end FrobeniusStability

/-! ### 2. Ideal Split Constants and Extremal Eigenvector Approximation -/

section EigenvectorApprox

private noncomputable def lpIdeal : ℝ := (1 + Real.sqrt 3) / 3
private noncomputable def lmIdeal : ℝ := (Real.sqrt 3 - 1) / 3
private noncomputable def c1Ideal : ℝ := Real.sqrt ((3 + Real.sqrt 3) / 4)
private noncomputable def c2Ideal : ℝ := Real.sqrt ((3 - Real.sqrt 3) / 4)
private noncomputable def c3Ideal : ℝ := Real.sqrt ((3 - Real.sqrt 3) / 2)
private noncomputable def c4Ideal : ℝ := Real.sqrt ((3 + Real.sqrt 3) / 2)

private lemma c1Ideal_sq : c1Ideal ^ 2 = (3 + Real.sqrt 3) / 4 :=
  Real.sq_sqrt (by linarith only [sqrt_three_bounds.left])

private lemma c2Ideal_sq : c2Ideal ^ 2 = (3 - Real.sqrt 3) / 4 :=
  Real.sq_sqrt (by linarith only [sqrt_three_bounds.right])

private lemma c3Ideal_sq : c3Ideal ^ 2 = (3 - Real.sqrt 3) / 2 :=
  Real.sq_sqrt (by linarith only [sqrt_three_bounds.right])

private lemma c4Ideal_sq : c4Ideal ^ 2 = (3 + Real.sqrt 3) / 2 :=
  Real.sq_sqrt (by linarith only [sqrt_three_bounds.left])

private lemma c1Ideal_pos : 0 < c1Ideal :=
  Real.sqrt_pos.mpr (by linarith only [sqrt_three_bounds.left])

private lemma c2Ideal_pos : 0 < c2Ideal :=
  Real.sqrt_pos.mpr (by linarith only [sqrt_three_bounds.right])

private lemma c3Ideal_pos : 0 < c3Ideal :=
  Real.sqrt_pos.mpr (by linarith only [sqrt_three_bounds.right])

private lemma c4Ideal_pos : 0 < c4Ideal :=
  Real.sqrt_pos.mpr (by linarith only [sqrt_three_bounds.left])

private lemma ideal_bounds :
    (9 / 10 : ℝ) < lpIdeal ∧ lpIdeal < 1 ∧
    (1 / 5 : ℝ) < lmIdeal ∧ lmIdeal < 3 / 10 ∧
    (1 : ℝ) < c1Ideal ∧ c1Ideal < 6 / 5 ∧
    (1 / 2 : ℝ) < c2Ideal ∧ c2Ideal < 3 / 5 ∧
    (7 / 10 : ℝ) < c3Ideal ∧ c3Ideal < 9 / 10 ∧
    (3 / 2 : ℝ) < c4Ideal ∧ c4Ideal < 8 / 5 := by
  have ⟨hlo, hhi⟩ := sqrt_three_bounds
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [lpIdeal]; linarith
  · simp only [lpIdeal]; linarith
  · simp only [lmIdeal]; linarith
  · simp only [lmIdeal]; linarith
  · nlinarith only [c1Ideal_sq, c1Ideal_pos, hlo]
  · nlinarith only [c1Ideal_sq, c1Ideal_pos, hhi]
  · nlinarith only [c2Ideal_sq, c2Ideal_pos, hhi]
  · nlinarith only [c2Ideal_sq, c2Ideal_pos, hlo]
  · nlinarith only [c3Ideal_sq, c3Ideal_pos, hhi]
  · nlinarith only [c3Ideal_sq, c3Ideal_pos, hlo]
  · nlinarith only [c4Ideal_sq, c4Ideal_pos, hlo]
  · nlinarith only [c4Ideal_sq, c4Ideal_pos, hhi]

private structure EigApproxData {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ε : ℝ) where
  T : Finset (Fin n)
  hT_card : |(T.card : ℝ) - (n : ℝ) / 3| ≤ ε * (n : ℝ)
  u : Fin n → ℝ
  v : Fin n → ℝ
  hu_nn : ∀ i, 0 ≤ u i
  hu_unit : dotProduct u u = 1
  hv_unit : dotProduct v v = 1
  hu_eig : G.adjMatrix ℝ *ᵥ u = (G.isSymm_adjMatrix (α := ℝ)).maxEigenvalue • u
  hv_eig : G.adjMatrix ℝ *ᵥ v = (G.isSymm_adjMatrix (α := ℝ)).minEigenvalue • v
  hlp_close : |(G.isSymm_adjMatrix (α := ℝ)).maxEigenvalue / (n : ℝ) - lpIdeal| ≤ 2 * ε
  hlm_close : |-(G.isSymm_adjMatrix (α := ℝ)).minEigenvalue / (n : ℝ) - lmIdeal| ≤ 2 * ε
  hu_approx : ∑ i : Fin n,
    (u i - (if i ∉ T then c1Ideal else c3Ideal) / Real.sqrt n) ^ 2 ≤ (25 * ε) ^ 2
  hv_approx : ∑ i : Fin n,
    (v i - (if i ∉ T then -c2Ideal else c4Ideal) / Real.sqrt n) ^ 2 ≤ (50 * ε) ^ 2

private lemma ratio_sqrt_close {ε p q r p0 q0 r0 D M s0 C : ℝ}
    (hε0 : 0 < ε) (hp : |p - p0| ≤ ε) (hq : |q - q0| ≤ ε) (hr : |r - r0| ≤ ε)
    (hp_pos : 0 < p) (hq_pos : 0 < q) (hr_pos : 0 < r)
    (hp0_pos : 0 < p0) (hq0_pos : 0 < q0) (hr0_pos : 0 < r0)
    (hM : q + r0 ≤ M) (hD_pos : 0 < D) (hD1 : D ≤ q * r) (hD2 : D ≤ q0 * r0)
    (hs0_pos : 0 < s0) (hs0_eq : s0 = Real.sqrt (p0 / (q0 * r0)))
    (hC : q0 * r0 + M * p0 ≤ C * D ^ 2 * s0) :
    |Real.sqrt (p / (q * r)) - s0| ≤ C * ε := by
  have hqr_close : |q * r - q0 * r0| ≤ M * ε := by
    have hid : q * r - q0 * r0 = q * (r - r0) + (q - q0) * r0 := by ring
    rw [hid]
    calc |q * (r - r0) + (q - q0) * r0|
        ≤ |q * (r - r0)| + |(q - q0) * r0| := abs_add_le _ _
      _ = q * |r - r0| + |q - q0| * r0 := by
            rw [abs_mul, abs_mul, abs_of_pos hq_pos, abs_of_pos hr0_pos]
      _ ≤ (q + r0) * ε := by nlinarith only [hq, hr, hq_pos, hr0_pos]
      _ ≤ M * ε := mul_le_mul_of_nonneg_right hM hε0.le
  have hnum : |p / (q * r) - p0 / (q0 * r0)| ≤ C * s0 * ε := by
    have hden_pos : 0 < (q * r) * (q0 * r0) :=
      mul_pos (mul_pos hq_pos hr_pos) (mul_pos hq0_pos hr0_pos)
    have hid : p / (q * r) - p0 / (q0 * r0) =
        ((p - p0) * (q0 * r0) - p0 * (q * r - q0 * r0)) / ((q * r) * (q0 * r0)) := by
      field_simp [hq_pos.ne', hr_pos.ne', hq0_pos.ne', hr0_pos.ne']; ring
    rw [hid, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    have htri : |(p - p0) * (q0 * r0) - p0 * (q * r - q0 * r0)| ≤
        |p - p0| * (q0 * r0) + p0 * |q * r - q0 * r0| := by
      calc _ ≤ |(p - p0) * (q0 * r0)| + |p0 * (q * r - q0 * r0)| := abs_sub _ _
        _ = _ := by
              rw [abs_mul (p - p0), abs_mul p0, abs_of_pos (mul_pos hq0_pos hr0_pos),
                abs_of_pos hp0_pos]
    have hDsq : D ^ 2 ≤ (q * r) * (q0 * r0) := by nlinarith only [hD_pos, hD1, hD2]
    have htop1 : |p - p0| * (q0 * r0) ≤ ε * (q0 * r0) :=
      mul_le_mul_of_nonneg_right hp (mul_pos hq0_pos hr0_pos).le
    have htop2 : p0 * |q * r - q0 * r0| ≤ p0 * (M * ε) :=
      mul_le_mul_of_nonneg_left hqr_close hp0_pos.le
    have htop : |p - p0| * (q0 * r0) + p0 * |q * r - q0 * r0| ≤ (q0 * r0 + M * p0) * ε := by
      linarith only [htop1, htop2]
    have hbot : (q0 * r0 + M * p0) * ε ≤ C * s0 * ε * ((q * r) * (q0 * r0)) := by
      have h1 : (q0 * r0 + M * p0) * ε ≤ C * D ^ 2 * s0 * ε :=
        mul_le_mul_of_nonneg_right hC hε0.le
      have hC_nn : 0 ≤ C := by
        have hpos1 : 0 < q0 * r0 + M * p0 := by
          have hM_pos : 0 < M := by linarith only [hq_pos, hr0_pos, hM]
          exact add_pos (mul_pos hq0_pos hr0_pos) (mul_pos hM_pos hp0_pos)
        have hpos2 : 0 < D ^ 2 * s0 := mul_pos (sq_pos_of_pos hD_pos) hs0_pos
        nlinarith only [hC, hpos1, hpos2]
      have h2 : C * s0 * ε * D ^ 2 ≤ C * s0 * ε * ((q * r) * (q0 * r0)) :=
        mul_le_mul_of_nonneg_left hDsq (mul_nonneg (mul_nonneg hC_nn hs0_pos.le) hε0.le)
      linarith only [h1, h2]
    linarith only [htri, htop, hbot]
  have hr1 : 0 < p / (q * r) := div_pos hp_pos (mul_pos hq_pos hr_pos)
  have hr0 : 0 < p0 / (q0 * r0) := div_pos hp0_pos (mul_pos hq0_pos hr0_pos)
  have hmul : |Real.sqrt (p / (q * r)) - s0| * (Real.sqrt (p / (q * r)) + s0) =
      |p / (q * r) - p0 / (q0 * r0)| := by
    rw [← abs_of_pos (add_pos (Real.sqrt_pos.mpr hr1) hs0_pos), ← abs_mul,
      show (Real.sqrt (p / (q * r)) - s0) * (Real.sqrt (p / (q * r)) + s0) =
        Real.sqrt (p / (q * r)) ^ 2 - s0 ^ 2 by ring,
      Real.sq_sqrt hr1.le, hs0_eq, Real.sq_sqrt hr0.le]
  have hden : s0 ≤ Real.sqrt (p / (q * r)) + s0 := by
    linarith only [Real.sqrt_nonneg (p / (q * r))]
  nlinarith only [hmul, hnum, hden, abs_nonneg (Real.sqrt (p / (q * r)) - s0), hs0_pos]

private lemma rank2_eigvec_perturbation {n : ℕ} {A L : Matrix (Fin n) (Fin n) ℝ}
    {u1 u2 x : Fin n → ℝ} {μ1 μ2 lam gap ε nR K C : ℝ}
    (hu1 : dotProduct u1 u1 = 1) (hu2 : dotProduct u2 u2 = 1) (h12 : dotProduct u1 u2 = 0)
    (hL : ∀ y : Fin n → ℝ,
      L *ᵥ y = (μ1 * dotProduct u1 y) • u1 + (μ2 * dotProduct u2 y) • u2)
    (hx1 : dotProduct x x = 1) (hxeig : A *ᵥ x = lam • x) (hsign : 0 ≤ dotProduct u1 x)
    (hEop : dotProduct ((A - L) *ᵥ x) ((A - L) *ᵥ x) ≤ ε ^ 2 * nR ^ 2)
    (hlam : |lam - μ1| ≤ ε * nR) (hε0 : 0 < ε) (hnR : 0 < nR) (hgap_pos : 0 < gap)
    (hgap1 : gap * nR ≤ |μ1 - μ2|) (hgap2 : gap * nR ≤ |μ1|)
    (hK1 : 4 ≤ gap ^ 2 * K) (hK2 : K * ε ≤ 1) (hC : K + 1 ≤ C ^ 2) :
    ∑ i : Fin n, (x i - u1 i) ^ 2 ≤ (C * ε) ^ 2 := by
  set α := dotProduct u1 x
  set β := dotProduct u2 x
  set w := x - α • u1 - β • u2
  have h21 : dotProduct u2 u1 = 0 := by rw [dotProduct_comm]; exact h12
  have hwu1 : dotProduct w u1 = 0 := by
    simp only [w, sub_dotProduct, smul_dotProduct, smul_eq_mul, hu1, h21, dotProduct_comm x u1, α]
    ring
  have hwu2 : dotProduct w u2 = 0 := by
    simp only [w, sub_dotProduct, smul_dotProduct, smul_eq_mul, hu2, h12, dotProduct_comm x u2, β]
    ring
  have hu1w : dotProduct u1 w = 0 := by rw [dotProduct_comm]; exact hwu1
  have hu2w : dotProduct u2 w = 0 := by rw [dotProduct_comm]; exact hwu2
  have hxx : dotProduct x x = α ^ 2 + β ^ 2 + dotProduct w w := by
    have hx_eq : x = w + α • u1 + β • u2 := by
      ext i; simp only [w, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    conv_lhs => rw [hx_eq]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hu1, hu2, h12, h21, hwu1, hwu2, hu1w, hu2w]
    ring
  have hres_eq : L *ᵥ x - μ1 • x = ((μ2 - μ1) * β) • u2 - μ1 • w := by
    rw [hL]; ext i; simp only [w, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hres_sq : dotProduct (L *ᵥ x - μ1 • x) (L *ᵥ x - μ1 • x) =
      (μ1 - μ2) ^ 2 * β ^ 2 + μ1 ^ 2 * dotProduct w w := by
    rw [hres_eq]
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hu2, hwu2, hu2w]
    ring
  have hres_le : dotProduct (L *ᵥ x - μ1 • x) (L *ᵥ x - μ1 • x) ≤ 4 * ε ^ 2 * nR ^ 2 := by
    have hid : L *ᵥ x - μ1 • x = (lam - μ1) • x - (A - L) *ᵥ x := by
      rw [Matrix.sub_mulVec, hxeig]; ext i; simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hid]
    have h1 : dotProduct ((lam - μ1) • x) ((lam - μ1) • x) ≤ ε ^ 2 * nR ^ 2 := by
      rw [smul_dotProduct, dotProduct_smul, hx1, smul_eq_mul, smul_eq_mul, mul_one, ← sq]
      nlinarith only [sq_abs (lam - μ1), hlam, abs_nonneg (lam - μ1), hnR, hε0]
    have htri : dotProduct ((lam - μ1) • x - (A - L) *ᵥ x) ((lam - μ1) • x - (A - L) *ᵥ x) ≤
        2 * dotProduct ((lam - μ1) • x) ((lam - μ1) • x) +
          2 * dotProduct ((A - L) *ᵥ x) ((A - L) *ᵥ x) := by
      simp only [dotProduct, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ by
        nlinarith only [sq_nonneg (((lam - μ1) • x) i + ((A - L) *ᵥ x) i)]
    linarith only [htri, h1, hEop]
  have hww_nn : 0 ≤ dotProduct w w := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hperp : β ^ 2 + dotProduct w w ≤ K * ε ^ 2 := by
    have hgn : 0 ≤ gap * nR := mul_nonneg hgap_pos.le hnR.le
    have hcoeff1 : gap ^ 2 * nR ^ 2 ≤ (μ1 - μ2) ^ 2 := by
      nlinarith only [hgap1, hgn, sq_abs (μ1 - μ2)]
    have hcoeff2 : gap ^ 2 * nR ^ 2 ≤ μ1 ^ 2 := by
      nlinarith only [hgap2, hgn, sq_abs μ1]
    have hsum : gap ^ 2 * nR ^ 2 * (β ^ 2 + dotProduct w w) ≤ 4 * ε ^ 2 * nR ^ 2 := by
      nlinarith only [hres_sq, hres_le, hcoeff1, hcoeff2, sq_nonneg β, hww_nn]
    have hsum2 : gap ^ 2 * (β ^ 2 + dotProduct w w) ≤ 4 * ε ^ 2 := by
      nlinarith only [hsum, sq_pos_of_pos hnR]
    have hsum3 : gap ^ 2 * (β ^ 2 + dotProduct w w) ≤ gap ^ 2 * (K * ε ^ 2) := by
      have := mul_le_mul_of_nonneg_right hK1 (sq_nonneg ε)
      linarith only [hsum2, this]
    nlinarith only [hsum3, sq_pos_of_pos hgap_pos]
  have hdiff_eq : ∑ i : Fin n, (x i - u1 i) ^ 2 = (1 - α) ^ 2 + β ^ 2 + dotProduct w w := by
    have hx_dec : x - u1 = w + (α - 1) • u1 + β • u2 := by
      ext i; simp only [w, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hdot : ∑ i : Fin n, (x i - u1 i) ^ 2 = dotProduct (x - u1) (x - u1) := by
      simp [dotProduct, sq]
    rw [hdot, hx_dec]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hu1, hu2, h12, h21, hwu1, hwu2, hu1w, hu2w]
    ring
  have hα_le1 : α ≤ 1 := by nlinarith only [hxx, hx1, sq_nonneg β, hww_nn, hsign]
  have h1mα : 1 - α ≤ β ^ 2 + dotProduct w w := by nlinarith only [hxx, hx1, hsign, hα_le1]
  have h1mα_sq : (1 - α) ^ 2 ≤ ε ^ 2 := by
    have hle1 : 1 - α ≤ K * ε ^ 2 := h1mα.trans hperp
    have hle2 : 1 - α ≤ ε := by nlinarith only [hle1, hK2, hε0]
    nlinarith only [hle2, hα_le1, hε0]
  rw [hdiff_eq]
  have htot : (1 - α) ^ 2 + β ^ 2 + dotProduct w w ≤ (K + 1) * ε ^ 2 := by
    linarith only [h1mα_sq, hperp]
  have hC_mul : (K + 1) * ε ^ 2 ≤ (C * ε) ^ 2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right hC (sq_nonneg ε)
  exact htot.trans hC_mul

private lemma ideal_model_l2_approx {n : ℕ} (hn_pos : 0 < (n : ℝ)) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 1000) (T : Finset (Fin n))
    {a0 ΔL μp μm Np Nm : ℝ} (ha0_pos : 0 < a0) (hΔL_pos : 0 < ΔL)
    (hμp_pos : 0 < μp) (hμm_neg : μm < 0) (hNp_pos : 0 < Np) (hNm_pos : 0 < Nm)
    (hNp_sq : Np ^ 2 = a0 * μp * ΔL) (hNm_sq : Nm ^ 2 = a0 * -μm * ΔL)
    (ha0_close : |a0 / (n : ℝ) - 2 / 3| ≤ ε) (hΔL_close : |ΔL / (n : ℝ) - 2 / Real.sqrt 3| ≤ ε)
    (hμp_close : |μp / (n : ℝ) - lpIdeal| ≤ ε) (hμm_close : |-μm / (n : ℝ) - lmIdeal| ≤ ε) :
    (∑ i : Fin n, ((if i ∉ T then μp else a0) / Np -
        (if i ∉ T then c1Ideal else c3Ideal) / Real.sqrt n) ^ 2 ≤ (18 * ε) ^ 2) ∧
    (∑ i : Fin n, ((if i ∉ T then μm else a0) / Nm -
        (if i ∉ T then -c2Ideal else c4Ideal) / Real.sqrt n) ^ 2 ≤ (35 * ε) ^ 2) := by
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqn_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  set an : ℝ := a0 / (n : ℝ)
  set Δn : ℝ := ΔL / (n : ℝ)
  set μpn : ℝ := μp / (n : ℝ)
  set μmn : ℝ := -μm / (n : ℝ)
  have han_pos : 0 < an := div_pos ha0_pos hn_pos
  have hΔn_pos : 0 < Δn := div_pos hΔL_pos hn_pos
  have hμpn_pos : 0 < μpn := div_pos hμp_pos hn_pos
  have hμmn_pos : 0 < μmn := div_pos (neg_pos.mpr hμm_neg) hn_pos
  have hs3_pos : 0 < Real.sqrt 3 := by linarith only [sqrt_three_bounds.left]
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2s3_pos : 0 < 2 / Real.sqrt 3 := by positivity
  have hlp_pos : 0 < lpIdeal := by linarith only [ideal_bounds.left]
  have hlm_pos : 0 < lmIdeal := by linarith only [ideal_bounds.right.right.left]
  have h2s3_ge : (11 / 10 : ℝ) ≤ 2 / Real.sqrt 3 := by
    rw [le_div_iff₀ hs3_pos]; linarith only [sqrt_three_bounds.right]
  have h2s3_le : 2 / Real.sqrt 3 ≤ 6 / 5 := by
    rw [div_le_iff₀ hs3_pos]; linarith only [sqrt_three_bounds.left]
  have hΔn_ge : (109 / 100 : ℝ) ≤ Δn := by linarith only [(abs_le.mp hΔL_close).left, h2s3_ge, hε1]
  have han_ge : (3 / 5 : ℝ) ≤ an := by linarith only [(abs_le.mp ha0_close).left, hε1]
  have han_le : an ≤ 7 / 10 := by linarith only [(abs_le.mp ha0_close).right, hε1]
  have hμpn_ge : (4 / 5 : ℝ) ≤ μpn := by
    linarith only [(abs_le.mp hμp_close).left, ideal_bounds.left, hε1]
  have hμpn_le : μpn ≤ 11 / 10 := by
    linarith only [(abs_le.mp hμp_close).right, ideal_bounds.right.left, hε1]
  have hμmn_ge : (199 / 1000 : ℝ) ≤ μmn := by
    linarith only [(abs_le.mp hμm_close).left, ideal_bounds.right.right.left, hε1]
  have hμmn_le : μmn ≤ 2 / 5 := by
    linarith only [(abs_le.mp hμm_close).right, ideal_bounds.right.right.right.left, hε1]
  have hlp_ne : (1 + Real.sqrt 3 : ℝ) ≠ 0 := by linarith only [hs3_pos]
  have hlm_ne : (Real.sqrt 3 - 1 : ℝ) ≠ 0 := by linarith only [sqrt_three_bounds.left]
  have huL_pt : ∀ i : Fin n,
      |Real.sqrt n * ((if i ∉ T then μp else a0) / Np) -
        (if i ∉ T then c1Ideal else c3Ideal)| ≤ 18 * ε := fun i ↦ by
    by_cases hi : i ∈ T
    · simp only [hi, not_true_eq_false, ite_false]
      have hlhs : Real.sqrt n * (a0 / Np) = Real.sqrt (an / (μpn * Δn)) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt n * (a0 / Np))]; congr 1
        rw [mul_pow, div_pow, hsqn_sq, hNp_sq]
        simp only [μpn, an, Δn]; field_simp [hn_pos.ne', ha0_pos.ne', hμp_pos.ne', hΔL_pos.ne']
      have hrhs : c3Ideal = Real.sqrt ((2 / 3) / (lpIdeal * (2 / Real.sqrt 3))) := by
        rw [← Real.sqrt_sq c3Ideal_pos.le, c3Ideal_sq]; congr 1
        simp only [lpIdeal]; field_simp [hs3_pos.ne', hlp_ne]; linear_combination (-1 : ℝ) * hs3_sq
      rw [hlhs]
      refine ratio_sqrt_close hε0 ha0_close hμp_close hΔL_close han_pos hμpn_pos hΔn_pos
        (by norm_num) hlp_pos h2s3_pos (M := 3) (D := 4 / 5)
        (by linarith only [hμpn_le, h2s3_le]) (by norm_num)
        (by nlinarith only [hμpn_ge, hΔn_ge]) (by nlinarith only [ideal_bounds.left, h2s3_ge])
        c3Ideal_pos hrhs ?_
      have hc3_ge : (7 / 10 : ℝ) ≤ c3Ideal :=
        ideal_bounds.right.right.right.right.right.right.right.right.left.le
      nlinarith only [h2s3_le, ideal_bounds.right.left, hc3_ge, hlp_pos, h2s3_pos]
    · simp only [hi, not_false_eq_true, ite_true]
      have hlhs : Real.sqrt n * (μp / Np) = Real.sqrt (μpn / (an * Δn)) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt n * (μp / Np))]; congr 1
        rw [mul_pow, div_pow, hsqn_sq, hNp_sq]
        simp only [μpn, an, Δn]; field_simp [hn_pos.ne', ha0_pos.ne', hμp_pos.ne', hΔL_pos.ne']
      have hrhs : c1Ideal = Real.sqrt (lpIdeal / ((2 / 3) * (2 / Real.sqrt 3))) := by
        rw [← Real.sqrt_sq c1Ideal_pos.le, c1Ideal_sq]; congr 1
        simp only [lpIdeal]; field_simp [hs3_pos.ne']; linear_combination (-4 : ℝ) * hs3_sq
      rw [hlhs]
      refine ratio_sqrt_close hε0 hμp_close ha0_close hΔL_close hμpn_pos han_pos hΔn_pos
        hlp_pos (by norm_num) h2s3_pos (M := 2) (D := 3 / 5)
        (by linarith only [han_le, h2s3_le]) (by norm_num)
        (by nlinarith only [han_ge, hΔn_ge]) (by nlinarith only [h2s3_ge]) c1Ideal_pos hrhs ?_
      have hc1_ge : (1 : ℝ) ≤ c1Ideal := ideal_bounds.right.right.right.right.left.le
      nlinarith only [h2s3_le, ideal_bounds.right.left, hc1_ge, hlp_pos, h2s3_pos]
  have hvL_pt : ∀ i : Fin n,
      |Real.sqrt n * ((if i ∉ T then μm else a0) / Nm) -
        (if i ∉ T then -c2Ideal else c4Ideal)| ≤ 35 * ε := fun i ↦ by
    by_cases hi : i ∈ T
    · simp only [hi, not_true_eq_false, ite_false]
      have hlhs : Real.sqrt n * (a0 / Nm) = Real.sqrt (an / (μmn * Δn)) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt n * (a0 / Nm))]; congr 1
        rw [mul_pow, div_pow, hsqn_sq, hNm_sq]
        simp only [μmn, an, Δn]
        field_simp [hn_pos.ne', ha0_pos.ne', (neg_pos.mpr hμm_neg).ne', hΔL_pos.ne']
      have hrhs : c4Ideal = Real.sqrt ((2 / 3) / (lmIdeal * (2 / Real.sqrt 3))) := by
        rw [← Real.sqrt_sq c4Ideal_pos.le, c4Ideal_sq]; congr 1
        simp only [lmIdeal]; field_simp [hs3_pos.ne', hlm_ne]; linear_combination hs3_sq
      rw [hlhs]
      refine ratio_sqrt_close hε0 ha0_close hμm_close hΔL_close han_pos hμmn_pos hΔn_pos
        (by norm_num) hlm_pos h2s3_pos (M := 2) (D := 1 / 5)
        (by linarith only [hμmn_le, h2s3_le]) (by norm_num)
        (by nlinarith only [hμmn_ge, hΔn_ge])
        (by nlinarith only [ideal_bounds.right.right.left, h2s3_ge]) c4Ideal_pos hrhs ?_
      have hc4_ge : (3 / 2 : ℝ) ≤ c4Ideal :=
        ideal_bounds.right.right.right.right.right.right.right.right.right.right.left.le
      nlinarith only [h2s3_le, ideal_bounds.right.right.right.left, hc4_ge, hlm_pos, h2s3_pos]
    · simp only [hi, not_false_eq_true, ite_true]
      rw [show Real.sqrt n * (μm / Nm) - -c2Ideal = -(Real.sqrt n * ((-μm) / Nm) - c2Ideal) by
        ring, abs_neg]
      have hlhs : Real.sqrt n * ((-μm) / Nm) = Real.sqrt (μmn / (an * Δn)) := by
        have hpos : 0 ≤ Real.sqrt n * ((-μm) / Nm) :=
          mul_nonneg hsqn_pos.le (div_nonneg (neg_nonneg.mpr hμm_neg.le) hNm_pos.le)
        rw [← Real.sqrt_sq hpos]; congr 1
        rw [mul_pow, div_pow, hsqn_sq, hNm_sq]
        simp only [μmn, an, Δn]
        field_simp [hn_pos.ne', ha0_pos.ne', (neg_pos.mpr hμm_neg).ne', hΔL_pos.ne']
      have hrhs : c2Ideal = Real.sqrt (lmIdeal / ((2 / 3) * (2 / Real.sqrt 3))) := by
        rw [← Real.sqrt_sq c2Ideal_pos.le, c2Ideal_sq]; congr 1
        simp only [lmIdeal]; field_simp [hs3_pos.ne']; linear_combination (-4 : ℝ) * hs3_sq
      rw [hlhs]
      refine ratio_sqrt_close hε0 hμm_close ha0_close hΔL_close hμmn_pos han_pos hΔn_pos
        hlm_pos (by norm_num) h2s3_pos (M := 2) (D := 3 / 5)
        (by linarith only [han_le, h2s3_le]) (by norm_num)
        (by nlinarith only [han_ge, hΔn_ge]) (by nlinarith only [h2s3_ge]) c2Ideal_pos hrhs ?_
      have hc2_ge : (1 / 2 : ℝ) ≤ c2Ideal :=
        ideal_bounds.right.right.right.right.right.right.left.le
      nlinarith only [h2s3_le, ideal_bounds.right.right.right.left, hc2_ge, hlm_pos, h2s3_pos]
  have hscale : ∀ a b : ℝ,
      (a - b / Real.sqrt n) ^ 2 = (Real.sqrt n * a - b) ^ 2 / (n : ℝ) := fun a b ↦ by
    have h1 : a - b / Real.sqrt n = (Real.sqrt n * a - b) / Real.sqrt n := by
      rw [sub_div, mul_div_cancel_left₀ _ hsqn_pos.ne']
    rw [h1, div_pow, hsqn_sq]
  have hsq_le : ∀ x c : ℝ, |x| ≤ c → 0 ≤ c → x ^ 2 ≤ c ^ 2 := fun x c hx hc ↦ by
    nlinarith only [hx, sq_abs x, abs_nonneg x, hc]
  refine ⟨?_, ?_⟩
  · calc ∑ i : Fin n, ((if i ∉ T then μp else a0) / Np -
            (if i ∉ T then c1Ideal else c3Ideal) / Real.sqrt n) ^ 2
        = (∑ i : Fin n, (Real.sqrt n * ((if i ∉ T then μp else a0) / Np) -
            (if i ∉ T then c1Ideal else c3Ideal)) ^ 2) / (n : ℝ) := by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ hscale _ _
      _ ≤ (∑ _i : Fin n, (18 * ε) ^ 2) / (n : ℝ) :=
            div_le_div_of_nonneg_right
              (Finset.sum_le_sum fun i _ ↦ hsq_le _ _ (huL_pt i) (by positivity)) hn_pos.le
      _ = (18 * ε) ^ 2 := by simp [hn_pos.ne']
  · calc ∑ i : Fin n, ((if i ∉ T then μm else a0) / Nm -
            (if i ∉ T then -c2Ideal else c4Ideal) / Real.sqrt n) ^ 2
        = (∑ i : Fin n, (Real.sqrt n * ((if i ∉ T then μm else a0) / Nm) -
            (if i ∉ T then -c2Ideal else c4Ideal)) ^ 2) / (n : ℝ) := by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ hscale _ _
      _ ≤ (∑ _i : Fin n, (35 * ε) ^ 2) / (n : ℝ) :=
            div_le_div_of_nonneg_right
              (Finset.sum_le_sum fun i _ ↦ hsq_le _ _ (hvL_pt i) (by positivity)) hn_pos.le
      _ = (35 * ε) ^ 2 := by simp [hn_pos.ne']

private structure Rank2Model {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : Finset (Fin n)) (ε : ℝ) where
  L : Matrix (Fin n) (Fin n) ℝ
  a0 : ℝ
  ΔL : ℝ
  μp : ℝ
  μm : ℝ
  Np : ℝ
  Nm : ℝ
  uL : Fin n → ℝ
  vL : Fin n → ℝ
  ha0_pos : 0 < a0
  hΔL_pos : 0 < ΔL
  hμp_pos : 0 < μp
  hμm_neg : μm < 0
  hNp_pos : 0 < Np
  hNm_pos : 0 < Nm
  hNp_sq : Np ^ 2 = a0 * μp * ΔL
  hNm_sq : Nm ^ 2 = a0 * -μm * ΔL
  ha0_close : |a0 / (n : ℝ) - 2 / 3| ≤ ε
  hΔL_close : |ΔL / (n : ℝ) - 2 / Real.sqrt 3| ≤ ε
  hμp_close : |μp / (n : ℝ) - lpIdeal| ≤ ε
  hμm_close : |-μm / (n : ℝ) - lmIdeal| ≤ ε
  huL_def : uL = fun i ↦ (if i ∉ T then μp else a0) / Np
  hvL_def : vL = fun i ↦ (if i ∉ T then μm else a0) / Nm
  huL_unit : dotProduct uL uL = 1
  hvL_unit : dotProduct vL vL = 1
  huvL_orth : dotProduct uL vL = 0
  hL_mulVec : ∀ x : Fin n → ℝ,
    L *ᵥ x = (μp * dotProduct uL x) • uL + (μm * dotProduct vL x) • vL
  hL_quad : ∀ x : Fin n → ℝ,
    dotProduct x (L *ᵥ x) = μp * (dotProduct uL x) ^ 2 + μm * (dotProduct vL x) ^ 2
  hE_op : ∀ x : Fin n → ℝ, dotProduct x x = 1 →
    dotProduct ((G.adjMatrix ℝ - L) *ᵥ x) ((G.adjMatrix ℝ - L) *ᵥ x) ≤ ε ^ 2 * (n : ℝ) ^ 2
  hE_quad : ∀ x : Fin n → ℝ, dotProduct x x = 1 →
    |dotProduct x (G.adjMatrix ℝ *ᵥ x) - dotProduct x (L *ᵥ x)| ≤ ε * (n : ℝ)
  hdecomp : ∀ x : Fin n → ℝ,
    let α := dotProduct uL x
    let β := dotProduct vL x
    let w := x - α • uL - β • vL
    dotProduct w uL = 0 ∧ dotProduct w vL = 0 ∧ dotProduct x x = α ^ 2 + β ^ 2 + dotProduct w w

private lemma exists_rank2Model {n : ℕ} (hn : 100 ≤ n) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / 1000) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : Finset (Fin n))
    (hT_card : |(T.card : ℝ) - (n : ℝ) / 3| ≤ ε * (n : ℝ))
    (hfrob : ∑ i : Fin n, ∑ j : Fin n,
      (G.adjMatrix ℝ i j - if i ∈ T ∧ j ∈ T then 0 else 1) ^ 2 ≤ ε ^ 2 * (n : ℝ) ^ 2) :
    Nonempty (Rank2Model G T ε) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  set A : Matrix (Fin n) (Fin n) ℝ := G.adjMatrix ℝ
  set L : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ if i ∈ T ∧ j ∈ T then 0 else 1
  set E : Matrix (Fin n) (Fin n) ℝ := A - L
  have hE_frob : ∑ i : Fin n, ∑ j : Fin n, (E i j) ^ 2 ≤ ε ^ 2 * (n : ℝ) ^ 2 := by
    simpa only [E, L, Matrix.sub_apply, Matrix.of_apply] using hfrob
  have hE_op : ∀ x : Fin n → ℝ, dotProduct x x = 1 →
      dotProduct (E *ᵥ x) (E *ᵥ x) ≤ ε ^ 2 * (n : ℝ) ^ 2 := fun x hx1 ↦ by
    calc dotProduct (E *ᵥ x) (E *ᵥ x)
        = ∑ i : Fin n, (∑ j : Fin n, E i j * x j) ^ 2 := by
            simp only [dotProduct, Matrix.mulVec, sq]
      _ ≤ ∑ i : Fin n, (∑ j : Fin n, (E i j) ^ 2) * (∑ j : Fin n, (x j) ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (E i) x
      _ = ∑ i : Fin n, ∑ j : Fin n, (E i j) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [show ∑ j : Fin n, (x j) ^ 2 = 1 by simpa [dotProduct, sq] using hx1, mul_one]
      _ ≤ ε ^ 2 * (n : ℝ) ^ 2 := hE_frob
  have hE_quad : ∀ x : Fin n → ℝ, dotProduct x x = 1 →
      |dotProduct x (A *ᵥ x) - dotProduct x (L *ᵥ x)| ≤ ε * (n : ℝ) := fun x hx1 ↦ by
    have hdiff : dotProduct x (A *ᵥ x) - dotProduct x (L *ᵥ x) = dotProduct x (E *ᵥ x) := by
      simp only [E, Matrix.sub_mulVec, dotProduct_sub]
    rw [hdiff]
    have hcs := sum_mul_le_sqrt_mul_sqrt Finset.univ x (E *ᵥ x)
    have hx_sq : ∑ i : Fin n, (x i) ^ 2 = 1 := by simpa [dotProduct, sq] using hx1
    have hEx_sq : ∑ i : Fin n, (E *ᵥ x) i ^ 2 ≤ ε ^ 2 * (n : ℝ) ^ 2 := by
      simpa [dotProduct, sq] using hE_op x hx1
    calc |dotProduct x (E *ᵥ x)|
        ≤ Real.sqrt (∑ i : Fin n, (x i) ^ 2) * Real.sqrt (∑ i : Fin n, (E *ᵥ x) i ^ 2) := hcs
      _ ≤ Real.sqrt 1 * Real.sqrt (ε ^ 2 * (n : ℝ) ^ 2) := by
            rw [hx_sq]
            exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hEx_sq) (Real.sqrt_nonneg _)
      _ = ε * (n : ℝ) := by
            rw [Real.sqrt_one, one_mul, ← mul_pow, Real.sqrt_sq (by positivity)]
  set S₀ : Finset (Fin n) := Tᶜ
  set a0 : ℝ := (S₀.card : ℝ); set b0 : ℝ := (T.card : ℝ)
  have hab_sum : a0 + b0 = (n : ℝ) := by
    have h1 : S₀.card + T.card = n := by
      have hle : T.card ≤ n := by simpa using Finset.card_le_univ T
      rw [Finset.card_compl, Fintype.card_fin]; omega
    simp only [a0, b0]; exact_mod_cast h1
  have hb0_close : |b0 / (n : ℝ) - 1 / 3| ≤ ε := by
    rw [show b0 / (n : ℝ) - 1 / 3 = (b0 - (n : ℝ) / 3) / (n : ℝ) by field_simp,
      abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
    exact hT_card
  have ha0_close : |a0 / (n : ℝ) - 2 / 3| ≤ ε := by
    have : a0 / (n : ℝ) - 2 / 3 = -(b0 / (n : ℝ) - 1 / 3) := by
      have : a0 / (n : ℝ) + b0 / (n : ℝ) = 1 := by rw [← add_div, hab_sum, div_self hn_pos.ne']
      linarith only [this]
    rw [this, abs_neg]; exact hb0_close
  have ha0_lo : (3 / 5 : ℝ) * (n : ℝ) ≤ a0 :=
    (le_div_iff₀ hn_pos).mp (by linarith only [(abs_le.mp ha0_close).left, hε1])
  have hb0_lo : (3 / 10 : ℝ) * (n : ℝ) ≤ b0 :=
    (le_div_iff₀ hn_pos).mp (by linarith only [(abs_le.mp hb0_close).left, hε1])
  have ha0_pos : 0 < a0 := by nlinarith only [ha0_lo, hn_pos]
  have hb0_pos : 0 < b0 := by nlinarith only [hb0_lo, hn_pos]
  set ΔL : ℝ := Real.sqrt (a0 ^ 2 + 4 * a0 * b0)
  have hΔL_pos : 0 < ΔL := Real.sqrt_pos.mpr (by positivity)
  have hΔL_sq : ΔL ^ 2 = a0 ^ 2 + 4 * a0 * b0 := Real.sq_sqrt (by positivity)
  set μp : ℝ := (a0 + ΔL) / 2; set μm : ℝ := (a0 - ΔL) / 2
  have hμp_pos : 0 < μp := by simp only [μp]; linarith only [ha0_pos, hΔL_pos]
  have hμm_neg : μm < 0 := by
    have hlt : a0 < ΔL := by nlinarith only [hΔL_sq, hΔL_pos, ha0_pos, hb0_pos]
    simp only [μm]; linarith only [hlt]
  have hΔL_close : |ΔL / (n : ℝ) - 2 / Real.sqrt 3| ≤ ε := by
    set δa : ℝ := a0 / (n : ℝ) - 2 / 3
    have hsq_id : (ΔL / (n : ℝ)) ^ 2 - (2 / Real.sqrt 3) ^ 2 = -3 * δa ^ 2 := by
      have hs3 : (2 / Real.sqrt 3) ^ 2 = 4 / 3 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have hb_eq : b0 / (n : ℝ) = 1 / 3 - δa := by
        have h1 : a0 / (n : ℝ) + b0 / (n : ℝ) = 1 := by
          rw [← add_div, hab_sum, div_self hn_pos.ne']
        simp only [δa]; linarith only [h1]
      have ha_eq : a0 / (n : ℝ) = 2 / 3 + δa := by simp only [δa]; ring
      have hdiv : (a0 ^ 2 + 4 * a0 * b0) / (n : ℝ) ^ 2 =
          (a0 / (n : ℝ)) ^ 2 + 4 * (a0 / (n : ℝ)) * (b0 / (n : ℝ)) := by
        field_simp [hn_pos.ne']
      rw [div_pow, hΔL_sq, hs3, hdiv, ha_eq, hb_eq]; ring
    have hsum_ge : (2 : ℝ) ≤ ΔL / (n : ℝ) + 2 / Real.sqrt 3 := by
      have h1 : (1 : ℝ) ≤ ΔL / (n : ℝ) := by
        rw [one_le_div hn_pos]; nlinarith only [hΔL_sq, hΔL_pos, ha0_lo, hb0_lo, hn_pos]
      have h2 : (1 : ℝ) ≤ 2 / Real.sqrt 3 := by
        rw [one_le_div (by linarith only [sqrt_three_bounds.left])]
        linarith only [sqrt_three_bounds.right]
      linarith only [h1, h2]
    have hnum_le : |(ΔL / (n : ℝ)) ^ 2 - (2 / Real.sqrt 3) ^ 2| ≤ ε := by
      rw [hsq_id, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow]
      nlinarith only [ha0_close, hε0, hε1, abs_nonneg δa]
    have habs_mul : |ΔL / (n : ℝ) - 2 / Real.sqrt 3| * (ΔL / (n : ℝ) + 2 / Real.sqrt 3) =
        |(ΔL / (n : ℝ)) ^ 2 - (2 / Real.sqrt 3) ^ 2| := by
      rw [← abs_of_pos (by linarith only [hsum_ge] : 0 < ΔL / (n : ℝ) + 2 / Real.sqrt 3),
        ← abs_mul, show (ΔL / (n : ℝ) - 2 / Real.sqrt 3) * (ΔL / (n : ℝ) + 2 / Real.sqrt 3) =
          (ΔL / (n : ℝ)) ^ 2 - (2 / Real.sqrt 3) ^ 2 by ring]
    nlinarith only [habs_mul, hnum_le, hsum_ge, abs_nonneg (ΔL / (n : ℝ) - 2 / Real.sqrt 3)]
  have hμp_close : |μp / (n : ℝ) - lpIdeal| ≤ ε := by
    have hid : μp / (n : ℝ) - lpIdeal =
        ((a0 / (n : ℝ) - 2 / 3) + (ΔL / (n : ℝ) - 2 / Real.sqrt 3)) / 2 := by
      have h1 : lpIdeal = (2 / 3 + 2 / Real.sqrt 3) / 2 := by
        have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have hs3_pos : 0 < Real.sqrt 3 := by linarith only [sqrt_three_bounds.left]
        simp only [lpIdeal]; field_simp [hs3_pos.ne']; linear_combination hs3
      rw [h1]; simp only [μp]; ring
    rw [hid, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [abs_add_le (a0 / (n : ℝ) - 2 / 3) (ΔL / (n : ℝ) - 2 / Real.sqrt 3),
      ha0_close, hΔL_close]
  have hμm_close : |-μm / (n : ℝ) - lmIdeal| ≤ ε := by
    have hid : -μm / (n : ℝ) - lmIdeal =
        (-(a0 / (n : ℝ) - 2 / 3) + (ΔL / (n : ℝ) - 2 / Real.sqrt 3)) / 2 := by
      have h1 : lmIdeal = (-2 / 3 + 2 / Real.sqrt 3) / 2 := by
        have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have hs3_pos : 0 < Real.sqrt 3 := by linarith only [sqrt_three_bounds.left]
        simp only [lmIdeal]; field_simp [hs3_pos.ne']; linear_combination hs3
      rw [h1]; simp only [μm]; ring
    rw [hid, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hneg : |-(a0 / (n : ℝ) - 2 / 3)| = |a0 / (n : ℝ) - 2 / 3| := abs_neg _
    linarith only [abs_add_le (-(a0 / (n : ℝ) - 2 / 3)) (ΔL / (n : ℝ) - 2 / Real.sqrt 3),
      hneg, ha0_close, hΔL_close]
  set Np : ℝ := Real.sqrt (a0 * μp * ΔL); set Nm : ℝ := Real.sqrt (a0 * (-μm) * ΔL)
  have hNp_pos : 0 < Np := Real.sqrt_pos.mpr (by positivity)
  have hNm_pos : 0 < Nm :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos ha0_pos (neg_pos.mpr hμm_neg)) hΔL_pos)
  have hNp_sq : Np ^ 2 = a0 * μp * ΔL := Real.sq_sqrt (by positivity)
  have hNm_sq : Nm ^ 2 = a0 * (-μm) * ΔL :=
    Real.sq_sqrt (mul_nonneg (mul_nonneg ha0_pos.le (neg_nonneg.mpr hμm_neg.le)) hΔL_pos.le)
  set uL : Fin n → ℝ := fun i ↦ (if i ∉ T then μp else a0) / Np
  set vL : Fin n → ℝ := fun i ↦ (if i ∉ T then μm else a0) / Nm
  have hsum_part : ∀ f : Fin n → ℝ, ∑ i : Fin n, f i =
      (∑ i ∈ S₀, f i) + ∑ i ∈ T, f i := fun f ↦ by
    simpa [S₀] using (Finset.sum_compl_add_sum T f).symm
  have huL_unit : dotProduct uL uL = 1 := by
    simp only [dotProduct, ← sq]; rw [hsum_part]
    have h1 : ∑ i ∈ S₀, (uL i) ^ 2 = a0 * (μp / Np) ^ 2 := by
      calc ∑ i ∈ S₀, (uL i) ^ 2
          = ∑ _i ∈ S₀, (μp / Np) ^ 2 := Finset.sum_congr rfl fun i hi ↦ by
              simp only [uL, Finset.mem_compl.mp hi, not_false_eq_true, ite_true]
        _ = a0 * (μp / Np) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ i ∈ T, (uL i) ^ 2 = b0 * (a0 / Np) ^ 2 := by
      calc ∑ i ∈ T, (uL i) ^ 2
          = ∑ _i ∈ T, (a0 / Np) ^ 2 := Finset.sum_congr rfl fun i hi ↦ by
              simp only [uL, hi, not_true_eq_false, ite_false]
        _ = b0 * (a0 / Np) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [h1, h2, show a0 * (μp / Np) ^ 2 + b0 * (a0 / Np) ^ 2 =
        (a0 * μp ^ 2 + b0 * a0 ^ 2) / Np ^ 2 by ring,
      hNp_sq, div_eq_one_iff_eq (by positivity)]
    simp only [μp]; linear_combination -(a0 / 4) * hΔL_sq
  have hvL_unit : dotProduct vL vL = 1 := by
    simp only [dotProduct, ← sq]; rw [hsum_part]
    have h1 : ∑ i ∈ S₀, (vL i) ^ 2 = a0 * (μm / Nm) ^ 2 := by
      calc ∑ i ∈ S₀, (vL i) ^ 2
          = ∑ _i ∈ S₀, (μm / Nm) ^ 2 := Finset.sum_congr rfl fun i hi ↦ by
              simp only [vL, Finset.mem_compl.mp hi, not_false_eq_true, ite_true]
        _ = a0 * (μm / Nm) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ i ∈ T, (vL i) ^ 2 = b0 * (a0 / Nm) ^ 2 := by
      calc ∑ i ∈ T, (vL i) ^ 2
          = ∑ _i ∈ T, (a0 / Nm) ^ 2 := Finset.sum_congr rfl fun i hi ↦ by
              simp only [vL, hi, not_true_eq_false, ite_false]
        _ = b0 * (a0 / Nm) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [h1, h2, show a0 * (μm / Nm) ^ 2 + b0 * (a0 / Nm) ^ 2 =
        (a0 * μm ^ 2 + b0 * a0 ^ 2) / Nm ^ 2 by ring,
      hNm_sq, div_eq_one_iff_eq (mul_pos (mul_pos ha0_pos (neg_pos.mpr hμm_neg)) hΔL_pos).ne']
    simp only [μm]; linear_combination -(a0 / 4) * hΔL_sq
  have huvL_orth : dotProduct uL vL = 0 := by
    simp only [dotProduct]; rw [hsum_part]
    have h1 : ∑ i ∈ S₀, uL i * vL i = a0 * (μp * μm / (Np * Nm)) := by
      calc ∑ i ∈ S₀, uL i * vL i
          = ∑ _i ∈ S₀, μp * μm / (Np * Nm) := Finset.sum_congr rfl fun i hi ↦ by
              simp only [uL, vL, Finset.mem_compl.mp hi, not_false_eq_true, ite_true]; ring
        _ = a0 * (μp * μm / (Np * Nm)) := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ i ∈ T, uL i * vL i = b0 * (a0 * a0 / (Np * Nm)) := by
      calc ∑ i ∈ T, uL i * vL i
          = ∑ _i ∈ T, a0 * a0 / (Np * Nm) := Finset.sum_congr rfl fun i hi ↦ by
              simp only [uL, vL, hi, not_true_eq_false, ite_false]; ring
        _ = b0 * (a0 * a0 / (Np * Nm)) := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [h1, h2]
    have hprod : μp * μm = -(a0 * b0) := by simp only [μp, μm]; linear_combination -hΔL_sq / 4
    rw [hprod]; ring
  have hL_rank2 : ∀ i j : Fin n, L i j = μp * uL i * uL j + μm * vL i * vL j := fun i j ↦ by
    simp only [L, Matrix.of_apply, uL, vL]
    have hμp0 : μp ≠ 0 := hμp_pos.ne'; have hμm0 : μm ≠ 0 := hμm_neg.ne
    have ha00 : a0 ≠ 0 := ha0_pos.ne'; have hΔL0 : ΔL ≠ 0 := hΔL_pos.ne'
    have hmid : μp * (a0 / Np) * (μp / Np) + μm * (a0 / Nm) * (μm / Nm) = 1 := by
      have h1 : μp * (a0 / Np) * (μp / Np) = μp / ΔL := by
        rw [show μp * (a0 / Np) * (μp / Np) = μp ^ 2 * a0 / Np ^ 2 by ring, hNp_sq]
        field_simp [ha00, hμp0, hΔL0]
      have h2 : μm * (a0 / Nm) * (μm / Nm) = -(μm / ΔL) := by
        rw [show μm * (a0 / Nm) * (μm / Nm) = μm ^ 2 * a0 / Nm ^ 2 by ring, hNm_sq]
        field_simp [ha00, hμm0, hΔL0]
      rw [h1, h2, ← sub_eq_add_neg, ← sub_div, show μp - μm = ΔL by simp only [μp, μm]; ring,
        div_self hΔL0]
    by_cases hi : i ∈ T <;> by_cases hj : j ∈ T
    · simp only [hi, hj, and_self, ite_true, not_true_eq_false, ite_false]
      have h1 : μp * (a0 / Np) * (a0 / Np) = a0 / ΔL := by
        rw [show μp * (a0 / Np) * (a0 / Np) = μp * a0 ^ 2 / Np ^ 2 by ring, hNp_sq]
        field_simp [ha00, hμp0, hΔL0]
      have h2 : μm * (a0 / Nm) * (a0 / Nm) = -(a0 / ΔL) := by
        rw [show μm * (a0 / Nm) * (a0 / Nm) = μm * a0 ^ 2 / Nm ^ 2 by ring, hNm_sq]
        field_simp [ha00, hμm0, hΔL0]
      linarith only [h1, h2]
    · simp only [hi, hj, and_false, ite_false, not_true_eq_false, not_false_eq_true, ite_true]
      exact hmid.symm
    · simp only [hi, hj, false_and, ite_false, not_true_eq_false, not_false_eq_true, ite_true]
      linarith only [hmid]
    · simp only [hi, hj, and_self, ite_false, not_false_eq_true, ite_true]
      have h1 : μp * (μp / Np) * (μp / Np) = μp ^ 2 / (a0 * ΔL) := by
        rw [show μp * (μp / Np) * (μp / Np) = μp ^ 3 / Np ^ 2 by ring, hNp_sq]
        field_simp [ha00, hμp0, hΔL0]
      have h2 : μm * (μm / Nm) * (μm / Nm) = -(μm ^ 2 / (a0 * ΔL)) := by
        rw [show μm * (μm / Nm) * (μm / Nm) = μm ^ 3 / Nm ^ 2 by ring, hNm_sq]
        field_simp [ha00, hμm0, hΔL0]
      rw [h1, h2, ← sub_eq_add_neg, ← sub_div,
        show μp ^ 2 - μm ^ 2 = a0 * ΔL by simp only [μp, μm]; ring,
        div_self (mul_ne_zero ha00 hΔL0)]
  have hL_mulVec : ∀ x : Fin n → ℝ,
      L *ᵥ x = (μp * dotProduct uL x) • uL + (μm * dotProduct vL x) • vL := fun x ↦ by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hL_rank2,
      add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1 <;> exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hL_quad : ∀ x : Fin n → ℝ,
      dotProduct x (L *ᵥ x) = μp * (dotProduct uL x) ^ 2 + μm * (dotProduct vL x) ^ 2 := fun x ↦ by
    rw [hL_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dotProduct_comm x uL, dotProduct_comm x vL]; ring
  have hdecomp : ∀ x : Fin n → ℝ,
      let α := dotProduct uL x
      let β := dotProduct vL x
      let w := x - α • uL - β • vL
      dotProduct w uL = 0 ∧ dotProduct w vL = 0 ∧
        dotProduct x x = α ^ 2 + β ^ 2 + dotProduct w w := fun x ↦ by
    intro α β w
    have hwu : dotProduct w uL = 0 := by
      simp only [w, sub_dotProduct, smul_dotProduct, smul_eq_mul, huL_unit,
        dotProduct_comm vL uL, huvL_orth, dotProduct_comm x uL, α]; ring
    have hwv : dotProduct w vL = 0 := by
      simp only [w, sub_dotProduct, smul_dotProduct, smul_eq_mul, hvL_unit,
        huvL_orth, dotProduct_comm x vL, β]; ring
    have hxx : dotProduct x x = α ^ 2 + β ^ 2 + dotProduct w w := by
      have hx : x = w + α • uL + β • vL := by simp only [w]; abel
      conv_lhs => rw [hx]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        huL_unit, hvL_unit, huvL_orth, dotProduct_comm vL uL, hwu, hwv,
        dotProduct_comm uL w, dotProduct_comm vL w]
      ring
    exact ⟨hwu, hwv, hxx⟩
  exact ⟨⟨L, a0, ΔL, μp, μm, Np, Nm, uL, vL, ha0_pos, hΔL_pos, hμp_pos, hμm_neg, hNp_pos,
    hNm_pos, hNp_sq, hNm_sq, ha0_close, hΔL_close, hμp_close, hμm_close, rfl, rfl, huL_unit,
    hvL_unit, huvL_orth, hL_mulVec, hL_quad, hE_op, hE_quad, hdecomp⟩⟩

private lemma exists_eigApproxData {n : ℕ} (hn : 100 ≤ n) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / 1000) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : Finset (Fin n))
    (hT_card : |(T.card : ℝ) - (n : ℝ) / 3| ≤ ε * (n : ℝ))
    (hfrob : ∑ i : Fin n, ∑ j : Fin n,
      (G.adjMatrix ℝ i j - if i ∈ T ∧ j ∈ T then 0 else 1) ^ 2 ≤ ε ^ 2 * (n : ℝ) ^ 2) :
    Nonempty (EigApproxData G ε) := by
  obtain ⟨⟨L, a0, ΔL, μp, μm, Np, Nm, uL, vL, ha0_pos, hΔL_pos, hμp_pos, hμm_neg, hNp_pos,
    hNm_pos, hNp_sq, hNm_sq, ha0_close, hΔL_close, hμp_close, hμm_close, huL_def, hvL_def,
    huL_unit, hvL_unit, huvL_orth, hL_mulVec, hL_quad, hE_op, hE_quad, hdecomp⟩⟩ :=
    exists_rank2Model hn hε0 hε1 G T hT_card hfrob
  have hn_pos : (0 : ℝ) < n := by positivity
  set A : Matrix (Fin n) (Fin n) ℝ := G.adjMatrix ℝ
  have hA_symm : A.IsSymm := G.isSymm_adjMatrix (α := ℝ)
  have hA_nn : ∀ i j : Fin n, 0 ≤ A i j := fun i j ↦ by
    simp only [A, SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set lam1 : ℝ := hA_symm.maxEigenvalue; set lamn : ℝ := hA_symm.minEigenvalue
  obtain ⟨UA, βA, hUAtUA, hdiagA, hβA_anti, hUA0_nn⟩ :=
    exists_nonneg_orth_eigenbasis_maxEigenvalue (by omega : 1 ≤ n) hA_symm hA_nn
  set u : Fin n → ℝ := fun i ↦ UA i ⟨0, by omega⟩
  have hu_nn : ∀ i, 0 ≤ u i := hUA0_nn
  have hu_unit : dotProduct u u = 1 := by
    have h0 := congrFun (congrFun hUAtUA ⟨0, by omega⟩) ⟨0, by omega⟩
    simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, u] using h0
  have hu_eig : A *ᵥ u = lam1 • u := by
    have hUAUAt : UA * UAᵀ = 1 := mul_eq_one_comm.mp hUAtUA
    have hAU : A * UA = UA * Matrix.diagonal βA := by
      calc A * UA = (UA * UAᵀ) * A * UA := by rw [hUAUAt, Matrix.one_mul]
        _ = UA * (UAᵀ * A * UA) := by simp [Matrix.mul_assoc]
        _ = UA * Matrix.diagonal βA := by rw [hdiagA]
    have hAu : A *ᵥ u = βA ⟨0, by omega⟩ • u := by
      ext i; have h0 := congrFun (congrFun hAU i) ⟨0, by omega⟩
      rw [Matrix.mul_diagonal] at h0
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, u, mul_comm] using h0
    have hβ0_eq_lam1 : βA ⟨0, by omega⟩ = lam1 := by
      refine le_antisymm ?_ ?_
      · exact (hA_symm.eigenvalue_mem_Icc_of_mulVec_eq_smul
          (fun h0 ↦ by rw [h0] at hu_unit; simp at hu_unit) hAu).right
      · obtain ⟨x, hx1, hAx⟩ := hA_symm.exists_unit_eigenvector_maxEigenvalue
        set y := UAᵀ *ᵥ x
        have hy1 : dotProduct y y = 1 := by
          calc dotProduct (UAᵀ *ᵥ x) (UAᵀ *ᵥ x)
              = dotProduct x (UA *ᵥ (UAᵀ *ᵥ x)) := by
                  conv_rhs => rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
            _ = dotProduct x x := by rw [Matrix.mulVec_mulVec, hUAUAt, Matrix.one_mulVec]
            _ = 1 := hx1
        have hray : lam1 = ∑ k : Fin n, βA k * (y k) ^ 2 := by
          have h1 : dotProduct x (A *ᵥ x) = lam1 := by
            rw [hAx, dotProduct_smul, hx1, smul_eq_mul, mul_one]
          have h2 : dotProduct x (A *ᵥ x) = dotProduct y ((UAᵀ * A * UA) *ᵥ y) := by
            have hx_eq : x = UA *ᵥ y := by
              simp only [y, Matrix.mulVec_mulVec, hUAUAt, Matrix.one_mulVec]
            calc dotProduct x (A *ᵥ x) = dotProduct (UA *ᵥ y) (A *ᵥ (UA *ᵥ y)) := by rw [hx_eq]
              _ = dotProduct y (UAᵀ *ᵥ (A *ᵥ (UA *ᵥ y))) := by
                    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
                      dotProduct_comm]
              _ = dotProduct y ((UAᵀ * A * UA) *ᵥ y) := by
                    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          rw [← h1, h2, hdiagA]; simp only [dotProduct, Matrix.mulVec_diagonal, sq]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hray]
        calc ∑ k : Fin n, βA k * (y k) ^ 2
            ≤ ∑ k : Fin n, βA ⟨0, by omega⟩ * (y k) ^ 2 := Finset.sum_le_sum fun k _ ↦
                mul_le_mul_of_nonneg_right
                  (hβA_anti (show (⟨0, by omega⟩ : Fin n) ≤ k from Nat.zero_le _)) (sq_nonneg _)
          _ = βA ⟨0, by omega⟩ := by
                rw [← Finset.mul_sum, show ∑ k : Fin n, (y k) ^ 2 = 1 by
                  simpa [dotProduct, sq] using hy1, mul_one]
    rwa [hβ0_eq_lam1] at hAu
  obtain ⟨v0, hv0_unit, hv0_eig⟩ := hA_symm.exists_unit_eigenvector_minEigenvalue
  set v : Fin n → ℝ := if 0 ≤ dotProduct vL v0 then v0 else -v0
  have hv_unit : dotProduct v v = 1 := by
    by_cases h : 0 ≤ dotProduct vL v0 <;> simp [v, h, hv0_unit]
  have hv_eig : A *ᵥ v = lamn • v := by
    by_cases h : 0 ≤ dotProduct vL v0
    · simp only [v, h, ite_true]; exact hv0_eig
    · simp only [v, h, ite_false, Matrix.mulVec_neg, smul_neg]; exact congrArg Neg.neg hv0_eig
  have hv_sign : 0 ≤ dotProduct vL v := by
    by_cases h : 0 ≤ dotProduct vL v0
    · simp only [v, h, ite_true]
    · simp only [v, h, ite_false, dotProduct_neg]; linarith only [h]
  have hu_sign : 0 ≤ dotProduct uL u := by
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ (hu_nn i)
    rw [huL_def]; by_cases hi : i ∈ T
    · simp only [hi, not_true_eq_false, ite_false]; exact div_nonneg ha0_pos.le hNp_pos.le
    · simp only [hi, not_false_eq_true, ite_true]; exact div_nonneg hμp_pos.le hNp_pos.le
  have hlam1_close : |lam1 - μp| ≤ ε * (n : ℝ) := by
    have hhi : lam1 ≤ μp + ε * (n : ℝ) := by
      have h1 := hE_quad u hu_unit
      have hAu : dotProduct u (A *ᵥ u) = lam1 := by
        rw [hu_eig, dotProduct_smul, hu_unit, smul_eq_mul, mul_one]
      have hLu_le : dotProduct u (L *ᵥ u) ≤ μp := by
        rw [hL_quad]
        have hα_le : (dotProduct uL u) ^ 2 ≤ 1 := by
          have : 0 ≤ dotProduct (u - dotProduct uL u • uL - dotProduct vL u • vL)
              (u - dotProduct uL u • uL - dotProduct vL u • vL) :=
            Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
          nlinarith only [(hdecomp u).right.right, hu_unit, sq_nonneg (dotProduct vL u), this]
        nlinarith only [hα_le, hμp_pos, hμm_neg, sq_nonneg (dotProduct vL u)]
      linarith only [(abs_le.mp h1).right, hAu, hLu_le]
    have hlo : μp - ε * (n : ℝ) ≤ lam1 := by
      have h1 := hE_quad uL huL_unit
      have hAuL : dotProduct uL (A *ᵥ uL) ≤ lam1 := by
        simpa [huL_unit] using hA_symm.dotProduct_mulVec_le_maxEigenvalue_mul uL
      have hLuL : dotProduct uL (L *ᵥ uL) = μp := by
        rw [hL_quad, huL_unit, dotProduct_comm vL uL, huvL_orth]; ring
      linarith only [(abs_le.mp h1).left, hAuL, hLuL]
    exact abs_le.mpr ⟨by linarith only [hlo], by linarith only [hhi]⟩
  have hlamn_close : |lamn - μm| ≤ ε * (n : ℝ) := by
    have hlo : μm - ε * (n : ℝ) ≤ lamn := by
      have h1 := hE_quad v hv_unit
      have hAv : dotProduct v (A *ᵥ v) = lamn := by
        rw [hv_eig, dotProduct_smul, hv_unit, smul_eq_mul, mul_one]
      have hLv_ge : μm ≤ dotProduct v (L *ᵥ v) := by
        rw [hL_quad]
        have hβ_le : (dotProduct vL v) ^ 2 ≤ 1 := by
          have : 0 ≤ dotProduct (v - dotProduct uL v • uL - dotProduct vL v • vL)
              (v - dotProduct uL v • uL - dotProduct vL v • vL) :=
            Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
          nlinarith only [(hdecomp v).right.right, hv_unit, sq_nonneg (dotProduct uL v), this]
        nlinarith only [hβ_le, hμp_pos, hμm_neg, sq_nonneg (dotProduct uL v)]
      linarith only [(abs_le.mp h1).left, hAv, hLv_ge]
    have hhi : lamn ≤ μm + ε * (n : ℝ) := by
      have h1 := hE_quad vL hvL_unit
      have hAvL : lamn ≤ dotProduct vL (A *ᵥ vL) := by
        simpa [hvL_unit] using hA_symm.minEigenvalue_mul_dotProduct_le vL
      have hLvL : dotProduct vL (L *ᵥ vL) = μm := by
        rw [hL_quad, hvL_unit, huvL_orth]; ring
      linarith only [(abs_le.mp h1).right, hAvL, hLvL]
    exact abs_le.mpr ⟨by linarith only [hlo], by linarith only [hhi]⟩
  have hlp_close : |lam1 / (n : ℝ) - lpIdeal| ≤ 2 * ε := by
    have h1 : |lam1 / (n : ℝ) - μp / (n : ℝ)| ≤ ε := by
      rw [← sub_div, abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]; exact hlam1_close
    have htri := abs_add_le (lam1 / (n : ℝ) - μp / (n : ℝ)) (μp / (n : ℝ) - lpIdeal)
    rw [sub_add_sub_cancel] at htri; linarith only [htri, h1, hμp_close]
  have hlm_close : |-lamn / (n : ℝ) - lmIdeal| ≤ 2 * ε := by
    have h1 : |-lamn / (n : ℝ) - (-μm / (n : ℝ))| ≤ ε := by
      rw [show -lamn / (n : ℝ) - -μm / (n : ℝ) = -(lamn - μm) / (n : ℝ) by ring,
        abs_div, abs_neg, abs_of_pos hn_pos, div_le_iff₀ hn_pos]; exact hlamn_close
    have htri := abs_add_le (-lamn / (n : ℝ) - (-μm / (n : ℝ))) (-μm / (n : ℝ) - lmIdeal)
    rw [sub_add_sub_cancel] at htri; linarith only [htri, h1, hμm_close]
  have hvuL_orth : dotProduct vL uL = 0 := by rw [dotProduct_comm]; exact huvL_orth
  have hu_uL : ∑ i : Fin n, (u i - uL i) ^ 2 ≤ (4 * ε) ^ 2 := by
    have hμp_ge : (4 / 5 : ℝ) * (n : ℝ) ≤ μp := (le_div_iff₀ hn_pos).mp
      (by linarith only [(abs_le.mp hμp_close).left, ideal_bounds.left, hε1])
    refine rank2_eigvec_perturbation huL_unit hvL_unit huvL_orth hL_mulVec hu_unit hu_eig hu_sign
      (hE_op u hu_unit) hlam1_close hε0 hn_pos (gap := 4 / 5) (K := 7) (by norm_num) ?_ ?_
      (by norm_num) (by linarith only [hε1]) (by norm_num)
    · rw [abs_of_pos (by linarith only [hμp_pos, hμm_neg])]; linarith only [hμp_ge, hμm_neg]
    · rw [abs_of_pos hμp_pos]; exact hμp_ge
  have hv_vL : ∑ i : Fin n, (v i - vL i) ^ 2 ≤ (14 * ε) ^ 2 := by
    have hμm_ge : (19 / 100 : ℝ) * (n : ℝ) ≤ -μm := (le_div_iff₀ hn_pos).mp
      (by linarith only [(abs_le.mp hμm_close).left, ideal_bounds.right.right.left, hε1])
    have hL_swap : ∀ y : Fin n → ℝ,
        L *ᵥ y = (μm * dotProduct vL y) • vL + (μp * dotProduct uL y) • uL := fun y ↦ by
      rw [hL_mulVec, add_comm]
    refine rank2_eigvec_perturbation hvL_unit huL_unit hvuL_orth hL_swap hv_unit hv_eig hv_sign
      (hE_op v hv_unit) hlamn_close hε0 hn_pos (gap := 19 / 100) (K := 115) (by norm_num) ?_ ?_
      (by norm_num) (by linarith only [hε1]) (by norm_num)
    · rw [abs_of_neg (by linarith only [hμp_pos, hμm_neg])]; linarith only [hμm_ge, hμp_pos]
    · rw [abs_of_neg hμm_neg]; exact hμm_ge
  obtain ⟨huL_ideal, hvL_ideal⟩ := ideal_model_l2_approx hn_pos hε0 hε1 T ha0_pos hΔL_pos
    hμp_pos hμm_neg hNp_pos hNm_pos hNp_sq hNm_sq ha0_close hΔL_close hμp_close hμm_close
  have hl2_tri : ∀ (f g h : Fin n → ℝ) (a b : ℝ), 0 ≤ a → 0 ≤ b →
      ∑ i, (f i - g i) ^ 2 ≤ a ^ 2 → ∑ i, (g i - h i) ^ 2 ≤ b ^ 2 →
      ∑ i, (f i - h i) ^ 2 ≤ (a + b) ^ 2 := fun f g h a b ha hb hfg hgh ↦ by
    have hcs := sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ f i - g i) (fun i ↦ g i - h i)
    have h1 : Real.sqrt (∑ i : Fin n, (f i - g i) ^ 2) ≤ a := by
      rw [← Real.sqrt_sq ha]; exact Real.sqrt_le_sqrt hfg
    have h2 : Real.sqrt (∑ i : Fin n, (g i - h i) ^ 2) ≤ b := by
      rw [← Real.sqrt_sq hb]; exact Real.sqrt_le_sqrt hgh
    have hexp : ∑ i : Fin n, (f i - h i) ^ 2 = (∑ i, (f i - g i) ^ 2) +
        2 * (∑ i, (f i - g i) * (g i - h i)) + ∑ i, (g i - h i) ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hexp]
    have hprod : ∑ i : Fin n, (f i - g i) * (g i - h i) ≤ a * b :=
      (le_abs_self _).trans (hcs.trans (mul_le_mul h1 h2 (Real.sqrt_nonneg _) ha))
    nlinarith only [hfg, hgh, hprod]
  have hu_approx : ∑ i : Fin n,
      (u i - (if i ∉ T then c1Ideal else c3Ideal) / Real.sqrt n) ^ 2 ≤ (25 * ε) ^ 2 := by
    have h := hl2_tri u uL (fun i ↦ (if i ∉ T then c1Ideal else c3Ideal) / Real.sqrt n)
      (4 * ε) (18 * ε) (by positivity) (by positivity) hu_uL (by rw [huL_def]; exact huL_ideal)
    nlinarith only [h, sq_nonneg ε]
  have hv_approx : ∑ i : Fin n,
      (v i - (if i ∉ T then -c2Ideal else c4Ideal) / Real.sqrt n) ^ 2 ≤ (50 * ε) ^ 2 := by
    have h := hl2_tri v vL (fun i ↦ (if i ∉ T then -c2Ideal else c4Ideal) / Real.sqrt n)
      (14 * ε) (35 * ε) (by positivity) (by positivity) hv_vL (by rw [hvL_def]; exact hvL_ideal)
    nlinarith only [h, sq_nonneg ε]
  exact ⟨⟨T, hT_card, u, v, hu_nn, hu_unit, hv_unit, hu_eig, hv_eig, hlp_close, hlm_close,
    hu_approx, hv_approx⟩⟩

/-- **Quantitative extremal eigenvalue and eigenvector stability for high-spread graphs**: for every
`ε > 0`, every sufficiently large simple graph `G` on `Fin n` with
`(2 * n - 1) / √3 < G.graphSpread` admits a vertex subset `T` with `|T.card - n / 3| ≤ ε * n`
and unit top/bottom adjacency eigenvectors `u ≥ 0` and `v` whose eigenvalues and entries
approximate those of the ideal `2/3 : 1/3` split graph to within `O(ε)`. -/
theorem graphSpread_eigenvector_stability :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 100 ≤ N₀ ∧ ∀ ⦃n : ℕ⦄, N₀ ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (2 * (n : ℝ) - 1) / Real.sqrt 3 < G.graphSpread →
        ∃ (T : Finset (Fin n)) (u v : Fin n → ℝ),
          |(T.card : ℝ) - (n : ℝ) / 3| ≤ ε * (n : ℝ) ∧
          (∀ i, 0 ≤ u i) ∧ dotProduct u u = 1 ∧ dotProduct v v = 1 ∧
          G.adjMatrix ℝ *ᵥ u = (G.isSymm_adjMatrix (α := ℝ)).maxEigenvalue • u ∧
          G.adjMatrix ℝ *ᵥ v = (G.isSymm_adjMatrix (α := ℝ)).minEigenvalue • v ∧
          |(G.isSymm_adjMatrix (α := ℝ)).maxEigenvalue / (n : ℝ) -
              (1 + Real.sqrt 3) / 3| ≤ 2 * ε ∧
          |-(G.isSymm_adjMatrix (α := ℝ)).minEigenvalue / (n : ℝ) -
              (Real.sqrt 3 - 1) / 3| ≤ 2 * ε ∧
          ∑ i : Fin n,
            (u i - (if i ∉ T then Real.sqrt ((3 + Real.sqrt 3) / 4)
              else Real.sqrt ((3 - Real.sqrt 3) / 2)) / Real.sqrt n) ^ 2 ≤ (25 * ε) ^ 2 ∧
          ∑ i : Fin n,
            (v i - (if i ∉ T then -Real.sqrt ((3 - Real.sqrt 3) / 4)
              else Real.sqrt ((3 + Real.sqrt 3) / 2)) / Real.sqrt n) ^ 2 ≤ (50 * ε) ^ 2 := by
  intro ε hε
  set ε' : ℝ := min ε (1 / 1000)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_le1 : ε' ≤ 1 / 1000 := min_le_right _ _
  obtain ⟨N₁, _, hN₁⟩ := graphSpread_frobenius_stability ε' hε'_pos
  refine ⟨max N₁ 100, le_max_right N₁ 100, fun {n} hn G _ hsp ↦ ?_⟩
  obtain ⟨T, hT_card, hfrob⟩ := hN₁ (le_trans (le_max_left N₁ 100) hn) G hsp
  obtain ⟨D⟩ := exists_eigApproxData (le_trans (le_max_right N₁ 100) hn) hε'_pos hε'_le1 G T
    hT_card hfrob
  refine ⟨D.T, D.u, D.v, D.hT_card.trans (mul_le_mul_of_nonneg_right hε'_le (Nat.cast_nonneg n)),
    D.hu_nn, D.hu_unit, D.hv_unit, D.hu_eig, D.hv_eig,
    D.hlp_close.trans (by linarith only [hε'_le]),
    D.hlm_close.trans (by linarith only [hε'_le]),
    D.hu_approx.trans (by nlinarith only [hε'_pos, hε'_le]),
    D.hv_approx.trans (by nlinarith only [hε'_pos, hε'_le])⟩

end EigenvectorApprox

end PaperLib
