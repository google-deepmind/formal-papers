/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.ToeplitzSymbol
public import PaperLib.NumericalAnalysis.LinearAlgebra.RugeStubenMultigrid.Convergence

/-!
# Full-Weighting Prolongation and Kronecker Laplacian Two-Grid Approximation

This module develops 1D and 2D full-weighting restriction and prolongation operators and their
Ruge–Stüben approximation bounds against 1D and 2D discrete Dirichlet Laplacians under standard
Lean axioms, building on `PaperLib.NumericalAnalysis.LinearAlgebra.RugeStubenMultigrid.Convergence`
and `PaperLib.Analysis.Matrix.ToeplitzSymbol`.

## Main definitions

* `PaperLib.Matrix.fullWeighting1D`: the `[1, 2, 1]` 1D full-weighting restriction matrix
  `Fin (N / 2) × Fin N → ℝ`.
* `PaperLib.Matrix.fullWeighting2D`: the 2D Kronecker-product full-weighting restriction matrix
  `fullWeighting1D N ⊗ₖ fullWeighting1D N`.

## Main results

* `PaperLib.Matrix.injective_mulVec_transpose_fullWeighting1D`,
  `PaperLib.Matrix.injective_mulVec_transpose_fullWeighting2D`: full column rank (injectivity) of
  the 1D and 2D full-weighting prolongation operators.
* `PaperLib.Matrix.exists_dotProduct_sub_fullWeighting1D_le`,
  `PaperLib.Matrix.exists_dotProduct_sub_fullWeighting2D_le`: sharp quadratic-form approximation
  inequalities against the 1D and 2D discrete Dirichlet Laplacians.
* `PaperLib.Matrix.rugeStuben_twoGrid_approximation_kron_laplacian`: `A`-energy approximation
  property for matrices with constant positive diagonal dominating the 2D Kronecker Laplacian.
* `PaperLib.Matrix.exists_rugeStuben_twoGrid_witness_fin_three`: explicit quantitative two-grid
  contraction witness on a `3 × 3` grid coarsened to `1 × 1`.

## References

* A. Brandt, *Algebraic multigrid theory: The symmetric case*, Applied Mathematics and
  Computation 19 (1986), 23–56, doi:10.1016/0096-3003(86)90095-0.
* K. Stüben, *A review of algebraic multigrid*, Journal of Computational and Applied Mathematics
  128 (2001), 281–309, doi:10.1016/S0377-0427(00)00516-1.
* Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM (2003),
  ISBN 978-0-89871-534-7, doi:10.1137/1.9780898718003.
* A. Greenbaum, *Iterative Methods for Solving Linear Systems*, SIAM (1997),
  ISBN 978-0-89871-393-0, doi:10.1137/1.9781611970937.
* Yang Hu, Juan Zhang, *Data-driven accelerated multigrid method for Riesz space fractional
  diffusion equations*, arXiv:2610.27017 (2026) (source licensed under CC BY 4.0).
-/

public section

open _root_.Matrix
open scoped ENNReal Kronecker MatrixOrder

namespace PaperLib.Matrix

/-! ### 1. 1D and 2D full-weighting prolongation and Kronecker Laplacian approximation -/

section FullWeighting

/-- The 1D full-weighting restriction matrix `fullWeighting1D N : Matrix (Fin (N / 2)) (Fin N) ℝ`
with `(r, c)` entry `1` at `c = 2r`, `2` at `c = 2r + 1`, `1` at `c = 2r + 2`, and `0` otherwise. -/
@[expose]
def fullWeighting1D (N : ℕ) : Matrix (Fin (N / 2)) (Fin N) ℝ :=
  Matrix.of fun r c ↦
    if c.val = 2 * r.val then 1 else if c.val = 2 * r.val + 1 then 2
    else if c.val = 2 * r.val + 2 then 1 else 0

/-- Definitional expansion of `fullWeighting1D`. -/
theorem fullWeighting1D_def (N : ℕ) :
    fullWeighting1D N = Matrix.of fun r c ↦
      if c.val = 2 * r.val then 1 else if c.val = 2 * r.val + 1 then 2
      else if c.val = 2 * r.val + 2 then 1 else 0 := rfl

/-- Entrywise formula for `fullWeighting1D`. -/
@[grind =]
theorem fullWeighting1D_apply (N : ℕ) (r : Fin (N / 2)) (c : Fin N) :
    fullWeighting1D N r c =
      if c.val = 2 * r.val then 1 else if c.val = 2 * r.val + 1 then 2
      else if c.val = 2 * r.val + 2 then 1 else 0 := rfl

/-- The 2D full-weighting restriction matrix
`fullWeighting2D N = fullWeighting1D N ⊗ₖ fullWeighting1D N`. -/
@[expose]
def fullWeighting2D (N : ℕ) : Matrix (Fin (N / 2) × Fin (N / 2)) (Fin N × Fin N) ℝ :=
  fullWeighting1D N ⊗ₖ fullWeighting1D N

/-- Definitional expansion of `fullWeighting2D`. -/
theorem fullWeighting2D_def (N : ℕ) :
    fullWeighting2D N = fullWeighting1D N ⊗ₖ fullWeighting1D N := rfl

/-- Entrywise formula for `fullWeighting2D`. -/
@[grind =]
theorem fullWeighting2D_apply (N : ℕ) (r₁ r₂ : Fin (N / 2)) (c₁ c₂ : Fin N) :
    fullWeighting2D N (r₁, r₂) (c₁, c₂) =
      fullWeighting1D N r₁ c₁ * fullWeighting1D N r₂ c₂ := rfl

private lemma transpose_fullWeighting1D_mulVec_odd (N : ℕ) (e_H : Fin (N / 2) → ℝ) (c : Fin N)
    (hc : ¬ Even c.val) :
    ((fullWeighting1D N)ᵀ *ᵥ e_H) c =
      2 * e_H ⟨c.val / 2, by have := c.isLt; have := Nat.not_even_iff.mp hc; omega⟩ := by
  have hc_lt := c.isLt; have hc_mod : c.val % 2 = 1 := Nat.not_even_iff.mp hc
  let r₀ : Fin (N / 2) := ⟨c.val / 2, by omega⟩
  rw [mulVec, dotProduct, Finset.sum_eq_single r₀]
  · simp only [Matrix.transpose_apply, fullWeighting1D_apply, r₀]; split_ifs <;> first | omega | rfl
  · intro r _ hr; have hr_val : r.val ≠ c.val / 2 := fun h ↦ hr (Fin.ext h)
    simp only [Matrix.transpose_apply, fullWeighting1D_apply]
    split_ifs <;> first | omega | rw [zero_mul]
  · intro hm; exact (hm (Finset.mem_univ r₀)).elim

private lemma transpose_fullWeighting1D_mulVec_even (N : ℕ) (e_H : Fin (N / 2) → ℝ) (c : Fin N)
    (hc : Even c.val) :
    ((fullWeighting1D N)ᵀ *ᵥ e_H) c =
      (if h : c.val + 1 < N then
        e_H ⟨c.val / 2, by have := Nat.even_iff.mp hc; omega⟩ else 0) +
      (if h : 0 < c.val then
        e_H ⟨c.val / 2 - 1, by have := c.isLt; omega⟩ else 0) := by
  have hc_lt := c.isLt; rcases hc with ⟨k, hk⟩
  have hc2 : 2 * (c.val / 2) = c.val := by rw [hk]; omega
  rw [mulVec, dotProduct]
  have hterm : ∀ r : Fin (N / 2), (fullWeighting1D N)ᵀ c r * e_H r =
      (if c.val = 2 * r.val then e_H r else 0) +
        (if c.val = 2 * r.val + 2 then e_H r else 0) := fun r ↦ by
    simp only [Matrix.transpose_apply, fullWeighting1D_apply]; split_ifs <;> first | omega | simp
  simp_rw [hterm, Finset.sum_add_distrib]; congr 1
  · split_ifs with hlt
    · have hk1 : c.val / 2 < N / 2 := by rw [hk]; omega
      let r₁ : Fin (N / 2) := ⟨c.val / 2, hk1⟩
      rw [Finset.sum_eq_single r₁]
      · exact ite_eq_left hc2.symm
      · intro r _ hr
        have hr_val : r.val ≠ c.val / 2 := fun h ↦ hr (Fin.ext h); exact ite_eq_right (by omega)
      · intro hm; exact (hm (Finset.mem_univ r₁)).elim
    · exact Finset.sum_eq_zero fun r _ ↦ ite_eq_right (by have := r.isLt; omega)
  · split_ifs with hpos
    · let r₂ : Fin (N / 2) := ⟨c.val / 2 - 1, by omega⟩
      rw [Finset.sum_eq_single r₂]
      · exact ite_eq_left (by dsimp [r₂]; omega)
      · intro r _ hr
        have hr_val : r.val ≠ c.val / 2 - 1 := fun h ↦ hr (Fin.ext h); exact ite_eq_right (by omega)
      · intro hm; exact (hm (Finset.mem_univ r₂)).elim
    · exact Finset.sum_eq_zero fun r _ ↦ ite_eq_right (by omega)

/-- **Full column rank / transpose injectivity of 1D full-weighting prolongation**:
`Function.Injective (fullWeighting1D N)ᵀ.mulVec` for every `N : ℕ`. -/
theorem injective_mulVec_transpose_fullWeighting1D (N : ℕ) :
    Function.Injective (fullWeighting1D N)ᵀ.mulVec := by
  intro u v huv; ext r; have hr_lt := r.isLt
  let c : Fin N := ⟨2 * r.val + 1, by omega⟩
  have hc_val : c.val = 2 * r.val + 1 := rfl
  have hc_odd : ¬ Even c.val := by rw [Nat.not_even_iff, hc_val]; omega
  have hc_eq := congr_fun huv c
  rw [transpose_fullWeighting1D_mulVec_odd N u c hc_odd,
    transpose_fullWeighting1D_mulVec_odd N v c hc_odd] at hc_eq
  have hr_eq : ∀ h, (⟨c.val / 2, h⟩ : Fin (N / 2)) = r := fun h ↦ by
    apply Fin.ext; change c.val / 2 = r.val; rw [hc_val]; omega
  have hu_eq : ∀ h, u ⟨c.val / 2, h⟩ = u r := fun h ↦ congrArg u (hr_eq h)
  have hv_eq : ∀ h, v ⟨c.val / 2, h⟩ = v r := fun h ↦ congrArg v (hr_eq h)
  rw [hu_eq _, hv_eq _] at hc_eq; linarith

/-- **Full column rank / transpose injectivity of 2D full-weighting prolongation**:
`Function.Injective (fullWeighting2D N)ᵀ.mulVec` for every `N : ℕ`. -/
theorem injective_mulVec_transpose_fullWeighting2D (N : ℕ) :
    Function.Injective (fullWeighting2D N)ᵀ.mulVec := by
  intro u v huv; ext ⟨r₁, r₂⟩; have hr₁_lt := r₁.isLt; have hr₂_lt := r₂.isLt
  let c₁ : Fin N := ⟨2 * r₁.val + 1, by omega⟩; let c₂ : Fin N := ⟨2 * r₂.val + 1, by omega⟩
  have heval : ∀ w : Fin (N / 2) × Fin (N / 2) → ℝ,
      ((fullWeighting2D N)ᵀ *ᵥ w) (c₁, c₂) = 4 * w (r₁, r₂) := fun w ↦ by
    rw [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single r₁]
    · rw [Finset.sum_eq_single r₂]
      · simp only [Matrix.transpose_apply, fullWeighting2D_apply, fullWeighting1D_apply, c₁, c₂]
        split_ifs <;> first | omega | ring
      · intro s₂ _ hs₂; have hs₂_val : s₂.val ≠ r₂.val := fun h ↦ hs₂ (Fin.ext h)
        simp only [Matrix.transpose_apply, fullWeighting2D_apply, fullWeighting1D_apply, c₁, c₂]
        split_ifs <;> first | omega | ring
      · intro hm; exact (hm (Finset.mem_univ r₂)).elim
    · intro s₁ _ hs₁; refine Finset.sum_eq_zero fun s₂ _ ↦ ?_
      have hs₁_val : s₁.val ≠ r₁.val := fun h ↦ hs₁ (Fin.ext h)
      simp only [Matrix.transpose_apply, fullWeighting2D_apply, fullWeighting1D_apply, c₁, c₂]
      split_ifs <;> first | omega | ring
    · intro hm; exact (hm (Finset.mem_univ r₁)).elim
  have hc_eq := congr_fun huv (c₁, c₂); rw [heval u, heval v] at hc_eq; linarith

private noncomputable def fullWeighting1DInterp (N : ℕ) (v : Fin N → ℝ) : Fin (N / 2) → ℝ :=
  fun r ↦ (1 / 2 : ℝ) * v ⟨2 * r.val + 1, by omega⟩

private lemma sum_adj_eq (M : ℕ) (f : Fin (M + 1) → Fin (M + 1) → ℝ) :
    (∑ i : Fin (M + 1), ∑ j : Fin (M + 1), if i.val + 1 = j.val then f i j else 0) =
      ∑ k : Fin M, f k.castSucc k.succ := by
  rw [Fin.sum_univ_castSucc]
  have hlast : (∑ j : Fin (M + 1),
      if (Fin.last M).val + 1 = j.val then f (Fin.last M) j else 0) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by have := j.isLt; simp; omega)
  rw [hlast, add_zero]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single k.succ]
  · simp
  · intro j _ hj; have hj_val : j.val ≠ k.val + 1 := fun h ↦ hj (Fin.ext (by simp [h]))
    exact ite_eq_right (by simp; omega)
  · intro hm; exact (hm (Finset.mem_univ k.succ)).elim

private lemma dotProduct_mulVec_laplacian1D (M : ℕ) (v : Fin (M + 1) → ℝ) :
    dotProduct v
        (realToeplitzSymbol (M + 1) (fun θ ↦ 4 * Real.sin (θ / 2) ^ 2) *ᵥ v) =
      v 0 ^ 2 + (∑ k : Fin M, (v k.succ - v k.castSucc) ^ 2) +
        v ⟨M, Nat.lt_succ_self M⟩ ^ 2 := by
  let L := realToeplitzSymbol (M + 1) (fun θ ↦ 4 * Real.sin (θ / 2) ^ 2)
  have hL_entry : ∀ i j : Fin (M + 1), L i j =
      (if i = j then 2 else 0) + (if i.val + 1 = j.val then -1 else 0) +
        (if j.val + 1 = i.val then -1 else 0) := fun i j ↦ by
    dsimp [L]; rw [realToeplitzSymbol_four_mul_sin_sq_half]
    by_cases hij : i = j
    · subst hij; have h1 : ¬ (i.val + 1 = i.val) := by omega
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right h1]; ring
    · split_ifs <;> first | omega | ring
  have hL_quad : dotProduct v (L *ᵥ v) =
      2 * (∑ i : Fin (M + 1), v i ^ 2) - 2 * (∑ k : Fin M, v k.castSucc * v k.succ) := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    have hterm : ∀ i j : Fin (M + 1), v i * (L i j * v j) =
        (if i = j then 2 * v i ^ 2 else 0) + (if i.val + 1 = j.val then -(v i * v j) else 0) +
          (if j.val + 1 = i.val then -(v i * v j) else 0) := fun i j ↦ by
      rw [hL_entry i j]
      by_cases hij : i = j
      · subst hij; have h1 : ¬ (i.val + 1 = i.val) := by omega
        simp only [↓reduceIte, h1]; ring
      · split_ifs <;> first | omega | ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have hdiag : (∑ i : Fin (M + 1), ∑ j : Fin (M + 1), if i = j then 2 * v i ^ 2 else 0) =
        2 * ∑ i : Fin (M + 1), v i ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp
    have hsup := sum_adj_eq M (fun i j ↦ -(v i * v j))
    have hsub : (∑ i : Fin (M + 1), ∑ j : Fin (M + 1),
        if j.val + 1 = i.val then -(v i * v j) else 0) =
        ∑ k : Fin M, -(v k.succ * v k.castSucc) := by
      rw [Finset.sum_comm]; exact sum_adj_eq M (fun j i ↦ -(v i * v j))
    have hcomm : ∑ k : Fin M, v k.succ * v k.castSucc =
        ∑ k : Fin M, v k.castSucc * v k.succ := Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hdiag, hsup, hsub]
    simp only [Finset.sum_neg_distrib, hcomm]
    ring_nf
    simp only [← Finset.sum_mul]
  have hsq_succ := Fin.sum_univ_succ (fun i : Fin (M + 1) ↦ v i ^ 2)
  have hsq_cast := Fin.sum_univ_castSucc (fun i : Fin (M + 1) ↦ v i ^ 2)
  have hlast_eq : Fin.last M = (⟨M, Nat.lt_succ_self M⟩ : Fin (M + 1)) := rfl
  rw [hlast_eq] at hsq_cast
  have hexp : ∑ k : Fin M, (v k.succ - v k.castSucc) ^ 2 =
      (∑ k : Fin M, v k.succ ^ 2) - 2 * (∑ k : Fin M, v k.castSucc * v k.succ) +
        (∑ k : Fin M, v k.castSucc ^ 2) := by
    simp_rw [fun k : Fin M ↦ show (v k.succ - v k.castSucc) ^ 2 =
      v k.succ ^ 2 - 2 * (v k.castSucc * v k.succ) + v k.castSucc ^ 2 by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change dotProduct v (L *ᵥ v) = _; linarith

private lemma dotProduct_sub_fullWeighting1DInterp_le (N : ℕ) (v : Fin N → ℝ) :
    dotProduct (v - (fullWeighting1D N)ᵀ *ᵥ fullWeighting1DInterp N v)
        (v - (fullWeighting1D N)ᵀ *ᵥ fullWeighting1DInterp N v) ≤
      (1 / 2 : ℝ) *
        dotProduct v (realToeplitzSymbol N (fun θ ↦ 4 * Real.sin (θ / 2) ^ 2) *ᵥ v) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [dotProduct]
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  set e_H := fullWeighting1DInterp (M + 1) v
  set w : Fin (M + 1) → ℝ := v - (fullWeighting1D (M + 1))ᵀ *ᵥ e_H
  let leftBdry : Fin (M + 1) → ℝ := fun c ↦ if c.val = 0 then v 0 ^ 2 else 0
  let rightBdry : Fin (M + 1) → ℝ :=
    fun c ↦ if Even c.val ∧ c.val = M then v ⟨M, Nat.lt_succ_self M⟩ ^ 2 else 0
  let leftEdge : Fin (M + 1) → ℝ :=
    fun c ↦ if h : Even c.val ∧ 0 < c.val then (v c - v ⟨c.val - 1, by omega⟩) ^ 2 else 0
  let rightEdge : Fin (M + 1) → ℝ :=
    fun c ↦ if h : Even c.val ∧ c.val + 1 < M + 1 then (v ⟨c.val + 1, h.2⟩ - v c) ^ 2 else 0
  have hpoint : ∀ c : Fin (M + 1),
      w c ^ 2 ≤ (1 / 2 : ℝ) * (leftBdry c + leftEdge c + rightEdge c + rightBdry c) := by
    intro c; have hc_lt := c.isLt
    by_cases hc : Even c.val
    · have hmod := Nat.even_iff.mp hc
      let vr : ℝ := if h : c.val + 1 < M + 1 then v ⟨c.val + 1, h⟩ else 0
      let vl : ℝ := if h : 0 < c.val then v ⟨c.val - 1, by omega⟩ else 0
      have hPc : ((fullWeighting1D (M + 1))ᵀ *ᵥ e_H) c = (1 / 2 : ℝ) * vr + (1 / 2 : ℝ) * vl := by
        rw [transpose_fullWeighting1D_mulVec_even (M + 1) e_H c hc]; congr 1
        · by_cases h1 : c.val + 1 < M + 1
          · rw [dite_eq_left h1]; dsimp [vr]; rw [dite_eq_left h1]
            simp only [e_H, fullWeighting1DInterp]; congr 2; exact Fin.ext (by simp; omega)
          · rw [dite_eq_right h1]; dsimp [vr]; rw [dite_eq_right h1]; ring
        · by_cases h2 : 0 < c.val
          · rw [dite_eq_left h2]; dsimp [vl]; rw [dite_eq_left h2]
            simp only [e_H, fullWeighting1DInterp]; congr 2; exact Fin.ext (by simp; omega)
          · rw [dite_eq_right h2]; dsimp [vl]; rw [dite_eq_right h2]; ring
      have hle_eq : leftEdge c = if Even c.val ∧ 0 < c.val then (v c - vl) ^ 2 else 0 := by
        dsimp [leftEdge, vl]; by_cases h2 : 0 < c.val
        · rw [dite_eq_left ⟨hc, h2⟩, dite_eq_left h2, ite_eq_left ⟨hc, h2⟩]
        · have hnot : ¬ (Even c.val ∧ 0 < c.val) := fun h ↦ h2 h.2
          rw [dite_eq_right hnot, ite_eq_right hnot]
      have hre_eq : rightEdge c = if Even c.val ∧ c.val + 1 < M + 1 then (vr - v c) ^ 2 else 0 := by
        dsimp [rightEdge, vr]; by_cases h1 : c.val + 1 < M + 1
        · rw [dite_eq_left ⟨hc, h1⟩, dite_eq_left h1, ite_eq_left ⟨hc, h1⟩]
        · have hnot : ¬ (Even c.val ∧ c.val + 1 < M + 1) := fun h ↦ h1 h.2
          rw [dite_eq_right hnot, ite_eq_right hnot]
      have hw_c : w c = v c - ((fullWeighting1D (M + 1))ᵀ *ᵥ e_H) c := rfl
      rw [hw_c, hPc, hle_eq, hre_eq]; dsimp only [leftBdry, rightBdry]
      by_cases hc0 : c.val = 0
      · have h0_eq : (0 : Fin (M + 1)) = c := Fin.ext hc0.symm
        by_cases hlt : c.val + 1 < M + 1
        · have hvl0 : vl = 0 := dite_eq_right (by omega)
          rw [hvl0, ite_eq_left hc0, ite_eq_right (by omega), ite_eq_left ⟨hc, hlt⟩,
            ite_eq_right (by omega), h0_eq]; nlinarith [sq_nonneg vr]
        · have hcM : c.val = M := by omega
          have hM_eq : (⟨M, Nat.lt_succ_self M⟩ : Fin (M + 1)) = c := Fin.ext hcM.symm
          have hvr0 : vr = 0 := dite_eq_right hlt; have hvl0 : vl = 0 := dite_eq_right (by omega)
          rw [hvr0, hvl0, ite_eq_left hc0, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left ⟨hc, hcM⟩, h0_eq, hM_eq]; nlinarith
      · by_cases hlt : c.val + 1 < M + 1
        · rw [ite_eq_right hc0, ite_eq_left ⟨hc, by omega⟩, ite_eq_left ⟨hc, hlt⟩,
            ite_eq_right (by omega)]; nlinarith [sq_nonneg (vr - vl)]
        · have hcM : c.val = M := by omega
          have hM_eq : (⟨M, Nat.lt_succ_self M⟩ : Fin (M + 1)) = c := Fin.ext hcM.symm
          have hvr0 : vr = 0 := dite_eq_right hlt
          rw [hvr0, ite_eq_right hc0, ite_eq_left ⟨hc, by omega⟩, ite_eq_right (by omega),
            ite_eq_left ⟨hc, hcM⟩, hM_eq]; nlinarith [sq_nonneg vl]
    · have hmod := Nat.not_even_iff.mp hc
      have hPc : ((fullWeighting1D (M + 1))ᵀ *ᵥ e_H) c = v c := by
        rw [transpose_fullWeighting1D_mulVec_odd (M + 1) e_H c hc]
        have hc_eq : (⟨2 * (c.val / 2) + 1, by omega⟩ : Fin (M + 1)) = c := Fin.ext (by simp; omega)
        simp only [e_H, fullWeighting1DInterp, hc_eq]; ring
      have hw0 : w c = 0 := by
        change v c - ((fullWeighting1D (M + 1))ᵀ *ᵥ e_H) c = 0; rw [hPc, sub_self]
      rw [hw0]
      have hnonneg : 0 ≤ leftBdry c + leftEdge c + rightEdge c + rightBdry c :=
        add_nonneg (add_nonneg (add_nonneg (by dsimp [leftBdry]; split_ifs <;> positivity)
          (by dsimp [leftEdge]; split_ifs <;> positivity))
          (by dsimp [rightEdge]; split_ifs <;> positivity))
          (by dsimp [rightBdry]; split_ifs <;> positivity)
      linarith
  have hsum_leftBdry : ∑ c : Fin (M + 1), leftBdry c = v 0 ^ 2 := by
    rw [Finset.sum_eq_single 0]
    · simp [leftBdry]
    · intro c _ hc0; have hc_val : c.val ≠ 0 := fun h ↦ hc0 (Fin.ext h)
      simp only [leftBdry, hc_val, ↓reduceIte]
    · intro hm; exact (hm (Finset.mem_univ 0)).elim
  have hsum_rightBdry : ∑ c : Fin (M + 1), rightBdry c ≤ v ⟨M, Nat.lt_succ_self M⟩ ^ 2 := by
    rw [Finset.sum_eq_single ⟨M, Nat.lt_succ_self M⟩]
    · dsimp [rightBdry]; split_ifs <;> [exact le_rfl; exact sq_nonneg _]
    · intro c _ hcM; have hc_val : c.val ≠ M := fun h ↦ hcM (Fin.ext h)
      simp only [rightBdry, hc_val, and_false, ↓reduceIte]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hsum_rightEdge : ∑ c : Fin (M + 1), rightEdge c =
      ∑ k : Fin M, if Even k.val then (v k.succ - v k.castSucc) ^ 2 else 0 := by
    rw [Fin.sum_univ_castSucc]
    have hlast : rightEdge (Fin.last M) = 0 := by
      dsimp [rightEdge]; split_ifs with h <;> [omega; rfl]
    rw [hlast, add_zero]; refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp [rightEdge]
    by_cases hk : Even k.val
    · rw [ite_eq_left hk, dite_eq_left ⟨hk, Nat.succ_lt_succ k.isLt⟩]; rfl
    · rw [ite_eq_right hk, dite_eq_right (fun h ↦ hk h.1)]
  have hsum_leftEdge : ∑ c : Fin (M + 1), leftEdge c =
      ∑ k : Fin M, if ¬ Even k.val then (v k.succ - v k.castSucc) ^ 2 else 0 := by
    rw [Fin.sum_univ_succ]
    have hfirst : leftEdge 0 = 0 := rfl
    rw [hfirst, zero_add]; refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp [leftEdge]
    have hev : Even k.succ.val ↔ ¬ Even k.val := by rw [Fin.val_succ]; exact Nat.even_add_one
    by_cases hk : Even k.val
    · rw [ite_eq_right (not_not.mpr hk), dite_eq_right (fun h ↦ (hev.mp h.1) hk)]
    · rw [ite_eq_left hk, dite_eq_left ⟨hev.mpr hk, Fin.succ_pos k⟩]; rfl
  have hsum_edges : ∑ c : Fin (M + 1), (rightEdge c + leftEdge c) =
      ∑ k : Fin M, (v k.succ - v k.castSucc) ^ 2 := by
    rw [Finset.sum_add_distrib, hsum_rightEdge, hsum_leftEdge, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by by_cases hev : Even k.val <;> simp [hev]
  have hdot_w : dotProduct w w = ∑ c : Fin (M + 1), w c ^ 2 := by
    simp only [dotProduct]; exact Finset.sum_congr rfl fun c _ ↦ (sq (w c)).symm
  rw [hdot_w, dotProduct_mulVec_laplacian1D M v]
  calc ∑ c : Fin (M + 1), w c ^ 2
    _ ≤ ∑ c : Fin (M + 1),
          (1 / 2 : ℝ) * (leftBdry c + leftEdge c + rightEdge c + rightBdry c) :=
        Finset.sum_le_sum fun c _ ↦ hpoint c
    _ = (1 / 2 : ℝ) * ((∑ c : Fin (M + 1), leftBdry c) +
          (∑ c : Fin (M + 1), (rightEdge c + leftEdge c)) +
          (∑ c : Fin (M + 1), rightBdry c)) := by
        rw [← Finset.mul_sum]; congr 1; simp only [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ ↦ by ring
    _ ≤ (1 / 2 : ℝ) * (v 0 ^ 2 + (∑ k : Fin M, (v k.succ - v k.castSucc) ^ 2) +
          v ⟨M, Nat.lt_succ_self M⟩ ^ 2) := by
        rw [hsum_leftBdry, hsum_edges]
        exact mul_le_mul_of_nonneg_left (add_le_add_right hsum_rightBdry _) (by norm_num)

/-- **Exact 1D full-weighting approximation bound**: for every `N : ℕ` and `v : Fin N → ℝ`,
letting `L_N := realToeplitzSymbol N (fun θ ↦ 4 * Real.sin (θ / 2) ^ 2)`, there exists
`e_H : Fin (N / 2) → ℝ` with
`dotProduct (v - (fullWeighting1D N)ᵀ *ᵥ e_H) (v - (fullWeighting1D N)ᵀ *ᵥ e_H) ≤`
`(1 / 2 : ℝ) * dotProduct v (L_N *ᵥ v)`. -/
theorem exists_dotProduct_sub_fullWeighting1D_le (N : ℕ) (v : Fin N → ℝ) :
    let L_N : Matrix (Fin N) (Fin N) ℝ :=
      realToeplitzSymbol N (fun θ ↦ 4 * Real.sin (θ / 2) ^ 2)
    ∃ e_H : Fin (N / 2) → ℝ,
      dotProduct (v - (fullWeighting1D N)ᵀ *ᵥ e_H) (v - (fullWeighting1D N)ᵀ *ᵥ e_H) ≤
        (1 / 2 : ℝ) * dotProduct v (L_N *ᵥ v) :=
  ⟨fullWeighting1DInterp N v, dotProduct_sub_fullWeighting1DInterp_le N v⟩

private lemma dotProduct_transpose_fullWeighting1D_mulVec_le (N : ℕ) (x : Fin (N / 2) → ℝ) :
    dotProduct ((fullWeighting1D N)ᵀ *ᵥ x) ((fullWeighting1D N)ᵀ *ᵥ x) ≤ 8 * dotProduct x x := by
  let P1T := (fullWeighting1D N)ᵀ
  have hnonneg : ∀ c : Fin N, ∀ r : Fin (N / 2), 0 ≤ P1T c r := fun c r ↦ by
    simp only [P1T, Matrix.transpose_apply, fullWeighting1D_apply]; split_ifs <;> norm_num
  have hrow_sum : ∀ c : Fin N, ∑ r : Fin (N / 2), P1T c r ≤ 2 := fun c ↦ by
    have hone : ∑ r : Fin (N / 2), P1T c r = (P1T *ᵥ fun _ : Fin (N / 2) ↦ (1 : ℝ)) c := by
      simp [mulVec, dotProduct]
    rw [hone]; by_cases hc : Even c.val
    · rw [transpose_fullWeighting1D_mulVec_even N _ c hc]; split_ifs <;> norm_num
    · rw [transpose_fullWeighting1D_mulVec_odd N _ c hc]; norm_num
  have hcol_sum : ∀ r : Fin (N / 2), ∑ c : Fin N, P1T c r ≤ 4 := fun r ↦ by
    have hpt : ∀ c : Fin N, P1T c r ≤
        (if c.val = 2 * r.val then 1 else 0) + (if c.val = 2 * r.val + 1 then 2 else 0) +
          (if c.val = 2 * r.val + 2 then 1 else 0) := fun c ↦ by
      simp only [P1T, Matrix.transpose_apply, fullWeighting1D_apply]
      split_ifs <;> first | omega | norm_num
    have hsum_ind : ∀ (k : ℕ) (w : ℝ), 0 ≤ w →
        ∑ c : Fin N, (if c.val = k then w else 0) ≤ w := fun k w hw ↦ by
      by_cases hk : k < N
      · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin N)]
        · simp
        · intro c _ hc; simp [Fin.val_ne_of_ne hc]
        · intro hm; exact (hm (Finset.mem_univ (⟨k, hk⟩ : Fin N))).elim
      · have hzero : ∑ c : Fin N, (if c.val = k then w else 0) = 0 :=
          Finset.sum_eq_zero fun c _ ↦ ite_eq_right (by have := c.isLt; omega)
        linarith
    calc ∑ c : Fin N, P1T c r
      _ ≤ ∑ c : Fin N, ((if c.val = 2 * r.val then 1 else 0) +
            (if c.val = 2 * r.val + 1 then 2 else 0) + (if c.val = 2 * r.val + 2 then 1 else 0)) :=
          Finset.sum_le_sum fun c _ ↦ hpt c
      _ = (∑ c : Fin N, if c.val = 2 * r.val then (1 : ℝ) else 0) +
            (∑ c : Fin N, if c.val = 2 * r.val + 1 then (2 : ℝ) else 0) +
            (∑ c : Fin N, if c.val = 2 * r.val + 2 then (1 : ℝ) else 0) := by
          simp only [Finset.sum_add_distrib]
      _ ≤ 1 + 2 + 1 := add_le_add (add_le_add (hsum_ind _ 1 zero_le_one)
          (hsum_ind _ 2 (by norm_num))) (hsum_ind _ 1 zero_le_one)
      _ = 4 := by norm_num
  have hcs : ∀ c : Fin N, (P1T *ᵥ x) c ^ 2 ≤ 2 * ∑ r : Fin (N / 2), P1T c r * x r ^ 2 := fun c ↦ by
    have hmul : (P1T *ᵥ x) c =
        ∑ r : Fin (N / 2), Real.sqrt (P1T c r) * (Real.sqrt (P1T c r) * x r) := by
      simp only [mulVec, dotProduct]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hnonneg c r)]
    have h1 : (∑ r : Fin (N / 2), Real.sqrt (P1T c r) ^ 2) = ∑ r : Fin (N / 2), P1T c r :=
      Finset.sum_congr rfl fun r _ ↦ Real.sq_sqrt (hnonneg c r)
    have h2 : (∑ r : Fin (N / 2), (Real.sqrt (P1T c r) * x r) ^ 2) =
        ∑ r : Fin (N / 2), P1T c r * x r ^ 2 :=
      Finset.sum_congr rfl fun r _ ↦ by rw [mul_pow, Real.sq_sqrt (hnonneg c r)]
    rw [hmul]
    calc (∑ r : Fin (N / 2), Real.sqrt (P1T c r) * (Real.sqrt (P1T c r) * x r)) ^ 2
      _ ≤ (∑ r : Fin (N / 2), Real.sqrt (P1T c r) ^ 2) *
            (∑ r : Fin (N / 2), (Real.sqrt (P1T c r) * x r) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = (∑ r : Fin (N / 2), P1T c r) * (∑ r : Fin (N / 2), P1T c r * x r ^ 2) := by rw [h1, h2]
      _ ≤ 2 * ∑ r : Fin (N / 2), P1T c r * x r ^ 2 :=
          mul_le_mul_of_nonneg_right (hrow_sum c)
            (Finset.sum_nonneg fun r _ ↦ mul_nonneg (hnonneg c r) (sq_nonneg _))
  have hdot1 : dotProduct (P1T *ᵥ x) (P1T *ᵥ x) = ∑ c : Fin N, (P1T *ᵥ x) c ^ 2 := by
    simp only [dotProduct]; exact Finset.sum_congr rfl fun c _ ↦ (sq _).symm
  have hdot2 : dotProduct x x = ∑ r : Fin (N / 2), x r ^ 2 := by
    simp only [dotProduct]; exact Finset.sum_congr rfl fun r _ ↦ (sq _).symm
  calc dotProduct (P1T *ᵥ x) (P1T *ᵥ x)
    _ = ∑ c : Fin N, (P1T *ᵥ x) c ^ 2 := hdot1
    _ ≤ ∑ c : Fin N, (2 * ∑ r : Fin (N / 2), P1T c r * x r ^ 2) :=
        Finset.sum_le_sum fun c _ ↦ hcs c
    _ = 2 * ∑ r : Fin (N / 2), (∑ c : Fin N, P1T c r) * x r ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1; exact Finset.sum_congr rfl fun r _ ↦ (Finset.sum_mul _ _ _).symm
    _ ≤ 2 * ∑ r : Fin (N / 2), 4 * x r ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right (hcol_sum r) (sq_nonneg _))
          (by norm_num)
    _ = 8 * dotProduct x x := by rw [← Finset.mul_sum, hdot2]; ring

private lemma dotProduct_kronecker_one_mulVec {m n : ℕ} (L : Matrix (Fin m) (Fin m) ℝ)
    (w : Fin m × Fin n → ℝ) :
    dotProduct w ((L ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ w) =
      ∑ j : Fin n, dotProduct (fun i ↦ w (i, j)) (L *ᵥ (fun i ↦ w (i, j))) := by
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1; rw [Finset.sum_comm, Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb.symm]
  · intro hm; exact (hm (Finset.mem_univ j)).elim

private lemma dotProduct_one_kronecker_mulVec {m n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (w : Fin m × Fin n → ℝ) :
    dotProduct w (((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ L) *ᵥ w) =
      ∑ i : Fin m, dotProduct (fun j ↦ w (i, j)) (L *ᵥ (fun j ↦ w (i, j))) := by
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1; rw [Finset.sum_eq_single i]
  · simp
  · intro a _ ha; simp [ha.symm]
  · intro hm; exact (hm (Finset.mem_univ i)).elim

/-- **2D Kronecker full-weighting approximation bound**: for every `N : ℕ` and
`w : Fin N × Fin N → ℝ`, letting `L_N := realToeplitzSymbol N (fun θ ↦ 4 * Real.sin (θ / 2) ^ 2)`,
there exists `e_H : Fin (N / 2) × Fin (N / 2) → ℝ` such that
`dotProduct (w - (fullWeighting2D N)ᵀ *ᵥ e_H) (w - (fullWeighting2D N)ᵀ *ᵥ e_H) ≤`
`2 * dotProduct w ((L_N ⊗ₖ 1 + 1 ⊗ₖ L_N) *ᵥ w)`. -/
theorem exists_dotProduct_sub_fullWeighting2D_le (N : ℕ) (w : Fin N × Fin N → ℝ) :
    let L_N : Matrix (Fin N) (Fin N) ℝ :=
      realToeplitzSymbol N (fun θ ↦ 4 * Real.sin (θ / 2) ^ 2)
    ∃ e_H : Fin (N / 2) × Fin (N / 2) → ℝ,
      dotProduct (w - (fullWeighting2D N)ᵀ *ᵥ e_H) (w - (fullWeighting2D N)ᵀ *ᵥ e_H) ≤
        2 * dotProduct w ((L_N ⊗ₖ 1 + 1 ⊗ₖ L_N) *ᵥ w) := by
  intro L_N
  let P1T : Matrix (Fin N) (Fin (N / 2)) ℝ := (fullWeighting1D N)ᵀ
  let e_H : Fin (N / 2) × Fin (N / 2) → ℝ :=
    fun p ↦ (1 / 4 : ℝ) * w (⟨2 * p.1.val + 1, by omega⟩, ⟨2 * p.2.val + 1, by omega⟩)
  refine ⟨e_H, ?_⟩
  let u_row : Fin N → Fin (N / 2) → ℝ := fun i ↦ fullWeighting1DInterp N (fun j ↦ w (i, j))
  let col_s : Fin (N / 2) → Fin N → ℝ := fun s i ↦ w (i, ⟨2 * s.val + 1, by omega⟩)
  let z : Fin N → Fin (N / 2) → ℝ :=
    fun i s ↦ col_s s i - (P1T *ᵥ fullWeighting1DInterp N (col_s s)) i
  have hP2T : (fullWeighting2D N)ᵀ = P1T ⊗ₖ P1T :=
    (kroneckerMap_transpose (· * ·) (fullWeighting1D N) (fullWeighting1D N)).symm
  have hdecomp : ∀ i j : Fin N,
      (w - (fullWeighting2D N)ᵀ *ᵥ e_H) (i, j) =
        ((fun j' ↦ w (i, j')) - P1T *ᵥ u_row i) j +
          (P1T *ᵥ (fun s ↦ (1 / 2 : ℝ) * z i s)) j := by
    intro i j; rw [Pi.sub_apply, hP2T, mulVec, dotProduct, Fintype.sum_prod_type]
    have h1 : ((P1T *ᵥ u_row i) j) =
        ∑ s : Fin (N / 2), P1T j s * ((1 / 2 : ℝ) * w (i, ⟨2 * s.val + 1, by omega⟩)) := by
      simp [mulVec, dotProduct, u_row, fullWeighting1DInterp]
    have h2 : (P1T *ᵥ (fun s ↦ (1 / 2 : ℝ) * z i s)) j =
        ∑ s : Fin (N / 2), P1T j s * ((1 / 2 : ℝ) * w (i, ⟨2 * s.val + 1, by omega⟩)) -
          ∑ r : Fin (N / 2), ∑ s : Fin (N / 2), (P1T ⊗ₖ P1T) (i, j) (r, s) * e_H (r, s) := by
      simp only [mulVec, dotProduct, z, col_s, fullWeighting1DInterp, kronecker_apply, e_H]
      rw [Finset.sum_comm]; simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
    simp only [Pi.sub_apply]; linarith
  have hL_psd : L_N.PosSemidef :=
    posSemidef_realToeplitzSymbol_of_nonneg (Continuous.intervalIntegrable (by fun_prop) _ _)
      fun θ _ ↦ mul_nonneg (by norm_num) (sq_nonneg _)
  have hrow_sum : ∑ i : Fin N,
      dotProduct ((fun j ↦ w (i, j)) - P1T *ᵥ u_row i)
        ((fun j ↦ w (i, j)) - P1T *ᵥ u_row i) ≤
      (1 / 2 : ℝ) * dotProduct w (((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ L_N) *ᵥ w) := by
    rw [dotProduct_one_kronecker_mulVec L_N w, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ dotProduct_sub_fullWeighting1DInterp_le N (fun j ↦ w (i, j))
  have hcol_sum : ∑ i : Fin N,
      dotProduct (P1T *ᵥ (fun s ↦ (1 / 2 : ℝ) * z i s))
        (P1T *ᵥ (fun s ↦ (1 / 2 : ℝ) * z i s)) ≤
      dotProduct w ((L_N ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ w) := by
    have hstep1 : ∀ i : Fin N,
        dotProduct (P1T *ᵥ (fun s ↦ (1 / 2 : ℝ) * z i s))
          (P1T *ᵥ (fun s ↦ (1 / 2 : ℝ) * z i s)) ≤ 2 * ∑ s : Fin (N / 2), z i s ^ 2 := by
      intro i
      have h8 := dotProduct_transpose_fullWeighting1D_mulVec_le N (fun s ↦ (1 / 2 : ℝ) * z i s)
      have hdot : dotProduct (fun s ↦ (1 / 2 : ℝ) * z i s) (fun s ↦ (1 / 2 : ℝ) * z i s) =
          (1 / 4 : ℝ) * ∑ s : Fin (N / 2), z i s ^ 2 := by
        simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring
      linarith
    have hstep2 : ∑ i : Fin N, (2 * ∑ s : Fin (N / 2), z i s ^ 2) =
        2 * ∑ s : Fin (N / 2), dotProduct (col_s s - P1T *ᵥ fullWeighting1DInterp N (col_s s))
          (col_s s - P1T *ᵥ fullWeighting1DInterp N (col_s s)) := by
      rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_; simp only [dotProduct, Pi.sub_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp [z]; ring
    have hstep3 : ∑ s : Fin (N / 2),
        dotProduct (col_s s - P1T *ᵥ fullWeighting1DInterp N (col_s s))
          (col_s s - P1T *ᵥ fullWeighting1DInterp N (col_s s)) ≤
        (1 / 2 : ℝ) * ∑ s : Fin (N / 2), dotProduct (col_s s) (L_N *ᵥ col_s s) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun s _ ↦ dotProduct_sub_fullWeighting1DInterp_le N (col_s s)
    have hstep4 : ∑ s : Fin (N / 2), dotProduct (col_s s) (L_N *ᵥ col_s s) ≤
        dotProduct w ((L_N ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ w) := by
      rw [dotProduct_kronecker_one_mulVec L_N w]
      let f_odd : Fin (N / 2) → Fin N := fun s ↦ ⟨2 * s.val + 1, by have := s.isLt; omega⟩
      have hf_inj : Function.Injective f_odd := fun s₁ s₂ h ↦
        Fin.ext (by have := congrArg Fin.val h; simp [f_odd] at this; omega)
      have hsum_img : ∑ j ∈ Finset.univ.image f_odd,
            dotProduct (fun i ↦ w (i, j)) (L_N *ᵥ (fun i ↦ w (i, j))) =
          ∑ s : Fin (N / 2), dotProduct (col_s s) (L_N *ᵥ col_s s) :=
        Finset.sum_image fun s₁ _ s₂ _ h ↦ hf_inj h
      rw [← hsum_img]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ by
        simpa only [star_trivial] using hL_psd.dotProduct_mulVec_nonneg (fun i ↦ w (i, j))
    calc ∑ i : Fin N,
          dotProduct (P1T *ᵥ (fun s ↦ (1 / 2 : ℝ) * z i s))
            (P1T *ᵥ (fun s ↦ (1 / 2 : ℝ) * z i s))
      _ ≤ ∑ i : Fin N, (2 * ∑ s : Fin (N / 2), z i s ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hstep1 i
      _ = 2 * ∑ s : Fin (N / 2), dotProduct (col_s s - P1T *ᵥ fullWeighting1DInterp N (col_s s))
            (col_s s - P1T *ᵥ fullWeighting1DInterp N (col_s s)) := hstep2
      _ ≤ 2 * ((1 / 2 : ℝ) * ∑ s : Fin (N / 2), dotProduct (col_s s) (L_N *ᵥ col_s s)) :=
          mul_le_mul_of_nonneg_left hstep3 (by norm_num)
      _ = ∑ s : Fin (N / 2), dotProduct (col_s s) (L_N *ᵥ col_s s) := by ring
      _ ≤ dotProduct w ((L_N ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ w) := hstep4
  have hquad_nonneg2 : 0 ≤ dotProduct w (((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ L_N) *ᵥ w) := by
    rw [dotProduct_one_kronecker_mulVec]
    exact Finset.sum_nonneg fun i _ ↦
      by simpa only [star_trivial] using hL_psd.dotProduct_mulVec_nonneg (fun j ↦ w (i, j))
  have h2d_sum :
      dotProduct (w - (fullWeighting2D N)ᵀ *ᵥ e_H) (w - (fullWeighting2D N)ᵀ *ᵥ e_H) ≤
        2 * (∑ i : Fin N, dotProduct ((fun j ↦ w (i, j)) - P1T *ᵥ u_row i)
          ((fun j ↦ w (i, j)) - P1T *ᵥ u_row i)) +
        2 * (∑ i : Fin N, dotProduct (P1T *ᵥ (fun s ↦ (1 / 2 : ℝ) * z i s))
          (P1T *ᵥ (fun s ↦ (1 / 2 : ℝ) * z i s))) := by
    simp only [dotProduct, Fintype.sum_prod_type]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_; rw [hdecomp i j]
    set a := ((fun j' ↦ w (i, j')) - P1T *ᵥ u_row i) j
    set b := (P1T *ᵥ (fun s ↦ (1 / 2 : ℝ) * z i s)) j
    nlinarith [sq_nonneg (a - b)]
  rw [add_mulVec, dotProduct_add]; linarith

/-- **2D Kronecker Laplacian approximation property in `A`-energy norm**: if
`A : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ` has constant positive diagonal `A i i = a₀ > 0`
and dominates `c • (L_N ⊗ₖ 1 + 1 ⊗ₖ L_N)` in quadratic form (`c > 0`), then `(fullWeighting2D N)ᵀ`
satisfies the Ruge–Stüben approximation property for `A` with constant `β = 2 * a₀ / c`. -/
theorem rugeStuben_twoGrid_approximation_kron_laplacian (N : ℕ)
    (A : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ) {a₀ c : ℝ} (ha₀ : 0 < a₀)
    (hdiag : ∀ i : Fin N × Fin N, A i i = a₀) (hc : 0 < c)
    (hdom : ∀ w : Fin N × Fin N → ℝ,
      let L_N : Matrix (Fin N) (Fin N) ℝ :=
        realToeplitzSymbol N (fun θ ↦ 4 * Real.sin (θ / 2) ^ 2)
      c * dotProduct w ((L_N ⊗ₖ 1 + 1 ⊗ₖ L_N) *ᵥ w) ≤ dotProduct w (A *ᵥ w)) :
    ∀ e : Fin N × Fin N → ℝ, ∃ e_H : Fin (N / 2) × Fin (N / 2) → ℝ,
      energyNorm0 A (e - (fullWeighting2D N)ᵀ *ᵥ e_H) ^ 2 ≤
        (2 * a₀ / c) * energyNorm1 A e ^ 2 := by
  intro e
  set L_N : Matrix (Fin N) (Fin N) ℝ :=
    realToeplitzSymbol N (fun θ ↦ 4 * Real.sin (θ / 2) ^ 2)
  obtain ⟨e_H, he_H⟩ := exists_dotProduct_sub_fullWeighting2D_le N e; refine ⟨e_H, ?_⟩
  set w : Fin N × Fin N → ℝ := e - (fullWeighting2D N)ᵀ *ᵥ e_H
  have h0_nonneg : 0 ≤ energyInner0 A w w := by
    rw [energyInner0_apply]
    exact Finset.sum_nonneg fun i _ ↦ by
      rw [hdiag i, mul_assoc]; exact mul_nonneg ha₀.le (mul_self_nonneg (w i))
  have h0_eq : energyNorm0 A w ^ 2 = a₀ * dotProduct w w := by
    rw [energyNorm0_def, Real.sq_sqrt h0_nonneg, energyInner0_apply, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hdiag i]; ring
  have hL_psd : L_N.PosSemidef :=
    posSemidef_realToeplitzSymbol_of_nonneg (Continuous.intervalIntegrable (by fun_prop) _ _)
      fun θ _ ↦ mul_nonneg (by norm_num) (sq_nonneg _)
  have hL2_nonneg : 0 ≤ dotProduct e ((L_N ⊗ₖ 1 + 1 ⊗ₖ L_N) *ᵥ e) := by
    rw [add_mulVec, dotProduct_add, dotProduct_kronecker_one_mulVec,
      dotProduct_one_kronecker_mulVec]
    exact add_nonneg
      (Finset.sum_nonneg fun j _ ↦ by
        simpa only [star_trivial] using hL_psd.dotProduct_mulVec_nonneg (fun i ↦ e (i, j)))
      (Finset.sum_nonneg fun i _ ↦ by
        simpa only [star_trivial] using hL_psd.dotProduct_mulVec_nonneg (fun j ↦ e (i, j)))
  have h1_nonneg : 0 ≤ energyInner1 A e e := (mul_nonneg hc.le hL2_nonneg).trans (hdom e)
  have h1_eq : energyNorm1 A e ^ 2 = dotProduct e (A *ᵥ e) := by
    rw [energyNorm1_def, Real.sq_sqrt h1_nonneg, energyInner1_apply]
  have hquad_le : dotProduct e ((L_N ⊗ₖ 1 + 1 ⊗ₖ L_N) *ᵥ e) ≤
      (1 / c) * dotProduct e (A *ᵥ e) := by
    rw [one_div, le_inv_mul_iff₀ hc]; exact hdom e
  rw [h0_eq, h1_eq]
  calc a₀ * dotProduct w w
    _ ≤ a₀ * (2 * dotProduct e ((L_N ⊗ₖ 1 + 1 ⊗ₖ L_N) *ᵥ e)) :=
        mul_le_mul_of_nonneg_left he_H ha₀.le
    _ ≤ a₀ * (2 * ((1 / c) * dotProduct e (A *ᵥ e))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hquad_le (by norm_num)) ha₀.le
    _ = (2 * a₀ / c) * dotProduct e (A *ᵥ e) := by ring

end FullWeighting

/-! ### 2. Concrete `N = 3` (`Fin 3 × Fin 3` → `Fin 1 × Fin 1`) two-grid contraction witness -/

section Witnesses

/-- **Concrete `N = 3` (`Fin 3 × Fin 3` → `Fin 1 × Fin 1`) two-grid contraction witness**:
for the 2D Kronecker discrete Laplacian `A = L_3 ⊗ₖ 1 + 1 ⊗ₖ L_3` on `Fin 3 × Fin 3`,
transpose full-weighting prolongation `P = (fullWeighting2D 3)ᵀ` to `Fin 1 × Fin 1`, and
weighted Jacobi smoother `G = weightedJacobiMatrix A (1 / 2)`. -/
theorem exists_rugeStuben_twoGrid_witness_fin_three :
    let L3 : Matrix (Fin 3) (Fin 3) ℝ :=
      realToeplitzSymbol 3 (fun θ ↦ 4 * Real.sin (θ / 2) ^ 2)
    let A : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ := L3 ⊗ₖ 1 + 1 ⊗ₖ L3
    let P : Matrix (Fin 3 × Fin 3) (Fin 1 × Fin 1) ℝ := (fullWeighting2D 3)ᵀ
    let G : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ := weightedJacobiMatrix A (1 / 2)
    A.PosDef ∧ Function.Injective P.mulVec ∧
      ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ α ≤ β ∧ 1 - α / β ≤ (15 / 16 : ℝ) ∧
        (∀ e : Fin 3 × Fin 3 → ℝ,
          energyNorm1 A (G *ᵥ e) ^ 2 ≤ energyNorm1 A e ^ 2 - α * energyNorm2 A e ^ 2) ∧
        (∀ e : Fin 3 × Fin 3 → ℝ, ∃ e_H : Fin 1 × Fin 1 → ℝ,
          energyNorm0 A (e - P *ᵥ e_H) ^ 2 ≤ β * energyNorm1 A e ^ 2) ∧
        (∀ e : Fin 3 × Fin 3 → ℝ,
          energyNorm1 A (rugeStubenTwoGridMatrix A P G *ᵥ e) ^ 2 ≤
            (1 - α / β) * energyNorm1 A e ^ 2) ∧
        (energyOpNorm1 A (rugeStubenTwoGridMatrix A P G) ≤ Real.sqrt (1 - α / β) ∧
          Real.sqrt (1 - α / β) < 1) ∧
        (spectralRadius ℂ ((rugeStubenTwoGridMatrix A P G).map Complex.ofReal) ≤
            ENNReal.ofReal (Real.sqrt (1 - α / β)) ∧
          spectralRadius ℂ ((rugeStubenTwoGridMatrix A P G).map Complex.ofReal) < 1) := by
  intro L3 A P G
  have hL3 : L3.PosDef := by
    refine posDef_realToeplitzSymbol_of_nonneg_of_pos_on_Ioo
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (fun θ _ ↦ mul_nonneg (by norm_num) (sq_nonneg _))
      ⟨0, Real.pi, by linarith [Real.pi_pos], Real.pi_pos, le_rfl, fun θ hθ ↦ ?_⟩
    have hsin : 0 < Real.sin (θ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
    positivity
  have hA : A.PosDef := (hL3.kronecker PosDef.one).add (PosDef.one.kronecker hL3)
  have hP : Function.Injective P.mulVec := injective_mulVec_transpose_fullWeighting2D 3
  have hdiag : ∀ i : Fin 3 × Fin 3, A i i = 4 := fun ⟨i₁, i₂⟩ ↦ by
    simp only [A, Matrix.add_apply, kronecker_apply, Matrix.one_apply, ↓reduceIte, L3,
      realToeplitzSymbol_four_mul_sin_sq_half]; norm_num
  have happrox : ∀ e : Fin 3 × Fin 3 → ℝ, ∃ e_H : Fin 1 × Fin 1 → ℝ,
      energyNorm0 A (e - P *ᵥ e_H) ^ 2 ≤ 8 * energyNorm1 A e ^ 2 := by
    have h := rugeStuben_twoGrid_approximation_kron_laplacian 3 A (a₀ := 4) (c := 1)
      (by norm_num) hdiag (by norm_num) (fun w ↦ by simp [A, L3])
    simpa only [show (2 : ℝ) * 4 / 1 = 8 by norm_num] using h
  have hL3_max : (isHermitian_realToeplitzSymbol 3
      (fun θ ↦ 4 * Real.sin (θ / 2) ^ 2)).maxEigenvalue ≤ 4 := by
    refine maxEigenvalue_realToeplitzSymbol_le
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun θ _ ↦ ?_
    linarith [Real.sin_sq_le_one (θ / 2)]
  have hA_norm_max_le : hA.diagNormalizedMatrix.isHermitian.maxEigenvalue ≤ 2 := by
    obtain ⟨i₀, hi₀⟩ :=
      hA.diagNormalizedMatrix.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
    let x : Fin 3 × Fin 3 → ℝ := (hA.diagNormalizedMatrix.isHermitian.eigenvectorBasis i₀).ofLp
    have hx_dot : dotProduct x x = 1 := by
      have hsq : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3 × Fin 3))‖ ^ 2 = dotProduct x x := by
        rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
      simpa [x, hA.diagNormalizedMatrix.isHermitian.eigenvectorBasis.norm_eq_one i₀] using hsq.symm
    have hx_eig : diagNormalizedMatrix A *ᵥ x =
        hA.diagNormalizedMatrix.isHermitian.maxEigenvalue • x := by
      simpa [x, hi₀, RCLike.real_smul_eq_coe_smul] using
        hA.diagNormalizedMatrix.isHermitian.mulVec_eigenvectorBasis i₀
    have hA_norm_eq : diagNormalizedMatrix A = (1 / 4 : ℝ) • A := by
      ext i j
      rw [diagNormalizedMatrix_apply, hdiag i, hdiag j, show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num), Matrix.smul_apply, smul_eq_mul]; ring
    have hA_quad : dotProduct x (A *ᵥ x) ≤ 8 * dotProduct x x := by
      simp only [A, add_mulVec, dotProduct_add, dotProduct_kronecker_one_mulVec,
        dotProduct_one_kronecker_mulVec]
      have hL3_quad : ∀ v : Fin 3 → ℝ, dotProduct v (L3 *ᵥ v) ≤ 4 * dotProduct v v := fun v ↦
        ((isHermitian_realToeplitzSymbol 3 _).dotProduct_le_maxEigenvalue_mul v).trans
          (mul_le_mul_of_nonneg_right hL3_max (Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _))
      have hsum1 : ∑ j : Fin 3, dotProduct (fun i ↦ x (i, j)) (L3 *ᵥ (fun i ↦ x (i, j))) ≤
          4 * dotProduct x x := by
        calc ∑ j : Fin 3, dotProduct (fun i ↦ x (i, j)) (L3 *ᵥ (fun i ↦ x (i, j)))
          _ ≤ ∑ j : Fin 3, 4 * dotProduct (fun i ↦ x (i, j)) (fun i ↦ x (i, j)) :=
              Finset.sum_le_sum fun j _ ↦ hL3_quad _
          _ = 4 * dotProduct x x := by
              rw [← Finset.mul_sum]; congr 1
              simp only [dotProduct, Fintype.sum_prod_type]; exact Finset.sum_comm
      have hsum2 : ∑ i : Fin 3, dotProduct (fun j ↦ x (i, j)) (L3 *ᵥ (fun j ↦ x (i, j))) ≤
          4 * dotProduct x x := by
        calc ∑ i : Fin 3, dotProduct (fun j ↦ x (i, j)) (L3 *ᵥ (fun j ↦ x (i, j)))
          _ ≤ ∑ i : Fin 3, 4 * dotProduct (fun j ↦ x (i, j)) (fun j ↦ x (i, j)) :=
              Finset.sum_le_sum fun i _ ↦ hL3_quad _
          _ = 4 * dotProduct x x := by
              rw [← Finset.mul_sum]; congr 1; simp only [dotProduct, Fintype.sum_prod_type]
      linarith
    have hquad_norm : dotProduct x (diagNormalizedMatrix A *ᵥ x) =
        hA.diagNormalizedMatrix.isHermitian.maxEigenvalue := by
      rw [hx_eig, dotProduct_smul, smul_eq_mul, hx_dot, mul_one]
    have hquad_scaled : dotProduct x (diagNormalizedMatrix A *ᵥ x) =
        (1 / 4 : ℝ) * dotProduct x (A *ᵥ x) := by
      rw [hA_norm_eq, smul_mulVec, dotProduct_smul, smul_eq_mul]
    nlinarith
  have hω0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hω2 : (1 / 2 : ℝ) * hA.diagNormalizedMatrix.isHermitian.maxEigenvalue < 2 := by linarith
  obtain ⟨hα_pos, hsmooth⟩ := weightedJacobi_smoothing_property hA hω0 hω2
  set α : ℝ := (1 / 2 : ℝ) * (2 - (1 / 2 : ℝ) * hA.diagNormalizedMatrix.isHermitian.maxEigenvalue)
  have hα_ge : (1 / 2 : ℝ) ≤ α := by dsimp [α]; linarith
  have hcard : Fintype.card (Fin 1 × Fin 1) < Fintype.card (Fin 3 × Fin 3) := by decide
  obtain ⟨hαβ, hcontr, hop, hspec⟩ :=
    rugeStuben_twoGrid_convergence hA hP G hcard hα_pos (by norm_num : (0 : ℝ) < 8)
      hsmooth happrox
  have hbound : 1 - α / 8 ≤ (15 / 16 : ℝ) := by linarith
  exact ⟨hA, hP, α, 8, hα_pos, by norm_num, hαβ, hbound, hsmooth, happrox, hcontr, hop, hspec⟩

end Witnesses

end PaperLib.Matrix
