/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.NonsymmetricLaplacian.Basic
public import PaperLib.LinearAlgebra.Matrix.NonsymmetricLaplacian.ConvexPolygon

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# The Kellogg--Dmitriev--Dynkin Eigenvalue Sector Theorem

This module proves the sharp eigenvalue sector and argument bounds of Dmitriev and Dynkin (1946)
and Kellogg (1972) for real $M$-matrices, nonsymmetric Laplacian matrices, and row-stochastic
matrices under standard Lean axioms, together with the regular-polygon equality rigidity lemma for
block-irreducible Laplacian matrices:

1. **Block-irreducible Laplacian sector and regular-polygon equality rigidity**
   (`PaperLib.Matrix.IsLaplacianMatrix.im_mul_sin_le_re_mul_cos_of_isBlockIrreducible`): if
   $L \in M_m(\mathbb{R})$ is a block-irreducible Laplacian matrix with $L u = \nu u$ ($u \ne 0$)
   and $0 < \mathrm{Im}(\nu)$, then $3 \le |m|$, $\mathrm{Im}(\nu)\sin(\pi/|m|) \le
   \mathrm{Re}(\nu)\cos(\pi/|m|)$, and equality forces $u$ to enumerate the vertices of a regular
   $|m|$-gon centered at $0$ and $L$ to vanish outside the predecessor cycle.
2. **Kellogg--Dmitriev--Dynkin Sector Theorem for $M$-matrices, Laplacians, and Markov matrices**
   (`PaperLib.Matrix.IsMMatrix.submatrix_injective`,
   `PaperLib.Matrix.IsZMatrix.im_eq_zero_of_card_le_two`,
   `PaperLib.Matrix.IsMMatrix.abs_im_mul_sin_le_re_mul_cos`,
   `PaperLib.Matrix.IsMMatrix.re_nonneg_of_mulVec_eq_smul`,
   `PaperLib.Matrix.IsMMatrix.abs_arg_eigenvalue_le`,
   `PaperLib.Matrix.IsLaplacianMatrix.abs_im_mul_sin_le_re_mul_cos`,
   `PaperLib.Matrix.IsLaplacianMatrix.abs_arg_eigenvalue_le`,
   `PaperLib.Matrix.abs_arg_one_sub_eigenvalue_le_of_mem_rowStochastic`): every complex eigenvalue
   $\mu$ of an $n \times n$ real $M$-matrix ($n \ge 2$) satisfies $0 \le \mathrm{Re}(\mu)$,
   $|\mathrm{Im}(\mu)|\sin(\pi/n) \le \mathrm{Re}(\mu)\cos(\pi/n)$, and
   $|\mathrm{arg}(\mu)| \le \frac{\pi}{2} - \frac{\pi}{n}$.

## Main results

* `PaperLib.Matrix.IsMMatrix.submatrix_injective`,
  `PaperLib.Matrix.IsZMatrix.im_eq_zero_of_card_le_two`,
  `PaperLib.Matrix.IsLaplacianMatrix.im_mul_sin_le_re_mul_cos_of_isBlockIrreducible`.
* `PaperLib.Matrix.IsMMatrix.abs_im_mul_sin_le_re_mul_cos`,
  `PaperLib.Matrix.IsMMatrix.re_nonneg_of_mulVec_eq_smul`,
  `PaperLib.Matrix.IsMMatrix.abs_arg_eigenvalue_le`,
  `PaperLib.Matrix.IsLaplacianMatrix.abs_im_mul_sin_le_re_mul_cos`,
  `PaperLib.Matrix.IsLaplacianMatrix.abs_arg_eigenvalue_le`,
  `PaperLib.Matrix.abs_arg_one_sub_eigenvalue_le_of_mem_rowStochastic`.

## References

* R. Bruce Kellogg, *On complex eigenvalues of $M$ and $P$ matrices*,
  Numerische Mathematik 19 (1972), 170--175, `doi:10.1007/bf01402527`.
* Abraham Berman and Robert J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*,
  Classics in Applied Mathematics 9, SIAM, 1994, `doi:10.1137/1.9781611971262`.
* Roger A. Horn and Charles R. Johnson, *Topics in Matrix Analysis*,
  Cambridge University Press, 1991, `doi:10.1017/cbo9780511840371`.
-/

public section

open scoped BigOperators Matrix ComplexConjugate

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Principal submatrices of $M$-matrices and $2 \times 2$ real $Z$-matrix eigenvalues -/

section Preliminaries

/-- Every principal submatrix of an $M$-matrix along an injective index map is an $M$-matrix. -/
theorem IsMMatrix.submatrix_injective {n κ : Type*} [Fintype n] [DecidableEq n]
    [Fintype κ] [DecidableEq κ] {A : Matrix n n ℝ} (hA : A.IsMMatrix) {f : κ → n}
    (hf : Function.Injective f) : (A.submatrix f f).IsMMatrix := by
  rw [isMMatrix_iff_isZMatrix_and_forall_add_smul_one] at hA ⊢
  refine ⟨hA.1.submatrix_of_injective hf, fun c hc ↦ ?_⟩
  have hsub : A.submatrix f f + c • 1 = (A + c • 1).submatrix f f := by
    ext i j
    by_cases hij : i = j <;> simp [hij, hf.eq_iff]
  rw [hsub, isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix]
  have hns := isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mp (hA.2 c hc)
  exact ⟨hns.1.submatrix_of_injective hf, hns.2.submatrix_injective hf⟩

/-- Every complex eigenvalue of a real $Z$-matrix on at most $2$ indices is real. -/
theorem IsZMatrix.im_eq_zero_of_card_le_two {n : Type*} [Fintype n] {A : Matrix n n ℝ}
    (hZ : A.IsZMatrix) (hcard : Fintype.card n ≤ 2) {μ : ℂ} {v : n → ℂ} (hv : v ≠ 0)
    (heig : A.map Complex.ofReal *ᵥ v = μ • v) : μ.im = 0 := by
  classical
  interval_cases hcn : Fintype.card n
  · have hemp : IsEmpty n := Fintype.card_eq_zero_iff.mp hcn
    exact absurd (Subsingleton.elim v 0) hv
  · obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq hcn
    let i₀ := e.symm 0
    have huniq : ∀ j : n, j = i₀ := fun j ↦ e.injective (Subsingleton.elim (e j) (e i₀))
    have hv0 : v i₀ ≠ 0 := fun h0 ↦ hv (funext fun j ↦ by rw [huniq j, h0]; rfl)
    have hrow := congrFun heig i₀
    have hsum1 : (A.map Complex.ofReal *ᵥ v) i₀ = (A i₀ i₀ : ℂ) * v i₀ := by
      simp only [mulVec, dotProduct]
      rw [← Equiv.sum_comp e.symm, Fin.sum_univ_one]
      simp [i₀]
    rw [hsum1, Pi.smul_apply, smul_eq_mul] at hrow
    have hμ_eq : μ = (A i₀ i₀ : ℂ) := mul_right_cancel₀ hv0 hrow.symm
    simp [hμ_eq]
  · obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq hcn
    let B : Matrix (Fin 2) (Fin 2) ℝ := A.submatrix e.symm e.symm
    have hBZ : B.IsZMatrix := hZ.submatrix_of_injective e.symm.injective
    let w : Fin 2 → ℂ := v ∘ e.symm
    have hw_ne : w ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by
      simpa [w, Function.comp_apply] using congrFun h0 (e i))
    have hBeig : B.map Complex.ofReal *ᵥ w = μ • w := by
      ext r
      simp only [B, w, mulVec, dotProduct, map_apply, submatrix_apply, Function.comp_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [Equiv.sum_comp e.symm (fun j ↦ (A (e.symm r) j : ℂ) * v j)]
      exact congrFun heig (e.symm r)
    by_contra him_ne
    have hw0_ne : w 0 ≠ 0 := by
      intro hw0
      have hr0 := congrFun hBeig 0
      simp only [mulVec, dotProduct, Fin.sum_univ_two, hw0, mul_zero, zero_add,
        Pi.smul_apply, smul_eq_mul, map_apply] at hr0
      have hw1_ne : w 1 ≠ 0 := fun hw1 ↦ hw_ne (funext fun r ↦ by fin_cases r <;> assumption)
      have hr1 := congrFun hBeig 1
      simp only [mulVec, dotProduct, Fin.sum_univ_two, hw0, mul_zero, zero_add,
        Pi.smul_apply, smul_eq_mul, map_apply] at hr1
      have hμ_real : μ = (B 1 1 : ℂ) := mul_right_cancel₀ hw1_ne hr1.symm
      exact him_ne (by simp [hμ_real])
    have hr0 := congrFun hBeig 0
    have hr1 := congrFun hBeig 1
    simp only [mulVec, dotProduct, Fin.sum_univ_two, map_apply, Pi.smul_apply,
      smul_eq_mul] at hr0 hr1
    have hquad : (μ - B 0 0) * (μ - B 1 1) = (B 0 1 : ℂ) * (B 1 0 : ℂ) := by
      have h0' : (B 0 1 : ℂ) * w 1 = (μ - B 0 0) * w 0 := by linear_combination hr0
      have h1' : (B 1 0 : ℂ) * (B 0 1 : ℂ) * w 0 = (μ - B 1 1) * ((B 0 1 : ℂ) * w 1) := by
        linear_combination (B 0 1 : ℂ) * hr1
      rw [h0'] at h1'
      exact mul_right_cancel₀ hw0_ne (by linear_combination -h1')
    have him_quad := congrArg Complex.im hquad
    simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, sub_zero] at him_quad
    have hre_sum : 2 * μ.re - B 0 0 - B 1 1 = 0 :=
      (mul_eq_zero.mp (show μ.im * (2 * μ.re - B 0 0 - B 1 1) = 0 by linarith)).resolve_left him_ne
    have hre_quad := congrArg Complex.re hquad
    simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, sub_zero] at hre_quad
    have hprod_nn : 0 ≤ B 0 1 * B 1 0 :=
      mul_nonneg_of_nonpos_of_nonpos (hBZ.offDiag_nonpos (by decide))
        (hBZ.offDiag_nonpos (by decide))
    have him_sq_pos : 0 < μ.im ^ 2 := sq_pos_of_ne_zero him_ne
    have hdisc : 4 * ((μ.re - B 0 0) * (μ.re - B 1 1)) = -(B 0 0 - B 1 1) ^ 2 := by
      linear_combination (2 * μ.re - B 0 0 - B 1 1) * hre_sum
    have : μ.im * μ.im = μ.im ^ 2 := (sq μ.im).symm
    nlinarith [sq_nonneg (B 0 0 - B 1 1)]

end Preliminaries

/-! ### 2. Block-irreducible Laplacian sector and regular-polygon equality rigidity -/

section BlockIrreducibleLaplacian

private lemma exists_pos_left_nullvec_of_isBlockIrreducible_isLaplacianMatrix
    {m : Type*} [Fintype m] [Nontrivial m] {L : Matrix m m ℝ}
    (hL : IsLaplacianMatrix L) (hirr : L.IsBlockIrreducible) :
    ∃ πw : m → ℝ, (∀ i, 0 < πw i) ∧ Lᵀ *ᵥ πw = 0 := by
  classical
  let α : ℝ := 1 + ∑ i : m, L i i
  have hα_gt : ∀ i : m, Lᵀ i i < α := fun i ↦ by
    have hle : L i i ≤ ∑ j : m, L j j :=
      Finset.single_le_sum (fun j _ ↦ hL.diag_nonneg j) (Finset.mem_univ i)
    simp only [transpose_apply]; linarith
  have hT_irr : (α • (1 : Matrix m m ℝ) - Lᵀ).IsIrreducible :=
    (isBlockIrreducible_transpose_iff.mpr hirr).isIrreducible_smul_one_sub
      hL.isZMatrix.transpose hα_gt
  obtain ⟨r, _, πw, hπ_pos, heig⟩ := hT_irr.exists_mulVec_eq_smul
  have hsum_pos : 0 < ∑ i : m, πw i :=
    Finset.sum_pos (fun i _ ↦ hπ_pos i) Finset.univ_nonempty
  have hdot1 : (fun _ : m ↦ (1 : ℝ)) ⬝ᵥ ((α • (1 : Matrix m m ℝ) - Lᵀ) *ᵥ πw) =
      r * ∑ i : m, πw i := by
    rw [heig]; simp [dotProduct, ← Finset.mul_sum]
  have hdot2 : (fun _ : m ↦ (1 : ℝ)) ⬝ᵥ ((α • (1 : Matrix m m ℝ) - Lᵀ) *ᵥ πw) =
      α * ∑ i : m, πw i := by
    have htr : (α • (1 : Matrix m m ℝ) - Lᵀ)ᵀ = α • (1 : Matrix m m ℝ) - L := by
      rw [transpose_sub, transpose_smul, transpose_one, transpose_transpose]
    have h1 : (fun _ : m ↦ (1 : ℝ)) ⬝ᵥ ((α • (1 : Matrix m m ℝ) - Lᵀ) *ᵥ πw) =
        ((α • (1 : Matrix m m ℝ) - L) *ᵥ (fun _ : m ↦ (1 : ℝ))) ⬝ᵥ πw := by
      rw [dotProduct_mulVec, ← mulVec_transpose, htr, dotProduct_comm]
    rw [h1, sub_mulVec, smul_mulVec, one_mulVec, hL.mulVec_const 1, sub_zero]
    simp [dotProduct, ← Finset.mul_sum]
  have hr_eq : r = α := mul_right_cancel₀ hsum_pos.ne' (hdot1.symm.trans hdot2)
  refine ⟨πw, hπ_pos, ?_⟩
  rw [hr_eq, sub_mulVec, smul_mulVec, one_mulVec] at heig
  ext i
  have hi := congrFun heig i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
  linarith

private lemma polygon_vertex_row_ineq {m : Type*} [Fintype m] [DecidableEq m]
    {L : Matrix m m ℝ} (hL : IsLaplacianMatrix L) {ν : ℂ} {u : m → ℂ}
    (heig : L.map Complex.ofReal *ᵥ u = ν • u)
    {k : ℕ} (hk1 : 1 ≤ k) {ι : Fin k → m} {γ : Fin k → ℝ}
    (hw_ne0 : ∀ r, u (ι r) ≠ 0)
    (hconj_mul : ∀ r, starRingEnd ℂ (u (ι (cyclicPred hk1 r))) * u (ι r) =
      ↑(‖u (ι (cyclicPred hk1 r))‖ * ‖u (ι r)‖) *
        (↑(Real.cos (γ r)) + ↑(Real.sin (γ r)) * Complex.I))
    (hedge_le_u : ∀ r j,
      (starRingEnd ℂ (u (ι r) - u (ι (cyclicPred hk1 r))) * (u (ι r) - u j)).im ≤ 0)
    (r : Fin k) :
    (starRingEnd ℂ (u (ι r) - u (ι (cyclicPred hk1 r))) * (ν * u (ι r))).im =
      ∑ j ∈ Finset.univ.erase (ι r),
        (-L (ι r) j) *
          (starRingEnd ℂ (u (ι r) - u (ι (cyclicPred hk1 r))) * (u (ι r) - u j)).im ∧
    ν.im ≤ (‖u (ι (cyclicPred hk1 r))‖ / ‖u (ι r)‖) *
      (ν.im * Real.cos (γ r) + ν.re * Real.sin (γ r)) := by
  set w : Fin k → ℂ := fun t ↦ u (ι t)
  set ρ : ℝ := ‖w (cyclicPred hk1 r)‖ / ‖w r‖
  have hrow_sum : (starRingEnd ℂ (w r - w (cyclicPred hk1 r)) * (ν * w r)).im =
      ∑ j ∈ Finset.univ.erase (ι r),
        (-L (ι r) j) * (starRingEnd ℂ (w r - w (cyclicPred hk1 r)) * (w r - u j)).im := by
    have heig_r := congrFun heig (ι r)
    simp only [mulVec, dotProduct, map_apply, Pi.smul_apply, smul_eq_mul] at heig_r
    have hdiag : (L (ι r) (ι r) : ℂ) = -∑ j ∈ Finset.univ.erase (ι r), (L (ι r) j : ℂ) := by
      rw [hL.diag_eq_neg_sum_erase (ι r), Complex.ofReal_neg, Complex.ofReal_sum]
    have hνw : ν * w r = ∑ j ∈ Finset.univ.erase (ι r), (-(L (ι r) j : ℂ)) * (w r - u j) := by
      dsimp [w]
      rw [← heig_r, ← Finset.add_sum_erase _ _ (Finset.mem_univ (ι r)), hdiag, neg_mul]
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hνw, Finset.mul_sum, Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.ofReal_neg, mul_left_comm, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
  refine ⟨hrow_sum, ?_⟩
  have hnonpos : (starRingEnd ℂ (w r - w (cyclicPred hk1 r)) * (ν * w r)).im ≤ 0 := by
    rw [hrow_sum]
    exact Finset.sum_nonpos fun j hj ↦ mul_nonpos_of_nonneg_of_nonpos
      (neg_nonneg.mpr (hL.offDiag_nonpos (Finset.ne_of_mem_erase hj).symm)) (hedge_le_u r j)
  have hnorm_sq_pos : 0 < ‖w r‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hw_ne0 r))
  have hcalc : (starRingEnd ℂ (w r - w (cyclicPred hk1 r)) * (ν * w r)).im =
      ‖w r‖ ^ 2 * (ν.im - ρ * (ν.im * Real.cos (γ r) + ν.re * Real.sin (γ r))) := by
    have hwr : starRingEnd ℂ (w r) * w r = ↑(‖w r‖ ^ 2) := by
      rw [Complex.conj_mul', Complex.ofReal_pow]
    have hexp : starRingEnd ℂ (w r - w (cyclicPred hk1 r)) * (ν * w r) =
        ν * (starRingEnd ℂ (w r) * w r - starRingEnd ℂ (w (cyclicPred hk1 r)) * w r) := by
      rw [map_sub]; ring
    rw [hexp, hwr]
    dsimp only [w]
    rw [hconj_mul r]
    have hρ_mul : ‖u (ι (cyclicPred hk1 r))‖ * ‖u (ι r)‖ = ‖u (ι r)‖ ^ 2 * ρ := by
      dsimp [w, ρ]; field_simp [(norm_pos_iff.mpr (hw_ne0 r)).ne']
    rw [hρ_mul]
    simp only [Complex.ofReal_mul, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.add_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
    ring
  rw [hcalc] at hnonpos
  linarith [nonpos_of_mul_nonpos_right hnonpos hnorm_sq_pos]

private lemma sector_ineq_from_star {k : ℕ} (hk1 : 1 ≤ k) (hk3 : 3 ≤ k) {ν : ℂ}
    (hν_im : 0 < ν.im) {ρ γ : Fin k → ℝ} (hρ_pos : ∀ r, 0 < ρ r)
    (hρ_prod : ∏ r : Fin k, ρ r = 1) (hγ_bounds : ∀ r, 0 < γ r ∧ γ r < Real.pi)
    (hγ_sum : ∑ r : Fin k, γ r = 2 * Real.pi)
    (hstar_r : ∀ r, ν.im ≤ ρ r * (ν.im * Real.cos (γ r) + ν.re * Real.sin (γ r))) :
    ν.im * Real.sin (Real.pi / k) ≤ ν.re * Real.cos (Real.pi / k) := by
  set δ : ℝ := Real.pi / k
  have hk_pos_r : (0 : ℝ) < k := by exact_mod_cast hk1
  have hδ_pos : 0 < δ := div_pos Real.pi_pos hk_pos_r
  have hδ_le_pi3 : δ ≤ Real.pi / 3 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hk3)
  have hδ_Icc : δ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcosδ_pos : 0 < Real.cos δ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hx_sum : ∑ r : Fin k, (γ r - δ) = k * δ := by
    simp only [Finset.sum_sub_distrib, hγ_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    linarith [mul_div_cancel₀ Real.pi hk_pos_r.ne']
  by_contra hgt; push Not at hgt
  have hlt_all : ∀ r : Fin k, Real.cos δ < ρ r * Real.cos (γ r - δ) := fun r ↦ by
    have hsinγ := Real.sin_pos_of_pos_of_lt_pi (hγ_bounds r).1 (hγ_bounds r).2
    have h1 := mul_le_mul_of_nonneg_right (hstar_r r) hcosδ_pos.le
    have h2 : ρ r * (ν.im * Real.cos (γ r) + ν.re * Real.sin (γ r)) * Real.cos δ <
        ρ r * ν.im * Real.cos (γ r - δ) := by
      rw [Real.cos_sub]
      have hst := mul_lt_mul_of_pos_right hgt (mul_pos (hρ_pos r) hsinγ)
      nlinarith
    exact lt_of_mul_lt_mul_left (by nlinarith : ν.im * Real.cos δ <
      ν.im * (ρ r * Real.cos (γ r - δ))) hν_im.le
  have hcos_x_pos : ∀ r : Fin k, 0 < Real.cos (γ r - δ) := fun r ↦
    pos_of_mul_pos_right (hcosδ_pos.trans (hlt_all r)) (hρ_pos r).le
  have hx_Icc : ∀ r : Fin k, γ r - δ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := fun r ↦ by
    refine ⟨by linarith [(hγ_bounds r).1, hδ_le_pi3, Real.pi_pos], ?_⟩
    by_contra hgt_pi2; push Not at hgt_pi2
    linarith [hcos_x_pos r, Real.cos_nonpos_of_pi_div_two_le_of_le hgt_pi2.le
      (by linarith [(hγ_bounds r).2, hδ_pos, Real.pi_pos])]
  have hprod_lt : Real.cos δ ^ k < ∏ r : Fin k, Real.cos (γ r - δ) := by
    simpa [Finset.prod_mul_distrib, hρ_prod] using
      Finset.prod_lt_prod₀ (s := Finset.univ)
        (fun _ _ ↦ hcosδ_pos) (fun r _ ↦ (hlt_all r).le)
        ⟨⟨0, hk1⟩, Finset.mem_univ _, hlt_all ⟨0, hk1⟩⟩
  exact (not_le_of_gt hprod_lt)
    (PaperLib.Real.prod_cos_le_pow_cos_of_sum_eq hx_Icc (fun r ↦ (hcos_x_pos r).le)
      hδ_Icc hcosδ_pos hx_sum)

private lemma eq_conj_cis_mul_of_conj_mul_eq {p q : ℂ} (hq : q ≠ 0) {θ : ℝ}
    (hcm : starRingEnd ℂ p * q =
      ↑(‖q‖ ^ 2) * (↑(Real.cos θ) + ↑(Real.sin θ) * Complex.I)) :
    p = (↑(Real.cos θ) - ↑(Real.sin θ) * Complex.I) * q := by
  have hconj_both := congrArg (fun z : ℂ ↦ starRingEnd ℂ z * q) hcm
  have hw_sq : q * starRingEnd ℂ q = ↑(‖q‖ ^ 2) := by
    rw [mul_comm, Complex.conj_mul', Complex.ofReal_pow]
  simp only [map_mul, map_add, Complex.conj_conj, Complex.conj_ofReal, Complex.conj_I,
    mul_neg] at hconj_both
  have hlhs : p * starRingEnd ℂ q * q = p * (q * starRingEnd ℂ q) := by ring
  have hrhs : ↑(‖q‖ ^ 2) * (↑(Real.cos θ) + -(↑(Real.sin θ) * Complex.I)) * q =
      ((↑(Real.cos θ) - ↑(Real.sin θ) * Complex.I) * q) * (q * starRingEnd ℂ q) := by
    rw [hw_sq]; ring
  rw [hlhs, hrhs] at hconj_both
  have hmul_ne0 : q * starRingEnd ℂ q ≠ 0 := by
    rw [hw_sq]; exact Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hq))
  exact mul_right_cancel₀ hmul_ne0 hconj_both

private lemma sector_and_rigidity_from_polygon {m : Type*} [Fintype m] [DecidableEq m]
    {L : Matrix m m ℝ} (hL : IsLaplacianMatrix L) {ν : ℂ} (hν_im : 0 < ν.im) {u : m → ℂ}
    {k : ℕ} (hk1 : 1 ≤ k) (hk3 : 3 ≤ k) (hk_le_m : k ≤ Fintype.card m)
    {ι : Fin k → m} (hι_inj : Function.Injective ι) {γ : Fin k → ℝ}
    (hw_ne0 : ∀ r, u (ι r) ≠ 0) (hγ_bounds : ∀ r, 0 < γ r ∧ γ r < Real.pi)
    (hγ_sum : ∑ r : Fin k, γ r = 2 * Real.pi)
    (hconj_mul : ∀ r, starRingEnd ℂ (u (ι (cyclicPred hk1 r))) * u (ι r) =
      ↑(‖u (ι (cyclicPred hk1 r))‖ * ‖u (ι r)‖) *
        (↑(Real.cos (γ r)) + ↑(Real.sin (γ r)) * Complex.I))
    (hedge_le_u : ∀ r j,
      (starRingEnd ℂ (u (ι r) - u (ι (cyclicPred hk1 r))) * (u (ι r) - u j)).im ≤ 0)
    (hedge_strict : ∀ r s, s ≠ cyclicPred hk1 r → s ≠ r →
      (starRingEnd ℂ (u (ι r) - u (ι (cyclicPred hk1 r))) * (u (ι r) - u (ι s))).im < 0)
    (hrow_sum : ∀ r, (starRingEnd ℂ (u (ι r) - u (ι (cyclicPred hk1 r))) * (ν * u (ι r))).im =
      ∑ j ∈ Finset.univ.erase (ι r),
        (-L (ι r) j) *
          (starRingEnd ℂ (u (ι r) - u (ι (cyclicPred hk1 r))) * (u (ι r) - u j)).im)
    (hstar_r : ∀ r, ν.im ≤ (‖u (ι (cyclicPred hk1 r))‖ / ‖u (ι r)‖) *
      (ν.im * Real.cos (γ r) + ν.re * Real.sin (γ r))) :
    ν.im * Real.sin (Real.pi / Fintype.card m) ≤
      ν.re * Real.cos (Real.pi / Fintype.card m) ∧
    (ν.im * Real.sin (Real.pi / Fintype.card m) =
      ν.re * Real.cos (Real.pi / Fintype.card m) →
      ∃ (k' : ℕ) (hk1' : 1 ≤ k') (_ : k' = Fintype.card m) (e : Fin k' ≃ m),
        (∀ r, u (e r) ≠ 0) ∧
        (∀ r, ‖u (e (cyclicPred hk1' r))‖ = ‖u (e r)‖) ∧
        (∀ r, u (e (cyclicPred hk1' r)) =
          (↑(Real.cos (2 * Real.pi / k')) - ↑(Real.sin (2 * Real.pi / k')) * Complex.I) *
            u (e r)) ∧
        (∀ r s, s ≠ cyclicPred hk1' r → s ≠ r → L (e r) (e s) = 0)) := by
  set w : Fin k → ℂ := fun r ↦ u (ι r)
  set ρ : Fin k → ℝ := fun r ↦ ‖w (cyclicPred hk1 r)‖ / ‖w r‖
  have hρ_pos : ∀ r, 0 < ρ r := fun r ↦
    div_pos (norm_pos_iff.mpr (hw_ne0 _)) (norm_pos_iff.mpr (hw_ne0 _))
  have hρ_prod : ∏ r : Fin k, ρ r = 1 := prod_norm_div_cyclicPred hk1 w hw_ne0
  set δ : ℝ := Real.pi / k
  have hk_pos_r : (0 : ℝ) < k := by exact_mod_cast hk1
  have hδ_pos : 0 < δ := div_pos Real.pi_pos hk_pos_r
  have hδ_le_pi3 : δ ≤ Real.pi / 3 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hk3)
  have hδ_Icc : δ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcosδ_pos : 0 < Real.cos δ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hx_sum : ∑ r : Fin k, (γ r - δ) = k * δ := by
    simp only [Finset.sum_sub_distrib, hγ_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    linarith [mul_div_cancel₀ Real.pi hk_pos_r.ne']
  have hsector_k : ν.im * Real.sin δ ≤ ν.re * Real.cos δ :=
    sector_ineq_from_star hk1 hk3 hν_im hρ_pos hρ_prod hγ_bounds hγ_sum hstar_r
  set δm : ℝ := Real.pi / Fintype.card m
  have hm_pos_r : (0 : ℝ) < Fintype.card m := by exact_mod_cast (by omega : 0 < Fintype.card m)
  have hδm_pos : 0 < δm := div_pos Real.pi_pos hm_pos_r
  have hδm_le_δ : δm ≤ δ :=
    div_le_div_of_nonneg_left Real.pi_pos.le hk_pos_r (by exact_mod_cast hk_le_m)
  have hcosδm_pos : 0 < Real.cos δm :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have htan_mono : Real.sin δm / Real.cos δm ≤ Real.sin δ / Real.cos δ := by
    rw [← Real.tan_eq_sin_div_cos, ← Real.tan_eq_sin_div_cos]
    exact Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hδm_le_δ
  have hsector_m : ν.im * Real.sin δm ≤ ν.re * Real.cos δm := by
    have h1 := mul_le_mul_of_nonneg_left htan_mono hν_im.le
    have h2 : ν.im * (Real.sin δ / Real.cos δ) ≤ ν.re := by
      rw [← mul_div_assoc]; exact (div_le_iff₀ hcosδ_pos).mpr hsector_k
    exact (div_le_iff₀ hcosδm_pos).mp (by rw [mul_div_assoc]; exact h1.trans h2)
  refine ⟨hsector_m, fun heq_m ↦ ?_⟩
  have hδm_eq_δ : δm = δ := by
    by_contra hne_δ
    have htan_lt : Real.sin δm / Real.cos δm < Real.sin δ / Real.cos δ := by
      rw [← Real.tan_eq_sin_div_cos, ← Real.tan_eq_sin_div_cos]
      exact Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (lt_of_le_of_ne hδm_le_δ hne_δ)
    have h1 := mul_lt_mul_of_pos_left htan_lt hν_im
    have h2 : ν.im * (Real.sin δ / Real.cos δ) ≤ ν.re := by
      rw [← mul_div_assoc]; exact (div_le_iff₀ hcosδ_pos).mpr hsector_k
    have hre_eq : ν.im * (Real.sin δm / Real.cos δm) = ν.re := by
      rw [← mul_div_assoc, div_eq_iff hcosδm_pos.ne']; exact heq_m
    linarith
  have hk_eq_m : k = Fintype.card m := by
    have hdiv_eq : Real.pi / (Fintype.card m : ℝ) = Real.pi / (k : ℝ) := hδm_eq_δ
    have hinv := mul_left_cancel₀ Real.pi_pos.ne'
      (show Real.pi * (Fintype.card m : ℝ)⁻¹ = Real.pi * (k : ℝ)⁻¹ by
        simpa [div_eq_mul_inv] using hdiv_eq)
    exact_mod_cast (inv_injective hinv).symm
  have heq_k : ν.im * Real.sin δ = ν.re * Real.cos δ := by rwa [← hδm_eq_δ]
  have hle_all : ∀ r : Fin k, Real.cos δ ≤ ρ r * Real.cos (γ r - δ) := fun r ↦ by
    have h1 := mul_le_mul_of_nonneg_right (hstar_r r) hcosδ_pos.le
    have h2 : ρ r * (ν.im * Real.cos (γ r) + ν.re * Real.sin (γ r)) * Real.cos δ =
        ρ r * ν.im * Real.cos (γ r - δ) := by
      rw [Real.cos_sub]
      calc ρ r * (ν.im * Real.cos (γ r) + ν.re * Real.sin (γ r)) * Real.cos δ
          = ρ r * (ν.im * Real.cos (γ r) * Real.cos δ +
              (ν.re * Real.cos δ) * Real.sin (γ r)) := by ring
        _ = ρ r * ν.im * (Real.cos (γ r) * Real.cos δ + Real.sin (γ r) * Real.sin δ) := by
              rw [← heq_k]; ring
    exact le_of_mul_le_mul_left
      (by nlinarith : ν.im * Real.cos δ ≤ ν.im * (ρ r * Real.cos (γ r - δ))) hν_im
  have hcos_x_pos : ∀ r : Fin k, 0 < Real.cos (γ r - δ) := fun r ↦
    pos_of_mul_pos_right (hcosδ_pos.trans_le (hle_all r)) (hρ_pos r).le
  have hx_Icc : ∀ r : Fin k, γ r - δ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := fun r ↦ by
    refine ⟨by linarith [(hγ_bounds r).1, hδ_le_pi3, Real.pi_pos], ?_⟩
    by_contra hgt_pi2; push Not at hgt_pi2
    linarith [hcos_x_pos r, Real.cos_nonpos_of_pi_div_two_le_of_le hgt_pi2.le
      (by linarith [(hγ_bounds r).2, hδ_pos, Real.pi_pos])]
  have hprod_eq : ∏ r : Fin k, Real.cos (γ r - δ) = Real.cos δ ^ k := le_antisymm
    (PaperLib.Real.prod_cos_le_pow_cos_of_sum_eq hx_Icc (fun r ↦ (hcos_x_pos r).le)
      hδ_Icc hcosδ_pos hx_sum)
    (by
      have hle := Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ ↦ hcosδ_pos.le)
        (fun r _ ↦ hle_all r)
      simpa [Finset.prod_mul_distrib, hρ_prod] using hle)
  have hx_eq : ∀ r : Fin k, γ r - δ = δ :=
    PaperLib.Real.eq_const_of_prod_cos_eq_pow_cos hx_Icc (fun r ↦ (hcos_x_pos r).le)
      hδ_Icc hcosδ_pos hx_sum hprod_eq
  have hγ_eq : ∀ r : Fin k, γ r = 2 * Real.pi / k := fun r ↦ by
    have hxr : γ r - Real.pi / k = Real.pi / k := hx_eq r
    linear_combination hxr
  have hρ_ge1 : ∀ r : Fin k, 1 ≤ ρ r := fun r ↦ by
    have hr := hle_all r; rw [hx_eq r] at hr
    exact le_of_mul_le_mul_right (by simpa using hr) hcosδ_pos
  have hρ_eq1 : ∀ r : Fin k, ρ r = 1 := fun r₀ ↦ by
    by_contra hne1
    have hgt1 : (1 : ℝ) < ∏ r : Fin k, ρ r := by
      simpa using Finset.prod_lt_prod₀ (s := Finset.univ) (f := fun _ ↦ (1 : ℝ))
        (g := ρ) (fun _ _ ↦ zero_lt_one) (fun r _ ↦ hρ_ge1 r)
        ⟨r₀, Finset.mem_univ r₀, lt_of_le_of_ne (hρ_ge1 r₀) (Ne.symm hne1)⟩
    exact hgt1.ne' hρ_prod
  let e : Fin k ≃ m := Equiv.ofBijective ι
    ((Fintype.bijective_iff_injective_and_card ι).mpr ⟨hι_inj, by rw [Fintype.card_fin, hk_eq_m]⟩)
  refine ⟨k, hk1, hk_eq_m, e, hw_ne0,
    fun r ↦ (div_eq_one_iff_eq (norm_ne_zero_iff.mpr (hw_ne0 r))).mp (hρ_eq1 r), ?_, ?_⟩
  · intro r
    have hcm := hconj_mul r
    have hnorm_eq : ‖u (ι (cyclicPred hk1 r))‖ = ‖u (ι r)‖ :=
      (div_eq_one_iff_eq (norm_ne_zero_iff.mpr (hw_ne0 r))).mp (hρ_eq1 r)
    rw [hnorm_eq, hγ_eq r, ← sq] at hcm
    exact eq_conj_cis_mul_of_conj_mul_eq (hw_ne0 r) hcm
  · intro r s hs_prev hs_r
    have him0 : (starRingEnd ℂ (w r - w (cyclicPred hk1 r)) * (ν * w r)).im = 0 := by
      have hwr : starRingEnd ℂ (w r) * w r = ↑(‖w r‖ ^ 2) := by
        rw [Complex.conj_mul', Complex.ofReal_pow]
      have hexp : starRingEnd ℂ (w r - w (cyclicPred hk1 r)) * (ν * w r) =
          ν * (starRingEnd ℂ (w r) * w r - starRingEnd ℂ (w (cyclicPred hk1 r)) * w r) := by
        rw [map_sub]; ring
      have hnorm_eq : ‖u (ι (cyclicPred hk1 r))‖ = ‖u (ι r)‖ :=
        (div_eq_one_iff_eq (norm_ne_zero_iff.mpr (hw_ne0 r))).mp (hρ_eq1 r)
      rw [hexp, hwr]
      dsimp only [w]
      rw [hconj_mul r, hnorm_eq, ← sq, hγ_eq r,
        show 2 * Real.pi / (k : ℝ) = 2 * δ by dsimp [δ]; ring, Real.cos_two_mul, Real.sin_two_mul]
      simp only [Complex.ofReal_mul, Complex.ofReal_sub,
        Complex.ofReal_one, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
      have hsc := Real.cos_sq_add_sin_sq δ
      linear_combination 2 * ‖u (ι r)‖ ^ 2 * Real.sin δ * heq_k -
        2 * ‖u (ι r)‖ ^ 2 * ν.im * hsc
    rw [hrow_sum r] at him0
    have hsum_neg : ∑ j ∈ Finset.univ.erase (e r),
        -((-L (e r) j) * (starRingEnd ℂ (w r - w (cyclicPred hk1 r)) * (w r - u j)).im) = 0 := by
      rw [Finset.sum_neg_distrib _]; exact neg_eq_zero.mpr him0
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦ neg_nonneg.mpr
      (mul_nonpos_of_nonneg_of_nonpos
        (neg_nonneg.mpr (hL.offDiag_nonpos (Finset.ne_of_mem_erase hj).symm))
        (hedge_le_u r j))).mp hsum_neg (e s)
      (Finset.mem_erase.mpr ⟨e.injective.ne hs_r, Finset.mem_univ (e s)⟩)
    linarith [(mul_eq_zero.mp (neg_eq_zero.mp h0)).resolve_right (hedge_strict r s hs_prev hs_r).ne]

/-- **Core sector and polygon-rigidity theorem for block-irreducible Laplacian matrices**:
if $L \in M_m(\mathbb{R})$ is a block-irreducible Laplacian matrix and $L u = \nu u$ ($u \ne 0$)
with $0 < \mathrm{Im}(\nu)$, then:
1. $3 \le |m|$ and $\mathrm{Im}(\nu) \sin(\pi/|m|) \le \mathrm{Re}(\nu) \cos(\pi/|m|)$, and
2. if equality holds, then there exists a bijection $e : \mathrm{Fin}\;|m| \simeq m$ such that
   $\|u(e r)\|$ is constant,
   $u(e(\mathrm{cyclicPred}\;r)) = e^{-2\pi i / |m|} u(e r)$,
   and in each row $e r$, $L_{e r, e s} = 0$ for all $s \notin \{\mathrm{cyclicPred}\;r, r\}$. -/
theorem IsLaplacianMatrix.im_mul_sin_le_re_mul_cos_of_isBlockIrreducible
    {m : Type*} [Fintype m] {L : Matrix m m ℝ}
    (hL : IsLaplacianMatrix L) (hirr : L.IsBlockIrreducible)
    {ν : ℂ} (hν_im : 0 < ν.im) {u : m → ℂ} (hu : u ≠ 0)
    (heig : L.map Complex.ofReal *ᵥ u = ν • u) :
    3 ≤ Fintype.card m ∧
      ν.im * Real.sin (Real.pi / Fintype.card m) ≤
        ν.re * Real.cos (Real.pi / Fintype.card m) ∧
      (ν.im * Real.sin (Real.pi / Fintype.card m) =
        ν.re * Real.cos (Real.pi / Fintype.card m) →
        ∃ (k : ℕ) (hk1 : 1 ≤ k) (_ : k = Fintype.card m) (e : Fin k ≃ m),
          (∀ r, u (e r) ≠ 0) ∧
          (∀ r, ‖u (e (cyclicPred hk1 r))‖ = ‖u (e r)‖) ∧
          (∀ r, u (e (cyclicPred hk1 r)) =
            (↑(Real.cos (2 * Real.pi / k)) - ↑(Real.sin (2 * Real.pi / k)) * Complex.I) *
              u (e r)) ∧
          (∀ r s, s ≠ cyclicPred hk1 r → s ≠ r → L (e r) (e s) = 0)) := by
  classical
  have hm3 : 3 ≤ Fintype.card m := by
    by_contra hlt3
    exact hν_im.ne' (IsZMatrix.im_eq_zero_of_card_le_two hL.isZMatrix (by omega) hu heig)
  have hnt : Nontrivial m := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨πw, hπ_pos, hLπ⟩ :=
    exists_pos_left_nullvec_of_isBlockIrreducible_isLaplacianMatrix hL hirr
  have hπu_zero : ∑ j : m, πw j • u j = 0 := by
    have h1 : (fun j ↦ (πw j : ℂ)) ⬝ᵥ (L.map Complex.ofReal *ᵥ u) =
        ν * ∑ j : m, (πw j : ℂ) * u j := by
      rw [heig]; simp [dotProduct, ← Finset.mul_sum, mul_left_comm]
    have h2 : (fun j ↦ (πw j : ℂ)) ⬝ᵥ (L.map Complex.ofReal *ᵥ u) = 0 := by
      have htr : ((L.map Complex.ofReal)ᵀ *ᵥ (fun j ↦ (πw j : ℂ))) = 0 := by
        ext j; simpa [mulVec, dotProduct, Complex.ofReal_sum] using
          congrArg Complex.ofReal (congrFun hLπ j)
      rw [dotProduct_mulVec, ← mulVec_transpose, htr, zero_dotProduct]
    have hν0 : ν ≠ 0 := fun h0 ↦ by simp [h0] at hν_im
    simpa [Complex.real_smul] using (mul_eq_zero.mp (h1.symm.trans h2)).resolve_left hν0
  have hnotline : ∀ z₀ : ℂ, ¬ ∀ j : m, ∃ t : ℝ, u j = t • z₀ := by
    intro z₀ hline
    by_cases hz₀ : z₀ = 0
    · subst hz₀; exact hu (funext fun j ↦ by obtain ⟨t, ht⟩ := hline j; simpa using ht)
    · choose t ht using hline
      obtain ⟨i₀, hi₀⟩ : ∃ i : m, t i ≠ 0 := by
        by_contra hall0; push Not at hall0
        exact hu (funext fun j ↦ by rw [ht j, hall0 j, zero_smul]; rfl)
      have hi := congrFun heig i₀
      simp only [mulVec, dotProduct, map_apply, Pi.smul_apply, smul_eq_mul] at hi
      have hsum_t : ∑ j : m, (L i₀ j : ℂ) * u j = ((L *ᵥ t) i₀ : ℂ) * z₀ := by
        simp only [mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [ht j, Complex.real_smul, mul_assoc]
      rw [hsum_t, ht i₀, Complex.real_smul, ← mul_assoc] at hi
      have him_eq := congrArg Complex.im (mul_right_cancel₀ hz₀ hi)
      simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, mul_zero, zero_add] at him_eq
      exact hi₀ ((mul_eq_zero.mp him_eq.symm).resolve_left hν_im.ne')
  obtain ⟨k, hk1, hk3, hk_le_m, ι, γ, hι_inj, hw_ne0, hγ_bounds, hγ_sum,
    hconj_mul, hedge_le_u, hedge_strict⟩ :=
    exists_cyclic_polygon_around_zero u hnotline hπ_pos hπu_zero
  have hrow := fun r ↦ polygon_vertex_row_ineq hL heig hk1 hw_ne0 hconj_mul hedge_le_u r
  exact ⟨hm3, sector_and_rigidity_from_polygon hL hν_im hk1 hk3 hk_le_m hι_inj hw_ne0
    hγ_bounds hγ_sum hconj_mul hedge_le_u hedge_strict (fun r ↦ (hrow r).1) (fun r ↦ (hrow r).2)⟩

end BlockIrreducibleLaplacian

/-! ### 3. Kellogg--Dmitriev--Dynkin Sector Theorem -/

section GeneralSector

private lemma exists_laplacian_shift_of_isBlockIrreducible_isMMatrix
    {m : Type*} [Fintype m] [DecidableEq m] [Nontrivial m] {B : Matrix m m ℝ}
    (hB : B.IsMMatrix) (hirr : B.IsBlockIrreducible) :
    ∃ (p : m → ℝ) (μ₀ : ℝ) (L₀ : Matrix m m ℝ),
      (∀ i, 0 < p i) ∧ 0 ≤ μ₀ ∧ IsLaplacianMatrix L₀ ∧ L₀.IsBlockIrreducible ∧
      ∀ i j, L₀ i j = (p i)⁻¹ * B i j * p j - if i = j then μ₀ else 0 := by
  let α : ℝ := 1 + ∑ i : m, max (B i i) 0
  have hα_gt : ∀ i : m, B i i < α := fun i ↦ by
    have hle : B i i ≤ ∑ j : m, max (B j j) 0 :=
      (le_max_left (B i i) 0).trans <|
        Finset.single_le_sum (fun j _ ↦ le_max_right (B j j) 0) (Finset.mem_univ i)
    linarith
  have hT_irr : (α • (1 : Matrix m m ℝ) - B).IsIrreducible :=
    hirr.isIrreducible_smul_one_sub hB.isZMatrix hα_gt
  obtain ⟨r, _, p, hp_pos, heig⟩ := hT_irr.exists_mulVec_eq_smul
  set μ₀ : ℝ := α - r
  have hBp : B *ᵥ p = μ₀ • p := by
    ext i
    have hi := congrFun heig i
    simp only [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, μ₀] at hi ⊢
    linarith
  have hμ₀_nn : 0 ≤ μ₀ := by
    by_contra hneg; push Not at hneg
    have hns := (isMMatrix_iff_isZMatrix_and_forall_add_smul_one.mp hB).2 (-μ₀) (neg_pos.mpr hneg)
    have hker : (B + (-μ₀) • 1) *ᵥ p = 0 := by
      rw [add_mulVec, smul_mulVec, one_mulVec, hBp]; ext i; simp
    obtain ⟨i₀⟩ := (inferInstance : Nonempty m)
    exact (hp_pos i₀).ne'
      (congrFun (_root_.Matrix.eq_zero_of_mulVec_eq_zero hns.det_ne_zero hker) i₀)
  let L₀ : Matrix m m ℝ := _root_.Matrix.of fun i j ↦
    (p i)⁻¹ * B i j * p j - if i = j then μ₀ else 0
  have hL₀ : IsLaplacianMatrix L₀ := by
    refine ⟨isZMatrix_iff.mpr fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · simp only [L₀, of_apply, hij, ↓reduceIte, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (hp_pos i).le)
          (hB.isZMatrix.offDiag_nonpos hij)) (hp_pos j).le
    · simp only [L₀, of_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
      have hi := congrFun hBp i
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
      have hrow : ∑ j : m, (p i)⁻¹ * B i j * p j = μ₀ := by
        calc ∑ j : m, (p i)⁻¹ * B i j * p j
            = (p i)⁻¹ * ∑ j : m, B i j * p j := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ = (p i)⁻¹ * (μ₀ * p i) := by rw [hi]
          _ = μ₀ := by field_simp [(hp_pos i).ne']
      rw [hrow, sub_self]
  have hL₀_irr : L₀.IsBlockIrreducible := by
    refine ⟨hirr.nonempty, fun ⟨s, hs, hs_ne, hzero⟩ ↦ ?_⟩
    obtain ⟨i, hi, j, hj, hBij⟩ := hirr.exists_apply_ne_zero_of_nonempty_of_ne_univ hs hs_ne
    have hij : i ≠ j := fun heq ↦ hi (heq ▸ hj)
    have hLij := hzero i hi j hj
    simp only [L₀, of_apply, hij, ↓reduceIte, sub_zero] at hLij
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero (hp_pos i).ne') hBij) (hp_pos j).ne' hLij
  exact ⟨p, μ₀, L₀, hp_pos, hμ₀_nn, hL₀, hL₀_irr, fun _ _ ↦ rfl⟩

private lemma exists_blockIrreducible_principal_eigenpair {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsMMatrix) {μ : ℂ} {v : n → ℂ} (hv : v ≠ 0)
    (heig : A.map Complex.ofReal *ᵥ v = μ • v) :
    ∃ s : Finset n, s.Nonempty ∧
      (A.submatrix (Subtype.val : s → n) Subtype.val).IsMMatrix ∧
      (A.submatrix (Subtype.val : s → n) Subtype.val).IsBlockIrreducible ∧
      ∃ w : s → ℂ, w ≠ 0 ∧
        (A.submatrix (Subtype.val : s → n) Subtype.val).map Complex.ofReal *ᵥ w = μ • w := by
  have hne_n : Nonempty n := by
    by_contra hemp; rw [not_nonempty_iff] at hemp; exact hv (Subsingleton.elim _ _)
  have hdet0_univ : (A.map Complex.ofReal - μ • 1).det = 0 := by
    by_contra hdet_ne
    have hker : (A.map Complex.ofReal - μ • 1) *ᵥ v = 0 := by
      rw [sub_mulVec, smul_mulVec, one_mulVec, heig, sub_self]
    exact hv (_root_.Matrix.eq_zero_of_mulVec_eq_zero hdet_ne hker)
  let Q : ℕ → Prop := fun m ↦ ∃ s : Finset n, s.Nonempty ∧ s.card = m ∧
    (((A.submatrix (Subtype.val : s → n) Subtype.val).map Complex.ofReal - μ • 1).det = 0)
  have hexQ : ∃ m, Q m := by
    refine ⟨Fintype.card n, Finset.univ, Finset.univ_nonempty, Finset.card_univ, ?_⟩
    let eu : {x : n // x ∈ (Finset.univ : Finset n)} ≃ n := Equiv.subtypeUnivEquiv Finset.mem_univ
    have hsub : (A.submatrix (Subtype.val : {x // x ∈ Finset.univ} → n) Subtype.val).map
        Complex.ofReal - μ • 1 =
        (A.map Complex.ofReal - μ • 1).submatrix eu eu := by
      ext i j; by_cases hij : i = j <;> simp [eu, hij]
    rw [hsub, _root_.Matrix.det_submatrix_equiv_self eu, hdet0_univ]
  set m := Nat.find hexQ
  obtain ⟨s, hs_ne, hs_card, hs_det0⟩ := Nat.find_spec hexQ
  let B : Matrix s s ℝ := A.submatrix Subtype.val Subtype.val
  have hBM : B.IsMMatrix := IsMMatrix.submatrix_injective hA Subtype.val_injective
  have hB_irr : B.IsBlockIrreducible := by
    have hnonempty_s : Nonempty s := hs_ne.coe_sort
    by_contra hnot_irr
    have hred : B.IsBlockReducible := by
      rw [isBlockIrreducible_def, not_and_or, not_not] at hnot_irr
      exact hnot_irr.resolve_left (not_not.mpr hnonempty_s)
    have hredC : (B.map Complex.ofReal - μ • 1).IsBlockReducible := by
      obtain ⟨t, ht_ne, ht_proper, hzero⟩ := hred
      refine ⟨t, ht_ne, ht_proper, fun i hi j hj ↦ ?_⟩
      have hij : i ≠ j := fun heq ↦ hi (heq ▸ hj)
      simp [hij, hzero i hi j hj]
    obtain ⟨t, ht_ne, ht_proper, hfac⟩ :=
      hredC.exists_det_eq_principalMinor_mul_principalMinor_compl
    rw [hs_det0] at hfac
    have hminor_sub : ∀ u : Finset s,
        (B.map Complex.ofReal - μ • 1).principalMinor u =
          ((A.submatrix (Subtype.val : (u.map ⟨Subtype.val, Subtype.val_injective⟩) → n)
            Subtype.val).map Complex.ofReal - μ • 1).det := by
      intro u
      let f_eu : u → (u.map ⟨Subtype.val, Subtype.val_injective⟩) :=
        fun x ↦ ⟨x.val.val, Finset.mem_map.mpr ⟨x.val, x.property, rfl⟩⟩
      have hf_inj : Function.Injective f_eu := fun x₁ x₂ h12 ↦ by
        have hv : (f_eu x₁).val = (f_eu x₂).val := congrArg Subtype.val h12
        exact Subtype.ext (Subtype.ext hv)
      let eu : u ≃ (u.map ⟨Subtype.val, Subtype.val_injective⟩) :=
        Equiv.ofBijective f_eu ((Fintype.bijective_iff_injective_and_card f_eu).mpr
          ⟨hf_inj, by rw [Fintype.card_coe, Fintype.card_coe, Finset.card_map]⟩)
      rw [principalMinor_def]
      have hmat : ((B.map Complex.ofReal - μ • 1).submatrix Subtype.val Subtype.val) =
          ((A.submatrix (Subtype.val : (u.map ⟨Subtype.val, Subtype.val_injective⟩) → n)
            Subtype.val).map Complex.ofReal - μ • 1).submatrix eu eu := by
        ext x y
        by_cases hxy : x = y
        · subst hxy; simp [B, eu, f_eu]
        · simp [B, eu, f_eu, hxy]
      rw [hmat, _root_.Matrix.det_submatrix_equiv_self eu]
    rcases mul_eq_zero.mp hfac.symm with hdet_t | hdet_tc
    · rw [hminor_sub t] at hdet_t
      have hlt_card : (t.map ⟨Subtype.val, Subtype.val_injective⟩).card < m := by
        change (t.map ⟨Subtype.val, Subtype.val_injective⟩).card < Nat.find hexQ
        have hsu : s.card = (Finset.univ : Finset s).card :=
          by rw [Finset.card_univ, Fintype.card_coe]
        rw [Finset.card_map, ← hs_card, hsu]
        exact Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ t, ht_proper⟩)
      exact Nat.find_min hexQ hlt_card
        ⟨t.map ⟨Subtype.val, Subtype.val_injective⟩, ht_ne.map, rfl, hdet_t⟩
    · rw [hminor_sub tᶜ] at hdet_tc
      have htc_ne : tᶜ.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        apply ht_proper; ext x; simp only [Finset.mem_univ, iff_true]
        by_contra hxt
        have : x ∈ (∅ : Finset s) := hemp ▸ Finset.mem_compl.mpr hxt
        exact Finset.notMem_empty x this
      have htc_proper : tᶜ ≠ Finset.univ := by
        intro hall; obtain ⟨x, hx⟩ := ht_ne
        exact (Finset.mem_compl.mp (hall ▸ Finset.mem_univ x)) hx
      have hlt_card : (tᶜ.map ⟨Subtype.val, Subtype.val_injective⟩).card < m := by
        change (tᶜ.map ⟨Subtype.val, Subtype.val_injective⟩).card < Nat.find hexQ
        have hsu : s.card = (Finset.univ : Finset s).card :=
          by rw [Finset.card_univ, Fintype.card_coe]
        rw [Finset.card_map, ← hs_card, hsu]
        exact Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ tᶜ, htc_proper⟩)
      exact Nat.find_min hexQ hlt_card
        ⟨tᶜ.map ⟨Subtype.val, Subtype.val_injective⟩, htc_ne.map, rfl, hdet_tc⟩
  obtain ⟨w, hw_ne, hBw0⟩ := _root_.Matrix.exists_mulVec_eq_zero_iff.mpr hs_det0
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hBw0
  exact ⟨s, hs_ne, hBM, hB_irr, w, hw_ne, hBw0⟩

private lemma real_eigenvalue_re_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsMMatrix) {μ : ℂ} (him0 : μ.im = 0)
    {v : n → ℂ} (hv : v ≠ 0) (heig : A.map Complex.ofReal *ᵥ v = μ • v) :
    0 ≤ μ.re := by
  by_contra hneg; push Not at hneg
  have hns := (isMMatrix_iff_isZMatrix_and_forall_add_smul_one.mp hA).2 (-μ.re) (neg_pos.mpr hneg)
  have hμ_eq : μ = ↑μ.re := Complex.ext rfl him0
  have hker : ((A + (-μ.re) • 1).map Complex.ofReal) *ᵥ v = 0 := by
    have hmap : (A + (-μ.re) • 1).map Complex.ofReal =
        A.map Complex.ofReal + (-(μ.re : ℂ)) • 1 := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hmap, add_mulVec, smul_mulVec, one_mulVec, heig, ← hμ_eq]
    ext i; simp
  have hdetC : ((A + (-μ.re) • 1).map Complex.ofReal).det ≠ 0 := by
    change ((Complex.ofRealHom.mapMatrix (A + (-μ.re) • 1)).det) ≠ 0
    rw [← RingHom.map_det]
    exact fun h0 ↦ hns.det_ne_zero (Complex.ofRealHom.injective (h0.trans (map_zero _).symm))
  exact hv (_root_.Matrix.eq_zero_of_mulVec_eq_zero hdetC hker)

/-- **Kellogg--Dmitriev--Dynkin Eigenvalue Sector Inequality (sine-cosine form)** for real
$M$-matrices: for any $M$-matrix $A \in M_n(\mathbb{R})$ on $2 \le |n|$ indices and any complex
eigenpair $A v = \mu v$ ($v \ne 0$),
$0 \le \mathrm{Re}(\mu)$ and
$|\mathrm{Im}(\mu)| \sin(\pi/|n|) \le \mathrm{Re}(\mu) \cos(\pi/|n|)$. -/
theorem IsMMatrix.abs_im_mul_sin_le_re_mul_cos {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsMMatrix) (hn : 2 ≤ Fintype.card n)
    {μ : ℂ} {v : n → ℂ} (hv : v ≠ 0)
    (heig : A.map Complex.ofReal *ᵥ v = μ • v) :
    0 ≤ μ.re ∧
      |μ.im| * Real.sin (Real.pi / Fintype.card n) ≤
        μ.re * Real.cos (Real.pi / Fintype.card n) := by
  by_cases him0 : μ.im = 0
  · have hre_nn := real_eigenvalue_re_nonneg hA him0 hv heig
    refine ⟨hre_nn, ?_⟩
    rw [him0, abs_zero, zero_mul]
    have hn_pos : (0 : ℝ) < Fintype.card n := by exact_mod_cast (by omega : 0 < Fintype.card n)
    exact mul_nonneg hre_nn (Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [div_pos Real.pi_pos hn_pos, Real.pi_pos],
        div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_two (by exact_mod_cast hn)⟩)
  wlog him_pos : 0 < μ.im generalizing μ v
  · have him_pos' : 0 < (starRingEnd ℂ μ).im := by
      simp only [Complex.conj_im]; linarith [lt_of_le_of_ne (not_lt.mp him_pos) him0]
    let v' : n → ℂ := fun i ↦ starRingEnd ℂ (v i)
    have hv'_ne : v' ≠ 0 := fun h0 ↦ hv (funext fun i ↦
      (RingHom.injective (starRingEnd ℂ)) (by simpa [v'] using congrFun h0 i))
    have heig' : A.map Complex.ofReal *ᵥ v' = starRingEnd ℂ μ • v' := by
      ext i; simpa [v', mulVec, dotProduct, map_sum] using
        congrArg (starRingEnd ℂ) (congrFun heig i)
    simpa [abs_neg] using this hv'_ne heig'
      (by simp only [Complex.conj_im, neg_eq_zero]; exact him0) him_pos'
  obtain ⟨s, _, hBM, hB_irr, w, hw_ne, hBeig⟩ :=
    exists_blockIrreducible_principal_eigenpair hA hv heig
  have hm3 : 3 ≤ Fintype.card s := by
    by_contra hlt3
    exact him_pos.ne' (IsZMatrix.im_eq_zero_of_card_le_two hBM.isZMatrix (by omega) hw_ne hBeig)
  have hnt_s : Nontrivial s := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨p, μ₀, L₀, hp_pos, hμ₀_nn, hL₀, hL₀_irr, hL₀_apply⟩ :=
    exists_laplacian_shift_of_isBlockIrreducible_isMMatrix hBM hB_irr
  let u : s → ℂ := fun i ↦ w i / (p i : ℂ)
  have hu_ne : u ≠ 0 := fun hu0 ↦ hw_ne (funext fun i ↦ by
    have hi := congrFun hu0 i
    simpa [u, (hp_pos i).ne'] using hi)
  have hL₀_eig : L₀.map Complex.ofReal *ᵥ u = (μ - μ₀) • u := by
    ext i
    have hwi := congrFun hBeig i
    simp only [mulVec, dotProduct, map_apply, Pi.smul_apply, smul_eq_mul, u, hL₀_apply] at hwi ⊢
    have hsum : ∑ j : s, (((p i)⁻¹ * A i.val j.val * p j - if i = j then μ₀ else 0 : ℝ) : ℂ) *
        (w j / ↑(p j)) =
        (↑(p i))⁻¹ * (∑ j : s, (A i.val j.val : ℂ) * w j) - ↑μ₀ * (w i / ↑(p i)) := by
      simp_rw [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]; congr 1
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hpj : (p j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hp_pos j).ne'
        push_cast; field_simp [hpj]
      · have hite : ∀ j : s, (↑(if i = j then μ₀ else 0) : ℂ) * (w j / ↑(p j)) =
            if j = i then ↑μ₀ * (w i / ↑(p i)) else 0 := fun j ↦ by
          by_cases hij : i = j <;> simp [hij, eq_comm]
        simp [hite]
    simp only [submatrix_apply] at hwi ⊢
    rw [hsum, hwi]
    have hpi : (p i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hp_pos i).ne'
    field_simp [hpi]
  obtain ⟨_, hsec_s, _⟩ := hL₀.im_mul_sin_le_re_mul_cos_of_isBlockIrreducible
    hL₀_irr (by simp [him_pos]) hu_ne hL₀_eig
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.sub_re, Complex.ofReal_re]
    at hsec_s
  have hs_le_n : Fintype.card s ≤ Fintype.card n := by rw [Fintype.card_coe]; exact s.card_le_univ
  have hs_pos_r : (0 : ℝ) < Fintype.card s := by exact_mod_cast (by omega : 0 < Fintype.card s)
  have hn_pos_r : (0 : ℝ) < Fintype.card n := by exact_mod_cast (by omega : 0 < Fintype.card n)
  have hs_pi3 : Real.pi / Fintype.card s ≤ Real.pi / 3 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hm3)
  have hn_le_s : Real.pi / Fintype.card n ≤ Real.pi / Fintype.card s :=
    div_le_div_of_nonneg_left Real.pi_pos.le hs_pos_r (by exact_mod_cast hs_le_n)
  have hcos_s_pos : 0 < Real.cos (Real.pi / Fintype.card s) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [div_pos Real.pi_pos hs_pos_r, Real.pi_pos],
      by linarith [Real.pi_pos]⟩
  have hcos_n_pos : 0 < Real.cos (Real.pi / Fintype.card n) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [div_pos Real.pi_pos hn_pos_r, Real.pi_pos],
      by linarith [Real.pi_pos]⟩
  have htan_le : Real.sin (Real.pi / Fintype.card n) / Real.cos (Real.pi / Fintype.card n) ≤
      Real.sin (Real.pi / Fintype.card s) / Real.cos (Real.pi / Fintype.card s) := by
    rw [← Real.tan_eq_sin_div_cos, ← Real.tan_eq_sin_div_cos]
    exact Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith [div_pos Real.pi_pos hn_pos_r, Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [div_pos Real.pi_pos hs_pos_r, Real.pi_pos], by linarith [Real.pi_pos]⟩ hn_le_s
  have hre_ge : μ.im * (Real.sin (Real.pi / Fintype.card s) /
      Real.cos (Real.pi / Fintype.card s)) ≤ μ.re := by
    have h1 : μ.im * (Real.sin (Real.pi / Fintype.card s) /
        Real.cos (Real.pi / Fintype.card s)) ≤ μ.re - μ₀ := by
      rw [← mul_div_assoc]; exact (div_le_iff₀ hcos_s_pos).mpr hsec_s
    linarith
  have hsin_s_pos : 0 < Real.sin (Real.pi / Fintype.card s) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hs_pos_r) (by linarith [Real.pi_pos])
  have hre_nn : 0 ≤ μ.re :=
    (mul_pos him_pos (div_pos hsin_s_pos hcos_s_pos)).le.trans hre_ge
  refine ⟨hre_nn, ?_⟩
  rw [abs_of_pos him_pos]
  exact (div_le_iff₀ hcos_n_pos).mp (by
    rw [mul_div_assoc]; exact (mul_le_mul_of_nonneg_left htan_le him_pos.le).trans hre_ge)

/-- Every complex eigenvalue of any real $M$-matrix (for any finite index type `n`) has
nonnegative real part. -/
theorem IsMMatrix.re_nonneg_of_mulVec_eq_smul {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsMMatrix) {μ : ℂ} {v : n → ℂ} (hv : v ≠ 0)
    (heig : A.map Complex.ofReal *ᵥ v = μ • v) : 0 ≤ μ.re := by
  by_cases hn2 : 2 ≤ Fintype.card n
  · exact (IsMMatrix.abs_im_mul_sin_le_re_mul_cos hA hn2 hv heig).1
  · exact real_eigenvalue_re_nonneg hA
      (IsZMatrix.im_eq_zero_of_card_le_two hA.isZMatrix (by omega) hv heig) hv heig

private lemma abs_arg_le_of_re_nonneg_of_abs_im_mul_sin_le {μ : ℂ} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ_pi2 : θ < Real.pi / 2) (hre : 0 ≤ μ.re)
    (hsec : |μ.im| * Real.sin (Real.pi / 2 - θ) ≤ μ.re * Real.cos (Real.pi / 2 - θ)) :
    |Complex.arg μ| ≤ θ := by
  by_cases hμ0 : μ = 0
  · subst hμ0; simpa [Complex.arg_zero] using hθ0
  · rw [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub] at hsec
    have harg_le_pi2 : |Complex.arg μ| ≤ Real.pi / 2 := by
      by_cases him_neg : μ.im < 0
      · have h1 : Complex.arg μ < 0 := Complex.arg_neg_iff.mpr him_neg
        rw [abs_of_neg h1]
        have hcos_nn : 0 ≤ Real.cos (Complex.arg μ) := by
          rw [Complex.cos_arg hμ0]; exact div_nonneg hre (norm_nonneg μ)
        by_contra hgt; push Not at hgt
        have hmem := Complex.arg_mem_Ioc μ
        have hcos_neg : Real.cos (Complex.arg μ) < 0 := by
          rw [← Real.cos_neg]
          exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith)
            (by linarith [hmem.1, Real.pi_pos])
        linarith
      · rw [abs_of_nonneg (Complex.arg_nonneg_iff.mpr (not_lt.mp him_neg))]
        exact Complex.arg_le_pi_div_two_iff.mpr (Or.inl hre)
    have hsin_abs : ‖μ‖ * Real.sin |Complex.arg μ| = |μ.im| := by
      have him := Complex.norm_mul_sin_arg μ
      rcases le_or_gt 0 (Complex.arg μ) with hnn | hneg
      · rw [abs_of_nonneg hnn, him, abs_of_nonneg (Complex.arg_nonneg_iff.mp hnn)]
      · rw [abs_of_neg hneg, Real.sin_neg, mul_neg, him,
          abs_of_neg (Complex.arg_neg_iff.mp hneg)]
    have hcos_abs : ‖μ‖ * Real.cos |Complex.arg μ| = μ.re := by
      rw [Real.cos_abs]; exact Complex.norm_mul_cos_arg μ
    rw [← hsin_abs, ← hcos_abs] at hsec
    have hsin_diff_nonpos : Real.sin (|Complex.arg μ| - θ) ≤ 0 := by
      have hmul_le : ‖μ‖ * Real.sin (|Complex.arg μ| - θ) ≤ 0 := by
        rw [Real.sin_sub]; linarith
      exact nonpos_of_mul_nonpos_right hmul_le (norm_pos_iff.mpr hμ0)
    by_contra hgt; push Not at hgt
    linarith [Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hgt)
      (by linarith [harg_le_pi2, hθ0, Real.pi_pos])]

/-- **Kellogg--Dmitriev--Dynkin Eigenvalue Argument Bound** for real $M$-matrices:
for $2 \le |n|$ and any complex eigenpair $A v = \mu v$ ($v \ne 0$) of $A \in M_n(\mathbb{R})$,
$|\mathrm{arg}(\mu)| \le \frac{\pi}{2} - \frac{\pi}{|n|}$. -/
theorem IsMMatrix.abs_arg_eigenvalue_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsMMatrix) (hn : 2 ≤ Fintype.card n)
    {μ : ℂ} {v : n → ℂ} (hv : v ≠ 0)
    (heig : A.map Complex.ofReal *ᵥ v = μ • v) :
    |Complex.arg μ| ≤ Real.pi / 2 - Real.pi / Fintype.card n := by
  obtain ⟨hre, hsec⟩ := IsMMatrix.abs_im_mul_sin_le_re_mul_cos hA hn hv heig
  have hn_pos : (0 : ℝ) < Fintype.card n := by exact_mod_cast (by omega : 0 < Fintype.card n)
  have hdiv_le : Real.pi / Fintype.card n ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_two (by exact_mod_cast hn)
  have hdiv_pos : 0 < Real.pi / Fintype.card n := div_pos Real.pi_pos hn_pos
  refine abs_arg_le_of_re_nonneg_of_abs_im_mul_sin_le (by linarith) (by linarith) hre ?_
  simpa [sub_sub_cancel] using hsec

/-- **Kellogg--Dmitriev--Dynkin Sector Inequality** for real nonsymmetric Laplacian matrices:
for $2 \le |n|$ and any complex eigenpair $L v = \mu v$ ($v \ne 0$) of a Laplacian matrix $L$,
$|\mathrm{Im}(\mu)| \sin(\pi/|n|) \le \mathrm{Re}(\mu) \cos(\pi/|n|)$. -/
theorem IsLaplacianMatrix.abs_im_mul_sin_le_re_mul_cos {n : Type*} [Fintype n]
    (hn : 2 ≤ Fintype.card n) {L : Matrix n n ℝ} (hL : IsLaplacianMatrix L)
    {μ : ℂ} {v : n → ℂ} (hv : v ≠ 0)
    (heig : L.map Complex.ofReal *ᵥ v = μ • v) :
    |μ.im| * Real.sin (Real.pi / Fintype.card n) ≤
      μ.re * Real.cos (Real.pi / Fintype.card n) := by
  classical
  exact (IsMMatrix.abs_im_mul_sin_le_re_mul_cos hL.isMMatrix hn hv heig).2

/-- **Kellogg--Dmitriev--Dynkin Argument Bound** for real nonsymmetric Laplacian matrices:
for $2 \le |n|$ and any complex eigenpair $L v = \mu v$ ($v \ne 0$) of a Laplacian matrix $L$,
$|\mathrm{arg}(\mu)| \le \frac{\pi}{2} - \frac{\pi}{|n|}$. -/
theorem IsLaplacianMatrix.abs_arg_eigenvalue_le {n : Type*} [Fintype n]
    (hn : 2 ≤ Fintype.card n) {L : Matrix n n ℝ} (hL : IsLaplacianMatrix L)
    {μ : ℂ} {v : n → ℂ} (hv : v ≠ 0)
    (heig : L.map Complex.ofReal *ᵥ v = μ • v) :
    |Complex.arg μ| ≤ Real.pi / 2 - Real.pi / Fintype.card n := by
  classical
  exact IsMMatrix.abs_arg_eigenvalue_le hL.isMMatrix hn hv heig

/-- **Dmitriev--Dynkin Sector Bound for Row-Stochastic Matrices** (1946):
for $2 \le |n|$, a row-stochastic matrix $P \in M_n(\mathbb{R})$, and any complex eigenpair
$P v = \lambda v$ ($v \ne 0$), $|\mathrm{arg}(1 - \lambda)| \le \frac{\pi}{2} - \frac{\pi}{|n|}$. -/
theorem abs_arg_one_sub_eigenvalue_le_of_mem_rowStochastic {n : Type*} [Fintype n] [DecidableEq n]
    (hn : 2 ≤ Fintype.card n) {P : Matrix n n ℝ} (hP : P ∈ rowStochastic ℝ n)
    {μ : ℂ} {v : n → ℂ} (hv : v ≠ 0)
    (heig : P.map Complex.ofReal *ᵥ v = μ • v) :
    |Complex.arg (1 - μ)| ≤ Real.pi / 2 - Real.pi / Fintype.card n := by
  have hL : IsLaplacianMatrix (1 - P) := by
    simpa using isLaplacianMatrix_smul_one_sub_of_mem_rowStochastic hP zero_le_one
  have heigL : (1 - P).map Complex.ofReal *ᵥ v = (1 - μ) • v := by
    have hmap : (1 - P).map Complex.ofReal = 1 - P.map Complex.ofReal := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hmap, sub_mulVec, one_mulVec, heig, sub_smul, one_smul]
  exact hL.abs_arg_eigenvalue_le hn hv heigL

end GeneralSector

end PaperLib.Matrix
