/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Conic.JointNumericalRange.Basic

import PaperLib.Optimization.Conic.JointNumericalRange.PlanarDefinite

/-!
# Flores-Bazán–Opazo Joint-Range Convexity Theorem

This module completes the proof of the Flores-Bazán–Opazo (2016) joint-range convexity theorem
by analyzing the remaining nonpositive-determinant pencil regimes in dimension two and combining
them with planar dimension reduction:

1. **Singular nonpositive-determinant pencil**:
   `Matrix.convex_jointQuadRange_of_semidef_pencil_fin_two`, reducing any linearly independent
   symmetric pair `(P, Q)` on `Fin 2` whose pencil has everywhere nonpositive determinant and
   admits a nonzero singular combination to `(diagonal ![1, 0], Matrix.of ![![0, 1], ![1, 0]])`,
   whose range is `Set.univ`, `{(0, 0)} ∪ {z | 0 < z.1}`, or `{z | 0 ≤ z.1}`.
2. **Strictly negative-determinant pencil**:
   `Matrix.convex_jointQuadRange_of_negDet_fin_two`, reducing any symmetric pair `(P, Q)` on
   `Fin 2` with `(s₁ • P + s₂ • Q).det < 0` for all `(s₁, s₂) ≠ (0, 0)` to
   `(diagonal ![1, -1], Matrix.of ![![d', 1], ![1, d']])` with `|d'| < 1`, whose range equals
   `Set.univ`.
3. **Flores-Bazán–Opazo Theorem 4.16 and sharpness**:
   `Matrix.convex_jointQuadRange` and `Matrix.convex_jointQuadRangeEuclidean` for arbitrary finite
   index types `n`, together with the `Fin 2` nonconvexity counterexample
   `Matrix.exists_not_convex_jointQuadRange_fin_two`.

## Main results

- `Matrix.convex_jointQuadRange_of_semidef_pencil_fin_two`: planar convexity for singular
  nonpositive-determinant pencils.
- `Matrix.convex_jointQuadRange_of_negDet_fin_two`: planar convexity for strictly
  negative-determinant pencils.
- `Matrix.convex_jointQuadRange`: Flores-Bazán–Opazo joint-range convexity theorem in `ℝ × ℝ`.
- `Matrix.convex_jointQuadRangeEuclidean`: Euclidean form in `EuclideanSpace ℝ (Fin 2)`.
- `Matrix.exists_not_convex_jointQuadRange_fin_two`: sharpness counterexample on `Fin 2` showing
  that linear independence of `P` and `Q` cannot be omitted.

## References

* F. Flores-Bazán and F. Opazo, *Characterizing the convexity of joint-range for a pair of
  inhomogeneous quadratic functions and strong duality*, Minimax Theory and its Applications **1**
  (2016), 257–290.
* [S. P. Boyd and L. Vandenberghe, *Convex Optimization*][boydVandenberghe2004], Cambridge
  University Press, 2004, ISBN 978-0-521-83378-3.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  ISBN 978-0-521-54823-6.
* Huu-Quang Nguyen, Ruey-Lin Sheu, Yong Xia, *Solving a new type of quadratic optimization
  problem having a joint numerical range constraint*, arXiv:2012.10327 (2020) (source licensed
  under CC BY 4.0).

## Tags

joint numerical range, quadratic forms, convexity, matrix pencil, Flores-Bazan-Opazo
-/

public section

open Set
open scoped Matrix

namespace Matrix

/-! ### Nonpositive-Determinant Pencil Classification -/

section NonpositivePencil

private def swapMatFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![1, 0]]

private lemma swapMatFinTwo_isSymm : swapMatFinTwo.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma swapMatFinTwo_det_ne_zero : swapMatFinTwo.det ≠ 0 := by
  rw [Matrix.det_fin_two]
  simp [swapMatFinTwo]

private lemma swapMatFinTwo_congr_zero_zero (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (swapMatFinTwoᵀ * A * swapMatFinTwo) 0 0 = A 1 1 := by
  simp [swapMatFinTwo, Matrix.mul_apply, Fin.sum_univ_two]

private lemma det_congr_mul_fin_two (M A : Matrix (Fin 2) (Fin 2) ℝ) :
    (Mᵀ * A * M).det = M.det ^ 2 * A.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

private lemma det_congr_mul_nonpos_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ)
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≤ 0) :
    (Mᵀ * A * M).det ≤ 0 := by
  rw [det_congr_mul_fin_two]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg M.det) hA

private lemma det_congr_mul_neg_fin_two {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det ≠ 0)
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det < 0) :
    (Mᵀ * A * M).det < 0 := by
  rw [det_congr_mul_fin_two]
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hM) hA

private lemma convex_range_b1_cubic {α₂ : ℝ} (hα₂ : α₂ ≠ 0) (β₂ : ℝ) :
    Convex ℝ (Set.range fun u : Fin 2 → ℝ ↦ (u 0 ^ 2 + α₂ * u 1, (2 * u 0 + β₂) * u 1)) := by
  have huniv :
      (Set.range fun u : Fin 2 → ℝ ↦ (u 0 ^ 2 + α₂ * u 1, (2 * u 0 + β₂) * u 1)) = Set.univ := by
    ext ⟨z₁, z₂⟩
    simp only [Set.mem_range, Set.mem_univ, iff_true, Prod.ext_iff]
    let f : ℝ → ℝ := fun t ↦ (2 * t + β₂) * (z₁ - t ^ 2)
    let M : ℝ := 2 + |β₂| + 2 * |z₁| + |α₂ * z₂|
    have hM2 : 2 ≤ M := by
      dsimp [M]
      linarith [abs_nonneg β₂, abs_nonneg z₁, abs_nonneg (α₂ * z₂)]
    have hM_bound : |β₂| * M ^ 2 + 2 * |z₁| * M + |β₂ * z₁| ≤ M ^ 3 := by
      have h1 : |β₂| * M ^ 2 ≤ (M - 2) * M ^ 2 := by
        nlinarith [abs_nonneg z₁, abs_nonneg (α₂ * z₂), sq_nonneg M]
      have h2 : 2 * |z₁| * M ≤ M * M := by nlinarith [abs_nonneg β₂, abs_nonneg (α₂ * z₂)]
      have h3 : |β₂ * z₁| ≤ M * M := by
        rw [abs_mul]
        nlinarith [abs_nonneg β₂, abs_nonneg z₁, abs_nonneg (α₂ * z₂)]
      linarith
    have hM3 : |α₂ * z₂| ≤ M ^ 3 := by
      have hM_le : |α₂ * z₂| ≤ M := by
        dsimp [M]
        linarith [abs_nonneg β₂, abs_nonneg z₁]
      nlinarith
    have hfM : -(α₂ * z₂) ≤ -f M := by
      have h1 := mul_le_mul_of_nonneg_right (neg_abs_le β₂) (sq_nonneg M)
      dsimp [f]
      nlinarith [le_abs_self z₁, le_abs_self (β₂ * z₁), neg_abs_le (α₂ * z₂), sq_nonneg M]
    have hf_negM : -f (-M) ≤ -(α₂ * z₂) := by
      have h1 := mul_le_mul_of_nonneg_right (le_abs_self β₂) (sq_nonneg M)
      have h2 : 2 * z₁ * M ≤ 2 * |z₁| * M := by nlinarith [le_abs_self z₁]
      rw [show -f (-M) = -2 * M ^ 3 + β₂ * M ^ 2 + 2 * z₁ * M - β₂ * z₁ by dsimp [f]; ring]
      linarith [hM_bound, (le_abs_self (α₂ * z₂)).trans hM3, neg_le_abs (β₂ * z₁)]
    have hcont : ContinuousOn (fun t ↦ -f t) (Icc (-M) M) := by dsimp [f]; fun_prop
    obtain ⟨u₀, _, hu₀⟩ := intermediate_value_Icc (by linarith : -M ≤ M) hcont ⟨hf_negM, hfM⟩
    refine ⟨![u₀, (z₁ - u₀ ^ 2) / α₂], ?_, ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp [hα₂]
      ring
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hfu₀ : f u₀ = α₂ * z₂ := by linarith
      dsimp [f] at hfu₀
      field_simp [hα₂]
      exact hfu₀
  rw [huniv]
  exact convex_univ

private lemma convex_range_b1_degen (β₂ : ℝ) :
    Convex ℝ (Set.range fun u : Fin 2 → ℝ ↦ (u 0 ^ 2, (2 * u 0 + β₂) * u 1)) := by
  by_cases hβ₂ : β₂ = 0
  · subst hβ₂
    let S : Set (ℝ × ℝ) := {(0, 0)} ∪ {p : ℝ × ℝ | 0 < p.1}
    have heq : (Set.range fun u : Fin 2 → ℝ ↦ (u 0 ^ 2, (2 * u 0 + 0) * u 1)) = S := by
      ext ⟨z₁, z₂⟩
      simp only [add_zero, Set.mem_range, Set.mem_union, Set.mem_singleton_iff,
        Set.mem_ofPred_eq, S, Prod.ext_iff]
      constructor
      · rintro ⟨u, rfl, rfl⟩
        rcases eq_or_ne (u 0) 0 with h0 | hne
        · left; simp [h0]
        · right; exact sq_pos_of_ne_zero hne
      · rintro (⟨rfl, rfl⟩ | hz1)
        · exact ⟨0, by simp, by simp⟩
        · have hu0 : 0 < Real.sqrt z₁ := Real.sqrt_pos.mpr hz1
          refine ⟨![Real.sqrt z₁, z₂ / (2 * Real.sqrt z₁)], by simp [Real.sq_sqrt hz1.le], ?_⟩
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          field_simp [hu0.ne']
    rw [heq]
    rintro x hx y hy a b ha hb hab
    rcases hx with rfl | hx_pos <;> rcases hy with rfl | hy_pos
    · left; simp
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · left; simp
      · right; simpa using mul_pos hb_pos hy_pos
    · rcases eq_or_lt_of_le ha with rfl | ha_pos
      · left; simp
      · right; simpa using mul_pos ha_pos hx_pos
    · right
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simpa [(by linarith : b = 1)] using hy_pos
      · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx_pos) (mul_nonneg hb hy_pos.le)
  · have heq : (Set.range fun u : Fin 2 → ℝ ↦ (u 0 ^ 2, (2 * u 0 + β₂) * u 1)) =
        {p : ℝ × ℝ | 0 ≤ p.1} := by
      ext ⟨z₁, z₂⟩
      simp only [Set.mem_range, Set.mem_ofPred_eq, Prod.ext_iff]
      constructor
      · rintro ⟨u, rfl, _⟩; exact sq_nonneg _
      · intro hz1
        let u₀ : ℝ := if 0 ≤ β₂ then Real.sqrt z₁ else -Real.sqrt z₁
        have hu₀_sq : u₀ ^ 2 = z₁ := by
          by_cases hpos : 0 ≤ β₂ <;> simp [u₀, hpos, Real.sq_sqrt hz1]
        have hlin_ne : 2 * u₀ + β₂ ≠ 0 := by
          have hrt : 0 ≤ Real.sqrt z₁ := Real.sqrt_nonneg z₁
          by_cases hpos : 0 ≤ β₂
          · have hβ_pos : 0 < β₂ := lt_of_le_of_ne hpos (Ne.symm hβ₂)
            simp only [u₀, hpos, ↓reduceIte]
            linarith
          · push Not at hpos
            simp only [u₀, hpos.not_ge, ↓reduceIte]
            linarith
        refine ⟨![u₀, z₂ / (2 * u₀ + β₂)], by simpa using hu₀_sq, ?_⟩
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        exact mul_div_cancel₀ z₂ hlin_ne
    rw [heq]
    exact fun _ hx _ hy _ _ ha hb _ ↦ add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

private lemma convex_jointQuadRange_normal_b1 (p q : Fin 2 → ℝ) (p₀ q₀ : ℝ) :
    Convex ℝ (jointQuadRange (Matrix.diagonal ![1, 0]) p p₀ swapMatFinTwo q q₀) := by
  refine convex_jointQuadRange_translate (isSymm_diagonal _) swapMatFinTwo_isSymm
    ![-p 0, -q 0] p q p₀ q₀ ?_
  rw [show Matrix.diagonal ![1, 0] *ᵥ ![-p 0, -q 0] + p = ![0, p 1] by
    ext i; fin_cases i <;> simp [mulVec_diagonal],
    show swapMatFinTwo *ᵥ ![-p 0, -q 0] + q = ![0, q 1 - p 0] by
    ext i; fin_cases i <;> simp [swapMatFinTwo]; ring]
  have hq1 : ∀ u : Fin 2 → ℝ,
      inhomogQuad (Matrix.diagonal ![1, 0]) ![0, p 1] 0 u = u 0 ^ 2 + (2 * p 1) * u 1 :=
    fun u ↦ by
      simp [inhomogQuad_apply, dotProduct, mulVec_diagonal, Fin.sum_univ_two]
      ring
  have hq2 : ∀ u : Fin 2 → ℝ,
      inhomogQuad swapMatFinTwo ![0, q 1 - p 0] 0 u =
        (2 * u 0 + 2 * (q 1 - p 0)) * u 1 := fun u ↦ by
    simp [inhomogQuad_apply, swapMatFinTwo, dotProduct, mulVec, Fin.sum_univ_two]
    ring
  rw [show jointQuadRange (Matrix.diagonal ![1, 0]) ![0, p 1] 0
      swapMatFinTwo ![0, q 1 - p 0] 0 =
      Set.range fun u : Fin 2 → ℝ ↦
        (u 0 ^ 2 + (2 * p 1) * u 1, (2 * u 0 + 2 * (q 1 - p 0)) * u 1)
    by ext ⟨z₁, z₂⟩; simp only [mem_jointQuadRange_iff, hq1, hq2, Set.mem_range, Prod.ext_iff]]
  by_cases hα₂ : 2 * p 1 = 0
  · rw [hα₂]; simpa using convex_range_b1_degen (2 * (q 1 - p 0))
  · exact convex_range_b1_cubic hα₂ (2 * (q 1 - p 0))

/-- **Singular nonpositive-pencil planar convexity**: if `P, Q : Matrix (Fin 2) (Fin 2) ℝ` are
symmetric and linearly independent, `(s₁ • P + s₂ • Q).det ≤ 0` everywhere, and some nontrivial
combination has determinant zero, then `Matrix.jointQuadRange P p p₀ Q q q₀` is convex. -/
theorem convex_jointQuadRange_of_semidef_pencil_fin_two
    {P Q : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.IsSymm) (hQ : Q.IsSymm)
    (hIndep : LinearIndependent ℝ ![P, Q])
    (hNonpos : ∀ s₁ s₂ : ℝ, (s₁ • P + s₂ • Q).det ≤ 0)
    (hZero : ∃ s₁ s₂ : ℝ, (s₁, s₂) ≠ (0, 0) ∧ (s₁ • P + s₂ • Q).det = 0)
    (p q : Fin 2 → ℝ) (p₀ q₀ : ℝ) :
    Convex ℝ (jointQuadRange P p p₀ Q q q₀) := by
  -- Step 1: Rotate `(P, Q)` to `(P₁, Q₁)` with `P₁.det = 0` and `P₁ ≠ 0`.
  obtain ⟨s₁₀, s₂₀, hs_ne, hs_det⟩ := hZero
  have hst₀ : s₁₀ * s₁₀ - s₂₀ * (-s₂₀) ≠ 0 := by
    rw [show s₁₀ * s₁₀ - s₂₀ * (-s₂₀) = s₁₀ ^ 2 + s₂₀ ^ 2 by ring]
    intro h0
    apply hs_ne
    ext <;> nlinarith [sq_nonneg s₁₀, sq_nonneg s₂₀]
  let P₁ : Matrix (Fin 2) (Fin 2) ℝ := s₁₀ • P + s₂₀ • Q
  let Q₁ : Matrix (Fin 2) (Fin 2) ℝ := (-s₂₀) • P + s₁₀ • Q
  have hP₁_symm : P₁.IsSymm := (hP.smul s₁₀).add (hQ.smul s₂₀)
  have hQ₁_symm : Q₁.IsSymm := (hP.smul (-s₂₀)).add (hQ.smul s₁₀)
  have hIndep₁ : LinearIndependent ℝ ![P₁, Q₁] := linearIndependent_output_equiv hIndep hst₀
  have hP₁_ne : P₁ ≠ 0 := fun h0 ↦
    one_ne_zero ((Fintype.linearIndependent_iff.mp hIndep₁) ![1, 0]
      (by simp [Fin.sum_univ_two, h0]) 0)
  have hNonpos₁ : ∀ r₁ r₂ : ℝ, (r₁ • P₁ + r₂ • Q₁).det ≤ 0 := fun r₁ r₂ ↦ by
    rw [show r₁ • P₁ + r₂ • Q₁ =
      (r₁ * s₁₀ + r₂ * (-s₂₀)) • P + (r₁ * s₂₀ + r₂ * s₁₀) • Q by
      simp only [P₁, Q₁, smul_add, add_smul, mul_smul]; abel]
    exact hNonpos _ _
  -- Step 2: Permute coordinates and sign-normalize so `(σ • P₁') 0 0 > 0` while `det = 0`.
  have hdiag_ne : P₁ 0 0 ≠ 0 ∨ P₁ 1 1 ≠ 0 := by
    by_contra! hboth
    have hd := Matrix.det_fin_two P₁
    rw [hs_det, hboth.1, hboth.2, zero_mul, zero_sub, ← hP₁_symm.apply 1 0] at hd
    have h01 : P₁ 0 1 = 0 := by nlinarith [sq_nonneg (P₁ 0 1)]
    apply hP₁_ne
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hboth.1, hboth.2, h01, ← hP₁_symm.apply 1 0]
  have hex_pos00 : ∃ J : Matrix (Fin 2) (Fin 2) ℝ, J.det ≠ 0 ∧ (Jᵀ * P₁ * J) 0 0 ≠ 0 := by
    by_cases h00 : P₁ 0 0 ≠ 0
    · exact ⟨1, by simp, by simpa using h00⟩
    · push Not at h00
      have h11 : P₁ 1 1 ≠ 0 := hdiag_ne.resolve_left (not_not.mpr h00)
      exact ⟨swapMatFinTwo, swapMatFinTwo_det_ne_zero,
        by rw [swapMatFinTwo_congr_zero_zero]; exact h11⟩
  obtain ⟨J, hJ_det, hJP_00⟩ := hex_pos00
  let P₁' : Matrix (Fin 2) (Fin 2) ℝ := Jᵀ * P₁ * J
  let Q₁' : Matrix (Fin 2) (Fin 2) ℝ := Jᵀ * Q₁ * J
  have hP₁'_symm : P₁'.IsSymm := hP₁_symm.congr_mul J
  have hQ₁'_symm : Q₁'.IsSymm := hQ₁_symm.congr_mul J
  have hIndep₁' : LinearIndependent ℝ ![P₁', Q₁'] := linearIndependent_congr hIndep₁ hJ_det
  have hP₁'_det : P₁'.det = 0 := by rw [det_congr_mul_fin_two, hs_det, mul_zero]
  have hNonpos₁' : ∀ r₁ r₂ : ℝ, (r₁ • P₁' + r₂ • Q₁').det ≤ 0 := fun r₁ r₂ ↦ by
    rw [show r₁ • P₁' + r₂ • Q₁' = Jᵀ * (r₁ • P₁ + r₂ • Q₁) * J by
      simp only [P₁', Q₁', Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]]
    exact det_congr_mul_nonpos_fin_two J (hNonpos₁ r₁ r₂)
  let σ : ℝ := if 0 < P₁' 0 0 then 1 else -1
  have hσ_ne : σ ≠ 0 := by by_cases h : 0 < P₁' 0 0 <;> simp [σ, h]
  have hσ_pos : 0 < (σ • P₁') 0 0 := by
    rcases lt_or_gt_of_ne hJP_00 with hneg | hpos
    · have hnot : ¬ 0 < P₁' 0 0 := not_lt.mpr hneg.le
      simp [σ, hnot]
      linarith
    · change 0 < P₁' 0 0 at hpos
      simp [σ, hpos]
  -- Step 3: Upper-triangular congruence sends `σ • P₁'` to `diag(1, 0)` and `Q₁'` to `Q₂`.
  have hac : (σ • P₁') 0 0 * (σ • P₁') 1 1 - (σ • P₁') 0 1 ^ 2 = 0 := by
    have hd := Matrix.det_fin_two (σ • P₁')
    have hσP_det : (σ • P₁').det = 0 := by rw [Matrix.det_smul, hP₁'_det, mul_zero]
    rw [← (hP₁'_symm.smul σ).apply 1 0] at hd
    linarith
  obtain ⟨hU_det_eq, hUP_eq⟩ := upperTri_congr_fin_two (hP₁'_symm.smul σ)
    (Real.sqrt ((σ • P₁') 0 0))⁻¹ 1
  let U : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![(Real.sqrt ((σ • P₁') 0 0))⁻¹, -(σ • P₁') 0 1 * 1], ![0, (σ • P₁') 0 0 * 1]]
  have hU_det : U.det ≠ 0 := by rw [hU_det_eq]; positivity
  have hUP : Uᵀ * (σ • P₁') * U = Matrix.diagonal ![1, 0] := by
    rw [hUP_eq, hac, mul_zero, zero_mul]
    have h00_eq : (σ • P₁') 0 0 * (Real.sqrt ((σ • P₁') 0 0))⁻¹ ^ 2 = 1 := by
      rw [inv_pow, Real.sq_sqrt hσ_pos.le, mul_inv_cancel₀ hσ_pos.ne']
    apply matrix_fin_two_ext <;> [exact h00_eq; simp; simp; simp]
  -- Step 4: Force `Q₂ 1 1 = 0` and `Q₂ 0 1 ≠ 0`, then normalize `(diag(1, 0), Q₂)` to Case B1.
  let Q₂ : Matrix (Fin 2) (Fin 2) ℝ := Uᵀ * Q₁' * U
  have hQ₂_symm : Q₂.IsSymm := hQ₁'_symm.congr_mul U
  have hIndep₂ : LinearIndependent ℝ ![Matrix.diagonal ![1, 0], Q₂] := by
    have h1 : LinearIndependent ℝ ![σ • P₁', Q₁'] := by
      simpa using linearIndependent_output_equiv hIndep₁'
        (a₁₁ := σ) (a₁₂ := 0) (a₂₁ := 0) (a₂₂ := 1) (by simpa using hσ_ne)
    have h2 := linearIndependent_congr h1 hU_det
    rwa [hUP] at h2
  have hNonpos₂ : ∀ r : ℝ, (r • Matrix.diagonal ![1, 0] + Q₂).det ≤ 0 := fun r ↦ by
    have hcomb : r • Matrix.diagonal ![1, 0] + Q₂ = Uᵀ * ((r * σ) • P₁' + Q₁') * U := by
      simp only [Q₂, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [← hUP]
      simp only [Matrix.mul_smul, Matrix.smul_mul, mul_smul]
    rw [hcomb]
    exact det_congr_mul_nonpos_fin_two U (by simpa using hNonpos₁' (r * σ) 1)
  have hQ₂_11 : Q₂ 1 1 = 0 := by
    by_contra! h11
    let C : ℝ := Q₂ 0 0 * Q₂ 1 1 - Q₂ 0 1 * Q₂ 1 0
    let r : ℝ := (|C| + 1) / Q₂ 1 1
    have hdet_r : (r • Matrix.diagonal ![1, 0] + Q₂).det = Q₂ 1 1 * r + C := by
      rw [Matrix.det_fin_two]
      simp [C]
      ring
    have hpos_r : 0 < Q₂ 1 1 * r + C := by
      have hmul : Q₂ 1 1 * r = |C| + 1 := mul_div_cancel₀ _ h11
      linarith [neg_abs_le C]
    linarith [hNonpos₂ r]
  have hQ₂_01 : Q₂ 0 1 ≠ 0 := by
    intro h01
    have h10 : Q₂ 1 0 = 0 := by rw [← hQ₂_symm.apply 1 0, h01]
    have hdiag : Q₂ = Q₂ 0 0 • Matrix.diagonal ![1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10, hQ₂_11]
    have hcomb : (-Q₂ 0 0) • Matrix.diagonal ![1, 0] + (1 : ℝ) • Q₂ = 0 := by
      rw [hdiag]
      apply matrix_fin_two_ext <;> simp
    exact one_ne_zero ((Fintype.linearIndependent_iff.mp hIndep₂) ![(-Q₂ 0 0), 1]
      (by simpa [Fin.sum_univ_two] using hcomb) 1)
  let q₁₁ : ℝ := Q₂ 0 0
  let q₁₂ : ℝ := Q₂ 0 1
  have hout2_det : (1 : ℝ) * (1 / q₁₂) - 0 * (-q₁₁ / q₁₂) ≠ 0 := by
    simpa using div_ne_zero one_ne_zero hQ₂_01
  have hP₃ : (1 : ℝ) • Matrix.diagonal ![1, 0] + (0 : ℝ) • Q₂ = Matrix.diagonal ![1, 0] := by simp
  have hQ₃ : (-q₁₁ / q₁₂) • Matrix.diagonal ![1, 0] + (1 / q₁₂) • Q₂ = swapMatFinTwo := by
    ext i j; fin_cases i <;> fin_cases j
    · simp [q₁₁, q₁₂, swapMatFinTwo]; field_simp [hQ₂_01]; ring
    · simp [q₁₁, q₁₂, swapMatFinTwo]; field_simp [hQ₂_01]
    · simp [q₁₁, q₁₂, swapMatFinTwo, ← hQ₂_symm.apply 1 0]; field_simp [hQ₂_01]
    · simp [q₁₁, q₁₂, swapMatFinTwo, hQ₂_11]
  exact convex_jointQuadRange_output_step hst₀ rfl rfl
    (fun _ _ _ _ ↦ convex_jointQuadRange_congr_step hP₁_symm hQ₁_symm hJ_det
      (P' := P₁') (Q' := Q₁') rfl rfl
      (fun _ _ _ _ ↦ convex_jointQuadRange_output_step (P := P₁') (Q := Q₁')
        (a₁₁ := σ) (a₁₂ := 0) (a₂₁ := 0) (a₂₂ := 1) (by simpa using hσ_ne) (by simp) (by simp)
        (fun _ _ _ _ ↦ convex_jointQuadRange_congr_step (hP₁'_symm.smul σ) hQ₁'_symm hU_det
          hUP rfl (fun _ _ _ _ ↦ convex_jointQuadRange_output_step hout2_det hP₃ hQ₃
            convex_jointQuadRange_normal_b1 _ _ _ _) _ _ _ _) _ _ _ _) _ _ _ _) p q p₀ q₀

private lemma exists_hyperbolic_branch_root {d' : ℝ} (hd' : |d'| < 1) (u : ℝ) (hu : 0 ≤ u)
    (A₀ A₁ z : ℝ) :
    ∃ t : ℝ, d' * (u ^ 2 + 2 * t ^ 2) + 2 * t * Real.sqrt (u ^ 2 + t ^ 2) +
      A₀ * Real.sqrt (u ^ 2 + t ^ 2) + A₁ * t = z := by
  let ψ : ℝ → ℝ := fun t ↦
    d' * (u ^ 2 + 2 * t ^ 2) + 2 * t * Real.sqrt (u ^ 2 + t ^ 2) +
      A₀ * Real.sqrt (u ^ 2 + t ^ 2) + A₁ * t
  let δ : ℝ := min (1 + d') (1 - d')
  have hδ : 0 < δ := lt_min (by linarith [(abs_lt.mp hd').1]) (by linarith [(abs_lt.mp hd').2])
  let C₁ : ℝ := |A₀| + |A₁|
  let C₀ : ℝ := u ^ 2 + |A₀| * u + |z|
  let T : ℝ := (C₁ + C₀ + 1) / (2 * δ) + 1
  have hT1 : 1 < T := by linarith [(by positivity : 0 < (C₁ + C₀ + 1) / (2 * δ))]
  have hT0 : 0 < T := by linarith
  have hT_dom : C₁ * T + C₀ < 2 * δ * T ^ 2 := by
    have h1 : C₁ + C₀ + 1 < 2 * δ * T := by
      linarith [(div_lt_iff₀ (by positivity : 0 < 2 * δ)).mp
        (by linarith : (C₁ + C₀ + 1) / (2 * δ) < T)]
    nlinarith [le_mul_of_one_le_right (by positivity : 0 ≤ C₀) hT1.le]
  have hsqrt_ge : ∀ t : ℝ, |t| ≤ Real.sqrt (u ^ 2 + t ^ 2) := fun t ↦ by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg u])
  have hsqrt_le : ∀ t : ℝ, Real.sqrt (u ^ 2 + t ^ 2) ≤ u + |t| := fun t ↦
    Real.sqrt_le_iff.mpr ⟨by positivity, by
      have hmul : 0 ≤ 2 * u * |t| := by positivity
      rw [add_pow_two, sq_abs]
      linarith⟩
  have hψ_T : z ≤ ψ T := by
    have hrt_ge : T ≤ Real.sqrt (u ^ 2 + T ^ 2) := by simpa [abs_of_pos hT0] using hsqrt_ge T
    have hrt_le : Real.sqrt (u ^ 2 + T ^ 2) ≤ u + T := by
      simpa [abs_of_pos hT0] using hsqrt_le T
    have hA0 := mul_le_mul_of_nonneg_right (neg_abs_le A₀) (Real.sqrt_nonneg (u ^ 2 + T ^ 2))
    have hA0' := mul_le_mul_of_nonneg_left hrt_le (abs_nonneg A₀)
    have hA1 := mul_le_mul_of_nonneg_right (neg_abs_le A₁) hT0.le
    dsimp [ψ, C₁, C₀] at hT_dom ⊢
    nlinarith [min_le_left (1 + d') (1 - d'), sq_nonneg T,
      mul_le_mul_of_nonneg_right (abs_lt.mp hd').1.le (sq_nonneg u), le_abs_self z]
  have hψ_negT : ψ (-T) ≤ z := by
    have hrt_ge : T ≤ Real.sqrt (u ^ 2 + (-T) ^ 2) := by
      simpa [abs_of_neg (neg_lt_zero.mpr hT0)] using hsqrt_ge (-T)
    have hrt_le : Real.sqrt (u ^ 2 + (-T) ^ 2) ≤ u + T := by
      simpa [abs_of_neg (neg_lt_zero.mpr hT0)] using hsqrt_le (-T)
    have hA0 := mul_le_mul_of_nonneg_right (le_abs_self A₀) (Real.sqrt_nonneg (u ^ 2 + (-T) ^ 2))
    have hA0' := mul_le_mul_of_nonneg_left hrt_le (abs_nonneg A₀)
    have hA1 := mul_le_mul_of_nonneg_right (neg_abs_le A₁) hT0.le
    dsimp [ψ, C₁, C₀] at hT_dom ⊢
    nlinarith [min_le_right (1 + d') (1 - d'), sq_nonneg T,
      mul_le_mul_of_nonneg_right (abs_lt.mp hd').2.le (sq_nonneg u), neg_abs_le z]
  have hcont : ContinuousOn ψ (Icc (-T) T) := by dsimp [ψ]; fun_prop
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (by linarith : -T ≤ T) hcont ⟨hψ_negT, hψ_T⟩
  exact ⟨t, ht⟩

private lemma exists_congr_eq_hyp_of_pos_zero_zero {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : P.IsSymm) (hdet : P.det < 0) (h00 : 0 < P 0 0) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ, M.det ≠ 0 ∧ Mᵀ * P * M = Matrix.diagonal ![1, -1] := by
  have hδ : 0 < P 0 1 ^ 2 - P 0 0 * P 1 1 := by
    have hd := Matrix.det_fin_two P
    rw [← hP.apply 1 0] at hd
    linarith
  let δ : ℝ := P 0 1 ^ 2 - P 0 0 * P 1 1
  obtain ⟨hM_det, hMP⟩ := upperTri_congr_fin_two hP (Real.sqrt (P 0 0))⁻¹
    (Real.sqrt (P 0 0 * δ))⁻¹
  refine ⟨_, by rw [hM_det]; positivity, ?_⟩
  rw [hMP, show P 0 0 * P 1 1 - P 0 1 ^ 2 = -δ by dsimp [δ]; ring]
  have h00_eq : P 0 0 * (Real.sqrt (P 0 0))⁻¹ ^ 2 = 1 := by
    rw [inv_pow, Real.sq_sqrt h00.le, mul_inv_cancel₀ h00.ne']
  have h11_eq : P 0 0 * -δ * (Real.sqrt (P 0 0 * δ))⁻¹ ^ 2 = -1 := by
    rw [inv_pow, Real.sq_sqrt (mul_pos h00 hδ).le,
      show P 0 0 * -δ * (P 0 0 * δ)⁻¹ = -((P 0 0 * δ) * (P 0 0 * δ)⁻¹) by ring,
      mul_inv_cancel₀ (mul_pos h00 hδ).ne']
  apply matrix_fin_two_ext <;> [exact h00_eq; simp; simp; exact h11_eq]

private lemma exists_congr_eq_hyp_of_ne_zero_zero {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : P.IsSymm) (hdet : P.det < 0) (h00 : P 0 0 ≠ 0) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ, M.det ≠ 0 ∧ Mᵀ * P * M = Matrix.diagonal ![1, -1] := by
  rcases lt_or_gt_of_ne h00 with hneg | hpos
  · obtain ⟨M₀, hM₀, hMP⟩ := exists_congr_eq_hyp_of_pos_zero_zero hP.neg
      (by rw [Matrix.det_neg, Fintype.card_fin]; simpa using hdet) (by simp [hneg])
    refine ⟨M₀ * swapMatFinTwo, ?_, ?_⟩
    · rw [Matrix.det_mul]; exact mul_ne_zero hM₀ swapMatFinTwo_det_ne_zero
    · have hM₀P : M₀ᵀ * P * M₀ = Matrix.diagonal ![-1, 1] := by
        ext i j
        have h := congrFun (congrFun hMP i) j
        fin_cases i <;> fin_cases j <;> simp_all
        linarith
      rw [show (M₀ * swapMatFinTwo)ᵀ * P * (M₀ * swapMatFinTwo) =
          swapMatFinTwoᵀ * (M₀ᵀ * P * M₀) * swapMatFinTwo by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc], hM₀P]
      apply congr_fin_two_eq <;> simp [swapMatFinTwo]
  · exact exists_congr_eq_hyp_of_pos_zero_zero hP hdet hpos

private lemma exists_congr_eq_hyp {P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : P.IsSymm) (hdet : P.det < 0) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ, M.det ≠ 0 ∧ Mᵀ * P * M = Matrix.diagonal ![1, -1] := by
  by_cases h00 : P 0 0 ≠ 0
  · exact exists_congr_eq_hyp_of_ne_zero_zero hP hdet h00
  · push Not at h00
    by_cases h11 : P 1 1 ≠ 0
    · let P' : Matrix (Fin 2) (Fin 2) ℝ := swapMatFinTwoᵀ * P * swapMatFinTwo
      have hP'_det : P'.det < 0 := det_congr_mul_neg_fin_two swapMatFinTwo_det_ne_zero hdet
      have hP'_00 : P' 0 0 ≠ 0 := by
        rw [show P' 0 0 = P 1 1 from swapMatFinTwo_congr_zero_zero P]
        exact h11
      obtain ⟨M₀, hM₀, hMP⟩ :=
        exists_congr_eq_hyp_of_ne_zero_zero (hP.congr_mul swapMatFinTwo) hP'_det hP'_00
      refine ⟨swapMatFinTwo * M₀, ?_, ?_⟩
      · rw [Matrix.det_mul]; exact mul_ne_zero swapMatFinTwo_det_ne_zero hM₀
      · rw [show (swapMatFinTwo * M₀)ᵀ * P * (swapMatFinTwo * M₀) = M₀ᵀ * P' * M₀ by
          simp only [P', Matrix.transpose_mul, Matrix.mul_assoc], hMP]
    · push Not at h11
      let b : ℝ := P 0 1
      have h10 : P 1 0 = b := (hP.apply 1 0).symm
      have hb_ne : b ≠ 0 := by
        have hd := Matrix.det_fin_two P
        rw [h00, h11, zero_mul, zero_sub, h10] at hd
        intro hb0
        rw [hb0] at hd
        linarith
      let r : ℝ := (2 * b)⁻¹
      let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![r, -r]]
      refine ⟨M, ?_, ?_⟩
      · rw [Matrix.det_fin_two]
        have h00' : M 0 0 = 1 := rfl
        have h01' : M 0 1 = 1 := rfl
        have h10' : M 1 0 = r := rfl
        have h11' : M 1 1 = -r := rfl
        rw [h00', h01', h10', h11']
        have hr : r ≠ 0 := inv_ne_zero (mul_ne_zero (by norm_num) hb_ne)
        intro h0
        apply hr
        linarith
      · apply congr_fin_two_eq <;> simp [M, h00, h11, h10] <;>
          dsimp [r] <;> field_simp [hb_ne] <;> ring

private lemma convex_jointQuadRange_normal_b2 {d' : ℝ} (hd' : |d'| < 1)
    (p q : Fin 2 → ℝ) (p₀ q₀ : ℝ) :
    Convex ℝ (jointQuadRange (Matrix.diagonal ![1, -1]) p p₀
      (Matrix.of ![![d', 1], ![1, d']]) q q₀) := by
  have hQ₃_symm : (Matrix.of ![![d', (1 : ℝ)], ![1, d']]).IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  refine convex_jointQuadRange_translate (isSymm_diagonal _) hQ₃_symm ![-p 0, p 1] p q p₀ q₀ ?_
  have h1 : Matrix.diagonal ![1, -1] *ᵥ ![-p 0, p 1] + p = 0 := by
    ext i; fin_cases i <;> simp [mulVec_diagonal]
  rw [h1]
  set q₄ : Fin 2 → ℝ := Matrix.of ![![d', 1], ![1, d']] *ᵥ ![-p 0, p 1] + q
  have hp_eval : ∀ a b : ℝ, inhomogQuad (Matrix.diagonal ![1, -1]) 0 0 ![a, b] = a ^ 2 - b ^ 2 :=
    fun a b ↦ by simp [inhomogQuad_apply, dotProduct, mulVec_diagonal, Fin.sum_univ_two]; ring
  have hq_eval : ∀ a b : ℝ, inhomogQuad (Matrix.of ![![d', 1], ![1, d']]) q₄ 0 ![a, b] =
      d' * (a ^ 2 + b ^ 2) + 2 * a * b + (2 * q₄ 0) * a + (2 * q₄ 1) * b := fun a b ↦ by
    simp [inhomogQuad_apply, dotProduct, mulVec, Fin.sum_univ_two]; ring
  have huniv :
      jointQuadRange (Matrix.diagonal ![1, -1]) 0 0
        (Matrix.of ![![d', 1], ![1, d']]) q₄ 0 = Set.univ := by
    ext ⟨z₁, z₂⟩
    simp only [mem_jointQuadRange_iff, Set.mem_univ, iff_true]
    by_cases hz₁ : 0 ≤ z₁
    · obtain ⟨t, ht⟩ := exists_hyperbolic_branch_root hd' (Real.sqrt z₁)
        (Real.sqrt_nonneg z₁) (2 * q₄ 0) (2 * q₄ 1) z₂
      have hw : Real.sqrt (Real.sqrt z₁ ^ 2 + t ^ 2) ^ 2 = Real.sqrt z₁ ^ 2 + t ^ 2 :=
        Real.sq_sqrt (by positivity)
      exact ⟨![Real.sqrt (Real.sqrt z₁ ^ 2 + t ^ 2), t],
        by rw [hp_eval, hw, Real.sq_sqrt hz₁]; ring, by rw [hq_eval, hw]; linear_combination ht⟩
    · push Not at hz₁
      obtain ⟨t, ht⟩ := exists_hyperbolic_branch_root hd' (Real.sqrt (-z₁))
        (Real.sqrt_nonneg (-z₁)) (2 * q₄ 1) (2 * q₄ 0) z₂
      have hw : Real.sqrt (Real.sqrt (-z₁) ^ 2 + t ^ 2) ^ 2 = Real.sqrt (-z₁) ^ 2 + t ^ 2 :=
        Real.sq_sqrt (by positivity)
      exact ⟨![t, Real.sqrt (Real.sqrt (-z₁) ^ 2 + t ^ 2)],
        by rw [hp_eval, hw, Real.sq_sqrt (by linarith)]; ring,
        by rw [hq_eval, hw]; linear_combination ht⟩
  rw [huniv]
  exact convex_univ

/-- **Negative-determinant pencil planar convexity**: if `P, Q : Matrix (Fin 2) (Fin 2) ℝ` are
symmetric and `(s₁ • P + s₂ • Q).det < 0` for all `(s₁, s₂) ≠ (0, 0)`, then
`Matrix.jointQuadRange P p p₀ Q q q₀` is convex (via reduction to a normal form with range
`Set.univ`). -/
theorem convex_jointQuadRange_of_negDet_fin_two
    {P Q : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.IsSymm) (hQ : Q.IsSymm)
    (hNeg : ∀ s₁ s₂ : ℝ, (s₁, s₂) ≠ (0, 0) → (s₁ • P + s₂ • Q).det < 0)
    (p q : Fin 2 → ℝ) (p₀ q₀ : ℝ) :
    Convex ℝ (jointQuadRange P p p₀ Q q q₀) := by
  -- Step 1: Congruently transform `P` to `diag(1, -1)` and `Q` to `Q₁ = Mᵀ * Q * M`.
  obtain ⟨M, hM_det, hMP⟩ := exists_congr_eq_hyp hP (by simpa using hNeg 1 0 (by simp))
  let Q₁ : Matrix (Fin 2) (Fin 2) ℝ := Mᵀ * Q * M
  have hQ₁_symm : Q₁.IsSymm := hQ.congr_mul M
  -- Step 2: Subtract a multiple of `diag(1, -1)` so the diagonal entries equalize to `d₀`.
  let q₁₁ : ℝ := Q₁ 0 0
  let q₁₂ : ℝ := Q₁ 0 1
  let q₂₂ : ℝ := Q₁ 1 1
  let μ : ℝ := (q₁₁ - q₂₂) / 2
  let d₀ : ℝ := (q₁₁ + q₂₂) / 2
  let Q₂ : Matrix (Fin 2) (Fin 2) ℝ := -μ • Matrix.diagonal ![1, -1] + Q₁
  have hQ₂_eq : Q₂ = Matrix.of ![![d₀, q₁₂], ![q₁₂, d₀]] := by
    ext i j; fin_cases i <;> fin_cases j
    · simp [Q₂, μ, d₀, q₁₁]; ring
    · simp [Q₂, q₁₂]
    · simp [Q₂, q₁₂, ← hQ₁_symm.apply 1 0]
    · simp [Q₂, μ, d₀, q₂₂]; ring
  -- Step 3: Verify `|d₀ / q₁₂| < 1` from `Q₂.det < 0` and reduce to Case B2 normal form.
  have hQ₂_det : Q₂.det < 0 := by
    rw [show Q₂ = Mᵀ * ((-μ) • P + (1 : ℝ) • Q) * M by
      simp only [Q₂, Q₁, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        one_smul]
      rw [hMP]]
    exact det_congr_mul_neg_fin_two hM_det (hNeg (-μ) 1 (by simp))
  have hQ₂_det_eq : Q₂.det = d₀ ^ 2 - q₁₂ ^ 2 := by rw [hQ₂_eq, Matrix.det_fin_two]; simp; ring
  have hq₁₂_ne : q₁₂ ≠ 0 := by intro h0; rw [hQ₂_det_eq, h0] at hQ₂_det; nlinarith [sq_nonneg d₀]
  let d' : ℝ := d₀ / q₁₂
  have hd'_abs : |d'| < 1 := by
    have hsq : d' ^ 2 < 1 ^ 2 := by
      dsimp [d']
      rw [div_pow, one_pow, div_lt_one (sq_pos_of_ne_zero hq₁₂_ne)]
      linarith
    rwa [sq_lt_sq, abs_one] at hsq
  have hout_det : (1 : ℝ) * (1 / q₁₂) - 0 * (-μ / q₁₂) ≠ 0 := by
    simpa using div_ne_zero one_ne_zero hq₁₂_ne
  have hP₃ : (1 : ℝ) • Matrix.diagonal ![1, -1] + (0 : ℝ) • Q₁ = Matrix.diagonal ![1, -1] := by
    simp
  have hQ₃ : (-μ / q₁₂) • Matrix.diagonal ![1, -1] + (1 / q₁₂) • Q₁ =
      Matrix.of ![![d', 1], ![1, d']] := by
    rw [show (-μ / q₁₂) • Matrix.diagonal ![1, -1] + (1 / q₁₂) • Q₁ = (1 / q₁₂) • Q₂ by
      simp only [Q₂, smul_add, smul_smul]; ring_nf, hQ₂_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [d', hq₁₂_ne] <;> ring
  exact convex_jointQuadRange_congr_step hP hQ hM_det hMP rfl
    (convex_jointQuadRange_output_step hout_det hP₃ hQ₃ (convex_jointQuadRange_normal_b2 hd'_abs))
    p q p₀ q₀

end NonpositivePencil

/-! ### Flores-Bazán–Opazo Theorem 4.16 and Sharpness -/

section MainTheorem

variable {n : Type*}

private theorem convex_jointQuadRange_fin_two
    {P Q : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.IsSymm) (hQ : Q.IsSymm)
    (hIndep : LinearIndependent ℝ ![P, Q]) (p q : Fin 2 → ℝ) (p₀ q₀ : ℝ) :
    Convex ℝ (jointQuadRange P p p₀ Q q q₀) := by
  by_cases hPos : ∃ s₁ s₂ : ℝ, 0 < (s₁ • P + s₂ • Q).det
  · exact convex_jointQuadRange_of_posDet_fin_two hP hQ hIndep hPos p q p₀ q₀
  · by_cases hZero : ∃ s₁ s₂ : ℝ, (s₁, s₂) ≠ (0, 0) ∧ (s₁ • P + s₂ • Q).det = 0
    · exact convex_jointQuadRange_of_semidef_pencil_fin_two hP hQ hIndep
        (fun s₁ s₂ ↦ not_lt.mp (not_exists.mp (not_exists.mp hPos s₁) s₂)) hZero p q p₀ q₀
    · exact convex_jointQuadRange_of_negDet_fin_two hP hQ (fun s₁ s₂ hne ↦ lt_of_le_of_ne
        (not_lt.mp (not_exists.mp (not_exists.mp hPos s₁) s₂))
        (fun heq ↦ hZero ⟨s₁, s₂, hne, heq⟩)) p q p₀ q₀

/-- **Flores-Bazán--Opazo Joint-Range Convexity Theorem (2016, Theorem 4.16)**: for any
finite-dimensional real symmetric matrices `P, Q : Matrix n n ℝ` that are linearly independent over
`ℝ`, and any linear terms `p, q : n → ℝ` and constants `p₀, q₀ : ℝ`, the joint numerical range
`Matrix.jointQuadRange P p p₀ Q q q₀` is convex in `ℝ × ℝ`. -/
theorem convex_jointQuadRange [Fintype n] {P Q : Matrix n n ℝ}
    (hP : P.IsSymm) (hQ : Q.IsSymm) (hIndep : LinearIndependent ℝ ![P, Q])
    (p q : n → ℝ) (p₀ q₀ : ℝ) :
    Convex ℝ (jointQuadRange P p p₀ Q q q₀) :=
  convex_jointQuadRange_of_fin_two (@convex_jointQuadRange_fin_two) hP hQ hIndep p q p₀ q₀

/-- **Flores-Bazán--Opazo Joint-Range Convexity Theorem (Euclidean form)**: for any
finite-dimensional real symmetric matrices `P, Q : Matrix n n ℝ` that are linearly independent over
`ℝ`, and any linear terms `p, q : n → ℝ` and constants `p₀, q₀ : ℝ`, the Euclidean joint numerical
range `Matrix.jointQuadRangeEuclidean P p p₀ Q q q₀` is convex in `EuclideanSpace ℝ (Fin 2)`. -/
theorem convex_jointQuadRangeEuclidean [Fintype n] {P Q : Matrix n n ℝ}
    (hP : P.IsSymm) (hQ : Q.IsSymm) (hIndep : LinearIndependent ℝ ![P, Q])
    (p q : n → ℝ) (p₀ q₀ : ℝ) :
    Convex ℝ (jointQuadRangeEuclidean P p p₀ Q q q₀) :=
  (convex_jointQuadRangeEuclidean_iff P p p₀ Q q q₀).mpr
    (convex_jointQuadRange hP hQ hIndep p q p₀ q₀)

/-- Sharpness of linear independence in the Flores-Bazán–Opazo theorem on `Fin 2`: for the
linearly dependent symmetric pair `P = 0` (`f(x) = x₀ + x₁`) and `Q = diagonal ![2, -1]`
(`g(x) = 2 x₀² - x₁²`), the joint numerical range contains `(-1, -2)` and `(1, -2)` but omits
their midpoint `(0, -2)`, hence is not convex. -/
theorem exists_not_convex_jointQuadRange_fin_two :
    ∃ (P Q : Matrix (Fin 2) (Fin 2) ℝ) (p q : Fin 2 → ℝ) (p₀ q₀ : ℝ),
      P.IsSymm ∧ Q.IsSymm ∧ ¬ LinearIndependent ℝ ![P, Q] ∧
      ¬ Convex ℝ (jointQuadRange P p p₀ Q q q₀) := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := 0
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, -1]
  let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]; let q : Fin 2 → ℝ := 0
  have hDep : ¬ LinearIndependent ℝ ![P, Q] := fun hIndep ↦
    one_ne_zero ((Fintype.linearIndependent_iff.mp hIndep) ![1, 0]
      (by simpa [Fin.sum_univ_two] using (by simp [P] : (1 : ℝ) • P + (0 : ℝ) • Q = 0)) 0)
  have hQuadP : ∀ x : Fin 2 → ℝ, inhomogQuad P p 0 x = x 0 + x 1 := fun x ↦ by
    simp [inhomogQuad_apply, P, p, dotProduct, Fin.sum_univ_two]; ring
  have hQuadQ : ∀ x : Fin 2 → ℝ, inhomogQuad Q q 0 x = 2 * x 0 ^ 2 - x 1 ^ 2 := fun x ↦ by
    simp [inhomogQuad_apply, Q, q, dotProduct, mulVec_diagonal, Fin.sum_univ_two]; ring
  have hNotConv : ¬ Convex ℝ (jointQuadRange P p 0 Q q 0) := fun hConv ↦ by
    have hx : ((-1 : ℝ), (-2 : ℝ)) ∈ jointQuadRange P p 0 Q q 0 := by
      rw [mem_jointQuadRange_iff]
      refine ⟨![1, -2], ?_, ?_⟩ <;> [rw [hQuadP]; rw [hQuadQ]] <;> norm_num
    have hy : ((1 : ℝ), (-2 : ℝ)) ∈ jointQuadRange P p 0 Q q 0 := by
      rw [mem_jointQuadRange_iff]
      refine ⟨![-1, 2], ?_, ?_⟩ <;> [rw [hQuadP]; rw [hQuadQ]] <;> norm_num
    have hmid := hConv hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    rw [show (1 / 2 : ℝ) • ((-1 : ℝ), (-2 : ℝ)) + (1 / 2 : ℝ) • ((1 : ℝ), (-2 : ℝ)) =
      ((0 : ℝ), (-2 : ℝ)) by ext <;> norm_num, mem_jointQuadRange_iff] at hmid
    obtain ⟨z, hz1, hz2⟩ := hmid
    dsimp at hz1 hz2; rw [hQuadP] at hz1; rw [hQuadQ] at hz2
    have : z 1 = -z 0 := by linarith
    rw [this] at hz2; nlinarith [sq_nonneg (z 0)]
  exact ⟨P, Q, p, q, 0, 0, isSymm_zero, isSymm_diagonal _, hDep, hNotConv⟩

end MainTheorem

end Matrix
