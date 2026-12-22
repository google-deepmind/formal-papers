/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeStability
public import PaperLib.Probability.RandomMatrixUniversality.EdgeMinorDecouple

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Complex Off-Diagonal Edge Swap Bounds and Minor Decoupling

Deterministic building blocks for single-step off-diagonal Hermitian coordinate replacement in
spectral-edge Green-function comparison:

1. **Complex elementary perturbations**
   (`PaperLib.Probability.RandomMatrix.complexElementary`): Hermiticity, coordinate
   update identities with `hermOfCoord`, support/entry-norm bounds, and exact `2 × 2` block trace
   formulas at orders `1..3`.
2. **Spectral-window resolvent bounds & parameterized leave-two-out stability**:
   `PaperLib.Probability.RandomMatrix.inv_sub_smul_one_diag_bounds`,
   `PaperLib.Probability.RandomMatrix.blockResolvent_diag_bounds`,
   `PaperLib.Probability.RandomMatrix.swapQuad`,
   `PaperLib.Probability.RandomMatrix.resolvent_offdiag_eq_mul_swapQuad_sub`,
   `PaperLib.Probability.RandomMatrix.abs_smoothedCount_sub_minor_le_of_re_le_neg`, and
   `PaperLib.Probability.RandomMatrix.abs_smoothedCount_sub_twoMinor_le_of_re_le`.
3. **Bivariate Taylor-3 and decoupled Taylor-4 expansions**:
   `PaperLib.Probability.RandomMatrix.swapCoeff10`, `swapCoeff01`, `swapCoeff20`,
   `swapCoeff02`, `swapCoeff11`, `swapLeadRe`, `swapLeadIm`,
   `PaperLib.Probability.RandomMatrix.abs_swapCoeff20_and_02_le`,
   `PaperLib.Probability.RandomMatrix.abs_taylor3_complexElementary_le`, and
   `PaperLib.Probability.RandomMatrix.abs_taylor4_complexElementary_sub_leading_le`.
-/

noncomputable section

open Complex Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate ContDiff ENNReal Matrix Matrix.Norms.L2Operator NNReal

namespace PaperLib.Probability.RandomMatrix

public section

/-! ### Section 1: Complex Elementary Perturbations and Exact Block Traces -/

/-- General Hermitian rank-2 off-diagonal perturbation
`s • symmElementary a b + t • skewHermitianElementary a b`. -/
def complexElementary {n : Type*} [DecidableEq n] (a b : n) (s t : ℝ) : Matrix n n ℂ :=
  s • Matrix.symmElementary a b + t • Matrix.skewHermitianElementary a b

/-- Definitional expansion of `complexElementary`. -/
theorem complexElementary_def {n : Type*} [DecidableEq n] (a b : n) (s t : ℝ) :
    complexElementary a b s t =
      s • Matrix.symmElementary a b + t • Matrix.skewHermitianElementary a b := by rfl

/-- `complexElementary a b 0 0 = 0`. -/
@[simp] theorem complexElementary_zero {n : Type*} [DecidableEq n] (a b : n) :
    complexElementary a b 0 0 = 0 := by simp [complexElementary_def]

/-- `complexElementary a b s t` is Hermitian. -/
theorem isHermitian_complexElementary {n : Type*} [DecidableEq n] (a b : n) (s t : ℝ) :
    (complexElementary a b s t).IsHermitian := by
  have hsmul : ∀ {M : Matrix n n ℂ}, M.IsHermitian → ∀ r : ℝ, (r • M).IsHermitian := by
    intro M hM r
    ext i j
    simp [Matrix.conjTranspose_apply, Complex.real_smul, hM.apply]
  rw [complexElementary_def]
  exact (hsmul (Matrix.isHermitian_symmElementary a b) s).add
    (hsmul (Matrix.isHermitian_skewHermitianElementary a b) t)

/-- Scalar multiplication law for `complexElementary`. -/
theorem smul_complexElementary {n : Type*} [DecidableEq n] (a b : n) (r s t : ℝ) :
    r • complexElementary a b s t = complexElementary a b (r * s) (r * t) := by
  ext i j
  simp [complexElementary_def, smul_add, mul_smul]

/-- Explicit entry formula for `complexElementary a b s t` when `a ≠ b`. -/
theorem complexElementary_apply {n : Type*} [DecidableEq n] {a b : n} (hab : a ≠ b) (s t : ℝ)
    (i j : n) :
    complexElementary a b s t i j =
      if i = a ∧ j = b then (s : ℂ) + (t : ℂ) * I
      else if i = b ∧ j = a then (s : ℂ) - (t : ℂ) * I
      else 0 := by
  rw [complexElementary_def, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.symmElementary_of_ne hab, Matrix.skewHermitianElementary_of_ne hab]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply,
    Complex.real_smul, smul_eq_mul]
  by_cases h1 : i = a ∧ j = b
  · rw [h1.1, h1.2]; simp [hab, hab.symm]
  · by_cases h2 : i = b ∧ j = a
    · rw [h2.1, h2.2]; simp [hab, hab.symm]; ring
    · have h1' : ¬(a = i ∧ b = j) := fun h ↦ h1 ⟨h.1.symm, h.2.symm⟩
      have h2' : ¬(b = i ∧ a = j) := fun h ↦ h2 ⟨h.1.symm, h.2.symm⟩
      simp [h1, h2, h1', h2']

/-- Support and entrywise norm bound for `complexElementary a b s t` (`a ≠ b`). -/
theorem complexElementary_supp_and_norm {n : Type*} [DecidableEq n] {a b : n} (hab : a ≠ b)
    (s t : ℝ) :
    (∀ i j : n, complexElementary a b s t i j ≠ 0 → (i = a ∨ i = b) ∧ (j = a ∨ j = b)) ∧
    (∀ i j : n, ‖complexElementary a b s t i j‖ ≤ Real.sqrt (s ^ 2 + t ^ 2)) := by
  have hnorm_add : ‖(s : ℂ) + (t : ℂ) * I‖ = Real.sqrt (s ^ 2 + t ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  have hnorm_sub : ‖(s : ℂ) - (t : ℂ) * I‖ = Real.sqrt (s ^ 2 + t ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  refine ⟨fun i j hne ↦ ?_, fun i j ↦ ?_⟩
  · rw [complexElementary_apply hab s t i j] at hne
    split_ifs at hne with h1 h2
    · exact ⟨Or.inl h1.1, Or.inr h1.2⟩
    · exact ⟨Or.inr h2.1, Or.inl h2.2⟩
    · exact absurd rfl hne
  · rw [complexElementary_apply hab s t i j]
    split_ifs
    · exact hnorm_add.le
    · exact hnorm_sub.le
    · rw [norm_zero]; exact Real.sqrt_nonneg _

private lemma complexElementary_unit_props {n : Type*} [DecidableEq n] {a b : n} (hab : a ≠ b)
    {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1) :
    (complexElementary a b u v).IsHermitian ∧
    (∀ i j : n, complexElementary a b u v i j ≠ 0 → (i = a ∨ i = b) ∧ (j = a ∨ j = b)) ∧
    (∀ i j : n, ‖complexElementary a b u v i j‖ ≤ 1) :=
  ⟨isHermitian_complexElementary a b u v, (complexElementary_supp_and_norm hab u v).1,
    fun i j ↦ by
      have h := (complexElementary_supp_and_norm hab u v).2 i j
      rwa [huv, Real.sqrt_one] at h⟩

/-- Updating the pair `((a, b), (b, a))` (`a < b`) in `hermOfCoord` adds
`complexElementary a b s t` to `hermOfCoord (zeroPair g a b)`. -/
theorem hermOfCoord_update_pair_eq {N : ℕ} (g : Fin N × Fin N → ℝ) {a b : Fin N} (hab : a < b)
    (s t : ℝ) :
    hermOfCoord (Function.update (Function.update g (a, b) s) (b, a) t) =
      hermOfCoord (zeroPair g a b) + complexElementary a b s t := by
  have hne : a ≠ b := hab.ne
  have hba : (a, b) ≠ (b, a) := fun h ↦ hne (Prod.mk.inj h).1
  ext i j
  rw [Matrix.add_apply, hermOfCoord_zeroPair_apply, complexElementary_apply hne s t i j]
  by_cases h1 : i = a ∧ j = b
  · rw [h1.1, h1.2]
    simp only [and_self, true_or, ↓reduceIte, zero_add]
    rw [hermOfCoord_def, ite_eq_left hab]
    simp only [Function.update_of_ne hba, Function.update_self]
    apply Complex.ext <;> simp
  · by_cases h2 : i = b ∧ j = a
    · rw [h2.1, h2.2]
      have hnotab : ¬(b = a ∧ a = b) := fun h ↦ hne h.1.symm
      have hnotlt : ¬ b < a := not_lt.mpr hab.le
      simp only [hnotab, and_self, or_true, ↓reduceIte, zero_add]
      rw [hermOfCoord_def, ite_eq_right hnotlt, ite_eq_right hne.symm]
      simp only [Function.update_of_ne hba, Function.update_self]
      apply Complex.ext <;> simp
    · simp only [h1, h2, or_self, ↓reduceIte, add_zero]
      have h1' : (i, j) ≠ (a, b) := fun h ↦ h1 ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2⟩
      have h2' : (i, j) ≠ (b, a) := fun h ↦ h2 ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2⟩
      have h3' : (j, i) ≠ (a, b) := fun h ↦ h2 ⟨(Prod.mk.inj h).2, (Prod.mk.inj h).1⟩
      have h4' : (j, i) ≠ (b, a) := fun h ↦ h1 ⟨(Prod.mk.inj h).2, (Prod.mk.inj h).1⟩
      rw [hermOfCoord_def, hermOfCoord_def]
      split_ifs with hlt heq
      · simp [Function.update_of_ne h2', Function.update_of_ne h1',
          Function.update_of_ne h4', Function.update_of_ne h3']
      · subst heq; simp [Function.update_of_ne h2', Function.update_of_ne h1']
      · simp [Function.update_of_ne h2', Function.update_of_ne h1',
          Function.update_of_ne h4', Function.update_of_ne h3']

/-- Updating a diagonal coordinate `(a, a)` in `hermOfCoord` adds `s • symmElementary a a`. -/
theorem hermOfCoord_update_diag_eq {N : ℕ} (g : Fin N × Fin N → ℝ) (a : Fin N) (s : ℝ) :
    hermOfCoord (Function.update g (a, a) s) =
      hermOfCoord (Function.update g (a, a) 0) + s • Matrix.symmElementary a a := by
  ext i j
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.symmElementary_self, Matrix.single_apply,
    Complex.real_smul]
  by_cases h : i = a ∧ j = a
  · rw [h.1, h.2]
    simp only [and_self, ↓reduceIte, mul_one]
    rw [hermOfCoord_def, hermOfCoord_def]
    simp only [lt_irrefl, ↓reduceIte, Function.update_self]
    apply Complex.ext <;> simp
  · have h' : ¬(a = i ∧ a = j) := fun hc ↦ h ⟨hc.1.symm, hc.2.symm⟩
    simp only [h', ↓reduceIte, mul_zero, add_zero]
    have h1 : (i, j) ≠ (a, a) := fun heq ↦ h ⟨(Prod.mk.inj heq).1, (Prod.mk.inj heq).2⟩
    have h2 : (j, i) ≠ (a, a) := fun heq ↦ h ⟨(Prod.mk.inj heq).2, (Prod.mk.inj heq).1⟩
    rw [hermOfCoord_def, hermOfCoord_def]
    split_ifs with hlt heq
    · simp [Function.update_of_ne h1, Function.update_of_ne h2]
    · subst heq; simp [Function.update_of_ne h1]
    · simp [Function.update_of_ne h1, Function.update_of_ne h2]

/-- Exact `2 × 2` block trace formulas for `complexElementary a b u v * G` (`a ≠ b`) at orders
`1, 2, 3`. -/
theorem trace_complexElementary_mul_orders {n : Type*} [Fintype n] [DecidableEq n]
    {a b : n} (hab : a ≠ b) (u v : ℝ) (G : Matrix n n ℂ) :
    let w : ℂ := (u : ℂ) + (v : ℂ) * I
    let w' : ℂ := (u : ℂ) - (v : ℂ) * I
    (complexElementary a b u v * G).trace = w * G b a + w' * G a b ∧
    ((complexElementary a b u v * G) ^ 2).trace =
      w ^ 2 * G b a ^ 2 + w' ^ 2 * G a b ^ 2 + 2 * (w * w') * G a a * G b b ∧
    ((complexElementary a b u v * G) ^ 3).trace =
      w ^ 3 * G b a ^ 3 + w' ^ 3 * G a b ^ 3 +
        3 * (w * w') * G a a * G b b * (w * G b a + w' * G a b) := by
  intro w w'
  set X := complexElementary a b u v * G
  have hsum_ab (f : n → ℂ) (hf : ∀ i, i ≠ a → i ≠ b → f i = 0) :
      ∑ i : n, f i = f a + f b := by
    rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset n)) (fun x _ hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      exact hf x hx.1 hx.2), Finset.sum_pair hab]
  have hXa (j : n) : X a j = w * G b j := by
    dsimp only [X]
    rw [Matrix.mul_apply, hsum_ab _ (fun k hka hkb ↦ by
      rw [complexElementary_apply hab u v a k]; simp [hkb, hab])]
    rw [complexElementary_apply hab u v a a, complexElementary_apply hab u v a b]; simp [hab, w]
  have hXb (j : n) : X b j = w' * G a j := by
    dsimp only [X]
    rw [Matrix.mul_apply, hsum_ab _ (fun k hka hkb ↦ by
      rw [complexElementary_apply hab u v b k]; simp [hka, hab.symm])]
    rw [complexElementary_apply hab u v b a, complexElementary_apply hab u v b b]
    simp [hab, hab.symm, w']
  have hXo {i : n} (ha : i ≠ a) (hb : i ≠ b) (j : n) : X i j = 0 := by
    dsimp only [X]
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [complexElementary_apply hab u v i k]; simp [ha, hb]
  have hmul_ab (Y : Matrix n n ℂ) (i j : n) :
      (Y * X) i j = Y i a * (w * G b j) + Y i b * (w' * G a j) := by
    rw [Matrix.mul_apply, hsum_ab _ (fun k hka hkb ↦ by rw [hXo hka hkb, mul_zero]), hXa, hXb]
  have htr_left (Y : Matrix n n ℂ) (hYo : ∀ i, i ≠ a → i ≠ b → ∀ j, Y i j = 0) :
      Y.trace = Y a a + Y b b :=
    hsum_ab _ (fun k hka hkb ↦ hYo k hka hkb k)
  have hX2_eq : X ^ 2 = X * X := pow_two X
  have hX3_eq : X ^ 3 = (X ^ 2) * X := pow_succ X 2
  have hX2_o (i : n) (ha : i ≠ a) (hb : i ≠ b) (j : n) : (X ^ 2) i j = 0 := by
    rw [hX2_eq, hmul_ab, hXo ha hb, hXo ha hb]; ring
  have hX3_o (i : n) (ha : i ≠ a) (hb : i ≠ b) (j : n) : (X ^ 3) i j = 0 := by
    rw [hX3_eq, hmul_ab, hX2_o i ha hb, hX2_o i ha hb]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [htr_left X (fun i ha hb j ↦ hXo ha hb j), hXa, hXb]
  · rw [htr_left (X ^ 2) hX2_o, hX2_eq, hmul_ab, hmul_ab, hXa, hXa, hXb, hXb]; ring
  · rw [htr_left (X ^ 3) hX3_o, hX3_eq, hmul_ab, hmul_ab,
      hX2_eq, hmul_ab, hmul_ab, hmul_ab, hmul_ab, hXa, hXa, hXb, hXb]; ring

/-! ### Section 2: Edge Block-Resolvent Bounds and General Leave-Two-Out Stability -/

private lemma abs_eig_le_opNorm' {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : B.IsHermitian) (k : n) : |hB.eigenvalues k| ≤ ‖B‖ := by
  have hv := hB.mulVec_eigenvectorBasis k
  have h1 := (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) B).le_opNorm (hB.eigenvectorBasis k)
  rw [Matrix.l2_opNorm_toEuclideanCLM, hB.eigenvectorBasis.orthonormal.1 k, mul_one] at h1
  have h2 : ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) B (hB.eigenvectorBasis k)‖ =
      |hB.eigenvalues k| := by
    have heq : Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) B (hB.eigenvectorBasis k) =
        (hB.eigenvalues k : ℂ) • hB.eigenvectorBasis k := by
      ext i; simp
    rw [heq, norm_smul, hB.eigenvectorBasis.orthonormal.1 k, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
  rwa [h2] at h1

/-- Parameterized spectral-window bounds on diagonal entries of `(B - w • 1)⁻¹` for a
Hermitian matrix `B`: whenever `0 < w.im ≤ γ`, `0 < δ ≤ w.re - ‖B‖`, and `w.re + ‖B‖ ≤ R`,
every diagonal entry satisfies `re ≤ -(δ / (δ * R + γ ^ 2))`, `0 < im ≤ w.im / δ ^ 2`, and
`‖(B - w • 1)⁻¹ i i‖ ≤ δ⁻¹`. -/
theorem inv_sub_smul_one_diag_bounds {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : B.IsHermitian) {w : ℂ} (hw : 0 < w.im)
    {δ R γ : ℝ} (hδ : 0 < δ) (hlo : δ ≤ w.re - ‖B‖) (hhi : w.re + ‖B‖ ≤ R)
    (hγ : w.im ≤ γ) (i : n) :
    ((B - w • 1)⁻¹ i i).re ≤ -(δ / (δ * R + γ ^ 2)) ∧
    0 < ((B - w • 1)⁻¹ i i).im ∧
    ((B - w • 1)⁻¹ i i).im ≤ w.im / δ ^ 2 ∧
    ‖(B - w • 1)⁻¹ i i‖ ≤ δ⁻¹ := by
  set U : Matrix n n ℂ := ↑hB.eigenvectorUnitary
  have hM_s : (B - w • 1)⁻¹ =
      U * Matrix.diagonal (fun k : n ↦ ((hB.eigenvalues k : ℂ) - w)⁻¹) * Uᴴ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using
      hB.inv_sub_smul_one_eq_conjStarAlgAut_diagonal
        (hB.notMem_spectrum_of_im_ne_zero hw.ne')
  have hdiag : (B - w • 1)⁻¹ i i =
      ∑ k : n, ((‖U i k‖ ^ 2 : ℝ) : ℂ) * ((hB.eigenvalues k : ℂ) - w)⁻¹ := by
    rw [hM_s, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.star_def, mul_right_comm,
      Complex.mul_conj', Complex.ofReal_pow]
  have hsum1 : ∑ k : n, ‖U i k‖ ^ 2 = 1 := by
    have hUU : U * Uᴴ = 1 := by
      simpa only [U, Matrix.star_eq_conjTranspose, Unitary.coe_star] using
        Unitary.coe_mul_star_self hB.eigenvectorUnitary
    have h1 := congrArg Complex.re (congrFun (congrFun hUU i) i)
    simp only [Matrix.mul_apply, Matrix.one_apply_eq, Matrix.conjTranspose_apply, Complex.re_sum,
      Complex.one_re] at h1
    rw [← h1]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hk_bounds (k : n) :
      (((hB.eigenvalues k : ℂ) - w)⁻¹).re ≤ -(δ / (δ * R + γ ^ 2)) ∧
      0 < (((hB.eigenvalues k : ℂ) - w)⁻¹).im ∧
      (((hB.eigenvalues k : ℂ) - w)⁻¹).im ≤ w.im / δ ^ 2 ∧
      ‖((hB.eigenvalues k : ℂ) - w)⁻¹‖ ≤ δ⁻¹ := by
    have hlam := abs_le.mp (abs_eig_le_opNorm' hB k)
    set x : ℝ := w.re - hB.eigenvalues k
    have hx_lo : δ ≤ x := by dsimp only [x]; linarith
    have hx_hi : x ≤ R := by dsimp only [x]; linarith
    have hx_pos : 0 < x := lt_of_lt_of_le hδ hx_lo
    have hR_pos : 0 < R := lt_of_lt_of_le hx_pos hx_hi
    have hden_ge : δ ^ 2 ≤ x ^ 2 + w.im ^ 2 := by nlinarith
    have hden_pos : 0 < x ^ 2 + w.im ^ 2 := by nlinarith
    have hD_pos : 0 < δ * R + γ ^ 2 := by nlinarith [sq_nonneg γ]
    have hns : Complex.normSq ((hB.eigenvalues k : ℂ) - w) = x ^ 2 + w.im ^ 2 := by
      rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_sub, neg_mul_neg]
      dsimp only [x]; ring
    have hre_k : (((hB.eigenvalues k : ℂ) - w)⁻¹).re = -x / (x ^ 2 + w.im ^ 2) := by
      rw [Complex.inv_re, hns, Complex.sub_re, Complex.ofReal_re]; dsimp only [x]; ring
    have him_k : (((hB.eigenvalues k : ℂ) - w)⁻¹).im = w.im / (x ^ 2 + w.im ^ 2) := by
      rw [Complex.inv_im, hns, Complex.sub_im, Complex.ofReal_im]; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hre_k, neg_div, neg_le_neg_iff, div_le_div_iff₀ hD_pos hden_pos]
      have h1 : δ * x ^ 2 ≤ x * (δ * R) := by
        nlinarith [mul_nonneg (mul_nonneg hδ.le hx_pos.le) (sub_nonneg.mpr hx_hi)]
      have h2 : w.im ^ 2 ≤ γ ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hγ) (add_nonneg hw.le (hw.le.trans hγ))]
      have h3 : δ * w.im ^ 2 ≤ x * γ ^ 2 :=
        (mul_le_mul_of_nonneg_right hx_lo (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_left h2 hx_pos.le)
      linarith
    · rw [him_k]; exact div_pos hw hden_pos
    · rw [him_k]; exact div_le_div_of_nonneg_left hw.le (sq_pos_of_pos hδ) hden_ge
    · rw [norm_inv]
      have hnorm_ge : δ ≤ ‖(hB.eigenvalues k : ℂ) - w‖ := by
        have h1 : x = (w - (hB.eigenvalues k : ℂ)).re := by simp [x]
        rw [norm_sub_rev]
        exact hx_lo.trans (h1 ▸ (le_abs_self _).trans (Complex.abs_re_le_norm _))
      exact inv_anti₀ hδ hnorm_ge
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hdiag, Complex.re_sum]
    calc ∑ k : n, (((‖U i k‖ ^ 2 : ℝ) : ℂ) * ((hB.eigenvalues k : ℂ) - w)⁻¹).re
        = ∑ k : n, ‖U i k‖ ^ 2 * (((hB.eigenvalues k : ℂ) - w)⁻¹).re :=
          Finset.sum_congr rfl fun k _ ↦ Complex.re_ofReal_mul _ _
      _ ≤ ∑ k : n, ‖U i k‖ ^ 2 * (-(δ / (δ * R + γ ^ 2))) :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hk_bounds k).1 (sq_nonneg _)
      _ = -(δ / (δ * R + γ ^ 2)) := by rw [← Finset.sum_mul, hsum1, one_mul]
  · rw [hdiag, Complex.im_sum]
    have hpos_ex : ∃ k : n, 0 < ‖U i k‖ ^ 2 := by
      by_contra hall; push Not at hall
      have h0 : ∑ k : n, ‖U i k‖ ^ 2 ≤ 0 := Finset.sum_nonpos fun k _ ↦ hall k
      linarith
    rcases hpos_ex with ⟨k₀, hk₀⟩
    have hterm_nn (k : n) :
        0 ≤ (((‖U i k‖ ^ 2 : ℝ) : ℂ) * ((hB.eigenvalues k : ℂ) - w)⁻¹).im := by
      rw [Complex.im_ofReal_mul]; exact mul_nonneg (sq_nonneg _) (hk_bounds k).2.1.le
    have hk₀_pos : 0 < (((‖U i k₀‖ ^ 2 : ℝ) : ℂ) * ((hB.eigenvalues k₀ : ℂ) - w)⁻¹).im := by
      rw [Complex.im_ofReal_mul]; exact mul_pos hk₀ (hk_bounds k₀).2.1
    exact lt_of_lt_of_le hk₀_pos
      (Finset.single_le_sum (fun k _ ↦ hterm_nn k) (Finset.mem_univ k₀))
  · rw [hdiag, Complex.im_sum]
    calc ∑ k : n, (((‖U i k‖ ^ 2 : ℝ) : ℂ) * ((hB.eigenvalues k : ℂ) - w)⁻¹).im
        = ∑ k : n, ‖U i k‖ ^ 2 * (((hB.eigenvalues k : ℂ) - w)⁻¹).im :=
          Finset.sum_congr rfl fun k _ ↦ Complex.im_ofReal_mul _ _
      _ ≤ ∑ k : n, ‖U i k‖ ^ 2 * (w.im / δ ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hk_bounds k).2.2.1 (sq_nonneg _)
      _ = w.im / δ ^ 2 := by rw [← Finset.sum_mul, hsum1, one_mul]
  · rw [hdiag]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k : n, ‖((‖U i k‖ ^ 2 : ℝ) : ℂ) * ((hB.eigenvalues k : ℂ) - w)⁻¹‖
        = ∑ k : n, ‖U i k‖ ^ 2 * ‖((hB.eigenvalues k : ℂ) - w)⁻¹‖ :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      _ ≤ ∑ k : n, ‖U i k‖ ^ 2 * δ⁻¹ :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hk_bounds k).2.2.2 (sq_nonneg _)
      _ = δ⁻¹ := by rw [← Finset.sum_mul, hsum1, one_mul]

/-- Parameterized spectral-gap bounds on diagonal entries of `blockResolvent B z` near the
semicircle upper edge `z = 2`: whenever `0 < z.im`, `0 < δ`, and
`‖B‖ + ‖z - 2‖ + √‖z - 2‖ ≤ 1 - δ`, every diagonal entry satisfies `re ≤ -δ`,
`0 < im ≤ (z.im + √‖z - 2‖) / δ ^ 2`, and `‖blockResolvent B z i i‖ ≤ δ⁻¹`. -/
theorem blockResolvent_diag_bounds {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : B.IsHermitian) {z : ℂ} (hz : 0 < z.im)
    {δ : ℝ} (hδ : 0 < δ) (hgap : ‖B‖ + ‖z - 2‖ + Real.sqrt ‖z - 2‖ ≤ 1 - δ) (i : n) :
    (blockResolvent B z i i).re ≤ -δ ∧
    0 < (blockResolvent B z i i).im ∧
    (blockResolvent B z i i).im ≤ (z.im + Real.sqrt ‖z - 2‖) / δ ^ 2 ∧
    ‖blockResolvent B z i i‖ ≤ δ⁻¹ := by
  set m : ℂ := resolventTransform (TauCeti.Probability.semicircleReal 0 1) z
  set w : ℂ := z + m
  have hm1 : ‖m + 1‖ ≤ Real.sqrt ‖z - 2‖ := norm_resolventTransform_add_one_le_sqrt hz
  have hw1 : ‖w - 1‖ ≤ ‖z - 2‖ + Real.sqrt ‖z - 2‖ := by
    rw [show w - 1 = (z - 2) + (m + 1) by dsimp only [w]; ring]
    exact (norm_add_le _ _).trans (add_le_add le_rfl hm1)
  have hw_re := abs_le.mp ((Complex.abs_re_le_norm (w - 1)).trans hw1)
  simp only [Complex.sub_re, Complex.one_re] at hw_re
  have hlo : δ ≤ w.re - ‖B‖ := by linarith [hw_re.1]
  have hhi : w.re + ‖B‖ ≤ 2 - δ := by linarith [hw_re.2]
  have hm_im_pos : 0 < m.im :=
    im_resolventTransform_pos (μ := TauCeti.Probability.semicircleReal 0 1)
      (IsProbabilityMeasure.ne_zero _) hz
  have hm_im_le : m.im ≤ Real.sqrt ‖z - 2‖ := im_resolventTransform_semicircleReal_le_sqrt hz
  have hw_im_pos : 0 < w.im := by simp only [w, Complex.add_im]; linarith
  have hw_im_le_sqrt : w.im ≤ z.im + Real.sqrt ‖z - 2‖ := by
    simp only [w, Complex.add_im]; linarith
  have hw_im_le : w.im ≤ 1 - δ := by
    have h1 := (abs_le.mp ((Complex.abs_im_le_norm (w - 1)).trans hw1)).2
    simp only [Complex.sub_im, Complex.one_im, sub_zero] at h1
    linarith [norm_nonneg B]
  have h := inv_sub_smul_one_diag_bounds hB hw_im_pos hδ hlo hhi hw_im_le i
  have hden : δ * (2 - δ) + (1 - δ) ^ 2 = 1 := by ring
  rw [hden, div_one] at h
  rw [blockResolvent_def]
  exact ⟨h.1, h.2.1,
    h.2.2.1.trans (div_le_div_of_nonneg_right hw_im_le_sqrt (sq_nonneg δ)), h.2.2.2⟩

/-- Off-diagonal two-minor Schur quadratic form
`∑_{k,l ∉ {a,b}} A a k * (A⁽ᵃᵇ⁾ - z • 1)⁻¹ k l * A l b`. -/
def swapQuad {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (z : ℂ) (a b : n) : ℂ :=
  ∑ k : {x : n // x ≠ a ∧ x ≠ b}, ∑ l : {x : n // x ≠ a ∧ x ≠ b},
    A a k.val * (twoMinor A a b - z • 1)⁻¹ k l * A l.val b

/-- Definitional expansion of `swapQuad`. -/
theorem swapQuad_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (z : ℂ)
    (a b : n) :
    swapQuad A z a b =
      ∑ k : {x : n // x ≠ a ∧ x ≠ b}, ∑ l : {x : n // x ≠ a ∧ x ≠ b},
        A a k.val * (twoMinor A a b - z • 1)⁻¹ k l * A l.val b := by rfl

/-- General off-diagonal 2-vertex Schur factorization allowing nonzero `A a b`:
`G a b = (G a a * G b b - G b a * G a b) * (swapQuad A z a b - A a b)`. -/
theorem resolvent_offdiag_eq_mul_swapQuad_sub {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) {a b : n} (hab : a ≠ b) :
    (A - z • 1)⁻¹ a b =
      ((A - z • 1)⁻¹ a a * (A - z • 1)⁻¹ b b - (A - z • 1)⁻¹ b a * (A - z • 1)⁻¹ a b) *
        (swapQuad A z a b - A a b) := by
  let C : Finset n := {a, b}
  have hC_a : a ∈ C := by simp [C]
  have hC_b : b ∈ C := by simp [C]
  set R := (A - z • 1)⁻¹
  let RC : Matrix {x // x ∈ C} {x // x ∈ C} ℂ := R.submatrix Subtype.val Subtype.val
  have hsch := block_schur_inv_eq hA hz C
  have hRC_u := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_submatrix_inv_sub_smul_one hA hz C)
  let e : {x : n // x ∉ C} ≃ {x : n // x ≠ a ∧ x ≠ b} :=
    { toFun := fun x ↦ ⟨x.val, by
        have hx := x.property
        simpa [C, Finset.mem_insert, Finset.mem_singleton, not_or] using hx⟩
      invFun := fun x ↦ ⟨x.val, by
        simpa [C, Finset.mem_insert, Finset.mem_singleton, not_or] using x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  set M_C : Matrix {x : n // x ∉ C} {x : n // x ∉ C} ℂ :=
    A.submatrix (Subtype.val : {x : n // x ∉ C} → n) Subtype.val - z • 1
  set M_2 : Matrix {x : n // x ≠ a ∧ x ≠ b} {x : n // x ≠ a ∧ x ≠ b} ℂ := twoMinor A a b - z • 1
  have hM_eq : M_C = M_2.submatrix e e := by
    ext i j
    simp only [M_C, M_2, Matrix.sub_apply, Matrix.submatrix_apply, twoMinor_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, e.injective.eq_iff]
    rfl
  have hu2 : IsUnit M_2.det := (Matrix.isUnit_iff_isUnit_det _).mp
    ((isHermitian_twoMinor hA a b).isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz))
  have huC : IsUnit M_C.det := (Matrix.isUnit_iff_isUnit_det _).mp
    ((hA.submatrix (Subtype.val : {x : n // x ∉ C} → n)).isUnit_sub_smul_one_of_im_ne_zero
      (by simpa using hz))
  have hinv_eq : M_C⁻¹ = M_2⁻¹.submatrix e e := by
    have hmul : M_2⁻¹.submatrix e e * M_C = 1 := by
      rw [hM_eq, Matrix.submatrix_mul_equiv M_2⁻¹ M_2 e e e,
        Matrix.nonsing_inv_mul M_2 hu2, Matrix.submatrix_one_equiv]
    calc M_C⁻¹ = 1 * M_C⁻¹ := (Matrix.one_mul _).symm
      _ = (M_2⁻¹.submatrix e e * M_C) * M_C⁻¹ := by rw [hmul]
      _ = M_2⁻¹.submatrix e e * (M_C * M_C⁻¹) := Matrix.mul_assoc _ _ _
      _ = M_2⁻¹.submatrix e e := by rw [Matrix.mul_nonsing_inv M_C huC, Matrix.mul_one]
  have hquad_eq :
      ((A.submatrix (Subtype.val : {x // x ∈ C} → n) (Subtype.val : {x // x ∉ C} → n) *
          M_C⁻¹ *
          A.submatrix (Subtype.val : {x // x ∉ C} → n) (Subtype.val : {x // x ∈ C} → n))
        ⟨a, hC_a⟩ ⟨b, hC_b⟩) = swapQuad A z a b := by
    rw [Matrix.mul_apply, hinv_eq, swapQuad_def]
    have h1 : ∀ l : {x : n // x ∉ C},
        ((A.submatrix (Subtype.val : {x // x ∈ C} → n) (Subtype.val : {x // x ∉ C} → n) *
            M_2⁻¹.submatrix e e) ⟨a, hC_a⟩ l) *
          A.submatrix (Subtype.val : {x // x ∉ C} → n) (Subtype.val : {x // x ∈ C} → n)
            l ⟨b, hC_b⟩ =
        ∑ k : {x : n // x ≠ a ∧ x ≠ b}, A a k.val * M_2⁻¹ k (e l) * A (e l).val b := fun l ↦ by
      rw [Matrix.mul_apply, Finset.sum_mul]
      rw [← Equiv.sum_comp e (fun k ↦ A a k.val * M_2⁻¹ k (e l) * A (e l).val b)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Matrix.submatrix_apply]; rfl
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact Equiv.sum_comp e (fun l ↦ A a k.val * M_2⁻¹ k l * A l.val b)
  have hRC_inv : RC⁻¹ ⟨a, hC_a⟩ ⟨b, hC_b⟩ = A a b - swapQuad A z a b := by
    have h1 := congrFun (congrFun hsch ⟨a, hC_a⟩) ⟨b, hC_b⟩
    change RC⁻¹ ⟨a, hC_a⟩ ⟨b, hC_b⟩ = _ at h1
    rw [h1]
    simp only [Matrix.sub_apply, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply,
      Subtype.mk.injEq, hab, ↓reduceIte, smul_zero, sub_zero]
    exact congrArg (A a b - ·) hquad_eq
  have hmul := Matrix.nonsing_inv_mul RC hRC_u
  have heq1 := congrFun (congrFun hmul ⟨a, hC_a⟩) ⟨a, hC_a⟩
  have heq2 := congrFun (congrFun hmul ⟨a, hC_a⟩) ⟨b, hC_b⟩
  have hsumC (f : {x // x ∈ C} → ℂ) : ∑ k : {x // x ∈ C}, f k = f ⟨a, hC_a⟩ + f ⟨b, hC_b⟩ := by
    let e2 : Fin 2 ≃ {x // x ∈ C} :=
      { toFun := fun i ↦ if i = 0 then ⟨a, hC_a⟩ else ⟨b, hC_b⟩
        invFun := fun x ↦ if x.val = a then 0 else 1
        left_inv := fun i ↦ by fin_cases i <;> simp [hab.symm]
        right_inv := fun x ↦ by
          have hx := x.property
          simp only [C, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hx | hx <;> apply Subtype.ext <;> simp [hx, hab.symm] }
    rw [← Equiv.sum_comp e2, Fin.sum_univ_two]
    simp [e2]
  rw [Matrix.mul_apply, hsumC, Matrix.one_apply_eq] at heq1
  rw [Matrix.mul_apply, hsumC, Matrix.one_apply_ne (by simp [hab])] at heq2
  have h2x2 : RC⁻¹ ⟨a, hC_a⟩ ⟨b, hC_b⟩ *
      (R a a * R b b - R b a * R a b) = -R a b := by
    simp only [RC, Matrix.submatrix_apply] at heq1 heq2
    linear_combination R a a * heq2 - R a b * heq1
  rw [hRC_inv] at h2x2
  linear_combination h2x2

/-- Parameterized one-vertex leave-one-out bound for `smoothedCount`: whenever `0 < c` and
`Re G_{ii}(E_k + i η) ≤ -c` for `k = 1, 2`, the leave-one-out difference is bounded by
`(Real.pi * c)⁻¹ * (Im G_{ii}(E₁ + i η) + Im G_{ii}(E₂ + i η))`. -/
theorem abs_smoothedCount_sub_minor_le_of_re_le_neg {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (E₁ E₂ : ℝ) {η c : ℝ} (hη : 0 < η) (hc : 0 < c)
    (i : n)
    (hre₁ : ((A - ((E₁ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).re ≤ -c)
    (hre₂ : ((A - ((E₂ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).re ≤ -c) :
    |smoothedCount A E₁ E₂ η -
        smoothedCount (A.submatrix Subtype.val Subtype.val : Matrix {a // a ≠ i} {a // a ≠ i} ℂ)
          E₁ E₂ η| ≤
      (Real.pi * c)⁻¹ * (((A - ((E₁ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).im +
        ((A - ((E₂ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).im) := by
  have harctan_le {u : ℝ} (hu : 0 ≤ u) : Real.arctan u ≤ u := by
    have hbd := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ ↦ (Real.hasDerivAt_arctan x).hasDerivWithinAt)
      (fun x _ ↦ by
        rw [Real.norm_eq_abs, one_div, abs_of_pos (inv_pos.mpr (by positivity))]
        exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x]))
      (Set.mem_univ (0 : ℝ)) (Set.mem_univ u)
    simp only [Real.arctan_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg hu, one_mul] at hbd
    exact (le_abs_self _).trans hbd
  have harctan_ge {t : ℝ} (ht : 0 < t) : Real.pi / 2 - t⁻¹ ≤ Real.arctan t := by
    have hinv := Real.arctan_inv_of_pos ht
    have hle := harctan_le (inv_nonneg.mpr ht.le)
    linarith
  rw [smoothedCount_sub_minor_eq_arctan hA E₁ E₂ hη i, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr Real.pi_pos.le)]
  set g₁ := (A - ((E₁ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i
  set g₂ := (A - ((E₂ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i
  have him₁ : 0 < g₁.im := by
    simpa [g₁] using hA.im_inv_sub_smul_one_apply_self_pos (z := (E₁ : ℂ) + (η : ℂ) * I)
      (by simpa using hη) i
  have him₂ : 0 < g₂.im := by
    simpa [g₂] using hA.im_inv_sub_smul_one_apply_self_pos (z := (E₂ : ℂ) + (η : ℂ) * I)
      (by simpa using hη) i
  have hinv₁ : (-g₁.re / g₁.im)⁻¹ ≤ g₁.im / c := by
    rw [inv_div]; exact div_le_div_of_nonneg_left him₁.le hc (by linarith)
  have hinv₂ : (-g₂.re / g₂.im)⁻¹ ≤ g₂.im / c := by
    rw [inv_div]; exact div_le_div_of_nonneg_left him₂.le hc (by linarith)
  have hb₁ : Real.pi / 2 - g₁.im / c ≤ Real.arctan (-g₁.re / g₁.im) := by
    linarith [harctan_ge (div_pos (by linarith : 0 < -g₁.re) him₁)]
  have hb₂ : Real.pi / 2 - g₂.im / c ≤ Real.arctan (-g₂.re / g₂.im) := by
    linarith [harctan_ge (div_pos (by linarith : 0 < -g₂.re) him₂)]
  have hu₁ : Real.arctan (-g₁.re / g₁.im) ≤ Real.pi / 2 := (Real.arctan_lt_pi_div_two _).le
  have hu₂ : Real.arctan (-g₂.re / g₂.im) ≤ Real.pi / 2 := (Real.arctan_lt_pi_div_two _).le
  have hdiff : |Real.arctan (-g₂.re / g₂.im) - Real.arctan (-g₁.re / g₁.im)| ≤
      (g₁.im + g₂.im) / c := by
    rw [abs_le, add_div]
    have hnn₁ : 0 ≤ g₁.im / c := div_nonneg him₁.le hc.le
    have hnn₂ : 0 ≤ g₂.im / c := div_nonneg him₂.le hc.le
    constructor <;> linarith
  calc (Real.pi)⁻¹ * |Real.arctan (-g₂.re / g₂.im) - Real.arctan (-g₁.re / g₁.im)|
      ≤ (Real.pi)⁻¹ * ((g₁.im + g₂.im) / c) :=
        mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr Real.pi_pos.le)
    _ = (Real.pi * c)⁻¹ * (g₁.im + g₂.im) := by rw [mul_inv_rev]; ring

/-- Parameterized two-vertex leave-two-out bound for `smoothedCount`: whenever `0 ≤ β < c` and
for `E ∈ {E₁, E₂}`, `i ∈ {a, b}` the resolvent satisfies `Re G_{ii} ≤ -c`, `Im G_{ii} ≤ β`,
and `‖G_{ab}‖, ‖G_{ba}‖ ≤ β`, one has
`|smoothedCount A - smoothedCount (twoMinor A a b)| ≤ (2 * β / Real.pi) * (c⁻¹ + (c - β)⁻¹)`. -/
theorem abs_smoothedCount_sub_twoMinor_le_of_re_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {a b : n} (hab : a ≠ b) (E₁ E₂ : ℝ)
    {η c β : ℝ} (hη : 0 < η) (hβ : 0 ≤ β) (hβc : β < c)
    (hG_re : ∀ E ∈ ({E₁, E₂} : Finset ℝ), ∀ i ∈ ({a, b} : Finset n),
      ((A - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).re ≤ -c)
    (hG_im : ∀ E ∈ ({E₁, E₂} : Finset ℝ), ∀ i ∈ ({a, b} : Finset n),
      ((A - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).im ≤ β)
    (hG_off : ∀ E ∈ ({E₁, E₂} : Finset ℝ),
      ‖(A - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ a b‖ ≤ β ∧
      ‖(A - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ b a‖ ≤ β) :
    |smoothedCount A E₁ E₂ η - smoothedCount (twoMinor A a b) E₁ E₂ η| ≤
      (2 * β / Real.pi) * (c⁻¹ + (c - β)⁻¹) := by
  set M₁ : Matrix {x : n // x ≠ a} {x : n // x ≠ a} ℂ := A.submatrix Subtype.val Subtype.val
  set b' : {x : n // x ≠ a} := ⟨b, hab.symm⟩
  have hM₁ : M₁.IsHermitian := hA.submatrix Subtype.val
  have hc : 0 < c := lt_of_le_of_lt hβ hβc
  have hcb : 0 < c - β := sub_pos.mpr hβc
  have hc' : 0 < (c ^ 2 - β ^ 2) / c := div_pos (by nlinarith) hc
  have hstep1 : |smoothedCount A E₁ E₂ η - smoothedCount M₁ E₁ E₂ η| ≤
      (2 * β / Real.pi) * c⁻¹ := by
    have h1 := abs_smoothedCount_sub_minor_le_of_re_le_neg hA E₁ E₂ hη hc a
      (hG_re E₁ (by simp) a (by simp)) (hG_re E₂ (by simp) a (by simp))
    calc |smoothedCount A E₁ E₂ η - smoothedCount M₁ E₁ E₂ η|
        ≤ (Real.pi * c)⁻¹ * (β + β) :=
          h1.trans (mul_le_mul_of_nonneg_left
            (add_le_add (hG_im E₁ (by simp) a (by simp)) (hG_im E₂ (by simp) a (by simp)))
            (by positivity))
      _ = (2 * β / Real.pi) * c⁻¹ := by rw [mul_inv_rev]; ring
  have hM₁_props (E : ℝ) (hEmem : E ∈ ({E₁, E₂} : Finset ℝ)) :
      ((M₁ - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ b' b').re ≤ -((c ^ 2 - β ^ 2) / c) ∧
      ((M₁ - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ b' b').im ≤ β + β ^ 2 / c := by
    set z : ℂ := (E : ℂ) + (η : ℂ) * I
    have hz : z.im ≠ 0 := by simp [z, hη.ne']
    have hGa_re := hG_re E hEmem a (by simp)
    have hGa_norm : c ≤ ‖(A - z • 1)⁻¹ a a‖ := by
      have habs : c ≤ |((A - z • 1)⁻¹ a a).re| := by rw [abs_of_neg (by linarith)]; linarith
      exact habs.trans (Complex.abs_re_le_norm _)
    have hGne : (A - z • 1)⁻¹ a a ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hc hGa_norm)
    have heq : (M₁ - z • 1)⁻¹ b' b' = (A - z • 1)⁻¹ b b -
        ((A - z • 1)⁻¹ b a * (A - z • 1)⁻¹ a b) / (A - z • 1)⁻¹ a a := by
      apply mul_left_cancel₀ hGne
      rw [mul_sub, mul_div_cancel₀ _ hGne]
      exact resolvent_minor_diag_eq hA hz hab
    have hcorr : ‖((A - z • 1)⁻¹ b a * (A - z • 1)⁻¹ a b) / (A - z • 1)⁻¹ a a‖ ≤ β ^ 2 / c := by
      rw [norm_div, norm_mul]
      have hnum : ‖(A - z • 1)⁻¹ b a‖ * ‖(A - z • 1)⁻¹ a b‖ ≤ β ^ 2 := by
        rw [sq]; exact mul_le_mul (hG_off E hEmem).2 (hG_off E hEmem).1 (norm_nonneg _) hβ
      exact div_le_div₀ (sq_nonneg β) hnum hc hGa_norm
    rw [heq, Complex.sub_re, Complex.sub_im]
    have hcre := (abs_le.mp ((Complex.abs_re_le_norm _).trans hcorr)).1
    have hcim := (abs_le.mp ((Complex.abs_im_le_norm _).trans hcorr)).1
    have hre_id : -c + β ^ 2 / c = -((c ^ 2 - β ^ 2) / c) := by field_simp [hc.ne']; ring
    exact ⟨by linarith [hG_re E hEmem b (by simp), hre_id],
      by linarith [hG_im E hEmem b (by simp)]⟩
  let e : {y : {x : n // x ≠ a} // y ≠ b'} ≃ {x : n // x ≠ a ∧ x ≠ b} :=
    { toFun := fun y ↦ ⟨y.val.val, y.val.property, fun h ↦ y.property (Subtype.ext h)⟩
      invFun := fun x ↦ ⟨⟨x.val, x.property.1⟩, fun h ↦ x.property.2 (congrArg Subtype.val h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsub_eq : (M₁.submatrix Subtype.val Subtype.val :
      Matrix {y : {x : n // x ≠ a} // y ≠ b'} {y : {x : n // x ≠ a} // y ≠ b'} ℂ) =
      (twoMinor A a b).submatrix e e := by
    ext i j; simp [M₁, twoMinor_apply, e]
  have hsc_eq : smoothedCount (M₁.submatrix Subtype.val Subtype.val :
      Matrix {y : {x : n // x ≠ a} // y ≠ b'} {y : {x : n // x ≠ a} // y ≠ b'} ℂ) E₁ E₂ η =
      smoothedCount (twoMinor A a b) E₁ E₂ η := by
    rw [hsub_eq]
    exact smoothedCount_submatrix_equiv e (isHermitian_twoMinor hA a b) E₁ E₂ hη.ne'
  have hstep2 : |smoothedCount M₁ E₁ E₂ η - smoothedCount (twoMinor A a b) E₁ E₂ η| ≤
      (2 * β / Real.pi) * (c - β)⁻¹ := by
    rw [← hsc_eq]
    have h2 := abs_smoothedCount_sub_minor_le_of_re_le_neg hM₁ E₁ E₂ hη hc' b'
      (hM₁_props E₁ (by simp)).1 (hM₁_props E₂ (by simp)).1
    have hid : (Real.pi * ((c ^ 2 - β ^ 2) / c))⁻¹ * ((β + β ^ 2 / c) + (β + β ^ 2 / c)) =
        (2 * β / Real.pi) * (c - β)⁻¹ := by
      have hsq : c ^ 2 - β ^ 2 ≠ 0 := by nlinarith
      field_simp [Real.pi_pos.ne', hc.ne', hcb.ne', hsq]; ring
    calc |smoothedCount M₁ E₁ E₂ η - smoothedCount _ E₁ E₂ η|
        ≤ (Real.pi * ((c ^ 2 - β ^ 2) / c))⁻¹ * ((β + β ^ 2 / c) + (β + β ^ 2 / c)) :=
          h2.trans (mul_le_mul_of_nonneg_left
            (add_le_add (hM₁_props E₁ (by simp)).2 (hM₁_props E₂ (by simp)).2)
            (by positivity))
      _ = (2 * β / Real.pi) * (c - β)⁻¹ := hid
  calc |smoothedCount A E₁ E₂ η - smoothedCount (twoMinor A a b) E₁ E₂ η|
      ≤ |smoothedCount A E₁ E₂ η - smoothedCount M₁ E₁ E₂ η| +
          |smoothedCount M₁ E₁ E₂ η - smoothedCount (twoMinor A a b) E₁ E₂ η| := abs_sub_le _ _ _
    _ ≤ (2 * β / Real.pi) * c⁻¹ + (2 * β / Real.pi) * (c - β)⁻¹ := add_le_add hstep1 hstep2
    _ = (2 * β / Real.pi) * (c⁻¹ + (c - β)⁻¹) := by ring

/-! ### Section 3: Bivariate Taylor-3 and Decoupled Taylor-4 Expansions -/

/-- First-order real-part swap derivative coefficient at `0`. -/
def swapCoeff10 {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (E₁ E₂ η : ℝ) (a b : n) : ℝ :=
  deriv (fun x : ℝ ↦ gueEdgeCut (smoothedCount (A + x • Matrix.symmElementary a b) E₁ E₂ η)) 0

/-- Definitional expansion of `swapCoeff10`. -/
theorem swapCoeff10_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (E₁ E₂ η : ℝ) (a b : n) :
    swapCoeff10 A E₁ E₂ η a b =
      deriv (fun x : ℝ ↦
        gueEdgeCut (smoothedCount (A + x • Matrix.symmElementary a b) E₁ E₂ η)) 0 := by rfl

/-- First-order imaginary-part swap derivative coefficient at `0`. -/
def swapCoeff01 {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (E₁ E₂ η : ℝ) (a b : n) : ℝ :=
  deriv (fun x : ℝ ↦
    gueEdgeCut (smoothedCount (A + x • Matrix.skewHermitianElementary a b) E₁ E₂ η)) 0

/-- Definitional expansion of `swapCoeff01`. -/
theorem swapCoeff01_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (E₁ E₂ η : ℝ) (a b : n) :
    swapCoeff01 A E₁ E₂ η a b =
      deriv (fun x : ℝ ↦
        gueEdgeCut (smoothedCount (A + x • Matrix.skewHermitianElementary a b) E₁ E₂ η)) 0 := by
  rfl

/-- Second-order pure real-part swap derivative coefficient at `0`. -/
def swapCoeff20 {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (E₁ E₂ η : ℝ) (a b : n) : ℝ :=
  iteratedDeriv 2 (fun x : ℝ ↦
    gueEdgeCut (smoothedCount (A + x • Matrix.symmElementary a b) E₁ E₂ η)) 0

/-- Definitional expansion of `swapCoeff20`. -/
theorem swapCoeff20_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (E₁ E₂ η : ℝ) (a b : n) :
    swapCoeff20 A E₁ E₂ η a b =
      iteratedDeriv 2 (fun x : ℝ ↦
        gueEdgeCut (smoothedCount (A + x • Matrix.symmElementary a b) E₁ E₂ η)) 0 := by rfl

/-- Second-order pure imaginary-part swap derivative coefficient at `0`. -/
def swapCoeff02 {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (E₁ E₂ η : ℝ) (a b : n) : ℝ :=
  iteratedDeriv 2 (fun x : ℝ ↦
    gueEdgeCut (smoothedCount (A + x • Matrix.skewHermitianElementary a b) E₁ E₂ η)) 0

/-- Definitional expansion of `swapCoeff02`. -/
theorem swapCoeff02_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (E₁ E₂ η : ℝ) (a b : n) :
    swapCoeff02 A E₁ E₂ η a b =
      iteratedDeriv 2 (fun x : ℝ ↦
        gueEdgeCut (smoothedCount (A + x • Matrix.skewHermitianElementary a b) E₁ E₂ η)) 0 := by
  rfl

/-- Mixed second-order swap derivative coefficient (`2 ∂_s ∂_t`) at `0`. -/
def swapCoeff11 {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (E₁ E₂ η : ℝ) (a b : n) : ℝ :=
  iteratedDeriv 2 (fun x : ℝ ↦
    gueEdgeCut (smoothedCount (A + x • complexElementary a b 1 1) E₁ E₂ η)) 0 -
    swapCoeff20 A E₁ E₂ η a b - swapCoeff02 A E₁ E₂ η a b

/-- Definitional expansion of `swapCoeff11`. -/
theorem swapCoeff11_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (E₁ E₂ η : ℝ) (a b : n) :
    swapCoeff11 A E₁ E₂ η a b =
      iteratedDeriv 2 (fun x : ℝ ↦
        gueEdgeCut (smoothedCount (A + x • complexElementary a b 1 1) E₁ E₂ η)) 0 -
        swapCoeff20 A E₁ E₂ η a b - swapCoeff02 A E₁ E₂ η a b := by rfl

/-- Minor-decoupled 3rd-order leading coefficient multiplying `(s ^ 2 + t ^ 2) * s` for
deterministic targets `c₁ = (d₁ a * d₁ b) ^ 2` and `c₂ = (d₂ a * d₂ b) ^ 2`. -/
def swapLeadRe {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (E₁ E₂ η : ℝ) (a b : n) (c₁ c₂ : ℂ) : ℝ :=
  -(1 / Real.pi) * deriv gueEdgeCut (smoothedCount (twoMinor A a b) E₁ E₂ η) *
    ((c₂ * (swapQuad A ((E₂ : ℂ) + (η : ℂ) * I) b a +
      swapQuad A ((E₂ : ℂ) + (η : ℂ) * I) a b)).im -
    (c₁ * (swapQuad A ((E₁ : ℂ) + (η : ℂ) * I) b a +
      swapQuad A ((E₁ : ℂ) + (η : ℂ) * I) a b)).im)

/-- Definitional expansion of `swapLeadRe`. -/
theorem swapLeadRe_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (E₁ E₂ η : ℝ) (a b : n) (c₁ c₂ : ℂ) :
    swapLeadRe A E₁ E₂ η a b c₁ c₂ =
      -(1 / Real.pi) * deriv gueEdgeCut (smoothedCount (twoMinor A a b) E₁ E₂ η) *
        ((c₂ * (swapQuad A ((E₂ : ℂ) + (η : ℂ) * I) b a +
          swapQuad A ((E₂ : ℂ) + (η : ℂ) * I) a b)).im -
        (c₁ * (swapQuad A ((E₁ : ℂ) + (η : ℂ) * I) b a +
          swapQuad A ((E₁ : ℂ) + (η : ℂ) * I) a b)).im) := by rfl

/-- Minor-decoupled 3rd-order leading coefficient multiplying `(s ^ 2 + t ^ 2) * t` for
deterministic targets `c₁ = (d₁ a * d₁ b) ^ 2` and `c₂ = (d₂ a * d₂ b) ^ 2`. -/
def swapLeadIm {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (E₁ E₂ η : ℝ) (a b : n) (c₁ c₂ : ℂ) : ℝ :=
  -(1 / Real.pi) * deriv gueEdgeCut (smoothedCount (twoMinor A a b) E₁ E₂ η) *
    ((c₂ * I * (swapQuad A ((E₂ : ℂ) + (η : ℂ) * I) b a -
      swapQuad A ((E₂ : ℂ) + (η : ℂ) * I) a b)).im -
    (c₁ * I * (swapQuad A ((E₁ : ℂ) + (η : ℂ) * I) b a -
      swapQuad A ((E₁ : ℂ) + (η : ℂ) * I) a b)).im)

/-- Definitional expansion of `swapLeadIm`. -/
theorem swapLeadIm_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (E₁ E₂ η : ℝ) (a b : n) (c₁ c₂ : ℂ) :
    swapLeadIm A E₁ E₂ η a b c₁ c₂ =
      -(1 / Real.pi) * deriv gueEdgeCut (smoothedCount (twoMinor A a b) E₁ E₂ η) *
        ((c₂ * I * (swapQuad A ((E₂ : ℂ) + (η : ℂ) * I) b a -
          swapQuad A ((E₂ : ℂ) + (η : ℂ) * I) a b)).im -
        (c₁ * I * (swapQuad A ((E₁ : ℂ) + (η : ℂ) * I) b a -
          swapQuad A ((E₁ : ℂ) + (η : ℂ) * I) a b)).im) := by rfl

private lemma deriv_and_secondDeriv_complexElementary_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {a b : n} (hab : a ≠ b) (E₁ E₂ : ℝ)
    {η : ℝ} (hη : η ≠ 0) (u v : ℝ) :
    let F := fun r : ℝ ↦ gueEdgeCut (smoothedCount (A + r • complexElementary a b u v) E₁ E₂ η)
    deriv F 0 = u * swapCoeff10 A E₁ E₂ η a b + v * swapCoeff01 A E₁ E₂ η a b ∧
    iteratedDeriv 2 F 0 =
      u ^ 2 * swapCoeff20 A E₁ E₂ η a b + v ^ 2 * swapCoeff02 A E₁ E₂ η a b +
        u * v * swapCoeff11 A E₁ E₂ η a b := by
  set G₁ := (A - ((E₁ : ℂ) + (η : ℂ) * I) • 1)⁻¹
  set G₂ := (A - ((E₂ : ℂ) + (η : ℂ) * I) • 1)⁻¹
  set d1S : ℝ := -(1 / Real.pi) * ((G₂ b a + G₂ a b).im - (G₁ b a + G₁ a b).im)
  set d1K : ℝ := -(1 / Real.pi) * ((I * (G₂ b a - G₂ a b)).im - (I * (G₁ b a - G₁ a b)).im)
  set d2S : ℝ := (1 / Real.pi) *
    ((G₂ b a ^ 2 + G₂ a b ^ 2 + 2 * G₂ a a * G₂ b b).im -
      (G₁ b a ^ 2 + G₁ a b ^ 2 + 2 * G₁ a a * G₁ b b).im)
  set d2K : ℝ := (1 / Real.pi) *
    ((-(G₂ b a ^ 2 + G₂ a b ^ 2) + 2 * G₂ a a * G₂ b b).im -
      (-(G₁ b a ^ 2 + G₁ a b ^ 2) + 2 * G₁ a a * G₁ b b).im)
  set d2SK : ℝ := (2 / Real.pi) *
    ((I * (G₂ b a ^ 2 - G₂ a b ^ 2)).im - (I * (G₁ b a ^ 2 - G₁ a b ^ 2)).im)
  have hF_form (x y : ℝ) :
      let Fxy := fun r : ℝ ↦ gueEdgeCut (smoothedCount (A + r • complexElementary a b x y) E₁ E₂ η)
      deriv Fxy 0 = deriv gueEdgeCut (smoothedCount A E₁ E₂ η) * (x * d1S + y * d1K) ∧
      iteratedDeriv 2 Fxy 0 =
        iteratedDeriv 2 gueEdgeCut (smoothedCount A E₁ E₂ η) * (x * d1S + y * d1K) ^ 2 +
          deriv gueEdgeCut (smoothedCount A E₁ E₂ η) *
            (x ^ 2 * d2S + y ^ 2 * d2K + x * y * d2SK) := by
    intro Fxy
    set B := complexElementary a b x y
    set g := fun r : ℝ ↦ smoothedCount (A + r • B) E₁ E₂ η
    have hB : B.IsHermitian := isHermitian_complexElementary a b x y
    have hg0 : g 0 = smoothedCount A E₁ E₂ η := by simp [g]
    have hg_cd : ContDiff ℝ ∞ g := contDiff_smoothedCount_perturbed hA hB E₁ E₂ hη
    have hfb := faaDiBruno_four contDiff_gueEdgeCut hg_cd 0
    have h0E (E : ℝ) : Matrix.perturbedResolvent A B ((E : ℂ) + (η : ℂ) * I) 0 =
        (A - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ := by simp [Matrix.perturbedResolvent_def]
    have htr1 (G : Matrix n n ℂ) :
        ((B * G).trace).im = x * (G b a + G a b).im + y * (I * (G b a - G a b)).im := by
      have h := (trace_complexElementary_mul_orders hab x y G).1
      have hsp : ((x : ℂ) + (y : ℂ) * I) * G b a + ((x : ℂ) - (y : ℂ) * I) * G a b =
          (x : ℂ) * (G b a + G a b) + (y : ℂ) * (I * (G b a - G a b)) := by ring
      rw [h, hsp, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul]
    have htr2 (G : Matrix n n ℂ) :
        (((B * G) ^ 2).trace).im =
          x ^ 2 * (G b a ^ 2 + G a b ^ 2 + 2 * G a a * G b b).im +
          y ^ 2 * (-(G b a ^ 2 + G a b ^ 2) + 2 * G a a * G b b).im +
          2 * x * y * (I * (G b a ^ 2 - G a b ^ 2)).im := by
      have h := (trace_complexElementary_mul_orders hab x y G).2.1
      have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
      have hsp : ((x : ℂ) + (y : ℂ) * I) ^ 2 * G b a ^ 2 +
          ((x : ℂ) - (y : ℂ) * I) ^ 2 * G a b ^ 2 +
          2 * (((x : ℂ) + (y : ℂ) * I) * ((x : ℂ) - (y : ℂ) * I)) * G a a * G b b =
          ((x ^ 2 : ℝ) : ℂ) * (G b a ^ 2 + G a b ^ 2 + 2 * G a a * G b b) +
          ((y ^ 2 : ℝ) : ℂ) * (-(G b a ^ 2 + G a b ^ 2) + 2 * G a a * G b b) +
          ((2 * x * y : ℝ) : ℂ) * (I * (G b a ^ 2 - G a b ^ 2)) := by
        push_cast
        linear_combination ((y : ℂ) ^ 2 * (G b a ^ 2 + G a b ^ 2 - 2 * G a a * G b b)) * hI2
      rw [h, hsp, Complex.add_im, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul,
        Complex.im_ofReal_mul]
    have hg1 : deriv g 0 = x * d1S + y * d1K := by
      have hd := iteratedDeriv_smoothedCount_perturbed hA hB E₁ E₂ hη 0 0
      rw [iteratedDeriv_one, h0E E₂, h0E E₁] at hd
      simp only [Nat.factorial_zero, Nat.cast_one, mul_one, zero_add, pow_one] at hd
      change deriv g 0 = _
      rw [hd, htr1 G₂, htr1 G₁]
      dsimp only [d1S, d1K]; ring
    have hg2 : iteratedDeriv 2 g 0 = x ^ 2 * d2S + y ^ 2 * d2K + x * y * d2SK := by
      have hd := iteratedDeriv_smoothedCount_perturbed hA hB E₁ E₂ hη 1 0
      rw [h0E E₂, h0E E₁] at hd
      simp only [Nat.factorial_one, Nat.cast_one, mul_one] at hd
      change iteratedDeriv 2 g 0 = _
      rw [hd, htr2 G₂, htr2 G₁]
      dsimp only [d2S, d2K, d2SK]; norm_num; ring
    refine ⟨?_, ?_⟩
    · change deriv (fun r ↦ gueEdgeCut (g r)) 0 = _
      rw [hfb.1, hg0, hg1]
    · change iteratedDeriv 2 (fun r ↦ gueEdgeCut (g r)) 0 = _
      rw [hfb.2.1, hg0, hg1, hg2]
  have h10_mat : complexElementary a b 1 0 = Matrix.symmElementary a b := by
    simp [complexElementary_def]
  have h01_mat : complexElementary a b 0 1 = Matrix.skewHermitianElementary a b := by
    simp [complexElementary_def]
  have hc10 : swapCoeff10 A E₁ E₂ η a b = deriv gueEdgeCut (smoothedCount A E₁ E₂ η) * d1S := by
    have h := (hF_form 1 0).1; rw [h10_mat] at h; simpa [swapCoeff10_def] using h
  have hc01 : swapCoeff01 A E₁ E₂ η a b = deriv gueEdgeCut (smoothedCount A E₁ E₂ η) * d1K := by
    have h := (hF_form 0 1).1; rw [h01_mat] at h; simpa [swapCoeff01_def] using h
  have hc20 : swapCoeff20 A E₁ E₂ η a b =
      iteratedDeriv 2 gueEdgeCut (smoothedCount A E₁ E₂ η) * d1S ^ 2 +
        deriv gueEdgeCut (smoothedCount A E₁ E₂ η) * d2S := by
    have h := (hF_form 1 0).2; rw [h10_mat] at h; simpa [swapCoeff20_def] using h
  have hc02 : swapCoeff02 A E₁ E₂ η a b =
      iteratedDeriv 2 gueEdgeCut (smoothedCount A E₁ E₂ η) * d1K ^ 2 +
        deriv gueEdgeCut (smoothedCount A E₁ E₂ η) * d2K := by
    have h := (hF_form 0 1).2; rw [h01_mat] at h; simpa [swapCoeff02_def] using h
  have hc11 : swapCoeff11 A E₁ E₂ η a b =
      2 * iteratedDeriv 2 gueEdgeCut (smoothedCount A E₁ E₂ η) * d1S * d1K +
        deriv gueEdgeCut (smoothedCount A E₁ E₂ η) * d2SK := by
    have h := (hF_form 1 1).2
    rw [swapCoeff11_def, h, hc20, hc02]; ring
  refine ⟨?_, ?_⟩
  · rw [(hF_form u v).1, hc10, hc01]; ring
  · rw [(hF_form u v).2, hc20, hc02, hc11]; ring

/-- Bounds `|swapCoeff20| ≤ 2048 * edgeCutoffDerivMax * β` and
`|swapCoeff02| ≤ 2048 * edgeCutoffDerivMax * β`. -/
theorem abs_swapCoeff20_and_02_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {a b : n} (hab : a ≠ b) (E₁ E₂ : ℝ)
    {η : ℝ} (hη : η ≠ 0) {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hG0_norm : ∀ E ∈ ({E₁, E₂} : Finset ℝ),
      ∀ i ∈ ({a, b} : Finset n), ∀ j ∈ ({a, b} : Finset n),
        ‖(A - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ i j‖ ≤ 2)
    (hG0_im : ∀ E ∈ ({E₁, E₂} : Finset ℝ),
      ∀ i ∈ ({a, b} : Finset n),
        |((A - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).im| ≤ β)
    (hG0_off : ∀ E ∈ ({E₁, E₂} : Finset ℝ),
      ∀ i ∈ ({a, b} : Finset n), ∀ j ∈ ({a, b} : Finset n), i ≠ j →
        ‖(A - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ i j‖ ≤ β) :
    |swapCoeff20 A E₁ E₂ η a b| ≤ 2048 * edgeCutoffDerivMax * β ∧
    |swapCoeff02 A E₁ E₂ η a b| ≤ 2048 * edgeCutoffDerivMax * β := by
  have h0 (B : Matrix n n ℂ) (E : ℝ) : Matrix.perturbedResolvent A B ((E : ℂ) + (η : ℂ) * I) 0 =
      (A - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ := by simp [Matrix.perturbedResolvent_def]
  refine ⟨?_, ?_⟩
  · rw [swapCoeff20_def]
    exact (abs_iteratedDeriv_edgeCutoff_smoothedCount_le hA (Matrix.isHermitian_symmElementary a b)
      a b (symmElementary_supp_and_norm a b).1 (symmElementary_supp_and_norm a b).2 E₁ E₂ hη hβ hβ1
      (fun E hE ↦ by simpa [h0] using hG0_norm E hE)
      (fun E hE ↦ by simpa [h0] using hG0_im E hE)
      (fun E hE ↦ by simpa [h0] using hG0_off E hE) (by norm_num : |(0 : ℝ)| ≤ 1 / 16)).2.1
  · rw [swapCoeff02_def]
    exact (abs_iteratedDeriv_edgeCutoff_smoothedCount_le hA
      (Matrix.isHermitian_skewHermitianElementary a b) a b
      (skewHermitianElementary_supp_and_norm hab).1 (skewHermitianElementary_supp_and_norm hab).2
      E₁ E₂ hη hβ hβ1
      (fun E hE ↦ by simpa [h0] using hG0_norm E hE)
      (fun E hE ↦ by simpa [h0] using hG0_im E hE)
      (fun E hE ↦ by simpa [h0] using hG0_off E hE) (by norm_num : |(0 : ℝ)| ≤ 1 / 16)).2.1

/-- Order-3 bivariate Taylor remainder bound for `complexElementary a b s t` (`a ≠ b`). -/
theorem abs_taylor3_complexElementary_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {a b : n} (hab : a ≠ b) (E₁ E₂ : ℝ)
    {η : ℝ} (hη : η ≠ 0) {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hG0_norm : ∀ E ∈ ({E₁, E₂} : Finset ℝ),
      ∀ i ∈ ({a, b} : Finset n), ∀ j ∈ ({a, b} : Finset n),
        ‖(A - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ i j‖ ≤ 2)
    (hG0_im : ∀ E ∈ ({E₁, E₂} : Finset ℝ),
      ∀ i ∈ ({a, b} : Finset n),
        |((A - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).im| ≤ β)
    (hG0_off : ∀ E ∈ ({E₁, E₂} : Finset ℝ),
      ∀ i ∈ ({a, b} : Finset n), ∀ j ∈ ({a, b} : Finset n), i ≠ j →
        ‖(A - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ i j‖ ≤ β)
    {s t : ℝ} (hst : Real.sqrt (s ^ 2 + t ^ 2) ≤ 1 / 16) :
    |gueEdgeCut (smoothedCount (A + complexElementary a b s t) E₁ E₂ η) -
      (gueEdgeCut (smoothedCount A E₁ E₂ η) +
        swapCoeff10 A E₁ E₂ η a b * s + swapCoeff01 A E₁ E₂ η a b * t +
        swapCoeff20 A E₁ E₂ η a b * s ^ 2 / 2 + swapCoeff02 A E₁ E₂ η a b * t ^ 2 / 2 +
        swapCoeff11 A E₁ E₂ η a b * (s * t) / 2)| ≤
      40000000 * edgeCutoffDerivMax * β * Real.sqrt (s ^ 2 + t ^ 2) ^ 3 := by
  set r : ℝ := Real.sqrt (s ^ 2 + t ^ 2)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hMpos : 0 ≤ edgeCutoffDerivMax := edgeCutoffDerivMax_pos.le
  by_cases hr0 : r = 0
  · have hsq0 : s ^ 2 + t ^ 2 = 0 := by
      nlinarith [Real.sq_sqrt (add_nonneg (sq_nonneg s) (sq_nonneg t))]
    have hs0 : s = 0 := by nlinarith [sq_nonneg s, sq_nonneg t]
    have ht0 : t = 0 := by nlinarith [sq_nonneg s, sq_nonneg t]
    subst hs0; subst ht0; simp [hr0]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr0)
    set u : ℝ := s / r
    set v : ℝ := t / r
    have huv : u ^ 2 + v ^ 2 = 1 := by
      dsimp only [u, v]
      rw [div_pow, div_pow, ← add_div, Real.sq_sqrt (add_nonneg (sq_nonneg s) (sq_nonneg t))]
      exact div_self (by nlinarith [hr_pos, Real.sq_sqrt (add_nonneg (sq_nonneg s) (sq_nonneg t))])
    have hru : r * u = s := mul_div_cancel₀ s hr_pos.ne'
    have hrv : r * v = t := mul_div_cancel₀ t hr_pos.ne'
    set B := complexElementary a b u v
    obtain ⟨hB, hBsupp, hBnorm⟩ := complexElementary_unit_props hab huv
    have hrB : r • B = complexElementary a b s t := by rw [smul_complexElementary, hru, hrv]
    have h0 (E : ℝ) : Matrix.perturbedResolvent A B ((E : ℂ) + (η : ℂ) * I) 0 =
        (A - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ := by simp [Matrix.perturbedResolvent_def]
    set F := fun x : ℝ ↦ gueEdgeCut (smoothedCount (A + x • B) E₁ E₂ η)
    have ht4 := abs_edgeCutoff_smoothedCount_taylor4_le hA hB a b hBsupp hBnorm E₁ E₂ hη hβ hβ1
      (fun E hE ↦ by simpa [h0] using hG0_norm E hE)
      (fun E hE ↦ by simpa [h0] using hG0_im E hE)
      (fun E hE ↦ by simpa [h0] using hG0_off E hE) (by rwa [abs_of_nonneg hr_nn])
    have hd3 := (abs_iteratedDeriv_edgeCutoff_smoothedCount_le hA hB a b hBsupp hBnorm E₁ E₂ hη hβ
      hβ1 (fun E hE ↦ by simpa [h0] using hG0_norm E hE)
      (fun E hE ↦ by simpa [h0] using hG0_im E hE)
      (fun E hE ↦ by simpa [h0] using hG0_off E hE) (by norm_num : |(0 : ℝ)| ≤ 1 / 16)).2.2.1
    have hd12 := deriv_and_secondDeriv_complexElementary_eq hA hab E₁ E₂ hη u v
    have hpoly : F 0 + deriv F 0 * r + iteratedDeriv 2 F 0 * r ^ 2 / 2 =
        gueEdgeCut (smoothedCount A E₁ E₂ η) +
          swapCoeff10 A E₁ E₂ η a b * s + swapCoeff01 A E₁ E₂ η a b * t +
          swapCoeff20 A E₁ E₂ η a b * s ^ 2 / 2 + swapCoeff02 A E₁ E₂ η a b * t ^ 2 / 2 +
          swapCoeff11 A E₁ E₂ η a b * (s * t) / 2 := by
      have hF0 : F 0 = gueEdgeCut (smoothedCount A E₁ E₂ η) := by simp [F]
      rw [hF0, hd12.1, hd12.2, ← hru, ← hrv]; ring
    have hFr : F r = gueEdgeCut (smoothedCount (A + complexElementary a b s t) E₁ E₂ η) := by
      simp [F, hrB]
    rw [← hFr, ← hpoly]
    have hsp : F r - (F 0 + deriv F 0 * r + iteratedDeriv 2 F 0 * r ^ 2 / 2) =
        (F r - (F 0 + deriv F 0 * r + iteratedDeriv 2 F 0 * r ^ 2 / 2 +
          iteratedDeriv 3 F 0 * r ^ 3 / 6)) + iteratedDeriv 3 F 0 * r ^ 3 / 6 := by ring
    rw [hsp]
    have hcub : |iteratedDeriv 3 F 0 * r ^ 3 / 6| ≤
        (200000 / 6 : ℝ) * edgeCutoffDerivMax * β * r ^ 3 := by
      rw [abs_div, abs_mul, abs_pow, abs_of_nonneg hr_nn, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      have h1 := mul_le_mul_of_nonneg_right hd3 (pow_nonneg hr_nn 3)
      linarith
    have hr4 : r ^ 4 ≤ (1 / 16 : ℝ) * r ^ 3 := by rw [pow_succ]; nlinarith [pow_nonneg hr_nn 3]
    calc _ ≤ |F r - (F 0 + deriv F 0 * r + iteratedDeriv 2 F 0 * r ^ 2 / 2 +
                iteratedDeriv 3 F 0 * r ^ 3 / 6)| + |iteratedDeriv 3 F 0 * r ^ 3 / 6| :=
            abs_add_le _ _
      _ ≤ 500000000 * edgeCutoffDerivMax * β * r ^ 4 +
            (200000 / 6 : ℝ) * edgeCutoffDerivMax * β * r ^ 3 := add_le_add ht4 hcub
      _ ≤ 500000000 * edgeCutoffDerivMax * β * ((1 / 16 : ℝ) * r ^ 3) +
            (200000 / 6 : ℝ) * edgeCutoffDerivMax * β * r ^ 3 :=
            add_le_add (mul_le_mul_of_nonneg_left hr4 (by positivity)) le_rfl
      _ ≤ 40000000 * edgeCutoffDerivMax * β * r ^ 3 := by
            have : 0 ≤ edgeCutoffDerivMax * β * r ^ 3 := by positivity
            nlinarith

private lemma norm_trace_cube_complexElementary_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {a b : n} (hab : a ≠ b) (E : ℝ)
    {η : ℝ} (hη : 0 < η) {β : ℝ} (hβ : 0 ≤ β) (hβ16 : β ≤ 1 / 16)
    (d : n → ℂ) (hd_r : (d a).re ≤ -(3 / 4 : ℝ) ∧ (d b).re ≤ -(3 / 4 : ℝ))
    (hd_n : ‖d a‖ ≤ 3 / 2 ∧ ‖d b‖ ≤ 3 / 2)
    (hGd : ‖(A - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ a a - d a‖ ≤ β ∧
      ‖(A - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ b b - d b‖ ≤ β)
    (hGo : ‖(A - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ a b‖ ≤ β ∧
      ‖(A - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ b a‖ ≤ β)
    {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1) :
    let z : ℂ := (E : ℂ) + (η : ℂ) * I
    let G := (A - z • 1)⁻¹
    let w : ℂ := (u : ℂ) + (v : ℂ) * I
    let w' : ℂ := (u : ℂ) - (v : ℂ) * I
    ‖((complexElementary a b u v * G) ^ 3).trace -
      3 * (d a * d b) ^ 2 * (w * swapQuad A z b a + w' * swapQuad A z a b)‖ ≤
      770 * β ^ 2 + 36 * ‖A a b‖ := by
  intro z G w w'
  have hz : z.im ≠ 0 := by simp [z, hη.ne']
  have hw_norm : ‖w‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg w), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [w, ← sq, huv]
  have hw'_norm : ‖w'‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg w'), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [w', ← sq, huv]
  have hww' : w * w' = 1 := by
    dsimp only [w, w']
    have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
    have : ((u : ℂ) + (v : ℂ) * I) * ((u : ℂ) - (v : ℂ) * I) = ((u ^ 2 + v ^ 2 : ℝ) : ℂ) := by
      push_cast; linear_combination -((v : ℂ) ^ 2) * hI2
    rw [this, huv, Complex.ofReal_one]
  have hGaa_n : ‖G a a‖ ≤ 2 := by have := norm_sub_norm_le (G a a) (d a); linarith [hGd.1, hd_n.1]
  have hGbb_n : ‖G b b‖ ≤ 2 := by have := norm_sub_norm_le (G b b) (d b); linarith [hGd.2, hd_n.2]
  have hda_ge : (3 / 4 : ℝ) ≤ ‖d a‖ := by
    have : (3 / 4 : ℝ) ≤ |(d a).re| := by rw [abs_of_neg (by linarith [hd_r.1])]; linarith
    exact this.trans (Complex.abs_re_le_norm _)
  have hdb_ge : (3 / 4 : ℝ) ≤ ‖d b‖ := by
    have : (3 / 4 : ℝ) ≤ |(d b).re| := by rw [abs_of_neg (by linarith [hd_r.2])]; linarith
    exact this.trans (Complex.abs_re_le_norm _)
  set D : ℂ := G a a * G b b - G b a * G a b
  have hprod_err72 : ‖G a a * G b b - d a * d b‖ ≤ (7 / 2 : ℝ) * β := by
    rw [show G a a * G b b - d a * d b = (G a a - d a) * G b b + d a * (G b b - d b) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h1 := mul_le_mul hGd.1 hGbb_n (norm_nonneg _) hβ
    have h2 := mul_le_mul hd_n.1 hGd.2 (norm_nonneg _) (by norm_num)
    linarith
  have hprod_err : ‖G a a * G b b - d a * d b‖ ≤ 4 * β := by linarith
  have hD_err : ‖D - d a * d b‖ ≤ 4 * β := by
    rw [show D - d a * d b = (G a a * G b b - d a * d b) - G b a * G a b by dsimp only [D]; ring]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have h1 := mul_le_mul hGo.2 hGo.1 (norm_nonneg _) hβ
    nlinarith
  have hD_ge : (1 / 4 : ℝ) ≤ ‖D‖ := by
    have hdad : (9 / 16 : ℝ) ≤ ‖d a * d b‖ := by rw [norm_mul]; nlinarith [hda_ge, hdb_ge]
    have hrev := norm_sub_norm_le (d a * d b) D
    rw [norm_sub_rev (d a * d b) D] at hrev
    linarith
  have hD_le : ‖D‖ ≤ 5 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h1 := mul_le_mul hGaa_n hGbb_n (norm_nonneg _) (by norm_num)
    have h2 := mul_le_mul hGo.2 hGo.1 (norm_nonneg _) hβ
    nlinarith
  have hdab_le : ‖d a * d b‖ ≤ 3 := by
    rw [norm_mul]
    exact (mul_le_mul hd_n.1 hd_n.2 (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hcoef_err : ‖G a a * G b b * D - (d a * d b) ^ 2‖ ≤ 32 * β := by
    rw [show G a a * G b b * D - (d a * d b) ^ 2 =
      (G a a * G b b - d a * d b) * D + (d a * d b) * (D - d a * d b) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h1 := mul_le_mul hprod_err hD_le (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul hdab_le hD_err (norm_nonneg _) (by norm_num)
    linarith
  have hc_le : ‖(d a * d b) ^ 2‖ ≤ 6 := by
    rw [norm_pow, norm_mul]
    have h1 : ‖d a‖ * ‖d b‖ ≤ 9 / 4 :=
      (mul_le_mul hd_n.1 hd_n.2 (norm_nonneg _) (by norm_num)).trans (by norm_num)
    exact (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h1 2).trans (by norm_num)
  have hfac_ab := resolvent_offdiag_eq_mul_swapQuad_sub hA hz hab
  have hfac_ba := resolvent_offdiag_eq_mul_swapQuad_sub hA hz hab.symm
  rw [show G b b * G a a - G a b * G b a = D by dsimp only [D]; ring] at hfac_ba
  have hq_ab_le : ‖swapQuad A z a b - A a b‖ ≤ 4 * β := by
    have hmul : (1 / 4 : ℝ) * ‖swapQuad A z a b - A a b‖ ≤ β :=
      (mul_le_mul_of_nonneg_right hD_ge (norm_nonneg _)).trans
        (by rw [← norm_mul, ← hfac_ab]; exact hGo.1)
    linarith
  have hq_ba_le : ‖swapQuad A z b a - A b a‖ ≤ 4 * β := by
    have hmul : (1 / 4 : ℝ) * ‖swapQuad A z b a - A b a‖ ≤ β :=
      (mul_le_mul_of_nonneg_right hD_ge (norm_nonneg _)).trans
        (by rw [← norm_mul, ← hfac_ba]; exact hGo.2)
    linarith
  have hAba_norm : ‖A b a‖ = ‖A a b‖ := by rw [← hA.apply b a, norm_star]
  have hterm (x y : n) (hfac : G x y = D * (swapQuad A z x y - A x y))
      (hq : ‖swapQuad A z x y - A x y‖ ≤ 4 * β) (hAx : ‖A x y‖ = ‖A a b‖) :
      ‖G a a * G b b * G x y - (d a * d b) ^ 2 * swapQuad A z x y‖ ≤
        128 * β ^ 2 + 6 * ‖A a b‖ := by
    have hsp : G a a * G b b * G x y - (d a * d b) ^ 2 * swapQuad A z x y =
        (G a a * G b b * D - (d a * d b) ^ 2) * (swapQuad A z x y - A x y) -
          (d a * d b) ^ 2 * A x y := by
      conv_lhs => rw [hfac]
      ring
    rw [hsp]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, hAx]
    have h1 := mul_le_mul hcoef_err hq (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right hc_le (norm_nonneg (A a b))
    linarith
  have hterm_ab := hterm a b hfac_ab hq_ab_le rfl
  have hterm_ba := hterm b a hfac_ba hq_ba_le hAba_norm
  have htr := (trace_complexElementary_mul_orders hab u v G).2.2
  rw [htr, hww', mul_one]
  have hsp : w ^ 3 * G b a ^ 3 + w' ^ 3 * G a b ^ 3 +
      3 * G a a * G b b * (w * G b a + w' * G a b) -
      3 * (d a * d b) ^ 2 * (w * swapQuad A z b a + w' * swapQuad A z a b) =
      w ^ 3 * G b a ^ 3 + w' ^ 3 * G a b ^ 3 +
      3 * w * (G a a * G b b * G b a - (d a * d b) ^ 2 * swapQuad A z b a) +
      3 * w' * (G a a * G b b * G a b - (d a * d b) ^ 2 * swapQuad A z a b) := by ring
  rw [hsp]
  have hcb1 : ‖w ^ 3 * G b a ^ 3‖ ≤ β ^ 2 := by
    rw [norm_mul, norm_pow, norm_pow, hw_norm, one_pow, one_mul]
    exact (pow_le_pow_left₀ (norm_nonneg _) hGo.2 3).trans (by nlinarith)
  have hcb2 : ‖w' ^ 3 * G a b ^ 3‖ ≤ β ^ 2 := by
    rw [norm_mul, norm_pow, norm_pow, hw'_norm, one_pow, one_mul]
    exact (pow_le_pow_left₀ (norm_nonneg _) hGo.1 3).trans (by nlinarith)
  have hm1 : ‖3 * w * (G a a * G b b * G b a - (d a * d b) ^ 2 * swapQuad A z b a)‖ ≤
      3 * (128 * β ^ 2 + 6 * ‖A a b‖) := by
    rw [norm_mul, norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num, hw_norm, mul_one]
    exact mul_le_mul_of_nonneg_left hterm_ba (by norm_num)
  have hm2 : ‖3 * w' * (G a a * G b b * G a b - (d a * d b) ^ 2 * swapQuad A z a b)‖ ≤
      3 * (128 * β ^ 2 + 6 * ‖A a b‖) := by
    rw [norm_mul, norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num, hw'_norm, mul_one]
    exact mul_le_mul_of_nonneg_left hterm_ab (by norm_num)
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  refine (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl).trans ?_
  linarith

private lemma abs_thirdDeriv_complexElementary_sub_leading_le {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℂ} (hA : A.IsHermitian) {a b : n} (hab : a ≠ b) (E₁ E₂ : ℝ)
    {η : ℝ} (hη : 0 < η) {β : ℝ} (hβ : 0 ≤ β) (hβ16 : β ≤ 1 / 16) (d₁ d₂ : n → ℂ)
    (hd_re : ∀ i ∈ ({a, b} : Finset n), (d₁ i).re ≤ -(3 / 4 : ℝ) ∧ (d₂ i).re ≤ -(3 / 4 : ℝ))
    (hd_norm : ∀ i ∈ ({a, b} : Finset n), ‖d₁ i‖ ≤ 3 / 2 ∧ ‖d₂ i‖ ≤ 3 / 2)
    (hG_diag : ∀ i ∈ ({a, b} : Finset n),
      ‖(A - ((E₁ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i - d₁ i‖ ≤ β ∧
      ‖(A - ((E₂ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i - d₂ i‖ ≤ β)
    (hG_im : ∀ E ∈ ({E₁, E₂} : Finset ℝ), ∀ i ∈ ({a, b} : Finset n),
      |((A - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).im| ≤ β)
    (hG_off : ∀ E ∈ ({E₁, E₂} : Finset ℝ),
      ‖(A - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ a b‖ ≤ β ∧
      ‖(A - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ b a‖ ≤ β)
    (hG0_norm : ∀ E ∈ ({E₁, E₂} : Finset ℝ),
      ∀ i ∈ ({a, b} : Finset n), ∀ j ∈ ({a, b} : Finset n),
        ‖(A - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ i j‖ ≤ 2)
    (hG0_off_all : ∀ E ∈ ({E₁, E₂} : Finset ℝ),
      ∀ i ∈ ({a, b} : Finset n), ∀ j ∈ ({a, b} : Finset n), i ≠ j →
        ‖(A - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ i j‖ ≤ β)
    {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1) :
    let w : ℂ := (u : ℂ) + (v : ℂ) * I
    let w' : ℂ := (u : ℂ) - (v : ℂ) * I
    let L₁ : ℂ := (d₁ a * d₁ b) ^ 2 *
      (w * swapQuad A ((E₁ : ℂ) + (η : ℂ) * I) b a + w' * swapQuad A ((E₁ : ℂ) + (η : ℂ) * I) a b)
    let L₂ : ℂ := (d₂ a * d₂ b) ^ 2 *
      (w * swapQuad A ((E₂ : ℂ) + (η : ℂ) * I) b a + w' * swapQuad A ((E₂ : ℂ) + (η : ℂ) * I) a b)
    |iteratedDeriv 3 (fun x : ℝ ↦
        gueEdgeCut (smoothedCount (A + x • complexElementary a b u v) E₁ E₂ η)) 0 -
      (-(6 / Real.pi) * deriv gueEdgeCut (smoothedCount (twoMinor A a b) E₁ E₂ η) *
        (L₂.im - L₁.im))| ≤
      240000 * edgeCutoffDerivMax * β ^ 2 + 72 * edgeCutoffDerivMax * ‖A a b‖ := by
  intro w w' L₁ L₂
  set B := complexElementary a b u v
  obtain ⟨hB, hBsupp, hBnorm⟩ := complexElementary_unit_props hab huv
  have h0 (E : ℝ) : Matrix.perturbedResolvent A B ((E : ℂ) + (η : ℂ) * I) 0 =
      (A - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ := by simp [Matrix.perturbedResolvent_def]
  have hMpos : 0 ≤ edgeCutoffDerivMax := edgeCutoffDerivMax_pos.le
  set g := fun x : ℝ ↦ smoothedCount (A + x • B) E₁ E₂ η
  have hg_cd : ContDiff ℝ ∞ g := contDiff_smoothedCount_perturbed hA hB E₁ E₂ hη.ne'
  have hfb3 := (faaDiBruno_four contDiff_gueEdgeCut hg_cd 0).2.2.1
  have hg_bd (k : ℕ) :
      |iteratedDeriv (k + 1) g 0| ≤ (k.factorial : ℝ) * (k + 1) * 16 ^ (k + 1) * β := by
    rw [iteratedDeriv_smoothedCount_perturbed hA hB E₁ E₂ hη.ne' k 0, abs_mul]
    have hcoef : |(-1 : ℝ) ^ (k + 1) * (k.factorial : ℝ) / Real.pi| ≤ (k.factorial : ℝ) / 2 := by
      rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos Real.pi_pos]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) zero_lt_two Real.two_le_pi
    have hbE (E : ℝ) (hE : E ∈ ({E₁, E₂} : Finset ℝ)) :
        |((B * Matrix.perturbedResolvent A B ((E : ℂ) + (η : ℂ) * I) 0) ^ (k + 1)).trace.im| ≤
          (k + 1 : ℝ) * 16 ^ (k + 1) * β :=
      abs_im_trace_pow_elementary_perturbed_le hA hB a b hBsupp hBnorm (by simp [hη.ne']) hβ
        (by simpa [h0] using hG0_norm E hE) (by simpa [h0] using hG_im E hE)
        (by simpa [h0] using hG0_off_all E hE) (by norm_num : |(0 : ℝ)| ≤ 1 / 16) k
    have hdiff :
        |((B * Matrix.perturbedResolvent A B ((E₂ : ℂ) + (η : ℂ) * I) 0) ^ (k + 1)).trace.im -
        ((B * Matrix.perturbedResolvent A B ((E₁ : ℂ) + (η : ℂ) * I) 0) ^ (k + 1)).trace.im| ≤
        2 * ((k + 1 : ℝ) * 16 ^ (k + 1) * β) :=
      (abs_sub _ _).trans (by linarith [hbE E₂ (by simp), hbE E₁ (by simp)])
    calc _ ≤ ((k.factorial : ℝ) / 2) * (2 * ((k + 1 : ℝ) * 16 ^ (k + 1) * β)) :=
          mul_le_mul hcoef hdiff (abs_nonneg _) (by positivity)
      _ = (k.factorial : ℝ) * (k + 1) * 16 ^ (k + 1) * β := by ring
  have hg1 : |deriv g 0| ≤ 16 * β := by
    have h := hg_bd 0; rw [iteratedDeriv_one] at h; norm_num at h; exact h
  have hg2 : |iteratedDeriv 2 g 0| ≤ 512 * β := by
    have h := hg_bd 1; norm_num [Nat.factorial] at h; exact h
  have hg3 : |iteratedDeriv 3 g 0| ≤ 24576 * β := by
    have h := hg_bd 2; norm_num [Nat.factorial] at h; exact h
  have hsc_diff : |smoothedCount A E₁ E₂ η - smoothedCount (twoMinor A a b) E₁ E₂ η| ≤ 6 * β := by
    have hG_re : ∀ E ∈ ({E₁, E₂} : Finset ℝ), ∀ i ∈ ({a, b} : Finset n),
        ((A - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).re ≤ -(11 / 16 : ℝ) := by
      intro E hE i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hE
      rcases hE with rfl | rfl
      · have h := (abs_le.mp ((Complex.abs_re_le_norm _).trans (hG_diag i hi).1)).2
        simp only [Complex.sub_re] at h; linarith [(hd_re i hi).1]
      · have h := (abs_le.mp ((Complex.abs_re_le_norm _).trans (hG_diag i hi).2)).2
        simp only [Complex.sub_re] at h; linarith [(hd_re i hi).2]
    have hbd := abs_smoothedCount_sub_twoMinor_le_of_re_le hA hab E₁ E₂ hη hβ
      (by linarith : β < (11 / 16 : ℝ)) hG_re
      (fun E hE i hi ↦ (le_abs_self _).trans (hG_im E hE i hi)) hG_off
    have h2pi : 2 * β / Real.pi ≤ β := by
      have h1 : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr Real.two_le_pi
      calc 2 * β / Real.pi = (2 / Real.pi) * β := by ring
        _ ≤ 1 * β := mul_le_mul_of_nonneg_right h1 hβ
        _ = β := one_mul β
    have hinv_le : (11 / 16 : ℝ)⁻¹ + (11 / 16 - β)⁻¹ ≤ 6 := by
      have h1 : (11 / 16 - β)⁻¹ ≤ (10 / 16 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      norm_num at h1 ⊢; linarith
    have hinv_nn : 0 ≤ (11 / 16 : ℝ)⁻¹ + (11 / 16 - β)⁻¹ :=
      add_nonneg (by norm_num) (inv_nonneg.mpr (by linarith))
    calc _ ≤ (2 * β / Real.pi) * ((11 / 16 : ℝ)⁻¹ + (11 / 16 - β)⁻¹) := hbd
      _ ≤ β * 6 := mul_le_mul h2pi hinv_le hinv_nn hβ
      _ = 6 * β := by ring
  have hφ'_diff : |deriv gueEdgeCut (smoothedCount A E₁ E₂ η) -
      deriv gueEdgeCut (smoothedCount (twoMinor A a b) E₁ E₂ η)| ≤
      6 * edgeCutoffDerivMax * β := by
    have hhd (x : ℝ) : HasDerivAt (deriv gueEdgeCut) (iteratedDeriv 2 gueEdgeCut x) x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have h1 : ContDiffAt ℝ 1 (deriv gueEdgeCut) x := by
        have heq : deriv gueEdgeCut = fun y ↦ (fderiv ℝ gueEdgeCut y) 1 := funext fun _ ↦ rfl
        rw [heq]
        exact ((contDiff_gueEdgeCut.contDiffAt.of_le
          (show (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).fderiv_right
          (m := 1) (by norm_num)).clm_apply contDiffAt_const
      exact (h1.differentiableAt one_ne_zero).hasDerivAt
    have hbd := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ ↦ (hhd x).hasDerivWithinAt)
      (fun x _ ↦ by simpa [Real.norm_eq_abs] using (abs_iteratedDeriv_edgeCutoff_le x).2.1)
      (Set.mem_univ (smoothedCount (twoMinor A a b) E₁ E₂ η))
      (Set.mem_univ (smoothedCount A E₁ E₂ η))
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hbd
    exact hbd.trans ((mul_le_mul_of_nonneg_left hsc_diff hMpos).trans_eq (by ring))
  have htr1_e := norm_trace_cube_complexElementary_sub_le hA hab E₁ hη hβ hβ16 d₁
    ⟨(hd_re a (by simp)).1, (hd_re b (by simp)).1⟩
    ⟨(hd_norm a (by simp)).1, (hd_norm b (by simp)).1⟩
    ⟨(hG_diag a (by simp)).1, (hG_diag b (by simp)).1⟩ (hG_off E₁ (by simp)) huv
  have htr2_e := norm_trace_cube_complexElementary_sub_le hA hab E₂ hη hβ hβ16 d₂
    ⟨(hd_re a (by simp)).2, (hd_re b (by simp)).2⟩
    ⟨(hd_norm a (by simp)).2, (hd_norm b (by simp)).2⟩
    ⟨(hG_diag a (by simp)).2, (hG_diag b (by simp)).2⟩ (hG_off E₂ (by simp)) huv
  have hg3_diff : |iteratedDeriv 3 g 0 - (-(6 / Real.pi) * (L₂.im - L₁.im))| ≤
      1540 * β ^ 2 + 72 * ‖A a b‖ := by
    rw [iteratedDeriv_smoothedCount_perturbed hA hB E₁ E₂ hη.ne' 2 0, h0 E₂, h0 E₁]
    set T₂ := ((B * (A - ((E₂ : ℂ) + (η : ℂ) * I) • 1)⁻¹) ^ 3).trace
    set T₁ := ((B * (A - ((E₁ : ℂ) + (η : ℂ) * I) • 1)⁻¹) ^ 3).trace
    have hsp : (-1 : ℝ) ^ (2 + 1) * ((2 : ℕ).factorial : ℝ) / Real.pi * (T₂.im - T₁.im) -
        -(6 / Real.pi) * (L₂.im - L₁.im) =
        -(2 / Real.pi) * ((T₂ - 3 * L₂).im - (T₁ - 3 * L₁).im) := by
      simp only [Nat.factorial, Complex.sub_im, show ∀ z : ℂ, (3 * z).im = 3 * z.im from
        fun z ↦ by simp]; norm_num; ring
    rw [hsp, abs_mul, abs_neg, abs_of_pos (div_pos zero_lt_two Real.pi_pos)]
    have h2pi : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr Real.two_le_pi
    have hi2 : |(T₂ - 3 * L₂).im| ≤ 770 * β ^ 2 + 36 * ‖A a b‖ := by
      simpa only [L₂, B, mul_assoc] using (Complex.abs_im_le_norm _).trans htr2_e
    have hi1 : |(T₁ - 3 * L₁).im| ≤ 770 * β ^ 2 + 36 * ‖A a b‖ := by
      simpa only [L₁, B, mul_assoc] using (Complex.abs_im_le_norm _).trans htr1_e
    calc (2 / Real.pi) * |(T₂ - 3 * L₂).im - (T₁ - 3 * L₁).im|
        ≤ 1 * ((770 * β ^ 2 + 36 * ‖A a b‖) + (770 * β ^ 2 + 36 * ‖A a b‖)) :=
          mul_le_mul h2pi ((abs_sub _ _).trans (add_le_add hi2 hi1)) (abs_nonneg _) zero_le_one
      _ = 1540 * β ^ 2 + 72 * ‖A a b‖ := by ring
  have hg0 : g 0 = smoothedCount A E₁ E₂ η := by simp [g]
  have ⟨_, hφ2, hφ3, _⟩ := abs_iteratedDeriv_edgeCutoff_le (g 0)
  have hφ1m := (abs_iteratedDeriv_edgeCutoff_le (smoothedCount (twoMinor A a b) E₁ E₂ η)).1
  have hsp_all : iteratedDeriv 3 (fun x ↦ gueEdgeCut (g x)) 0 - (-(6 / Real.pi) *
        deriv gueEdgeCut (smoothedCount (twoMinor A a b) E₁ E₂ η) * (L₂.im - L₁.im)) =
      iteratedDeriv 3 gueEdgeCut (g 0) * deriv g 0 ^ 3 +
        3 * iteratedDeriv 2 gueEdgeCut (g 0) * deriv g 0 * iteratedDeriv 2 g 0 +
        (deriv gueEdgeCut (g 0) - deriv gueEdgeCut (smoothedCount (twoMinor A a b) E₁ E₂ η)) *
          iteratedDeriv 3 g 0 +
        deriv gueEdgeCut (smoothedCount (twoMinor A a b) E₁ E₂ η) *
          (iteratedDeriv 3 g 0 - (-(6 / Real.pi) * (L₂.im - L₁.im))) := by
    rw [hfb3]; ring
  change |iteratedDeriv 3 (fun x ↦ gueEdgeCut (g x)) 0 - _| ≤ _
  rw [hsp_all]
  have ht1 : |iteratedDeriv 3 gueEdgeCut (g 0) * deriv g 0 ^ 3| ≤
      4096 * edgeCutoffDerivMax * β ^ 2 := by
    rw [abs_mul, abs_pow]
    have hcb : |deriv g 0| ^ 3 ≤ 4096 * β ^ 2 :=
      (pow_le_pow_left₀ (abs_nonneg _) hg1 3).trans (by nlinarith)
    exact (mul_le_mul hφ3 hcb (pow_nonneg (abs_nonneg _) 3) hMpos).trans_eq (by ring)
  have ht2 : |3 * iteratedDeriv 2 gueEdgeCut (g 0) * deriv g 0 * iteratedDeriv 2 g 0| ≤
      24576 * edgeCutoffDerivMax * β ^ 2 := by
    rw [show 3 * iteratedDeriv 2 gueEdgeCut (g 0) * deriv g 0 * iteratedDeriv 2 g 0 =
      3 * (iteratedDeriv 2 gueEdgeCut (g 0) * (deriv g 0 * iteratedDeriv 2 g 0)) by ring,
      abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have h12 : |deriv g 0| * |iteratedDeriv 2 g 0| ≤ 8192 * β ^ 2 :=
      (mul_le_mul hg1 hg2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have h := mul_le_mul hφ2 h12 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hMpos
    linarith
  have ht3 : |(deriv gueEdgeCut (g 0) -
      deriv gueEdgeCut (smoothedCount (twoMinor A a b) E₁ E₂ η)) * iteratedDeriv 3 g 0| ≤
      147456 * edgeCutoffDerivMax * β ^ 2 := by
    rw [abs_mul, hg0]
    exact (mul_le_mul hφ'_diff hg3 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have ht4' : |deriv gueEdgeCut (smoothedCount (twoMinor A a b) E₁ E₂ η) *
      (iteratedDeriv 3 g 0 - (-(6 / Real.pi) * (L₂.im - L₁.im)))| ≤
      1540 * edgeCutoffDerivMax * β ^ 2 + 72 * edgeCutoffDerivMax * ‖A a b‖ := by
    rw [abs_mul]; exact (mul_le_mul hφ1m hg3_diff (abs_nonneg _) hMpos).trans_eq (by ring)
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  refine (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl).trans ?_
  linarith [mul_nonneg hMpos (sq_nonneg β)]

/-- Decoupled order-4 bivariate Taylor expansion for `complexElementary a b s t` (`a ≠ b`) around
arbitrary deterministic targets `d₁, d₂` with `re ≤ -(3 / 4)` and `‖·‖ ≤ 3 / 2`, allowing nonzero
`A a b`. -/
theorem abs_taylor4_complexElementary_sub_leading_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {a b : n} (hab : a ≠ b) (E₁ E₂ : ℝ)
    {η : ℝ} (hη : 0 < η) {β : ℝ} (hβ : 0 ≤ β) (hβ16 : β ≤ 1 / 16)
    (d₁ d₂ : n → ℂ)
    (hd_re : ∀ i ∈ ({a, b} : Finset n), (d₁ i).re ≤ -(3 / 4 : ℝ) ∧ (d₂ i).re ≤ -(3 / 4 : ℝ))
    (hd_norm : ∀ i ∈ ({a, b} : Finset n), ‖d₁ i‖ ≤ 3 / 2 ∧ ‖d₂ i‖ ≤ 3 / 2)
    (hG_diag : ∀ i ∈ ({a, b} : Finset n),
      ‖(A - ((E₁ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i - d₁ i‖ ≤ β ∧
      ‖(A - ((E₂ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i - d₂ i‖ ≤ β)
    (hG_im : ∀ E ∈ ({E₁, E₂} : Finset ℝ), ∀ i ∈ ({a, b} : Finset n),
      |((A - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).im| ≤ β)
    (hG_off : ∀ E ∈ ({E₁, E₂} : Finset ℝ),
      ‖(A - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ a b‖ ≤ β ∧
      ‖(A - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ b a‖ ≤ β)
    {s t : ℝ} (hst : Real.sqrt (s ^ 2 + t ^ 2) ≤ 1 / 16) :
    let c₁ : ℂ := (d₁ a * d₁ b) ^ 2
    let c₂ : ℂ := (d₂ a * d₂ b) ^ 2
    |gueEdgeCut (smoothedCount (A + complexElementary a b s t) E₁ E₂ η) -
      (gueEdgeCut (smoothedCount A E₁ E₂ η) +
        swapCoeff10 A E₁ E₂ η a b * s + swapCoeff01 A E₁ E₂ η a b * t +
        swapCoeff20 A E₁ E₂ η a b * s ^ 2 / 2 + swapCoeff02 A E₁ E₂ η a b * t ^ 2 / 2 +
        swapCoeff11 A E₁ E₂ η a b * (s * t) / 2 +
        (s ^ 2 + t ^ 2) * s * swapLeadRe A E₁ E₂ η a b c₁ c₂ +
        (s ^ 2 + t ^ 2) * t * swapLeadIm A E₁ E₂ η a b c₁ c₂)| ≤
      (40000 * edgeCutoffDerivMax * β ^ 2 + 12 * edgeCutoffDerivMax * ‖A a b‖) *
        Real.sqrt (s ^ 2 + t ^ 2) ^ 3 +
      500000000 * edgeCutoffDerivMax * β * (s ^ 2 + t ^ 2) ^ 2 := by
  intro c₁ c₂
  set r : ℝ := Real.sqrt (s ^ 2 + t ^ 2)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  by_cases hr0 : r = 0
  · have hsq0 : s ^ 2 + t ^ 2 = 0 := by
      nlinarith [Real.sq_sqrt (add_nonneg (sq_nonneg s) (sq_nonneg t))]
    have hs0 : s = 0 := by nlinarith [sq_nonneg s, sq_nonneg t]
    have ht0 : t = 0 := by nlinarith [sq_nonneg s, sq_nonneg t]
    subst hs0; subst ht0; simp [hr0]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr0)
    set u : ℝ := s / r
    set v : ℝ := t / r
    have hr_sq : r ^ 2 = s ^ 2 + t ^ 2 := Real.sq_sqrt (add_nonneg (sq_nonneg s) (sq_nonneg t))
    have huv : u ^ 2 + v ^ 2 = 1 := by
      dsimp only [u, v]; rw [div_pow, div_pow, ← add_div, hr_sq]
      exact div_self (by nlinarith [hr_pos, hr_sq])
    have hru : r * u = s := mul_div_cancel₀ s hr_pos.ne'
    have hrv : r * v = t := mul_div_cancel₀ t hr_pos.ne'
    set B := complexElementary a b u v
    obtain ⟨hB, hBsupp, hBnorm⟩ := complexElementary_unit_props hab huv
    have hrB : r • B = complexElementary a b s t := by rw [smul_complexElementary, hru, hrv]
    have hG0_off_all : ∀ E ∈ ({E₁, E₂} : Finset ℝ),
        ∀ i ∈ ({a, b} : Finset n), ∀ j ∈ ({a, b} : Finset n), i ≠ j →
          ‖(A - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ i j‖ ≤ β := by
      intro E hE i hi j hj hij
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact absurd rfl hij
      · exact (hG_off E hE).1
      · exact (hG_off E hE).2
      · exact absurd rfl hij
    have hG0_norm : ∀ E ∈ ({E₁, E₂} : Finset ℝ),
        ∀ i ∈ ({a, b} : Finset n), ∀ j ∈ ({a, b} : Finset n),
          ‖(A - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ i j‖ ≤ 2 := by
      intro E hE i hi j hj
      by_cases hij : i = j
      · subst hij
        simp only [Finset.mem_insert, Finset.mem_singleton] at hE
        rcases hE with hE1 | hE2
        · rw [hE1]
          have h1 := norm_sub_norm_le ((A - ((E₁ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i) (d₁ i)
          linarith [(hG_diag i hi).1, (hd_norm i hi).1]
        · rw [hE2]
          have h1 := norm_sub_norm_le ((A - ((E₂ : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i) (d₂ i)
          linarith [(hG_diag i hi).2, (hd_norm i hi).2]
      · exact (hG0_off_all E hE i hi j hj hij).trans (by linarith)
    have h0 (E : ℝ) : Matrix.perturbedResolvent A B ((E : ℂ) + (η : ℂ) * I) 0 =
        (A - ((E : ℂ) + (η : ℂ) * I) • 1)⁻¹ := by simp [Matrix.perturbedResolvent_def]
    set F := fun x : ℝ ↦ gueEdgeCut (smoothedCount (A + x • B) E₁ E₂ η)
    have ht4 := abs_edgeCutoff_smoothedCount_taylor4_le hA hB a b hBsupp hBnorm E₁ E₂ hη.ne'
      hβ (by linarith)
      (fun E hE ↦ by simpa [h0] using hG0_norm E hE)
      (fun E hE ↦ by simpa [h0] using hG_im E hE)
      (fun E hE ↦ by simpa [h0] using hG0_off_all E hE) (by rwa [abs_of_nonneg hr_nn])
    have hd12 := deriv_and_secondDeriv_complexElementary_eq hA hab E₁ E₂ hη.ne' u v
    have hF3_diff := abs_thirdDeriv_complexElementary_sub_leading_le hA hab E₁ E₂ hη hβ hβ16
      d₁ d₂ hd_re hd_norm hG_diag hG_im hG_off hG0_norm hG0_off_all huv
    set w : ℂ := (u : ℂ) + (v : ℂ) * I
    set w' : ℂ := (u : ℂ) - (v : ℂ) * I
    set L₁ : ℂ := c₁ * (w * swapQuad A ((E₁ : ℂ) + (η : ℂ) * I) b a +
      w' * swapQuad A ((E₁ : ℂ) + (η : ℂ) * I) a b)
    set L₂ : ℂ := c₂ * (w * swapQuad A ((E₂ : ℂ) + (η : ℂ) * I) b a +
      w' * swapQuad A ((E₂ : ℂ) + (η : ℂ) * I) a b)
    have hlead_eq : (-(6 / Real.pi) *
          deriv gueEdgeCut (smoothedCount (twoMinor A a b) E₁ E₂ η) * (L₂.im - L₁.im)) *
          r ^ 3 / 6 =
        (s ^ 2 + t ^ 2) * s * swapLeadRe A E₁ E₂ η a b c₁ c₂ +
          (s ^ 2 + t ^ 2) * t * swapLeadIm A E₁ E₂ η a b c₁ c₂ := by
      have hLim (c q₁ q₂ : ℂ) : (c * (w * q₁ + w' * q₂)).im =
          u * (c * (q₁ + q₂)).im + v * (c * I * (q₁ - q₂)).im := by
        have hsp : c * (w * q₁ + w' * q₂) =
            (u : ℂ) * (c * (q₁ + q₂)) + (v : ℂ) * (c * I * (q₁ - q₂)) := by
          dsimp only [w, w']; ring
        rw [hsp, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul]
      have hr3u : r ^ 3 * u = (s ^ 2 + t ^ 2) * s := by
        rw [show r ^ 3 * u = r ^ 2 * (r * u) by ring, hr_sq, hru]
      have hr3v : r ^ 3 * v = (s ^ 2 + t ^ 2) * t := by
        rw [show r ^ 3 * v = r ^ 2 * (r * v) by ring, hr_sq, hrv]
      rw [hLim c₂, hLim c₁, swapLeadRe_def, swapLeadIm_def, ← hr3u, ← hr3v]; ring
    have hpoly : F 0 + deriv F 0 * r + iteratedDeriv 2 F 0 * r ^ 2 / 2 =
        gueEdgeCut (smoothedCount A E₁ E₂ η) +
          swapCoeff10 A E₁ E₂ η a b * s + swapCoeff01 A E₁ E₂ η a b * t +
          swapCoeff20 A E₁ E₂ η a b * s ^ 2 / 2 + swapCoeff02 A E₁ E₂ η a b * t ^ 2 / 2 +
          swapCoeff11 A E₁ E₂ η a b * (s * t) / 2 := by
      have hF0 : F 0 = gueEdgeCut (smoothedCount A E₁ E₂ η) := by simp [F]
      rw [hF0, hd12.1, hd12.2, ← hru, ← hrv]; ring
    have hFr : F r = gueEdgeCut (smoothedCount (A + complexElementary a b s t) E₁ E₂ η) := by
      simp [F, hrB]
    have hr4_eq : r ^ 4 = (s ^ 2 + t ^ 2) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hr_sq]
    rw [← hFr, ← hr4_eq]
    have hsplit : F r - (gueEdgeCut (smoothedCount A E₁ E₂ η) +
          swapCoeff10 A E₁ E₂ η a b * s + swapCoeff01 A E₁ E₂ η a b * t +
          swapCoeff20 A E₁ E₂ η a b * s ^ 2 / 2 + swapCoeff02 A E₁ E₂ η a b * t ^ 2 / 2 +
          swapCoeff11 A E₁ E₂ η a b * (s * t) / 2 +
          (s ^ 2 + t ^ 2) * s * swapLeadRe A E₁ E₂ η a b c₁ c₂ +
          (s ^ 2 + t ^ 2) * t * swapLeadIm A E₁ E₂ η a b c₁ c₂) =
        (F r - (F 0 + deriv F 0 * r + iteratedDeriv 2 F 0 * r ^ 2 / 2 +
          iteratedDeriv 3 F 0 * r ^ 3 / 6)) +
        (iteratedDeriv 3 F 0 - (-(6 / Real.pi) *
          deriv gueEdgeCut (smoothedCount (twoMinor A a b) E₁ E₂ η) * (L₂.im - L₁.im))) *
          r ^ 3 / 6 := by
      linear_combination hpoly + hlead_eq
    rw [hsplit]
    have h3term : |(iteratedDeriv 3 F 0 - (-(6 / Real.pi) *
          deriv gueEdgeCut (smoothedCount (twoMinor A a b) E₁ E₂ η) * (L₂.im - L₁.im))) *
          r ^ 3 / 6| ≤
        (40000 * edgeCutoffDerivMax * β ^ 2 + 12 * edgeCutoffDerivMax * ‖A a b‖) * r ^ 3 := by
      rw [abs_div, abs_mul, abs_pow, abs_of_nonneg hr_nn, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      have h1 := mul_le_mul_of_nonneg_right hF3_diff (pow_nonneg hr_nn 3)
      linarith
    exact (abs_add_le _ _).trans (by linarith [ht4, h3term])

end

end PaperLib.Probability.RandomMatrix
