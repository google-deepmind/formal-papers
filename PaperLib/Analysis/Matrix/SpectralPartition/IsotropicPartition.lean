/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.SpectralPartition.Basic
public import PaperLib.Analysis.Matrix.SpectralPartition.MixedCharPoly

import PaperLib.Analysis.Matrix.SpectralPartition.BarrierBound
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Isotropic Spectral Partition: Marcus–Spielman–Srivastava Theorem 1.4 and Corollary 1.5

Applies the multivariate real-stability barrier method
(`MvPolynomial.IsRealAboveRoots.sub_pderiv_shift`) to `det(∑ z_i B_i)` (`Matrix.detSumPoly`),
proving Marcus–Spielman–Srivastava (2015) Theorem 1.4 and Corollary 1.5 for isotropic families of
rank-one outer products:

1. **Sum pencil and diagonal barrier specialization (`Matrix.detSumPoly`,
   `Matrix.mixedCharPoly_eval_eq_prodOneSubPDeriv`)**: links `(mixedCharPoly B).eval b` to
   `(prodOneSubPDeriv (finRange m) (detSumPoly m B)).eval (fun _ ↦ b)` when `∑ i, B i = 1`,
   establishes upper-half-plane stability of `detSumPoly m B`, and computes the diagonal barrier
   ratio `(B i).trace / t`.
2. **MSS Theorem 1.4 (`Matrix.exists_sumVecMulVec_le_one_add_sqrt_sq`)**: for independent rank-1
   random vectors `v i (x i)` whose expected outer products sum to `1` with per-step trace bound
   `≤ ε`, realizes a positive-probability selection `x` with outer-product sum `≤ (1 + √ε) ^ 2 • 1`.
3. **MSS Corollary 1.5 (`Matrix.exists_partition_sumVecMulVec_le_of_isotropic`,
   `Matrix.exists_bipartition_sumVecMulVec_le_of_isotropic`)**: embeds any isotropic family
   `sumVecMulVec v = 1` with `v i ⬝ᵥ v i ≤ α` into block-diagonal `r`-block space `Fin r × d`,
   yielding an `r`-way partition with each piece `≤ (1 / √r + √α) ^ 2 • 1`.
4. **Isotropic orthonormal witness (`Matrix.partition_isotropic_finTwo_witness`)**: verifies the
   theorem on the `2 × 2` standard basis (`α = 1`).

## Main declarations

* `Matrix.detSumPoly`, `Matrix.detSumPoly_def`, `Matrix.eval_detSumPoly`,
  `Matrix.mixedCharPoly_eval_eq_prodOneSubPDeriv`.
* `Matrix.exists_sumVecMulVec_le_one_add_sqrt_sq`,
  `Matrix.exists_partition_sumVecMulVec_le_of_isotropic`,
  `Matrix.exists_bipartition_sumVecMulVec_le_of_isotropic`.
* `Matrix.partition_isotropic_finTwo_witness`.
-/

public section

open scoped MatrixOrder Polynomial

namespace Matrix

/-! ### 1. Determinant Sum Pencil and Diagonal Barrier Specialization -/

section IsotropicBarrier

private lemma real_matrix_le_iff_dotProduct_mulVec {d : Type*} [Fintype d]
    {A B : Matrix d d ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    A ≤ B ↔ ∀ x : d → ℝ, x ⬝ᵥ A *ᵥ x ≤ x ⬝ᵥ B *ᵥ x := by
  rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, h⟩ x ↦ ?_, fun h ↦ ⟨hB.sub hA, fun x ↦ ?_⟩⟩
  · simpa only [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg] using h x
  · simpa only [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg] using h x

private lemma isHermitian_real_smul_one {d : Type*} [DecidableEq d] (r : ℝ) :
    (r • (1 : Matrix d d ℝ)).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, star_trivial, isHermitian_one.eq]

private lemma star_dotProduct_map_ofReal_im_eq_zero {d : Type*} [Fintype d]
    {M : Matrix d d ℝ} (hM : M.IsHermitian) (v : d → ℂ) :
    (star v ⬝ᵥ (M.map (algebraMap ℝ ℂ)) *ᵥ v).im = 0 := by
  have hconj : star (star v ⬝ᵥ (M.map (algebraMap ℝ ℂ)) *ᵥ v) =
      star v ⬝ᵥ (M.map (algebraMap ℝ ℂ)) *ᵥ v := by
    have hM_C : (M.map (algebraMap ℝ ℂ)).IsHermitian := by
      ext i j
      simp only [conjTranspose_apply, map_apply, Complex.coe_algebraMap, Complex.star_def,
        Complex.conj_ofReal]
      exact congrArg ((↑) : ℝ → ℂ) (by simpa using (congrFun (congrFun hM.eq j) i).symm)
    calc star (star v ⬝ᵥ (M.map (algebraMap ℝ ℂ)) *ᵥ v)
        = star ((M.map (algebraMap ℝ ℂ)) *ᵥ v) ⬝ᵥ v := by simp [dotProduct, mul_comm]
      _ = star v ⬝ᵥ (M.map (algebraMap ℝ ℂ))ᴴ *ᵥ v := by
          rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]
      _ = star v ⬝ᵥ (M.map (algebraMap ℝ ℂ)) *ᵥ v := by rw [hM_C.eq]
  exact Complex.conj_eq_iff_im.mp hconj

private lemma star_dotProduct_map_ofReal_re_nonneg {d : Type*} [Fintype d]
    {M : Matrix d d ℝ} (hM : M.PosSemidef) (v : d → ℂ) :
    0 ≤ (star v ⬝ᵥ (M.map (algebraMap ℝ ℂ)) *ᵥ v).re := by
  let x : d → ℝ := fun a ↦ (v a).re
  let y : d → ℝ := fun a ↦ (v a).im
  have hsplit : (star v ⬝ᵥ (M.map (algebraMap ℝ ℂ)) *ᵥ v).re =
      x ⬝ᵥ M *ᵥ x + y ⬝ᵥ M *ᵥ y := by
    calc (star v ⬝ᵥ (M.map (algebraMap ℝ ℂ)) *ᵥ v).re
        = ∑ a : d, (star (v a) * ∑ b : d, ((M a b : ℂ) * v b)).re := by
            simp only [dotProduct, mulVec, Matrix.map_apply, Complex.coe_algebraMap, Pi.star_apply,
              Complex.re_sum]
      _ = ∑ a : d, ∑ b : d, (star (v a) * ((M a b : ℂ) * v b)).re := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum, Complex.re_sum]
      _ = ∑ a : d, ∑ b : d, (x a * (M a b * x b) + y a * (M a b * y b)) := by
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
            simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, zero_mul, sub_zero, add_zero,
              x, y]
            ring
      _ = x ⬝ᵥ M *ᵥ x + y ⬝ᵥ M *ᵥ y := by
            simp only [Finset.sum_add_distrib, dotProduct, mulVec, Finset.mul_sum]
  rw [hsplit]
  exact add_nonneg (hM.dotProduct_mulVec_nonneg x) (hM.dotProduct_mulVec_nonneg y)

/-- Determinant sum polynomial `det(∑ i : Fin m, z_i • B_i)` in `MvPolynomial (Fin m) ℝ`. -/
noncomputable def detSumPoly {d : Type*} [Fintype d] [DecidableEq d]
    (m : ℕ) (B : Fin m → Matrix d d ℝ) : MvPolynomial (Fin m) ℝ :=
  (∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) ℝ) • (B i).map MvPolynomial.C).det

/-- Definitional expansion of `Matrix.detSumPoly`. -/
theorem detSumPoly_def {d : Type*} [Fintype d] [DecidableEq d]
    (m : ℕ) (B : Fin m → Matrix d d ℝ) :
    detSumPoly m B =
      (∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) ℝ) • (B i).map MvPolynomial.C).det :=
  by rw [detSumPoly]

@[simp]
theorem eval_detSumPoly {d : Type*} [Fintype d] [DecidableEq d]
    {m : ℕ} (B : Fin m → Matrix d d ℝ) (z : Fin m → ℝ) :
    (detSumPoly m B).eval z = (∑ i : Fin m, z i • B i).det := by
  rw [detSumPoly_def, RingHom.map_det]
  refine congrArg Matrix.det (Matrix.ext fun a b ↦ ?_)
  simp [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply]

private noncomputable def shiftSumHom (m : ℕ) :
    MvPolynomial (Fin m) ℝ →+* MvPolynomial (Option (Fin m)) ℝ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i ↦ MvPolynomial.X none + MvPolynomial.X (some i))

private lemma shiftSumHom_X {m : ℕ} (i : Fin m) :
    shiftSumHom m (MvPolynomial.X i) = MvPolynomial.X none + MvPolynomial.X (some i) :=
  MvPolynomial.eval₂Hom_X' _ _ i

private lemma shiftSumHom_C {m : ℕ} (r : ℝ) :
    shiftSumHom m (MvPolynomial.C r) = MvPolynomial.C r :=
  MvPolynomial.eval₂Hom_C _ _ r

private lemma pderiv_some_shiftSumHom {m : ℕ} (i : Fin m) (F : MvPolynomial (Fin m) ℝ) :
    MvPolynomial.pderiv (some i) (shiftSumHom m F) = shiftSumHom m (MvPolynomial.pderiv i F) := by
  induction F using MvPolynomial.induction_on with
  | C r => rw [shiftSumHom_C, MvPolynomial.pderiv_C, MvPolynomial.pderiv_C, map_zero]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f k hf =>
    rw [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hf,
      shiftSumHom_X]
    by_cases hki : k = i
    · subst hki
      have hne : (none : Option (Fin m)) ≠ some k := by simp
      simp [MvPolynomial.pderiv_X_of_ne hne]
    · have hne1 : (none : Option (Fin m)) ≠ some i := by simp
      have hne2 : some k ≠ some i := fun h ↦ hki (Option.some.inj h)
      simp [MvPolynomial.pderiv_X_of_ne hne1, MvPolynomial.pderiv_X_of_ne hne2,
        MvPolynomial.pderiv_X_of_ne hki]

private lemma prodOneSubPDeriv_shiftSumHom {m : ℕ} (l : List (Fin m))
    (F : MvPolynomial (Fin m) ℝ) :
    MvPolynomial.prodOneSubPDeriv (l.map some) (shiftSumHom m F) =
      shiftSumHom m (MvPolynomial.prodOneSubPDeriv l F) := by
  induction l with
  | nil => simp [MvPolynomial.prodOneSubPDeriv_nil]
  | cons i t ih =>
    simp only [List.map_cons, MvPolynomial.prodOneSubPDeriv_cons, ih, map_sub,
      pderiv_some_shiftSumHom]

private lemma shiftSumHom_detSumPoly {d : Type*} [Fintype d] [DecidableEq d]
    {m : ℕ} {B : Fin m → Matrix d d ℝ} (hsum : ∑ i : Fin m, B i = 1) :
    shiftSumHom m (detSumPoly m B) = detPencilPoly m 0 B := by
  rw [detSumPoly_def, detPencilPoly_def, RingHom.map_det]
  refine congrArg Matrix.det (Matrix.ext fun a b ↦ ?_)
  have hsum_ab : ∑ i : Fin m, B i a b = (1 : Matrix d d ℝ) a b := by
    rw [← hsum, Matrix.sum_apply]
  simp only [RingHom.mapMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    map_sum, map_mul, shiftSumHom_X, shiftSumHom_C, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, Matrix.add_apply, Matrix.sub_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply, Matrix.zero_apply]
  rw [← map_sum, hsum_ab, Matrix.one_apply]
  by_cases hab : a = b <;> simp [hab]

/-- Evaluation formula expressing `(mixedCharPoly B).eval b` via `prodOneSubPDeriv` on
`detSumPoly m B` along the diagonal point `fun _ ↦ b` whenever `∑ i, B i = 1`. -/
theorem mixedCharPoly_eval_eq_prodOneSubPDeriv {d : Type*} [Fintype d] [DecidableEq d]
    {m : ℕ} {B : Fin m → Matrix d d ℝ} (hsum : ∑ i : Fin m, B i = 1) (b : ℝ) :
    (mixedCharPoly B).eval b =
      (MvPolynomial.prodOneSubPDeriv (List.finRange m) (detSumPoly m B)).eval (fun _ ↦ b) := by
  rw [mixedCharPoly_def, mixedCharPolyShift_def, ← shiftSumHom_detSumPoly hsum,
    prodOneSubPDeriv_shiftSumHom]
  let Q := MvPolynomial.prodOneSubPDeriv (List.finRange m) (detSumPoly m B)
  change (Polynomial.evalRingHom b) (MvPolynomial.eval₂ Polynomial.C (Option.elim' Polynomial.X 0)
    (shiftSumHom m Q)) = Q.eval (fun _ ↦ b)
  induction Q using MvPolynomial.induction_on with
  | C r => simp [shiftSumHom_C]
  | add f g hf hg =>
    rw [map_add, MvPolynomial.eval₂_add, map_add, hf, hg, map_add]
  | mul_X f i hf =>
    rw [map_mul, MvPolynomial.eval₂_mul, map_mul, hf, shiftSumHom_X, MvPolynomial.eval₂_add,
      MvPolynomial.eval₂_X, MvPolynomial.eval₂_X, map_add, map_mul, MvPolynomial.eval_X,
      Option.elim'_none, Option.elim'_some, Pi.zero_apply, Polynomial.coe_evalRingHom,
      Polynomial.eval_X, Polynomial.eval_zero, add_zero]

private lemma isHalfPlaneStable_detSumPoly {d : Type*} [Fintype d] [DecidableEq d]
    {m : ℕ} {B : Fin m → Matrix d d ℝ} (hB : ∀ i, (B i).PosSemidef)
    (hsum : ∑ i : Fin m, B i = 1) :
    ((detSumPoly m B).map (algebraMap ℝ ℂ)).IsHalfPlaneStable := by
  rw [MvPolynomial.isHalfPlaneStable_iff_forall]
  intro z hz heval
  let M : Matrix d d ℂ := ∑ i : Fin m, z i • (B i).map (algebraMap ℝ ℂ)
  have hdet : M.det = 0 := by
    let ev := MvPolynomial.eval₂Hom (algebraMap ℝ ℂ) z
    have hmap : MvPolynomial.eval z ((detSumPoly m B).map (algebraMap ℝ ℂ)) = M.det := by
      rw [detSumPoly_def, MvPolynomial.eval_map, ← MvPolynomial.coe_eval₂Hom]
      change ev _ = M.det
      rw [RingHom.map_det]
      refine congrArg Matrix.det (Matrix.ext fun a b ↦ ?_)
      simp [ev, M, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply]
    rwa [hmap] at heval
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hq : star v ⬝ᵥ M *ᵥ v = 0 := by rw [hv_ker, dotProduct_zero]
  have him := congrArg Complex.im hq
  rw [show star v ⬝ᵥ M *ᵥ v = ∑ i : Fin m, z i * (star v ⬝ᵥ (B i).map (algebraMap ℝ ℂ) *ᵥ v) by
    simp only [M, Matrix.sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul, smul_eq_mul],
    Complex.im_sum, Complex.zero_im] at him
  have hB_im (i : Fin m) := star_dotProduct_map_ofReal_im_eq_zero (hB i).isHermitian v
  have hB_re (i : Fin m) := star_dotProduct_map_ofReal_re_nonneg (hB i) v
  have him_prod (i : Fin m) :
      (z i * (star v ⬝ᵥ (B i).map (algebraMap ℝ ℂ) *ᵥ v)).im =
        (z i).im * (star v ⬝ᵥ (B i).map (algebraMap ℝ ℂ) *ᵥ v).re := by
    rw [Complex.mul_im, hB_im i, mul_zero, zero_add]
  simp_rw [him_prod] at him
  have hsum_pos : 0 < ∑ i : Fin m,
      (z i).im * (star v ⬝ᵥ (B i).map (algebraMap ℝ ℂ) *ᵥ v).re := by
    have hsum_re : ∑ i : Fin m, (star v ⬝ᵥ (B i).map (algebraMap ℝ ℂ) *ᵥ v).re =
        (star v ⬝ᵥ v).re := by
      rw [← Complex.re_sum]
      congr 1
      have h1 : (∑ i : Fin m, (B i).map (algebraMap ℝ ℂ)) = 1 := by
        ext a b
        have := congrArg (algebraMap ℝ ℂ) (by rw [← hsum, Matrix.sum_apply] :
          ∑ i : Fin m, B i a b = (1 : Matrix d d ℝ) a b)
        simpa [Matrix.sum_apply, Matrix.one_apply] using this
      rw [← dotProduct_sum, ← Matrix.sum_mulVec, h1, one_mulVec]
    have hvv_pos : 0 < (star v ⬝ᵥ v).re := by
      have hne : ∃ a : d, v a ≠ 0 := by
        by_contra h
        push Not at h
        exact hv_ne (_root_.funext h)
      obtain ⟨a₀, ha₀⟩ := hne
      have hre : (star v ⬝ᵥ v).re = ∑ a : d, Complex.normSq (v a) := by
        simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def,
          Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
        exact Finset.sum_congr rfl fun a _ ↦ by ring
      rw [hre]
      exact Finset.sum_pos' (fun _ _ ↦ Complex.normSq_nonneg _)
        ⟨a₀, Finset.mem_univ a₀, Complex.normSq_pos.mpr ha₀⟩
    have hex : ∃ i : Fin m, 0 < (star v ⬝ᵥ (B i).map (algebraMap ℝ ℂ) *ᵥ v).re := by
      by_contra hle
      push Not at hle
      have h0 : ∑ i : Fin m, (star v ⬝ᵥ (B i).map (algebraMap ℝ ℂ) *ᵥ v).re = 0 :=
        Finset.sum_eq_zero fun i _ ↦ le_antisymm (hle i) (hB_re i)
      linarith [hsum_re, hvv_pos]
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hz i).le (hB_re i))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (hz i₀) hi₀⟩
  linarith

private lemma isRealAboveRoots_detSumPoly {d : Type*} [Fintype d] [DecidableEq d]
    {m : ℕ} {B : Fin m → Matrix d d ℝ} (hB : ∀ i, (B i).PosSemidef)
    (hsum : ∑ i : Fin m, B i = 1) {t : ℝ} (ht : 0 < t) :
    (detSumPoly m B).IsRealAboveRoots (fun _ ↦ t) := by
  have hpos_of_ge : ∀ y : Fin m → ℝ, (∀ i, t ≤ y i) → 0 < (detSumPoly m B).eval y := by
    intro y hy
    rw [eval_detSumPoly]
    have hlo : t • (1 : Matrix d d ℝ) ≤ ∑ i : Fin m, y i • B i := by
      rw [Matrix.le_iff]
      have hdiff : (∑ i : Fin m, y i • B i) - t • (1 : Matrix d d ℝ) =
          ∑ i : Fin m, (y i - t) • B i := by
        rw [← hsum, Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [sub_smul]
      rw [hdiff]
      exact Finset.sum_induction _ PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) PosSemidef.zero
        fun i _ ↦ (hB i).smul (sub_nonneg.mpr (hy i))
    have hpd : (∑ i : Fin m, y i • B i).PosDef := by
      rw [← add_sub_cancel (t • (1 : Matrix d d ℝ)) (∑ i : Fin m, y i • B i)]
      exact (PosDef.one.smul ht).add_posSemidef (Matrix.le_iff.mp hlo)
    exact hpd.det_pos
  rw [MvPolynomial.isRealAboveRoots_iff]
  exact ⟨isHalfPlaneStable_detSumPoly hB hsum, hpos_of_ge _ (fun _ ↦ le_rfl),
    fun y hy ↦ (hpos_of_ge y hy).ne'⟩

private lemma coeff_one_prod_C_add_C_mul_X {d : Type*} (s : Finset d) (t : ℝ) (f : d → ℝ) :
    (∏ a ∈ s, (Polynomial.C t + Polynomial.C (f a) * Polynomial.X : ℝ[X])).coeff 1 =
      (∑ a ∈ s, f a) * t ^ (s.card - 1) ∧
    (∏ a ∈ s, (Polynomial.C t + Polynomial.C (f a) * Polynomial.X : ℝ[X])).coeff 0 =
      t ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    set P := ∏ b ∈ s, (Polynomial.C t + Polynomial.C (f b) * Polynomial.X : ℝ[X])
    have hc1 : ((Polynomial.C t + Polynomial.C (f a) * Polynomial.X) * P).coeff 1 =
        (f a + ∑ b ∈ s, f b) * t ^ s.card := by
      rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, mul_assoc,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, ih.1, ih.2]
      by_cases hs : s.card = 0
      · rw [Finset.card_eq_zero.mp hs] at ih ⊢
        simp
      · have hpow : t * t ^ (s.card - 1) = t ^ s.card := by
          conv_rhs => rw [show s.card = (s.card - 1) + 1 by omega, pow_succ']
        calc t * ((∑ b ∈ s, f b) * t ^ (s.card - 1)) + f a * t ^ s.card
            = (∑ b ∈ s, f b) * (t * t ^ (s.card - 1)) + f a * t ^ s.card := by ring
          _ = (f a + ∑ b ∈ s, f b) * t ^ s.card := by rw [hpow]; ring
    have hc0 : ((Polynomial.C t + Polynomial.C (f a) * Polynomial.X) * P).coeff 0 =
        t ^ (s.card + 1) := by
      rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, ih.2, mul_assoc,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero, mul_zero, add_zero, pow_succ']
    exact ⟨hc1, hc0⟩

private lemma barrierRatio_detSumPoly_diag {d : Type*} [Fintype d] [DecidableEq d]
    [Nonempty d] {m : ℕ} {B : Fin m → Matrix d d ℝ} (hsum : ∑ i : Fin m, B i = 1)
    {t : ℝ} (ht : 0 < t) (i : Fin m) :
    MvPolynomial.barrierRatio (detSumPoly m B) i (fun _ ↦ t) = (B i).trace / t := by
  let Mpoly : Matrix d d ℝ[X] :=
    (t • (1 : Matrix d d ℝ)).map Polynomial.C + (Polynomial.X : ℝ[X]) • (B i).map Polynomial.C
  have huniv : MvPolynomial.univarCoordShift (detSumPoly m B) (fun _ ↦ t) i = Mpoly.det := by
    rw [MvPolynomial.univarCoordShift_def, detSumPoly_def]
    have hdet : ∀ M : Matrix d d (MvPolynomial (Fin m) ℝ),
        (MvPolynomial.aeval
          (Function.update (fun _ ↦ Polynomial.C t) i (Polynomial.C t + Polynomial.X))) M.det =
        (M.map (MvPolynomial.aeval
          (Function.update (fun _ ↦ Polynomial.C t) i (Polynomial.C t + Polynomial.X)))).det :=
      fun M ↦ RingHom.map_det _ M
    rw [hdet]
    refine congrArg Matrix.det (Matrix.ext fun a b ↦ ?_)
    have hsum_ab : ∑ k : Fin m, B k a b = (1 : Matrix d d ℝ) a b := by
      rw [← hsum, Matrix.sum_apply]
    rw [Matrix.map_apply, Matrix.sum_apply, map_sum]
    have hterm_ab (k : Fin m) :
        (MvPolynomial.aeval
            (Function.update (fun _ ↦ Polynomial.C t) i (Polynomial.C t + Polynomial.X)))
            (((MvPolynomial.X k : MvPolynomial (Fin m) ℝ) • (B k).map MvPolynomial.C) a b) =
          Function.update (fun _ ↦ Polynomial.C t) i (Polynomial.C t + Polynomial.X) k *
            Polynomial.C (B k a b) := by
      rw [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, MvPolynomial.aeval_X,
        MvPolynomial.aeval_C]
      rfl
    simp_rw [hterm_ab]
    have hsplit :
        (∑ k : Fin m, Function.update (fun _ ↦ Polynomial.C t) i (Polynomial.C t + Polynomial.X) k *
            Polynomial.C (B k a b)) =
          Polynomial.C t * (∑ k : Fin m, Polynomial.C (B k a b)) +
            Polynomial.X * Polynomial.C (B i a b) := by
      have hupd (k : Fin m) :
          Function.update (fun _ ↦ Polynomial.C t) i (Polynomial.C t + Polynomial.X) k *
              Polynomial.C (B k a b) =
            Polynomial.C t * Polynomial.C (B k a b) +
              (if k = i then Polynomial.X * Polynomial.C (B k a b) else 0) := by
        by_cases hki : k = i
        · subst hki; simp; ring
        · simp [hki]
      simp_rw [hupd, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsplit, ← map_sum, hsum_ab]
    by_cases hab : a = b <;> simp [Mpoly, hab, Matrix.add_apply, Matrix.one_apply]
  have hpderiv_eq : (MvPolynomial.pderiv i (detSumPoly m B)).eval (fun _ ↦ t) =
      (B i).trace * t ^ (Fintype.card d - 1) := by
    have hev : (MvPolynomial.pderiv i (detSumPoly m B)).eval (fun _ ↦ t) =
        (MvPolynomial.univarCoordShift (detSumPoly m B) (fun _ ↦ t) i).derivative.eval 0 := by
      rw [← MvPolynomial.univarCoordShift_pderiv_self, MvPolynomial.eval_univarCoordShift]
      simp
    have hderiv0 (q : ℝ[X]) : q.derivative.eval 0 = q.coeff 1 := by
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
      | monomial n a =>
        rcases n with _ | _ | n
        · simp
        · simp
        · simp [Polynomial.eval_monomial, Polynomial.coeff_monomial]
    rw [hev, huniv, hderiv0, Matrix.det_apply', Polynomial.finsetSum_coeff]
    have hdiag (σ : Equiv.Perm d) (hσ : σ ≠ 1) :
        (((Equiv.Perm.sign σ : ℤ) : ℝ[X]) * ∏ r : d, Mpoly (σ r) r).coeff 1 = 0 := by
      have hex : ∃ r₁ r₂ : d, r₁ ≠ r₂ ∧ σ r₁ ≠ r₁ ∧ σ r₂ ≠ r₂ := by
        have hne_id : ∃ r₁ : d, σ r₁ ≠ r₁ := by
          by_contra h; push Not at h; exact hσ (Equiv.ext h)
        obtain ⟨r₁, hr₁⟩ := hne_id
        refine ⟨r₁, σ r₁, hr₁.symm, hr₁, fun heq ↦ hr₁ (σ.injective heq)⟩
      obtain ⟨r₁, r₂, hr₁₂, hσ₁, hσ₂⟩ := hex
      have hsplit : ∏ r : d, Mpoly (σ r) r =
          (Polynomial.X * Polynomial.C (B i (σ r₁) r₁)) *
            (Polynomial.X * Polynomial.C (B i (σ r₂) r₂)) *
            ∏ r ∈ (Finset.univ.erase r₁).erase r₂, Mpoly (σ r) r := by
        have hm1 : r₁ ∈ (Finset.univ : Finset d) := Finset.mem_univ r₁
        have hm2 : r₂ ∈ (Finset.univ : Finset d).erase r₁ :=
          Finset.mem_erase.mpr ⟨hr₁₂.symm, Finset.mem_univ r₂⟩
        rw [← Finset.mul_prod_erase _ _ hm1, ← Finset.mul_prod_erase _ _ hm2]
        have h1 : Mpoly (σ r₁) r₁ = Polynomial.X * Polynomial.C (B i (σ r₁) r₁) := by
          simp [Mpoly, hσ₁]
        have h2 : Mpoly (σ r₂) r₂ = Polynomial.X * Polynomial.C (B i (σ r₂) r₂) := by
          simp [Mpoly, hσ₂]
        rw [h1, h2]
        ring
      rw [← map_intCast (Polynomial.C : ℝ →+* ℝ[X]), Polynomial.coeff_C_mul, hsplit,
        show (Polynomial.X * Polynomial.C (B i (σ r₁) r₁)) *
            (Polynomial.X * Polynomial.C (B i (σ r₂) r₂)) *
            ∏ r ∈ (Finset.univ.erase r₁).erase r₂, Mpoly (σ r) r =
          Polynomial.X ^ 2 * (Polynomial.C (B i (σ r₁) r₁ * B i (σ r₂) r₂) *
            ∏ r ∈ (Finset.univ.erase r₁).erase r₂, Mpoly (σ r) r) by
          rw [sq, map_mul]; ring,
        Polynomial.coeff_X_pow_mul']
      simp
    rw [Finset.sum_eq_single (1 : Equiv.Perm d) (fun σ _ hσ ↦ hdiag σ hσ)
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one, id_eq]
    have hterm : ∏ r : d, Mpoly r r =
        ∏ r : d, (Polynomial.C t + Polynomial.C (B i r r) * Polynomial.X) :=
      Finset.prod_congr rfl fun r _ ↦ by simp [Mpoly]
    rw [hterm, (coeff_one_prod_C_add_C_mul_X Finset.univ t (fun r ↦ B i r r)).1,
      Finset.card_univ]
    rfl
  have hev_t : (detSumPoly m B).eval (fun _ ↦ t) = t ^ Fintype.card d := by
    rw [eval_detSumPoly, ← Finset.smul_sum, hsum, det_smul, det_one, mul_one]
  rw [MvPolynomial.barrierRatio_def, hpderiv_eq, hev_t]
  have hd_pos : 1 ≤ Fintype.card d := Fintype.card_pos
  have hpow : t ^ Fintype.card d = t * t ^ (Fintype.card d - 1) := by
    conv_lhs => rw [show Fintype.card d = (Fintype.card d - 1) + 1 by omega, pow_succ']
  rw [hpow]
  have ht0 : t ≠ 0 := ht.ne'
  have hp0 : t ^ (Fintype.card d - 1) ≠ 0 := pow_ne_zero _ ht0
  field_simp [ht0, hp0]

/-! ### 2. Marcus–Spielman–Srivastava Theorem 1.4 and Corollary 1.5 -/

/-- **Marcus–Spielman–Srivastava Theorem 1.4**: for independent rank-1 random vectors `v i (x i)`
whose expected outer products `B i = ∑ a, p i a • vecMulVec (v i a) (v i a)` sum to `1` and each
satisfy `∑ a, p i a * (v i a ⬝ᵥ v i a) ≤ ε`, there exists a positive-probability outcome `x` whose
outer-product sum is bounded in Loewner order by `(1 + √ε) ^ 2 • 1`. -/
theorem exists_sumVecMulVec_le_one_add_sqrt_sq
    {d : Type*} [Fintype d] [DecidableEq d]
    {m : ℕ} (κ : Fin m → Type*) (hκ : ∀ i, Fintype (κ i))
    (v : ∀ i : Fin m, κ i → d → ℝ) (p : ∀ i : Fin m, κ i → ℝ)
    (hp_nn : ∀ i a, 0 ≤ p i a)
    (hp_sum : ∀ i : Fin m, ∑ a ∈ @Finset.univ (κ i) (hκ i), p i a = 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hiso : ∑ i : Fin m, ∑ a ∈ @Finset.univ (κ i) (hκ i),
      p i a • Matrix.vecMulVec (v i a) (v i a) = (1 : Matrix d d ℝ))
    (htr : ∀ i : Fin m, ∑ a ∈ @Finset.univ (κ i) (hκ i),
      p i a * (v i a ⬝ᵥ v i a) ≤ ε) :
    ∃ x : ∀ i : Fin m, κ i, (∀ i, 0 < p i (x i)) ∧
      ∑ i : Fin m, Matrix.vecMulVec (v i (x i)) (v i (x i)) ≤
        (1 + Real.sqrt ε) ^ 2 • (1 : Matrix d d ℝ) := by
  let B : Fin m → Matrix d d ℝ :=
    fun i ↦ ∑ a ∈ @Finset.univ (κ i) (hκ i), p i a • Matrix.vecMulVec (v i a) (v i a)
  obtain ⟨x, hx_pos, hx_le⟩ := exists_sumVecMulVec_le_maxRoot_mixedCharPoly_smul_one κ hκ v p hp_nn
    hp_sum
  rcases isEmpty_or_nonempty d with hd0 | hd_ne
  · refine ⟨x, hx_pos, ?_⟩
    have heq : ∑ i : Fin m, Matrix.vecMulVec (v i (x i)) (v i (x i)) =
        (1 + Real.sqrt ε) ^ 2 • (1 : Matrix d d ℝ) := Matrix.ext fun a ↦ False.elim (hd0.false a)
    rw [heq]
  · have htr_B (i : Fin m) : (B i).trace ≤ ε := by
      have hteq : (B i).trace = ∑ a ∈ @Finset.univ (κ i) (hκ i), p i a * (v i a ⬝ᵥ v i a) := by
        simp only [B, trace_sum, trace_smul, smul_eq_mul, trace_vecMulVec]
      exact hteq ▸ htr i
    have hε_pos : 0 < ε := by
      have hcard : (Fintype.card d : ℝ) ≤ ∑ i : Fin m, ε := by
        calc (Fintype.card d : ℝ)
            = (1 : Matrix d d ℝ).trace := by simp
          _ = (∑ i : Fin m, B i).trace := by rw [← hiso]
          _ = ∑ i : Fin m, (B i).trace := trace_sum _ _
          _ ≤ ∑ i : Fin m, ε := Finset.sum_le_sum fun i _ ↦ htr_B i
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hcard
      have hcard_pos : (0 : ℝ) < (Fintype.card d : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      by_contra! hε0
      have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hle0 : (m : ℝ) * ε ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm_nn hε0
      linarith
    have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
    let δ : ℝ := 1 + Real.sqrt ε
    let t : ℝ := ε + Real.sqrt ε
    let φ : ℝ := Real.sqrt ε / (1 + Real.sqrt ε)
    have hδ_pos : 0 < δ := by positivity
    have ht_pos : 0 < t := by positivity
    have hφ_slack : φ + 1 / δ = 1 := by
      dsimp [φ, δ]
      field_simp [hδ_pos.ne']
      ring
    have hε_div_t : ε / t = φ := by
      dsimp [t, φ]
      have heq : ε = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt hε).symm
      calc ε / (ε + Real.sqrt ε)
          = (Real.sqrt ε * Real.sqrt ε) / (Real.sqrt ε * Real.sqrt ε + Real.sqrt ε) := by
            rw [← heq]
        _ = Real.sqrt ε / (1 + Real.sqrt ε) := by
            field_simp [hsq_pos.ne', hδ_pos.ne']; ring
    have htd_eq : t + δ = (1 + Real.sqrt ε) ^ 2 := by
      have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε
      dsimp [t, δ]
      linarith [show (1 + Real.sqrt ε) ^ 2 = 1 + 2 * Real.sqrt ε + Real.sqrt ε ^ 2 by ring]
    have hB_psd (i : Fin m) : (B i).PosSemidef := by
      refine Finset.sum_induction _ PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) PosSemidef.zero
        fun a _ ↦ (posSemidef_vecMulVec_self_star (v i a)).smul (hp_nn i a)
    have hbase : (detSumPoly m B).IsRealAboveRoots (fun _ ↦ t) :=
      isRealAboveRoots_detSumPoly hB_psd hiso ht_pos
    have hbase_br (i : Fin m) : MvPolynomial.barrierRatio (detSumPoly m B) i (fun _ ↦ t) ≤ φ := by
      rw [barrierRatio_detSumPoly_diag hiso ht_pos i, ← hε_div_t]
      exact div_le_div_of_nonneg_right (htr_B i) ht_pos.le
    have hind : ∀ l : List (Fin m), l.Nodup →
        let P := MvPolynomial.prodOneSubPDeriv l (detSumPoly m B)
        let z : Fin m → ℝ := fun k ↦ if k ∈ l then t + δ else t
        P.IsRealAboveRoots z ∧ ∀ i : Fin m, MvPolynomial.barrierRatio P i z ≤ φ := by
      intro l hl
      induction l with
      | nil => simpa using ⟨hbase, hbase_br⟩
      | cons a s ih =>
        obtain ⟨ha_not, hs_nd⟩ := List.nodup_cons.mp hl
        obtain ⟨hPs, hbrs⟩ := ih hs_nd
        let zs : Fin m → ℝ := fun k ↦ if k ∈ s then t + δ else t
        have hstep := hPs.sub_pderiv_shift a hδ_pos (by linarith [hbrs a, hφ_slack])
        have hz_eq : Function.update zs a (zs a + δ) = fun k ↦ if k ∈ a :: s then t + δ else t := by
          ext k
          by_cases hka : k = a
          · subst hka; simp [zs, ha_not]
          · simp [zs, hka]
        rw [hz_eq] at hstep
        rw [MvPolynomial.prodOneSubPDeriv_cons]
        exact ⟨hstep.1, fun i ↦ (hstep.2 i).trans (hbrs i)⟩
    have hfin := hind (List.finRange m) (List.nodup_finRange m)
    have hfin_eq : (fun k : Fin m ↦ if k ∈ List.finRange m then t + δ else t) =
        fun _ ↦ (1 + Real.sqrt ε) ^ 2 := by
      ext k
      simp [List.mem_finRange, htd_eq]
    rw [hfin_eq] at hfin
    have hmix_pos : (mixedCharPoly B).IsPosLeadRealRooted :=
      mixedCharPoly_isPosLeadRealRooted hB_psd
    have hmix_deg : 1 ≤ (mixedCharPoly B).natDegree := by
      rw [mixedCharPoly_natDegree]
      exact Fintype.card_pos
    have hmax_lt : (mixedCharPoly B).maxRoot < (1 + Real.sqrt ε) ^ 2 := by
      refine Polynomial.maxRoot_lt_of_eval_ne_zero_of_le hmix_pos hmix_deg fun b hb ↦ ?_
      rw [mixedCharPoly_eval_eq_prodOneSubPDeriv hiso b]
      exact hfin.1.eval_ne_zero fun _ ↦ hb
    have hloew : (mixedCharPoly B).maxRoot • (1 : Matrix d d ℝ) ≤
        (1 + Real.sqrt ε) ^ 2 • (1 : Matrix d d ℝ) := by
      rw [Matrix.le_iff, ← sub_smul]
      exact PosSemidef.one.smul (sub_nonneg.mpr hmax_lt.le)
    exact ⟨x, hx_pos, hx_le.trans hloew⟩

/-- **Marcus–Spielman–Srivastava Corollary 1.5**: for an isotropic vector family `v : ι → d → ℝ`
(`sumVecMulVec v = 1`) with squared Euclidean norms `v i ⬝ᵥ v i ≤ α`, every integer `r ≥ 1`
admits a partition `part : ι → Fin r` whose pieces each satisfy
`finsetSumVecMulVec {i | part i = a} v ≤ (1 / √r + √α) ^ 2 • 1`. -/
theorem exists_partition_sumVecMulVec_le_of_isotropic
    {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]
    (r : ℕ) (hr : 1 ≤ r) (v : ι → d → ℝ)
    (hiso : sumVecMulVec v = (1 : Matrix d d ℝ))
    {α : ℝ} (hα : 0 ≤ α) (hnorm : ∀ i : ι, v i ⬝ᵥ v i ≤ α) :
    ∃ part : ι → Fin r, ∀ a : Fin r,
      finsetSumVecMulVec (Finset.univ.filter fun i ↦ part i = a) v ≤
        (1 / Real.sqrt r + Real.sqrt α) ^ 2 • (1 : Matrix d d ℝ) := by
  classical
  let m : ℕ := Fintype.card ι
  let e : Fin m ≃ ι := (Fintype.equivFin ι).symm
  let κ : Fin m → Type := fun _ ↦ Fin r
  let hκ : ∀ i, Fintype (κ i) := fun _ ↦ inferInstance
  let p : ∀ i : Fin m, κ i → ℝ := fun _ _ ↦ (r : ℝ)⁻¹
  let vHat : ∀ i : Fin m, κ i → (Fin r × d) → ℝ :=
    fun i a (b, x) ↦ if b = a then Real.sqrt r * v (e i) x else 0
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hp_nn (i : Fin m) (a : κ i) : 0 ≤ p i a := by dsimp [p]; positivity
  have hp_sum (i : Fin m) : ∑ a ∈ @Finset.univ (κ i) (hκ i), p i a = 1 := by
    dsimp [κ, p]
    simp [hr_pos.ne']
  have hsq_r : Real.sqrt r * Real.sqrt r = (r : ℝ) := Real.mul_self_sqrt hr_pos.le
  have hsum_vHat :
      ∑ i : Fin m, ∑ a ∈ @Finset.univ (κ i) (hκ i),
        p i a • Matrix.vecMulVec (vHat i a) (vHat i a) =
        (1 : Matrix (Fin r × d) (Fin r × d) ℝ) := by
    ext ⟨b₁, x₁⟩ ⟨b₂, x₂⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
      Matrix.one_apply, Prod.mk.injEq, vHat, p]
    by_cases hb : b₁ = b₂
    · subst hb
      have hterm (i : Fin m) :
          (∑ a : Fin r, (r : ℝ)⁻¹ *
            ((if b₁ = a then Real.sqrt r * v (e i) x₁ else 0) *
             (if b₁ = a then Real.sqrt r * v (e i) x₂ else 0))) = v (e i) x₁ * v (e i) x₂ := by
        rw [Finset.sum_eq_single b₁ (fun a _ ha ↦ by simp [ha.symm])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
        simp only [↓reduceIte]
        calc (r : ℝ)⁻¹ * (Real.sqrt r * v (e i) x₁ * (Real.sqrt r * v (e i) x₂))
            = (r : ℝ)⁻¹ * (Real.sqrt r * Real.sqrt r) * (v (e i) x₁ * v (e i) x₂) := by ring
          _ = (r : ℝ)⁻¹ * (r : ℝ) * (v (e i) x₁ * v (e i) x₂) := by rw [hsq_r]
          _ = v (e i) x₁ * v (e i) x₂ := by field_simp [hr_pos.ne']
      calc ∑ i : Fin m, ∑ a ∈ @Finset.univ (κ i) (hκ i), (r : ℝ)⁻¹ *
              ((if b₁ = a then Real.sqrt r * v (e i) x₁ else 0) *
               (if b₁ = a then Real.sqrt r * v (e i) x₂ else 0))
          = ∑ i : Fin m, v (e i) x₁ * v (e i) x₂ := Finset.sum_congr rfl fun i _ ↦ hterm i
        _ = ∑ k : ι, v k x₁ * v k x₂ := e.sum_comp (fun k ↦ v k x₁ * v k x₂)
        _ = (if b₁ = b₁ ∧ x₁ = x₂ then (1 : ℝ) else 0) := by
            have hcomp := congrFun₂ hiso x₁ x₂
            rw [sumVecMulVec_apply] at hcomp
            simp only [star_trivial] at hcomp
            rw [hcomp]
            by_cases hx : x₁ = x₂ <;> simp [Matrix.one_apply, hx]
    · have h0 (i : Fin m) (a : Fin r) :
          (r : ℝ)⁻¹ * ((if b₁ = a then Real.sqrt r * v (e i) x₁ else 0) *
            (if b₂ = a then Real.sqrt r * v (e i) x₂ else 0)) = 0 := by
        by_cases h1 : b₁ = a
        · have h2 : b₂ ≠ a := fun h ↦ hb (h1.trans h.symm)
          simp [h1, h2]
        · simp [h1]
      calc ∑ i : Fin m, ∑ a ∈ @Finset.univ (κ i) (hκ i), (r : ℝ)⁻¹ *
              ((if b₁ = a then Real.sqrt r * v (e i) x₁ else 0) *
               (if b₂ = a then Real.sqrt r * v (e i) x₂ else 0))
          = 0 := Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun a _ ↦ h0 i a
        _ = if b₁ = b₂ ∧ x₁ = x₂ then (1 : ℝ) else 0 := by simp [hb]
  have htr_vHat (i : Fin m) :
      ∑ a ∈ @Finset.univ (κ i) (hκ i), p i a * (vHat i a ⬝ᵥ vHat i a) ≤ (r : ℝ) * α := by
    have hdot (a : Fin r) : vHat i a ⬝ᵥ vHat i a = (r : ℝ) * (v (e i) ⬝ᵥ v (e i)) := by
      simp only [dotProduct, Fintype.sum_prod_type, vHat]
      rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [hba])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp only [↓reduceIte]
      calc (∑ x : d, Real.sqrt r * v (e i) x * (Real.sqrt r * v (e i) x))
          = (Real.sqrt r * Real.sqrt r) * ∑ x : d, v (e i) x * v (e i) x := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (r : ℝ) * (v (e i) ⬝ᵥ v (e i)) := by rw [hsq_r]; rfl
    simp_rw [hdot]
    dsimp [κ, p]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (r : ℝ) * ((r : ℝ)⁻¹ * ((r : ℝ) * (v (e i) ⬝ᵥ v (e i))))
        = (r : ℝ) * (v (e i) ⬝ᵥ v (e i)) := by field_simp [hr_pos.ne']
      _ ≤ (r : ℝ) * α := mul_le_mul_of_nonneg_left (hnorm (e i)) hr_pos.le
  obtain ⟨x, _, hx_le⟩ := exists_sumVecMulVec_le_one_add_sqrt_sq κ hκ vHat p hp_nn hp_sum
    (mul_nonneg hr_pos.le hα) hsum_vHat htr_vHat
  let part : ι → Fin r := fun k ↦ x (e.symm k)
  refine ⟨part, fun a ↦ ?_⟩
  rw [real_matrix_le_iff_dotProduct_mulVec (posSemidef_finsetSumVecMulVec _ v).isHermitian
    (isHermitian_real_smul_one _)]
  intro y
  let yHat : (Fin r × d) → ℝ := fun (b, j) ↦ if b = a then y j else 0
  have hquad := (Matrix.le_iff.mp hx_le).dotProduct_mulVec_nonneg yHat
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg, sum_mulVec, dotProduct_sum] at hquad
  have hyHat_norm : yHat ⬝ᵥ yHat = y ⬝ᵥ y := by
    simp only [dotProduct, Fintype.sum_prod_type, yHat]
    rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [hba])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp
  have hyHat_lhs :
      ∑ i : Fin m, yHat ⬝ᵥ (Matrix.vecMulVec (vHat i (x i)) (vHat i (x i))) *ᵥ yHat =
        (r : ℝ) * (y ⬝ᵥ finsetSumVecMulVec (Finset.univ.filter fun k ↦ part k = a) v *ᵥ y) := by
    have hterm (i : Fin m) :
        yHat ⬝ᵥ (Matrix.vecMulVec (vHat i (x i)) (vHat i (x i))) *ᵥ yHat =
          if x i = a then (r : ℝ) * (v (e i) ⬝ᵥ y) ^ 2 else 0 := by
      rw [dotProduct_vecMulVec_mulVec]
      have hdot : vHat i (x i) ⬝ᵥ yHat =
          if x i = a then Real.sqrt r * (v (e i) ⬝ᵥ y) else 0 := by
        simp only [dotProduct, Fintype.sum_prod_type, vHat, yHat]
        by_cases hxa : x i = a
        · rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [hba])
            (fun h ↦ (h (Finset.mem_univ _)).elim)]
          simp only [hxa, ↓reduceIte, mul_assoc, ← Finset.mul_sum]
        · simp only [hxa, ↓reduceIte]
          exact Finset.sum_eq_zero fun b _ ↦ by
            by_cases hba : b = a
            · subst hba; simp [Ne.symm hxa]
            · simp [hba]
      rw [hdot]
      split_ifs
      · rw [mul_pow, Real.sq_sqrt hr_pos.le]
      · simp
    calc ∑ i : Fin m, yHat ⬝ᵥ (Matrix.vecMulVec (vHat i (x i)) (vHat i (x i))) *ᵥ yHat
        = ∑ i : Fin m, if x i = a then (r : ℝ) * (v (e i) ⬝ᵥ y) ^ 2 else 0 :=
          Finset.sum_congr rfl fun i _ ↦ hterm i
      _ = ∑ i : Fin m, if part (e i) = a then (r : ℝ) * (v (e i) ⬝ᵥ y) ^ 2 else 0 :=
          Finset.sum_congr rfl fun i _ ↦
            congrArg (fun k : Fin r ↦ if k = a then (r : ℝ) * (v (e i) ⬝ᵥ y) ^ 2 else 0)
              (show x i = part (e i) from by dsimp [part]; rw [e.symm_apply_apply])
      _ = ∑ k : ι, if part k = a then (r : ℝ) * (v k ⬝ᵥ y) ^ 2 else 0 :=
          e.sum_comp (fun k ↦ if part k = a then (r : ℝ) * (v k ⬝ᵥ y) ^ 2 else 0)
      _ = (r : ℝ) * ∑ k ∈ Finset.univ.filter (fun k ↦ part k = a), (v k ⬝ᵥ y) ^ 2 := by
          rw [← Finset.sum_filter, Finset.mul_sum]
      _ = (r : ℝ) * (y ⬝ᵥ finsetSumVecMulVec (Finset.univ.filter fun k ↦ part k = a) v *ᵥ y) := by
          rw [dotProduct_finsetSumVecMulVec_mulVec]
  rw [hyHat_norm, hyHat_lhs] at hquad
  have hdiv : y ⬝ᵥ finsetSumVecMulVec (Finset.univ.filter fun k ↦ part k = a) v *ᵥ y ≤
      ((1 + Real.sqrt ((r : ℝ) * α)) ^ 2 / (r : ℝ)) * (y ⬝ᵥ y) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hr_pos, mul_comm _ (r : ℝ)]
    exact hquad
  have hconst : (1 + Real.sqrt ((r : ℝ) * α)) ^ 2 / (r : ℝ) =
      (1 / Real.sqrt r + Real.sqrt α) ^ 2 := by
    have hsqrt_r_ne : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
    rw [Real.sqrt_mul hr_pos.le]
    field_simp [hsqrt_r_ne, hr_pos.ne']
    rw [Real.sq_sqrt hr_pos.le]
  rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, ← hconst]
  exact hdiv

/-- Two-part specialization (`r = 2`) of `Matrix.exists_partition_sumVecMulVec_le_of_isotropic`:
if `sumVecMulVec v = 1` and `∀ i, v i ⬝ᵥ v i ≤ α` (`0 ≤ α`), then `ι` admits a disjoint partition
`T₁, T₂` with `finsetSumVecMulVec T_j v ≤ (1 / √2 + √α) ^ 2 • 1` for both `j ∈ {1, 2}`. -/
theorem exists_bipartition_sumVecMulVec_le_of_isotropic
    {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]
    (v : ι → d → ℝ) (hiso : sumVecMulVec v = (1 : Matrix d d ℝ))
    {α : ℝ} (hα : 0 ≤ α) (hnorm : ∀ i : ι, v i ⬝ᵥ v i ≤ α) :
    ∃ T₁ T₂ : Finset ι, Disjoint T₁ T₂ ∧ (∀ i : ι, i ∈ T₁ ∨ i ∈ T₂) ∧
      finsetSumVecMulVec T₁ v ≤ (1 / Real.sqrt 2 + Real.sqrt α) ^ 2 • (1 : Matrix d d ℝ) ∧
      finsetSumVecMulVec T₂ v ≤ (1 / Real.sqrt 2 + Real.sqrt α) ^ 2 • (1 : Matrix d d ℝ) := by
  classical
  obtain ⟨part, hpart⟩ :=
    exists_partition_sumVecMulVec_le_of_isotropic 2 (by decide) v hiso hα hnorm
  let T₁ := Finset.univ.filter fun i ↦ part i = 0
  let T₂ := Finset.univ.filter fun i ↦ part i = 1
  refine ⟨T₁, T₂, Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ by simp [h1] at h2,
    fun i ↦ ?_, ?_, ?_⟩
  · by_cases h0 : part i = 0
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩)
  · simpa using hpart 0
  · simpa using hpart 1

end IsotropicBarrier

/-! ### 3. Base-Case Witness -/

section Witnesses

/-- Concrete `2 × 2` isotropic orthonormal witness: for the standard basis `e₀, e₁` of `ℝ²`
(`α = 1`), `sumVecMulVec v = 1` and `T₁ = {0}`, `T₂ = {1}` yields
`finsetSumVecMulVec T_j v ≤ 1 ≤ (1 / √2 + √1) ^ 2 • 1`. -/
theorem partition_isotropic_finTwo_witness :
    let v : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 1 else 0
    sumVecMulVec v = (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      (∀ i : Fin 2, v i ⬝ᵥ v i = 1) ∧
      ∃ T₁ T₂ : Finset (Fin 2), Disjoint T₁ T₂ ∧ (∀ i : Fin 2, i ∈ T₁ ∨ i ∈ T₂) ∧
        finsetSumVecMulVec T₁ v ≤
          (1 / Real.sqrt 2 + Real.sqrt 1) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
        finsetSumVecMulVec T₂ v ≤
          (1 / Real.sqrt 2 + Real.sqrt 1) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  dsimp only
  set v : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 1 else 0
  have hiso : sumVecMulVec v = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [sumVecMulVec_apply, v]
  have hnorm (i : Fin 2) : v i ⬝ᵥ v i = 1 := by
    fin_cases i <;> simp [dotProduct, v]
  exact ⟨hiso, hnorm, exists_bipartition_sumVecMulVec_le_of_isotropic v hiso zero_le_one
    fun i ↦ (hnorm i).le⟩

end Witnesses

end Matrix

end
