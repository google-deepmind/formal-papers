/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.KolmogorovMatrix

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import PaperLib.LinearAlgebra.Matrix.KolmogorovNormalForm
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic

/-!
# Exponential Semigroups, Ergodicity, and Transient Extinction for Kolmogorov Matrices

This module proves quantitative exponential decay for Hurwitz-stable real matrices, nonnegativity
and total-mass conservation for Kolmogorov matrix exponential semigroups `t ↦ exp (t • C)`,
exponential ergodicity toward the rank-one projection `vecMulVec k 1` for block-irreducible
Kolmogorov matrices, and exponential extinction on all transient states for arbitrary Kolmogorov
matrices. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main results

* `Matrix.exists_exp_decay_of_forall_charpoly_re_lt_zero`,
  `Matrix.tendsto_exp_smul_atTop_zero_of_forall_charpoly_re_lt_zero`: quantitative exponential
  decay and convergence to `0` at `+∞` for Hurwitz-stable real matrices.
* `Matrix.IsKolmogorov.exp_smul_isEntrywiseNonneg`,
  `Matrix.IsKolmogorov.vecMul_ones_exp_smul`,
  `Matrix.IsKolmogorov.sum_exp_smul_mulVec`: entrywise nonnegativity and total-mass
  conservation of Kolmogorov matrix exponential semigroups.
* `Matrix.IsKolmogorov.exists_exp_sub_vecMulVec_le_of_isBlockIrreducible`,
  `Matrix.IsKolmogorov.tendsto_exp_smul_of_isBlockIrreducible`,
  `Matrix.IsKolmogorov.tendsto_exp_smul_mulVec_of_isBlockIrreducible`: exponential ergodicity
  toward the stationary rank-one projection for block-irreducible Kolmogorov matrices.
* `Matrix.IsKolmogorov.exists_exp_decay_transient`,
  `Matrix.IsKolmogorov.tendsto_exp_smul_mulVec_transient_zero`: quantitative exponential
  extinction on all transient states for arbitrary Kolmogorov matrices.

## References

* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, Chapters 2–3,
  doi:10.1017/cbo9780511810633, ISBN 978-0-521-48181-6.
* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*,
  Graduate Texts in Mathematics, Springer, 2000, doi:10.1007/b97696, ISBN 0-387-98463-1.
* Amartya Goswami, *Multidimensional population modeling with transition structures*,
  arXiv:2209.12514 (2022) (source licensed under CC BY 4.0).

## Tags

Kolmogorov matrix, matrix exponential, Hurwitz stability, Markov semigroup, exponential
ergodicity, transient state
-/

public section

open Filter Topology
open scoped Matrix BigOperators

namespace Matrix

/-! ### 1. Exponential decay for Hurwitz-stable matrices and Kolmogorov semigroups -/

section ExponentialSemigroup

private noncomputable def toEndCLMReal {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℝ ≃ₐ[ℝ] ((ι → ℝ) →L[ℝ] (ι → ℝ)) where
  toFun A := A.mulVecLin.toContinuousLinearMap
  invFun T := LinearMap.toMatrix' T.toLinearMap
  left_inv A := Matrix.toMatrix'_mulVecLin A
  right_inv T := by
    ext x i
    change ((LinearMap.toMatrix' T.toLinearMap).mulVecLin x) i = T x i
    rw [LinearMap.mulVecLin_toMatrix']
    rfl
  map_mul' A B := by
    ext x i
    change ((A * B).mulVecLin x) i = (A.mulVecLin (B.mulVecLin x)) i
    rw [Matrix.mulVecLin_mul]
    rfl
  map_add' A B := by
    ext x i
    change ((A + B).mulVecLin x) i = (A.mulVecLin x) i + (B.mulVecLin x) i
    simp
  map_smul' c A := by
    ext x i
    change ((c • A).mulVecLin x) i = c * (A.mulVecLin x) i
    simp

private lemma toEndCLMReal_symm_continuous {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Continuous (toEndCLMReal (ι := ι)).symm := by
  refine continuous_matrix fun i j ↦ ?_
  have h : (fun T : (ι → ℝ) →L[ℝ] (ι → ℝ) ↦ (toEndCLMReal (ι := ι)).symm T i j) =
      fun T ↦ T (Pi.single j 1) i := by
    funext T
    have h1 : (toEndCLMReal (toEndCLMReal.symm T)) (Pi.single j 1) i =
        (toEndCLMReal.symm T) i j := by
      change ((toEndCLMReal.symm T) *ᵥ Pi.single j 1) i = (toEndCLMReal.symm T) i j
      rw [Matrix.mulVec_single_one]
      rfl
    rw [← h1, AlgEquiv.apply_symm_apply]
  rw [h]
  exact (continuous_apply i).comp (ContinuousLinearMap.apply ℝ (ι → ℝ) (Pi.single j 1)).continuous

private lemma toEndCLMReal_map_exp {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    toEndCLMReal (NormedSpace.exp A) = NormedSpace.exp (toEndCLMReal A) := by
  rw [NormedSpace.exp_eq_tsum ℝ, NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  have hsum_end : Summable (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • (toEndCLMReal A) ^ k) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_summable (𝕂 := ℝ) (toEndCLMReal A)
  have hhas_mat : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • A ^ k)
      ((toEndCLMReal (ι := ι)).symm (∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • (toEndCLMReal A) ^ k)) := by
    have h :=
      hsum_end.hasSum.map (toEndCLMReal (ι := ι)).symm.toAddMonoidHom toEndCLMReal_symm_continuous
    simpa [Function.comp_def, map_smul, map_pow] using h
  rw [hhas_mat.tsum_eq, AlgEquiv.apply_symm_apply]

private lemma toEndCLMReal_exp_smul {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
    (t : ℝ) :
    toEndCLMReal (NormedSpace.exp (t • M)) = NormedSpace.exp (t • toEndCLMReal M) := by
  rw [toEndCLMReal_map_exp, map_smul]

private lemma hasSum_exp_matrix {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    HasSum (fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹) • A ^ m) (NormedSpace.exp A) := by
  have hsum_end : Summable (fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹) • (toEndCLMReal A) ^ m) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_summable (𝕂 := ℝ) (toEndCLMReal A)
  have h := hsum_end.hasSum.map (toEndCLMReal (ι := ι)).symm.toAddMonoidHom
    toEndCLMReal_symm_continuous
  have h1 : (toEndCLMReal (ι := ι)).symm.toAddMonoidHom
      (∑' m : ℕ, ((m.factorial : ℝ)⁻¹) • (toEndCLMReal A) ^ m) = NormedSpace.exp A := by
    change (toEndCLMReal (ι := ι)).symm
        (∑' m : ℕ, ((m.factorial : ℝ)⁻¹) • (toEndCLMReal A) ^ m) = NormedSpace.exp A
    have hts : (∑' m : ℕ, ((m.factorial : ℝ)⁻¹) • (toEndCLMReal A) ^ m) =
        NormedSpace.exp (toEndCLMReal A) := by
      rw [NormedSpace.exp_eq_tsum ℝ]
    rw [hts, ← toEndCLMReal_map_exp, AlgEquiv.symm_apply_apply]
  rw [h1] at h
  exact h.congr_fun fun m ↦ by simp

private lemma tendsto_mul_exp_neg_mul_atTop_zero (K : ℝ) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun t : ℝ ↦ K * Real.exp (-α * t)) atTop (𝓝 0) := by
  have harg : Tendsto (fun t : ℝ ↦ -α * t) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hα)
  simpa [mul_zero] using (Real.tendsto_exp_atBot.comp harg).const_mul K

private lemma vecMulVec_ones_mul_self {ι : Type*} [Fintype ι] {k : ι → ℝ} (hk : ∑ i, k i = 1) :
    Matrix.vecMulVec k (fun _ : ι ↦ (1 : ℝ)) * Matrix.vecMulVec k (fun _ : ι ↦ (1 : ℝ)) =
      Matrix.vecMulVec k (fun _ : ι ↦ (1 : ℝ)) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, mul_one, ← Finset.mul_sum, hk]

private lemma mul_vecMulVec_ones_eq_zero {ι : Type*} [Fintype ι] {C : Matrix ι ι ℝ} {k : ι → ℝ}
    (hCk : C *ᵥ k = 0) :
    C * Matrix.vecMulVec k (fun _ : ι ↦ (1 : ℝ)) = 0 := by
  ext i j
  have hi := congrFun hCk i
  simpa [Matrix.mul_apply, Matrix.vecMulVec_apply, mul_one, Matrix.mulVec, dotProduct] using hi

private lemma vecMulVec_ones_mul_eq_zero {ι : Type*} [Fintype ι] {C : Matrix ι ι ℝ}
    (hC : C.IsKolmogorov) (k : ι → ℝ) :
    Matrix.vecMulVec k (fun _ : ι ↦ (1 : ℝ)) * C = 0 := by
  ext i j
  simpa [Matrix.mul_apply, Matrix.vecMulVec_apply, one_mul, ← Finset.mul_sum] using
    mul_eq_zero_of_right (k i) (hC.colSum_eq_zero j)

private lemma charpoly_sub_vecMulVec_re_lt_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : C.IsKolmogorov) (hirr : C.IsBlockIrreducible) {k : ι → ℝ}
    (hksum : ∑ i, k i = 1) :
    let P : Matrix ι ι ℝ := Matrix.vecMulVec k (fun _ ↦ 1)
    ∀ z : ℂ, Polynomial.aeval z (C - P).charpoly = 0 → z.re < 0 := by
  intro P z hz
  have haeval : ((C - P).map Complex.ofReal).charpoly.eval z = 0 := by
    rw [charpoly_map_ofReal, Polynomial.eval_map]
    exact hz
  rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at haeval
  obtain ⟨v, hv0, hveq⟩ := haeval
  have hmul : ((C - P).map Complex.ofReal) *ᵥ v = z • v := by
    ext i
    have hi := congrFun hveq i
    simp only [Matrix.sub_mulVec, Matrix.scalar_apply, Pi.sub_apply, Pi.zero_apply,
      sub_eq_zero] at hi
    simpa [Matrix.map_apply] using hi.symm
  let s : ℂ := ∑ j : ι, v j
  have hPv : (P.map Complex.ofReal) *ᵥ v = s • (fun j ↦ (k j : ℂ)) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, P, Matrix.vecMulVec_apply, mul_one,
      Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, s]
    ring
  have hCv_sum : ∑ i : ι, ((C.map Complex.ofReal) *ᵥ v) i = 0 := by
    calc ∑ i : ι, ((C.map Complex.ofReal) *ᵥ v) i
        = ∑ i : ι, ∑ j : ι, (C i j : ℂ) * v j := by simp [Matrix.mulVec, dotProduct]
      _ = ∑ j : ι, (∑ i : ι, (C i j : ℂ)) * v j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
      _ = 0 := Finset.sum_eq_zero fun j _ ↦ by
          have hc : (∑ i : ι, (C i j : ℂ)) = 0 := by exact_mod_cast hC.colSum_eq_zero j
          rw [hc, zero_mul]
  have hPv_sum : ∑ i : ι, ((P.map Complex.ofReal) *ᵥ v) i = s := by
    rw [hPv]
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    have hkC : (∑ i : ι, (k i : ℂ)) = 1 := by exact_mod_cast hksum
    rw [hkC, mul_one]
  have hmap : (C - P).map Complex.ofReal = C.map Complex.ofReal - P.map Complex.ofReal := by
    ext i j; simp
  have hsum_eq : -s = z * s := by
    have hlhs : ∑ i : ι, (((C - P).map Complex.ofReal) *ᵥ v) i = -s := by
      rw [hmap]
      simp only [Matrix.sub_mulVec, Pi.sub_apply, Finset.sum_sub_distrib, hCv_sum, hPv_sum,
        zero_sub]
    have hrhs : ∑ i : ι, (((C - P).map Complex.ofReal) *ᵥ v) i = z * s := by
      rw [hmul]
      simp [s, ← Finset.mul_sum]
    exact hlhs.symm.trans hrhs
  by_cases hs0 : s = 0
  · have hCv : (C.map Complex.ofReal) *ᵥ v = z • v := by
      rw [hmap, Matrix.sub_mulVec, hPv, hs0, zero_smul, sub_zero] at hmul
      exact hmul
    have hz_mem : z ∈ spectrum ℂ (C.map Complex.ofReal) :=
      Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv0, hCv⟩
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hCv
      let vr : ι → ℝ := fun j ↦ (v j).re
      let vi : ι → ℝ := fun j ↦ (v j).im
      have hCvr : C *ᵥ vr = 0 := by
        ext i
        have hi := congrArg Complex.re (congrFun hCv i)
        simpa [Matrix.mulVec, dotProduct, vr, Complex.mul_re] using hi
      have hCvi : C *ᵥ vi = 0 := by
        ext i
        have hi := congrArg Complex.im (congrFun hCv i)
        simpa [Matrix.mulVec, dotProduct, vi, Complex.mul_im] using hi
      obtain ⟨k₀, ⟨⟨_, _, _⟩, hspan⟩, _⟩ :=
        hC.existsUnique_normalized_perronVec_of_isBlockIrreducible hirr
      have hvr_eq : vr = (∑ i, vr i) • k₀ := hspan vr hCvr
      have hvi_eq : vi = (∑ i, vi i) • k₀ := hspan vi hCvi
      have hsr : ∑ i, vr i = 0 := by
        have := congrArg Complex.re hs0
        simpa [s, vr] using this
      have hsi : ∑ i, vi i = 0 := by
        have := congrArg Complex.im hs0
        simpa [s, vi] using this
      rw [hsr, zero_smul] at hvr_eq
      rw [hsi, zero_smul] at hvi_eq
      exact hv0 (funext fun j ↦ Complex.ext (congrFun hvr_eq j) (congrFun hvi_eq j))
    exact (hC.isDominantEigenvalue_zero_of_isBlockIrreducible hirr).2 z hz_mem hz0
  · have hz1 : z = -1 := by
      have hfac : (z + 1) * s = 0 := by linear_combination -hsum_eq
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfac).resolve_right hs0)
    rw [hz1]
    norm_num

private lemma exp_smul_mul_eq_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C P : Matrix ι ι ℝ} (hCP : C * P = 0) (t : ℝ) :
    NormedSpace.exp (t • C) * P = P := by
  have hpow_P : ∀ m : ℕ, (t • C) ^ (m + 1) * P = 0 := fun m ↦ by
    rw [pow_succ, Matrix.mul_assoc, Matrix.smul_mul, hCP, smul_zero, Matrix.mul_zero]
  have hhas_mat := hasSum_exp_matrix (t • C)
  let R : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
    { toFun := fun M ↦ M * P
      map_add' := fun M N ↦ Matrix.add_mul M N P
      map_smul' := fun c M ↦ Matrix.smul_mul c M P
      cont := continuous_id.matrix_mul continuous_const }
  have hhas_R : HasSum (fun m : ℕ ↦ if m = 0 then P else 0) (NormedSpace.exp (t • C) * P) :=
    (hhas_mat.map R.toAddMonoidHom R.continuous).congr_fun fun m ↦ by
      cases m with
      | zero => simp [R]
      | succ m => simp [R, hpow_P m]
  exact hhas_R.unique (hasSum_ite_eq (0 : ℕ) P)

private lemma exp_smul_idempotent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hPP : P * P = P) (s : ℝ) :
    NormedSpace.exp (s • P) = 1 + (Real.exp s - 1) • P := by
  have hpow_P : ∀ m : ℕ, (s • P) ^ (m + 1) = (s ^ (m + 1)) • P := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih, Matrix.smul_mul, Matrix.mul_smul, hPP, smul_smul, pow_succ]
      ring_nf
  have hhas_mat := hasSum_exp_matrix (s • P)
  have hhas_exp : HasSum (fun m : ℕ ↦ (s ^ m / (m.factorial : ℝ)) • P) (Real.exp s • P) := by
    have hsumm : Summable (fun m : ℕ ↦ s ^ m / (m.factorial : ℝ)) :=
      Real.summable_pow_div_factorial s
    have hts : ∑' m : ℕ, s ^ m / (m.factorial : ℝ) = Real.exp s := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
      refine tsum_congr fun m ↦ ?_
      simp [div_eq_inv_mul, mul_comm]
    have hhs : HasSum (fun m : ℕ ↦ s ^ m / (m.factorial : ℝ)) (Real.exp s) :=
      hts ▸ hsumm.hasSum
    exact hhs.smul_const P
  have hsub := hhas_exp.sub (hasSum_ite_eq (0 : ℕ) P)
  have hdiff : HasSum (fun m : ℕ ↦ if m = 0 then (1 : Matrix ι ι ℝ) else
      ((m.factorial : ℝ)⁻¹) • (s • P) ^ m) (1 + (Real.exp s • P - P)) := by
    have hsum_add := (hasSum_ite_eq (0 : ℕ) (1 : Matrix ι ι ℝ)).add hsub
    refine hsum_add.congr_fun fun m ↦ ?_
    cases m with
    | zero => simp
    | succ m =>
      rw [hpow_P m, smul_smul, div_eq_inv_mul, mul_comm]
      simp
  have hmatch : (fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹) • (s • P) ^ m) =
      fun m : ℕ ↦ if m = 0 then (1 : Matrix ι ι ℝ) else ((m.factorial : ℝ)⁻¹) • (s • P) ^ m := by
    funext m; cases m <;> simp
  rw [hmatch] at hhas_mat
  rw [hhas_mat.unique hdiff, sub_smul, one_smul]

private lemma exp_smul_mul_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℝ) (s : ℝ) :
    NormedSpace.exp (s • C) * C = C * NormedSpace.exp (s • C) := by
  have hhas := hasSum_exp_matrix (s • C)
  let L : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
    { toFun := fun M ↦ M * C
      map_add' := fun M N ↦ Matrix.add_mul M N C
      map_smul' := fun c M ↦ Matrix.smul_mul c M C
      cont := continuous_id.matrix_mul continuous_const }
  let R : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
    { toFun := fun M ↦ C * M
      map_add' := fun M N ↦ Matrix.mul_add C M N
      map_smul' := fun c M ↦ Matrix.mul_smul C c M
      cont := continuous_const.matrix_mul continuous_id }
  have hpow_comm : ∀ m : ℕ, (s • C) ^ m * C = C * (s • C) ^ m := fun m ↦
    ((Commute.refl C).smul_left s).pow_left m
  have hL : HasSum (fun m : ℕ ↦ (((m.factorial : ℝ)⁻¹) • (s • C) ^ m) * C)
      (NormedSpace.exp (s • C) * C) :=
    hhas.map L.toAddMonoidHom L.continuous
  have hR : HasSum (fun m : ℕ ↦ (((m.factorial : ℝ)⁻¹) • (s • C) ^ m) * C)
      (C * NormedSpace.exp (s • C)) :=
    (hhas.map R.toAddMonoidHom R.continuous).congr_fun fun m ↦ by
      change (((m.factorial : ℝ)⁻¹) • (s • C) ^ m) * C =
        C * (((m.factorial : ℝ)⁻¹) • (s • C) ^ m)
      rw [Matrix.mul_smul, Matrix.smul_mul, hpow_comm m]
  exact hL.unique hR

private lemma transientSubmatrix_charpoly_re_lt_zero {ι : Type*} [Fintype ι]
    {C : Matrix ι ι ℝ} (hC : C.IsKolmogorov) (nf : KolmogorovNormalForm C)
    [Fintype {j : ι // IsTransientState C j}]
    [DecidableEq {j : ι // IsTransientState C j}] :
    ∀ z : ℂ, Polynomial.aeval z
      (C.submatrix (Subtype.val : {j : ι // IsTransientState C j} → ι) Subtype.val).charpoly = 0 →
      z.re < 0 := by
  classical
  intro z hz
  let U := {j : ι // IsTransientState C j}
  let Ctr : Matrix U U ℝ := C.submatrix Subtype.val Subtype.val
  change Polynomial.aeval z Ctr.charpoly = 0 at hz
  have htr_map : ∀ x : U, ∃ b : Fin nf.numTransient, x.val ∈ nf.transientSet b := fun x ↦
    (nf.mem_transientSet_iff x.val).mpr x.property
  choose bIdx hbIdx using htr_map
  have hBT : Ctr.BlockTriangular bIdx := fun x y hlt ↦
    nf.transient_upperTriangular hlt x.val (hbIdx x) y.val (hbIdx y)
  have hchar : Ctr.charpoly = ∏ b ∈ Finset.image bIdx Finset.univ,
      (Ctr.toSquareBlock bIdx b).charpoly := hBT.charpoly_eq
  have hchar_block : ∀ b : Fin nf.numTransient,
      (Ctr.toSquareBlock bIdx b).charpoly = (nf.transientBlock b).charpoly := fun b ↦ by
    have hiff : ∀ x : U, bIdx x = b ↔ x.val ∈ nf.transientSet b := fun x ↦ by
      constructor
      · intro heq; exact heq ▸ hbIdx x
      · intro hx
        by_contra hne
        exact Finset.disjoint_left.mp (nf.pairwise_disjoint_transientSet hne) (hbIdx x) hx
    let e : {x : U // bIdx x = b} ≃ ↥(nf.transientSet b) :=
      { toFun := fun x ↦ ⟨x.val.val, (hiff x.val).mp x.property⟩
        invFun := fun y ↦ ⟨⟨y.val, (nf.mem_transientSet_iff y.val).mp ⟨b, y.property⟩⟩,
          (hiff _).mpr y.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hre : Matrix.reindex e e (Ctr.toSquareBlock bIdx b) = nf.transientBlock b := by
      ext i j; rfl
    rw [← hre, Matrix.charpoly_reindex]
  rw [hchar, ← Polynomial.eval_map_algebraMap, Polynomial.map_prod,
    Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨b, _, hb_root⟩ := hz
  rw [Polynomial.eval_map_algebraMap, hchar_block b] at hb_root
  have hmem : z ∈ spectrum ℂ ((nf.transientBlock b).map Complex.ofReal) := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_map_ofReal, Polynomial.IsRoot.def,
      Polynomial.eval_map]
    exact hb_root
  exact (nf.spectralBound_transientBlock_lt_zero hC b).2 z hmem

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Quantitative exponential decay for Hurwitz-stable matrices**: if every complex root of
`M.charpoly` has strictly negative real part, then there exist `K > 0` and `α > 0` such that for
all `t ≥ 0`, `‖NormedSpace.exp (t • M) *ᵥ v‖ ≤ K * Real.exp (-α * t) * ‖v‖` and every entry
satisfies `|(NormedSpace.exp (t • M)) i j| ≤ K * Real.exp (-α * t)`. -/
theorem exists_exp_decay_of_forall_charpoly_re_lt_zero (M : Matrix ι ι ℝ)
    (hroots : ∀ z : ℂ, Polynomial.aeval z M.charpoly = 0 → z.re < 0) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t →
      (∀ v : ι → ℝ, ‖NormedSpace.exp (t • M) *ᵥ v‖ ≤ K * Real.exp (-α * t) * ‖v‖) ∧
      (∀ i j : ι, |(NormedSpace.exp (t • M)) i j| ≤ K * Real.exp (-α * t)) := by
  let φ := (toEndCLMReal (ι := ι)).toAlgHom
  let L : (ι → ℝ) →L[ℝ] (ι → ℝ) := toEndCLMReal M
  have haeval : Polynomial.aeval L M.charpoly = 0 := by
    change Polynomial.aeval (φ M) M.charpoly = 0
    rw [Polynomial.aeval_algHom_apply φ M M.charpoly, Matrix.aeval_self_charpoly, map_zero]
  obtain ⟨K, α, hK, hα, hbound⟩ :=
    ContinuousLinearMap.exists_norm_exp_smul_le_of_aeval_eq_zero L haeval hroots
  refine ⟨K, α, hK, hα, fun t ht ↦ ⟨fun v ↦ ?_, fun i j ↦ ?_⟩⟩
  · have hmul : NormedSpace.exp (t • M) *ᵥ v = NormedSpace.exp (t • L) v := by
      change (toEndCLMReal (NormedSpace.exp (t • M))) v = (NormedSpace.exp (t • L)) v
      rw [toEndCLMReal_exp_smul]
    rw [hmul]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg v))
  · have hcol : (NormedSpace.exp (t • M) *ᵥ Pi.single j (1 : ℝ)) i =
        (NormedSpace.exp (t • M)) i j := by
      rw [Matrix.mulVec_single_one]
      rfl
    have hvec_norm : ‖(Pi.single j (1 : ℝ) : ι → ℝ)‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro k
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [Pi.single_eq_of_ne hkj]
    calc |(NormedSpace.exp (t • M)) i j|
        = ‖(NormedSpace.exp (t • M) *ᵥ Pi.single j (1 : ℝ)) i‖ := by rw [hcol, Real.norm_eq_abs]
      _ ≤ ‖NormedSpace.exp (t • M) *ᵥ Pi.single j (1 : ℝ)‖ := norm_le_pi_norm _ i
      _ ≤ ‖NormedSpace.exp (t • L)‖ * ‖(Pi.single j (1 : ℝ) : ι → ℝ)‖ := by
          change ‖(toEndCLMReal (NormedSpace.exp (t • M))) (Pi.single j 1)‖ ≤ _
          rw [toEndCLMReal_exp_smul]
          exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ (K * Real.exp (-α * t)) * 1 :=
          mul_le_mul (hbound t ht) hvec_norm (norm_nonneg _) (by positivity)
      _ = K * Real.exp (-α * t) := mul_one _

/-- If every complex root of `M.charpoly` has negative real part, then `NormedSpace.exp (t • M)`
converges to `0` as `t → +∞`. -/
theorem tendsto_exp_smul_atTop_zero_of_forall_charpoly_re_lt_zero (M : Matrix ι ι ℝ)
    (hroots : ∀ z : ℂ, Polynomial.aeval z M.charpoly = 0 → z.re < 0) :
    Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • M)) atTop (𝓝 0) := by
  obtain ⟨K, α, _, hα, hdecay⟩ := exists_exp_decay_of_forall_charpoly_re_lt_zero M hroots
  refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
  refine squeeze_zero_norm' (a := fun t : ℝ ↦ K * Real.exp (-α * t)) ?_
    (tendsto_mul_exp_neg_mul_atTop_zero K hα)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simpa [Real.norm_eq_abs] using (hdecay t ht).2 i j

/-- For any Kolmogorov matrix `C` and any `t ≥ 0`, `NormedSpace.exp (t • C)` is entrywise
nonnegative. -/
theorem IsKolmogorov.exp_smul_isEntrywiseNonneg {C : Matrix ι ι ℝ} (hC : C.IsKolmogorov)
    {t : ℝ} (ht : 0 ≤ t) : (NormedSpace.exp (t • C)).IsEntrywiseNonneg :=
  (isMetzler_iff_forall_exp_nonneg C).mp hC.isMetzler t ht

/-- For any Kolmogorov matrix `C` and any `t : ℝ`, the constant all-ones vector is a left
fixed vector of `NormedSpace.exp (t • C)`: `(fun _ ↦ 1) ᵥ* NormedSpace.exp (t • C) = fun _ ↦ 1`. -/
theorem IsKolmogorov.vecMul_ones_exp_smul {C : Matrix ι ι ℝ} (hC : C.IsKolmogorov) (t : ℝ) :
    (fun _ : ι ↦ (1 : ℝ)) ᵥ* NormedSpace.exp (t • C) = fun _ ↦ 1 := by
  have h1 : (fun _ : ι ↦ (1 : ℝ)) ᵥ* (t • C) = (0 : ι → ℝ) := by
    ext j
    simp [Matrix.vecMul, dotProduct, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      hC.colSum_eq_zero j]
  have hpow : ∀ k : ℕ, (fun _ : ι ↦ (1 : ℝ)) ᵥ* (t • C) ^ k =
      if k = 0 then (fun _ : ι ↦ (1 : ℝ)) else (0 : ι → ℝ) := by
    intro k
    cases k with
    | zero => simp
    | succ k =>
      rw [pow_succ', ← Matrix.vecMul_vecMul, h1, Matrix.zero_vecMul]
      simp
  have hhas_mat := hasSum_exp_matrix (t • C)
  let L : Matrix ι ι ℝ →L[ℝ] (ι → ℝ) :=
    { toFun := fun M ↦ (fun _ : ι ↦ (1 : ℝ)) ᵥ* M
      map_add' := fun M N ↦ Matrix.vecMul_add _ _ _
      map_smul' := fun c M ↦ Matrix.vecMul_smul _ _ _
      cont := continuous_pi fun j ↦ by
        simp only [Matrix.vecMul, dotProduct, one_mul]
        fun_prop }
  have hhas_vec : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) •
      ((fun _ : ι ↦ (1 : ℝ)) ᵥ* (t • C) ^ k))
      ((fun _ : ι ↦ (1 : ℝ)) ᵥ* NormedSpace.exp (t • C)) := by
    simpa [L, Function.comp_def, Matrix.vecMul_smul] using
      hhas_mat.map L.toAddMonoidHom L.continuous
  have hterm : (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • ((fun _ : ι ↦ (1 : ℝ)) ᵥ* (t • C) ^ k)) =
      fun k : ℕ ↦ if k = 0 then (fun _ : ι ↦ (1 : ℝ)) else (0 : ι → ℝ) := by
    funext k
    rw [hpow k]
    by_cases hk : k = 0
    · subst hk; simp
    · simp [hk]
  rw [hterm] at hhas_vec
  have hsingle : HasSum (fun k : ℕ ↦ if k = 0 then (fun _ : ι ↦ (1 : ℝ)) else (0 : ι → ℝ))
      (fun _ : ι ↦ (1 : ℝ)) := hasSum_ite_eq (0 : ℕ) (fun _ : ι ↦ (1 : ℝ))
  exact hhas_vec.unique hsingle

/-- **Conservation of total population**: for every Kolmogorov matrix `C`, initial vector `u₀`,
and `t : ℝ`, `∑ i, (NormedSpace.exp (t • C) *ᵥ u₀) i = ∑ i, u₀ i`. -/
theorem IsKolmogorov.sum_exp_smul_mulVec {C : Matrix ι ι ℝ} (hC : C.IsKolmogorov)
    (t : ℝ) (u₀ : ι → ℝ) :
    ∑ i : ι, (NormedSpace.exp (t • C) *ᵥ u₀) i = ∑ i : ι, u₀ i := by
  calc ∑ i : ι, (NormedSpace.exp (t • C) *ᵥ u₀) i
      = (fun _ : ι ↦ (1 : ℝ)) ⬝ᵥ (NormedSpace.exp (t • C) *ᵥ u₀) := by simp [dotProduct]
    _ = ((fun _ : ι ↦ (1 : ℝ)) ᵥ* NormedSpace.exp (t • C)) ⬝ᵥ u₀ := Matrix.dotProduct_mulVec _ _ _
    _ = (fun _ : ι ↦ (1 : ℝ)) ⬝ᵥ u₀ := by rw [hC.vecMul_ones_exp_smul t]
    _ = ∑ i : ι, u₀ i := by simp [dotProduct]

/-- **Exponential ergodicity of irreducible Kolmogorov semigroups**: if `C` is a block-irreducible
Kolmogorov matrix with unique normalized positive Perron vector `k` (`C *ᵥ k = 0`, `∑ i, k i = 1`),
then there exist `K > 0` and `α > 0` such that
`|NormedSpace.exp (t • C) i j - k i| ≤ K * Real.exp (-α * t)` for all `t ≥ 0` and `i, j : ι`. -/
theorem IsKolmogorov.exists_exp_sub_vecMulVec_le_of_isBlockIrreducible {C : Matrix ι ι ℝ}
    (hC : C.IsKolmogorov) (hirr : C.IsBlockIrreducible) {k : ι → ℝ}
    (hCk : C *ᵥ k = 0) (hksum : ∑ i, k i = 1) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧ ∀ t : ℝ, 0 ≤ t → ∀ i j : ι,
      |(NormedSpace.exp (t • C)) i j - k i| ≤ K * Real.exp (-α * t) := by
  -- Step 1: Set up the rank-one stationary projector `P = k 1ᵀ` and show `C - P` is Hurwitz.
  let P : Matrix ι ι ℝ := Matrix.vecMulVec k (fun _ ↦ 1)
  have hCP : C * P = 0 := mul_vecMulVec_ones_eq_zero hCk
  have hPC : P * C = 0 := vecMulVec_ones_mul_eq_zero hC k
  have hPP : P * P = P := vecMulVec_ones_mul_self hksum
  have hroots : ∀ z : ℂ, Polynomial.aeval z (C - P).charpoly = 0 → z.re < 0 :=
    charpoly_sub_vecMulVec_re_lt_zero hC hirr hksum
  obtain ⟨K, α, hK, hα, hdecay⟩ := exists_exp_decay_of_forall_charpoly_re_lt_zero (C - P) hroots
  -- Step 2: Express `exp (t • C) - P = exp (t • (C - P)) - exp (-t) • P`.
  have hid : ∀ t : ℝ, NormedSpace.exp (t • C) - P =
      NormedSpace.exp (t • (C - P)) - Real.exp (-t) • P := fun t ↦ by
    have hcomm : Commute (t • C) ((-t) • P) := by
      simp [Commute, SemiconjBy, hCP, hPC]
    have hsplit : t • (C - P) = t • C + (-t) • P := by
      rw [smul_sub, neg_smul, sub_eq_add_neg]
    rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, exp_smul_idempotent hPP (-t),
      Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, exp_smul_mul_eq_self hCP t,
      sub_smul, one_smul]
    abel
  -- Step 3: Bound `|k i| ≤ 1` and combine the two exponential decay rates via `β = min α 1`.
  let β : ℝ := min α 1
  have hβ : 0 < β := lt_min hα zero_lt_one
  refine ⟨K + 1, β, by positivity, hβ, fun t ht i j ↦ ?_⟩
  have hP_entry : P i j = k i := by simp [P, Matrix.vecMulVec_apply]
  have hk_nn : ∀ r : ι, 0 ≤ k r := fun r ↦ by
    by_contra hneg
    push Not at hneg
    obtain ⟨k₀, ⟨⟨hk₀_pos, _, _⟩, hspan⟩, _⟩ :=
      hC.existsUnique_normalized_perronVec_of_isBlockIrreducible hirr
    have hkeq : k = (∑ s, k s) • k₀ := hspan k hCk
    rw [hksum, one_smul] at hkeq
    exact hneg.not_ge (hkeq ▸ (hk₀_pos r).le)
  have hk_le : |k i| ≤ 1 := by
    have hki_le : k i ≤ ∑ r : ι, k r :=
      Finset.single_le_sum (fun r _ ↦ hk_nn r) (Finset.mem_univ i)
    rw [hksum] at hki_le
    rwa [abs_of_nonneg (hk_nn i)]
  have htri : |(NormedSpace.exp (t • C)) i j - k i| ≤
      |(NormedSpace.exp (t • (C - P))) i j| + Real.exp (-t) * |k i| := by
    have he := congrFun (congrFun (hid t) i) j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hP_entry] at he
    rw [he]
    calc |(NormedSpace.exp (t • (C - P))) i j - Real.exp (-t) * k i|
        ≤ |(NormedSpace.exp (t • (C - P))) i j| + |Real.exp (-t) * k i| := abs_sub _ _
      _ = |(NormedSpace.exp (t • (C - P))) i j| + Real.exp (-t) * |k i| := by
          rw [abs_mul, abs_of_pos (Real.exp_pos (-t))]
  have hexp1 : Real.exp (-α * t) ≤ Real.exp (-β * t) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_left α 1])
  have hexp2 : Real.exp (-t) ≤ Real.exp (-β * t) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_right α 1])
  calc |(NormedSpace.exp (t • C)) i j - k i|
      ≤ |(NormedSpace.exp (t • (C - P))) i j| + Real.exp (-t) * |k i| := htri
    _ ≤ K * Real.exp (-α * t) + Real.exp (-t) * 1 := by
        gcongr
        exact (hdecay t ht).2 i j
    _ ≤ K * Real.exp (-β * t) + 1 * Real.exp (-β * t) := by
        rw [mul_one, one_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hexp1 hK.le) hexp2
    _ = (K + 1) * Real.exp (-β * t) := by ring

/-- For a block-irreducible Kolmogorov matrix `C` with unique normalized Perron vector `k`,
`NormedSpace.exp (t • C)` converges as `t → +∞` to the rank-one projection `vecMulVec k 1`. -/
theorem IsKolmogorov.tendsto_exp_smul_of_isBlockIrreducible {C : Matrix ι ι ℝ}
    (hC : C.IsKolmogorov) (hirr : C.IsBlockIrreducible) {k : ι → ℝ}
    (hCk : C *ᵥ k = 0) (hksum : ∑ i, k i = 1) :
    Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • C)) atTop
      (𝓝 (Matrix.vecMulVec k (fun _ ↦ 1))) := by
  obtain ⟨K, α, _, hα, hbound⟩ :=
    hC.exists_exp_sub_vecMulVec_le_of_isBlockIrreducible hirr hCk hksum
  refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp (tendsto_mul_exp_neg_mul_atTop_zero K hα)) ε hε
  refine ⟨max T 0, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := (le_max_right T 0).trans ht
  have htT : T ≤ t := (le_max_left T 0).trans ht
  have hdist : dist (K * Real.exp (-α * t)) 0 < ε := hT t htT
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
  simpa [Real.dist_eq, Matrix.vecMulVec_apply] using (hbound t ht0 i j).trans_lt hdist

/-- **Asymptotic convergence to the stable patch distribution**: for a block-irreducible
Kolmogorov matrix `C` with unique normalized Perron vector `k`, any trajectory
`t ↦ NormedSpace.exp (t • C) *ᵥ u₀` converges as `t → +∞` to `(∑ i, u₀ i) • k` (and for fixed
`t > 0`, `NormedSpace.exp ((t / ε) • C) *ᵥ u₀ → (∑ i, u₀ i) • k` as `ε → 0⁺`). -/
theorem IsKolmogorov.tendsto_exp_smul_mulVec_of_isBlockIrreducible {C : Matrix ι ι ℝ}
    (hC : C.IsKolmogorov) (hirr : C.IsBlockIrreducible) {k : ι → ℝ}
    (hCk : C *ᵥ k = 0) (hksum : ∑ i, k i = 1) (u₀ : ι → ℝ) :
    Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • C) *ᵥ u₀) atTop (𝓝 ((∑ i, u₀ i) • k)) ∧
      ∀ t : ℝ, 0 < t →
        Tendsto (fun ε : ℝ ↦ NormedSpace.exp ((t / ε) • C) *ᵥ u₀) (𝓝[>] 0)
          (𝓝 ((∑ i, u₀ i) • k)) := by
  have hcont : Continuous (fun M : Matrix ι ι ℝ ↦ M *ᵥ u₀) :=
    continuous_id.matrix_mulVec continuous_const
  have hmul : Matrix.vecMulVec k (fun _ : ι ↦ (1 : ℝ)) *ᵥ u₀ = (∑ i, u₀ i) • k := by
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, ← Finset.mul_sum, mul_comm]
  have htend := (hcont.tendsto _).comp
    (hC.tendsto_exp_smul_of_isBlockIrreducible hirr hCk hksum)
  rw [hmul] at htend
  refine ⟨htend, fun t ht ↦ htend.comp ?_⟩
  exact (tendsto_inv_nhdsGT_zero.const_mul_atTop ht).congr fun ε ↦ (div_eq_mul_inv t ε).symm

/-- **Exponential extinction on transient states**: for any Kolmogorov matrix `C` and any initial
vector `u₀ : ι → ℝ`, the trajectory `t ↦ NormedSpace.exp (t • C) *ᵥ u₀` decays exponentially to `0`
on every transient state `j`. -/
theorem IsKolmogorov.exists_exp_decay_transient {C : Matrix ι ι ℝ} (hC : C.IsKolmogorov) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧ ∀ (u₀ : ι → ℝ) (t : ℝ), 0 ≤ t → ∀ j : ι, IsTransientState C j →
      |(NormedSpace.exp (t • C) *ᵥ u₀) j| ≤ K * Real.exp (-α * t) * ‖u₀‖ := by
  classical
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · exact ⟨1, 1, zero_lt_one, zero_lt_one, fun _ _ _ j ↦ isEmptyElim j⟩
  -- Step 1: Show the transient principal submatrix `Ctr` is Hurwitz via `KolmogorovNormalForm`.
  obtain ⟨nf⟩ := hC.exists_normalForm
  let U := {j : ι // IsTransientState C j}
  let _ : Fintype U := Subtype.fintype _
  let _ : DecidableEq U := Classical.decEq U
  let Ctr : Matrix U U ℝ := C.submatrix Subtype.val Subtype.val
  have hroots : ∀ z : ℂ, Polynomial.aeval z Ctr.charpoly = 0 → z.re < 0 :=
    transientSubmatrix_charpoly_re_lt_zero hC nf
  obtain ⟨K, α, hK, hα, hdecay⟩ := exists_exp_decay_of_forall_charpoly_re_lt_zero Ctr hroots
  refine ⟨K, α, hK, hα, fun u₀ t ht j hj ↦ ?_⟩
  -- Step 2: Restrict the trajectory to `U` and show it solves `u' = Ctr *ᵥ u`.
  let u : ℝ → U → ℝ := fun s x ↦ (NormedSpace.exp (s • C) *ᵥ u₀) x.val
  have hu_deriv : ∀ s : ℝ, HasDerivAt u (Ctr *ᵥ u s) s := by
    intro s
    rw [hasDerivAt_pi]
    intro x
    have hrow : (fun r : ℝ ↦ (NormedSpace.exp (r • C) *ᵥ u₀) x.val) =
        fun r : ℝ ↦ ∑ k : ι, (NormedSpace.exp (r • C)) x.val k * u₀ k := by
      funext r; simp [Matrix.mulVec, dotProduct]
    have hderiv_sum : HasDerivAt
        (fun r : ℝ ↦ ∑ k : ι, (NormedSpace.exp (r • C)) x.val k * u₀ k)
        (∑ k : ι, ((NormedSpace.exp (s • C) * C) x.val k) * u₀ k) s :=
      HasDerivAt.fun_sum fun k _ ↦ (Matrix.hasDerivAt_exp_smul_apply C x.val k s).mul_const (u₀ k)
    have hval_eq : (∑ k : ι, ((NormedSpace.exp (s • C) * C) x.val k) * u₀ k) = (Ctr *ᵥ u s) x := by
      rw [exp_smul_mul_comm C s]
      have h1 : (∑ k : ι, ((C * NormedSpace.exp (s • C)) x.val k) * u₀ k) =
          (C *ᵥ (NormedSpace.exp (s • C) *ᵥ u₀)) x.val := by
        change ((C * NormedSpace.exp (s • C)) *ᵥ u₀) x.val =
          (C *ᵥ (NormedSpace.exp (s • C) *ᵥ u₀)) x.val
        rw [Matrix.mulVec_mulVec]
      rw [h1, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
      have hsplit : ∑ k : ι, C x.val k * (NormedSpace.exp (s • C) *ᵥ u₀) k =
          ∑ k ∈ Finset.univ.filter (fun k : ι ↦ IsTransientState C k),
            C x.val k * (NormedSpace.exp (s • C) *ᵥ u₀) k := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : ι ↦ IsTransientState C k)]
        have hcl_sum : ∑ k ∈ Finset.univ.filter (fun k : ι ↦ ¬ IsTransientState C k),
            C x.val k * (NormedSpace.exp (s • C) *ᵥ u₀) k = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            have hk_cl : IsClosedState C k :=
              (isClosedState_or_isTransientState C k).resolve_right (Finset.mem_filter.mp hk).2
            rw [apply_eq_zero_of_isTransientState_of_isClosedState x.property hk_cl, zero_mul]
        rw [hcl_sum, add_zero]
      rw [hsplit, ← Finset.sum_coe_sort (Finset.univ.filter fun k : ι ↦ IsTransientState C k)]
      let eU : ↥(Finset.univ.filter (fun k : ι ↦ IsTransientState C k)) ≃ U :=
        { toFun := fun k ↦ ⟨k.val, (Finset.mem_filter.mp k.property).2⟩
          invFun := fun k ↦ ⟨k.val, Finset.mem_filter.mpr ⟨Finset.mem_univ k.val, k.property⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← Equiv.sum_comp eU.symm]
      exact Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hrow]
    exact hderiv_sum.congr_deriv hval_eq
  -- Step 3: Conclude `u t = exp (t • Ctr) *ᵥ u 0` and apply the Hurwitz decay bound on `Ctr`.
  have hu_exp : u t = NormedSpace.exp (t • Ctr) *ᵥ u 0 := by
    let Ltr : (U → ℝ) →L[ℝ] (U → ℝ) := toEndCLMReal Ctr
    have hu_L : ∀ s : ℝ, HasDerivAt u (Ltr (u s)) s := hu_deriv
    have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun s ↦ (hu_L s).continuousAt
    have heq := ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt
      hu_cont.continuousOn (fun s _ ↦ (hu_L s).hasDerivWithinAt) ht
    change u t = (NormedSpace.exp (t • Ltr)) (u 0) at heq
    rw [← toEndCLMReal_exp_smul] at heq
    exact heq
  have hu0_norm : ‖u 0‖ ≤ ‖u₀‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg u₀)]
    intro x
    have hx0 : u 0 x = u₀ x.val := by simp [u]
    rw [hx0]
    exact norm_le_pi_norm u₀ x.val
  calc |(NormedSpace.exp (t • C) *ᵥ u₀) j|
      = ‖u t ⟨j, hj⟩‖ := by simp [u, Real.norm_eq_abs]
    _ ≤ ‖u t‖ := norm_le_pi_norm _ _
    _ = ‖NormedSpace.exp (t • Ctr) *ᵥ u 0‖ := by rw [hu_exp]
    _ ≤ K * Real.exp (-α * t) * ‖u 0‖ := (hdecay t ht).1 (u 0)
    _ ≤ K * Real.exp (-α * t) * ‖u₀‖ :=
        mul_le_mul_of_nonneg_left hu0_norm (by positivity)

/-- **Asymptotic extinction on transient states**: for any Kolmogorov matrix `C` and any
transient state `j`, `(NormedSpace.exp (t • C) *ᵥ u₀) j → 0` as `t → +∞` (and for fixed `t > 0`,
`(NormedSpace.exp ((t / ε) • C) *ᵥ u₀) j → 0` as `ε → 0⁺`). -/
theorem IsKolmogorov.tendsto_exp_smul_mulVec_transient_zero {C : Matrix ι ι ℝ}
    (hC : C.IsKolmogorov) (u₀ : ι → ℝ) {j : ι} (hj : IsTransientState C j) :
    Tendsto (fun t : ℝ ↦ (NormedSpace.exp (t • C) *ᵥ u₀) j) atTop (𝓝 0) ∧
      ∀ t : ℝ, 0 < t →
        Tendsto (fun ε : ℝ ↦ (NormedSpace.exp ((t / ε) • C) *ᵥ u₀) j) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨K, α, _, hα, hdecay⟩ := hC.exists_exp_decay_transient
  have hlim : Tendsto (fun t : ℝ ↦ (NormedSpace.exp (t • C) *ᵥ u₀) j) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ K * Real.exp (-α * t) * ‖u₀‖) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      simpa [Real.norm_eq_abs] using hdecay u₀ t ht j hj
    · simpa [zero_mul] using (tendsto_mul_exp_neg_mul_atTop_zero K hα).mul_const ‖u₀‖
  refine ⟨hlim, fun t ht ↦ hlim.comp ?_⟩
  exact (tendsto_inv_nhdsGT_zero.const_mul_atTop ht).congr fun ε ↦ (div_eq_mul_inv t ε).symm

end ExponentialSemigroup

end Matrix
