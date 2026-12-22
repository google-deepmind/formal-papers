/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.SymmetricGrothendieck

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Spectral Energy Lower Bounds, Submatrix Monotonicity, and Operator-Norm Bounds

This module extends `PaperLib.Analysis.Matrix.SymmetricGrothendieck` with spectral and submatrix
inequalities for finite real matrices under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Energy-to-SDP-surplus lower bound**
   (`Matrix.IsHermitian.energy_div_four_le_sdpSurplus`):
   for every real symmetric traceless matrix `A : Matrix n n ℝ`, `(1 / 4 : ℝ) * hA.energy ≤
   A.sdpSurplus`, proved by testing `A.sdpSurplus` against the orthogonal spectral projection
   onto the strictly negative eigenspace of `A`.
2. **Energy-to-cut-surplus logarithmic lower bound**
   (`Matrix.IsHermitian.energy_div_log_le_cutSurplus`): for `2 ≤ Fintype.card n` and
   zero-diagonal real symmetric `A`, combining `energy_div_four_le_sdpSurplus` with
   `Matrix.sdpSurplus_le_mul_log` yields
   `(1 / 240 : ℝ) * (hA.energy / Real.log (Fintype.card n)) ≤ A.cutSurplus`.
3. **Submatrix monotonicity of `cutSurplus`** (`Matrix.cutSurplus_submatrix_le`): for any
   zero-diagonal matrix `A : Matrix n n ℝ` and embedding `f : m ↪ n`,
   `(A.submatrix f f).cutSurplus ≤ A.cutSurplus`, proved by extending `±1` vertex assignments on
   `m` one outside vertex at a time using the zero-diagonal averaging identity.
4. **Frobenius-squared and submatrix operator-norm bounds**
   (`Matrix.IsHermitian.sum_sq_le_l2_opNorm_mul_energy`,
   `Matrix.IsHermitian.l2_opNorm_submatrix_le`): in scope `Matrix.Norms.L2Operator`,
   `∑ i, ∑ j, A i j ^ 2 ≤ ‖A‖ * hA.energy` and `‖A.submatrix f f‖ ≤ ‖A‖` (via Cauchy
   eigenvalue interlacing).
5. **Non-vacuity and sharpness witnesses** (`Matrix.exists_energy_surplus_witness_fin_three`,
   `Matrix.not_cutSurplus_submatrix_le_of_diag_ne_zero`): concrete verification of all five
   bounds on the `K₃` adjacency matrix with `Fin 2 ↪ Fin 3`, and a `1 × 1` positive-diagonal
   counterexample showing `cutSurplus_submatrix_le` fails when `A 0 0 ≠ 0`.

## Main results

- `Matrix.IsHermitian.energy_div_four_le_sdpSurplus`
- `Matrix.IsHermitian.energy_div_log_le_cutSurplus`
- `Matrix.cutSurplus_submatrix_le`
- `Matrix.IsHermitian.sum_sq_le_l2_opNorm_mul_energy`
- `Matrix.IsHermitian.l2_opNorm_submatrix_le`
- `Matrix.exists_energy_surplus_witness_fin_three`
- `Matrix.not_cutSurplus_submatrix_le_of_diag_ne_zero`

## References

- R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer, 1997,
  doi:10.1007/978-1-4612-0653-8, ISBN 978-0-387-94846-1.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  doi:10.1017/cbo9781139020411, ISBN 978-0-521-54823-6.
* Eero Räty, István Tomon, *Large cuts in hypergraphs via energy*, arXiv:2410.01682 (2024)
  (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### 1. Energy Lower Bounds for SDP and Cut Surpluses -/

section EnergyLowerBounds

/-- **Energy-to-SDP-surplus lower bound.** For any traceless real symmetric matrix
`A : Matrix n n ℝ`, `(1 / 4 : ℝ) * hA.energy ≤ A.sdpSurplus`. -/
theorem IsHermitian.energy_div_four_le_sdpSurplus {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (htr : A.trace = 0) :
    (1 / 4 : ℝ) * hA.energy ≤ A.sdpSurplus := by
  rcases isEmpty_or_nonempty n with _ | _
  · have he : hA.energy = 0 := by
      rw [hA.energy_def, Fintype.sum_empty]
    rw [he, mul_zero]
    exact A.sdpSurplus_nonneg
  classical
  -- Step 1: Project onto the strictly negative eigenspace of `A` as a PSD test matrix `X`.
  let U : Matrix n n ℝ := hA.eigenvectorUnitary
  let d : n → ℝ := fun i ↦ if hA.eigenvalues i < 0 then 1 else 0
  let X : Matrix n n ℝ := U * diagonal d * Uᴴ
  have hX_psd : X.PosSemidef := by
    have hd : (diagonal d).PosSemidef := posSemidef_diagonal_iff.mpr fun i ↦ by
      dsimp [d]
      split_ifs <;> norm_num
    simpa only [X, Matrix.mul_assoc] using hd.mul_mul_conjTranspose_same U
  have hUU : U * Uᴴ = 1 := by
    simpa only [U, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.property
  have hU_mul : Uᴴ * U = 1 := by
    simpa only [U, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.property
  -- Step 2: Verify diagonal entries `X j j ≤ 1` from `d k ≤ 1` and orthogonality of `U`.
  have hX_diag : ∀ j, X j j ≤ 1 := fun j ↦ by
    have hdiag_entry : X j j = ∑ k : n, d k * (U j k * U j k) := by
      dsimp only [X]
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, star_trivial]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hUU_entry : (1 : Matrix n n ℝ) j j = ∑ k : n, U j k * U j k := by
      rw [← hUU, Matrix.mul_apply]
      simp only [Matrix.conjTranspose_apply, star_trivial]
    rw [hdiag_entry]
    calc ∑ k : n, d k * (U j k * U j k)
        ≤ ∑ k : n, 1 * (U j k * U j k) := by
          refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (mul_self_nonneg _)
          dsimp [d]
          split_ifs <;> norm_num
      _ = ∑ k : n, U j k * U j k := by simp only [one_mul]
      _ = (1 : Matrix n n ℝ) j j := hUU_entry.symm
      _ = 1 := Matrix.one_apply_eq j
  -- Step 3: Evaluate `-(1 / 2) * ∑ i, ∑ j, A i j * X i j = (1 / 4) * hA.energy`.
  have hspec : A = U * diagonal hA.eigenvalues * Uᴴ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
      Matrix.star_eq_conjTranspose] using hA.spectral_theorem
  have hAX_tr : ∑ i, ∑ j, A i j * X i j = ∑ k : n, hA.eigenvalues k * d k := by
    have hsum_tr : ∑ i, ∑ j, A i j * X i j = (A * X).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hXji : X j i = X i j := by simpa only [star_trivial] using hX_psd.isHermitian.apply i j
      rw [hXji]
    have hAX : A * X = U * diagonal (fun k ↦ hA.eigenvalues k * d k) * Uᴴ := by
      calc A * X
          = (U * diagonal hA.eigenvalues * Uᴴ) * (U * diagonal d * Uᴴ) := by
              conv_lhs => lhs; rw [hspec]
        _ = U * diagonal hA.eigenvalues * (Uᴴ * U) * diagonal d * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = U * (diagonal hA.eigenvalues * diagonal d) * Uᴴ := by
            rw [hU_mul, Matrix.mul_one, Matrix.mul_assoc U]
        _ = U * diagonal (fun k ↦ hA.eigenvalues k * d k) * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal]
    rw [hsum_tr, hAX, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_mul, Matrix.one_mul,
      Matrix.trace_diagonal]
  have hsum_eig : ∑ k : n, hA.eigenvalues k = 0 := by
    simpa [htr] using hA.trace_eq_sum_eigenvalues.symm
  have hval : -(1 / 2 : ℝ) * ∑ i, ∑ j, A i j * X i j = (1 / 4 : ℝ) * hA.energy := by
    rw [hAX_tr, Finset.mul_sum]
    have hterm : ∀ k : n,
        -(1 / 2 : ℝ) * (hA.eigenvalues k * d k) =
          (1 / 4 : ℝ) * (|hA.eigenvalues k| - hA.eigenvalues k) := fun k ↦ by
      dsimp [d]
      split_ifs with hk
      · rw [abs_of_neg hk]; ring
      · rw [abs_of_nonneg (not_lt.mp hk)]; ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, hsum_eig, sub_zero,
      ← hA.energy_def]
  rw [← hval]
  exact (A.sdpSurplus_le_iff).mp le_rfl X hX_psd hX_diag

/-- **Energy-to-cut-surplus logarithmic lower bound.** For any zero-diagonal real symmetric matrix
`A : Matrix n n ℝ` with `2 ≤ Fintype.card n`,
`(1 / 240 : ℝ) * (hA.energy / Real.log (Fintype.card n)) ≤ A.cutSurplus`. -/
theorem IsHermitian.energy_div_log_le_cutSurplus {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (hdiag : ∀ i, A i i = 0)
    (hn : 2 ≤ Fintype.card n) :
    (1 / 240 : ℝ) * (hA.energy / Real.log (Fintype.card n)) ≤ A.cutSurplus := by
  have htr : A.trace = 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, hdiag, Finset.sum_const_zero]
  have hsdp := hA.energy_div_four_le_sdpSurplus htr
  have hgroth := A.sdpSurplus_le_mul_log hdiag hn
  have hcard : (1 : ℝ) < Fintype.card n := by exact_mod_cast (by omega : 1 < Fintype.card n)
  have hlog_pos : 0 < Real.log (Fintype.card n) := Real.log_pos hcard
  rw [mul_div_assoc', div_le_iff₀ hlog_pos]
  linarith

end EnergyLowerBounds

/-! ### 2. Submatrix Monotonicity of `cutSurplus` -/

section SubmatrixMonotonicity

private lemma cutForm_update_one_add_neg_one {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hdiag : ∀ i, A i i = 0) (y : n → ℝ) (v : n) (hyv : y v = 0) :
    (-(1 / 2 : ℝ) * ∑ i, ∑ j, A i j * Function.update y v 1 i * Function.update y v 1 j) +
      (-(1 / 2 : ℝ) *
        ∑ i, ∑ j, A i j * Function.update y v (-1) i * Function.update y v (-1) j) =
      2 * (-(1 / 2 : ℝ) * ∑ i, ∑ j, A i j * y i * y j) := by
  have hterm : ∀ i j : n,
      A i j * Function.update y v 1 i * Function.update y v 1 j +
        A i j * Function.update y v (-1) i * Function.update y v (-1) j =
      2 * (A i j * y i * y j) := fun i j ↦ by
    by_cases hi : i = v <;> by_cases hj : j = v
    · subst hi hj
      simp [hdiag, hyv]
    · subst hi
      simp [hj, hyv]
    · subst hj
      simp [hi, hyv]
    · simp only [Function.update_of_ne hi, Function.update_of_ne hj]
      ring
  have hsum : (∑ i, ∑ j, A i j * Function.update y v 1 i * Function.update y v 1 j) +
      (∑ i, ∑ j, A i j * Function.update y v (-1) i * Function.update y v (-1) j) =
      2 * ∑ i, ∑ j, A i j * y i * y j := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hterm i j
  linarith

private lemma exists_sign_ge_of_zero_outside {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (hdiag : ∀ i, A i i = 0) (s : Finset n) :
    ∀ y : n → ℝ, (∀ v ∈ s, y v = 0) → (∀ v ∉ s, y v ∈ ({-1, 1} : Set ℝ)) →
      ∃ z : n → ℝ, (∀ v, z v ∈ ({-1, 1} : Set ℝ)) ∧
        -(1 / 2 : ℝ) * ∑ i, ∑ j, A i j * y i * y j ≤
          -(1 / 2 : ℝ) * ∑ i, ∑ j, A i j * z i * z j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro y _ hy1
      exact ⟨y, fun v ↦ hy1 v (Finset.notMem_empty v), le_rfl⟩
  | @insert v s hv ih =>
      intro y hy0 hy1
      have hyv : y v = 0 := hy0 v (Finset.mem_insert_self v s)
      have havg := cutForm_update_one_add_neg_one A hdiag y v hyv
      let F : (n → ℝ) → ℝ := fun w ↦ -(1 / 2 : ℝ) * ∑ i, ∑ j, A i j * w i * w j
      have hchoose : ∃ t ∈ ({-1, 1} : Set ℝ), F y ≤ F (Function.update y v t) := by
        by_cases h1 : F y ≤ F (Function.update y v 1)
        · exact ⟨1, Or.inr rfl, h1⟩
        · exact ⟨-1, Or.inl rfl, by dsimp [F] at havg h1 ⊢; linarith⟩
      obtain ⟨t, ht, hFy⟩ := hchoose
      let y' : n → ℝ := Function.update y v t
      have hy'0 : ∀ u ∈ s, y' u = 0 := fun u hu ↦ by
        have huv : u ≠ v := fun h ↦ hv (h ▸ hu)
        simp only [y', Function.update_of_ne huv]
        exact hy0 u (Finset.mem_insert_of_mem hu)
      have hy'1 : ∀ u ∉ s, y' u ∈ ({-1, 1} : Set ℝ) := fun u hu ↦ by
        by_cases huv : u = v
        · subst huv; simpa only [y', Function.update_self] using ht
        · simp only [y', Function.update_of_ne huv]
          exact hy1 u fun hmem ↦ (Finset.mem_insert.mp hmem).elim huv hu
      obtain ⟨z, hz, hFz⟩ := ih y' hy'0 hy'1
      exact ⟨z, hz, hFy.trans hFz⟩

/-- **Submatrix monotonicity of `cutSurplus`.** For any zero-diagonal matrix `A : Matrix n n ℝ`
and embedding `f : m ↪ n`, `(A.submatrix f f).cutSurplus ≤ A.cutSurplus`. -/
theorem cutSurplus_submatrix_le {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix n n ℝ) (hdiag : ∀ i, A i i = 0) (f : m ↪ n) :
    (A.submatrix f f).cutSurplus ≤ A.cutSurplus := by
  classical
  rw [cutSurplus_le_iff]
  intro x hx
  let y : n → ℝ := Function.extend f x (fun _ ↦ 0)
  let s : Finset n := Finset.univ.filter (· ∉ Set.range f)
  have hy0 : ∀ v ∈ s, y v = 0 := fun v hv ↦
    Function.extend_apply' x (fun _ ↦ 0) v (Finset.mem_filter.mp hv).2
  have hy1 : ∀ v ∉ s, y v ∈ ({-1, 1} : Set ℝ) := fun v hv ↦ by
    have hv' : v ∈ Set.range f := by
      by_contra hnot
      exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hnot⟩)
    obtain ⟨i, rfl⟩ := hv'
    simpa only [y, f.injective.extend_apply] using hx i
  have hsub_eq : ∑ i : m, ∑ j : m, (A.submatrix f f) i j * x i * x j =
      ∑ i : n, ∑ j : n, A i j * y i * y j := by
    have hsum_i : ∑ i : n, ∑ j : n, A i j * y i * y j =
        ∑ i ∈ Finset.univ.image f, ∑ j ∈ Finset.univ.image f, A i j * y i * y j := by
      have hi_sub : ∀ i ∈ Finset.univ, i ∉ Finset.univ.image f →
          ∑ j : n, A i j * y i * y j = 0 := fun i _ hi ↦ by
        have hni : i ∉ Set.range f := by simpa [Finset.mem_image] using hi
        have hyi : y i = 0 := Function.extend_apply' x (fun _ ↦ 0) i hni
        simp [hyi]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) hi_sub]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hj_sub : ∀ j ∈ Finset.univ, j ∉ Finset.univ.image f →
          A i j * y i * y j = 0 := fun j _ hj ↦ by
        have hnj : j ∉ Set.range f := by simpa [Finset.mem_image] using hj
        have hyj : y j = 0 := Function.extend_apply' x (fun _ ↦ 0) j hnj
        simp [hyj]
      exact (Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) hj_sub).symm
    rw [hsum_i, Finset.sum_image (fun a _ b _ h ↦ f.injective h)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_image (fun a _ b _ h ↦ f.injective h)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [y, f.injective.extend_apply, submatrix_apply]
  obtain ⟨z, hz, hFz⟩ := exists_sign_ge_of_zero_outside A hdiag s y hy0 hy1
  rw [hsub_eq]
  exact hFz.trans ((A.cutSurplus_le_iff).mp le_rfl z hz)

end SubmatrixMonotonicity

/-! ### 3. Frobenius-Squared and Principal Submatrix Operator-Norm Bounds -/

section SpectralNormBounds

open scoped Matrix.Norms.L2Operator

/-- **Frobenius-norm-squared vs operator-norm-times-energy bound.** For any real symmetric matrix
`A : Matrix n n ℝ`, `∑ i, ∑ j, A i j ^ 2 ≤ ‖A‖ * hA.energy` under `Matrix.Norms.L2Operator`. -/
theorem IsHermitian.sum_sq_le_l2_opNorm_mul_energy {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    ∑ i, ∑ j, A i j ^ 2 ≤ ‖A‖ * hA.energy := by
  have hsq : ∑ i, ∑ j, A i j ^ 2 = (A * A).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hji : A j i = A i j := by simpa only [star_trivial] using hA.apply i j
    rw [hji, sq]
  have htr : (A * A).trace = ∑ k : n, hA.eigenvalues k ^ 2 := by
    simpa [← sq A] using hA.trace_pow_eq_sum_eigenvalues_pow 2
  have hle : ∑ k : n, hA.eigenvalues k ^ 2 ≤ ∑ k : n, ‖A‖ * |hA.eigenvalues k| := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk : |hA.eigenvalues k| ≤ ‖A‖ := by
      rw [hA.l2_opNorm_eq_norm_eigenvalues, ← Real.norm_eq_abs]
      exact norm_le_pi_norm hA.eigenvalues k
    calc hA.eigenvalues k ^ 2 = |hA.eigenvalues k| * |hA.eigenvalues k| := by rw [← sq_abs, sq]
      _ ≤ ‖A‖ * |hA.eigenvalues k| := mul_le_mul_of_nonneg_right hk (abs_nonneg _)
  rw [hsq, htr, hA.energy_def, Finset.mul_sum]
  exact hle

/-- **Principal submatrix operator norm bound.** For any real symmetric matrix `A : Matrix n n ℝ`
and embedding `f : m ↪ n`, `‖A.submatrix f f‖ ≤ ‖A‖` under `Matrix.Norms.L2Operator`. -/
theorem IsHermitian.l2_opNorm_submatrix_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsHermitian) (f : m ↪ n) :
    ‖A.submatrix f f‖ ≤ ‖A‖ := by
  have hsub : (A.submatrix f f).IsHermitian := hA.submatrix f
  rw [hsub.l2_opNorm_eq_norm_eigenvalues]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg A)).mpr fun j ↦ ?_
  let em := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))
  let en := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let i : Fin (Fintype.card m) := em.symm j
  have hij : hsub.eigenvalues j = hsub.eigenvalues₀ i := by
    simpa only [i, em, Equiv.apply_symm_apply] using hsub.eigenvalues_apply_equivOfCardEq i
  have hbound : ∀ k : Fin (Fintype.card n), |hA.eigenvalues₀ k| ≤ ‖A‖ := fun k ↦ by
    rw [← hA.eigenvalues_apply_equivOfCardEq k, hA.l2_opNorm_eq_norm_eigenvalues,
      ← Real.norm_eq_abs]
    exact norm_le_pi_norm hA.eigenvalues (en k)
  have hup : hsub.eigenvalues₀ i ≤ ‖A‖ :=
    (hA.eigenvalues₀_submatrix_le f i).trans
      (abs_le.mp (hbound (Fin.castLE (Fintype.card_le_of_embedding f) i))).2
  have hlow : -‖A‖ ≤ hsub.eigenvalues₀ i :=
    (abs_le.mp (hbound (Fin.cast (Nat.add_sub_of_le (Fintype.card_le_of_embedding f))
      (i.addNat (Fintype.card n - Fintype.card m))))).1.trans
      (hA.eigenvalues₀_le_eigenvalues₀_submatrix f i)
  rw [Real.norm_eq_abs, hij]
  exact abs_le.mpr ⟨hlow, hup⟩

end SpectralNormBounds

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

open scoped Matrix.Norms.L2Operator

/-- Concrete non-vacuity witness on `Fin 3` (`K₃` adjacency matrix with `Fin 2 ↪ Fin 3`),
explicitly verifying all five spectral energy, surplus, Frobenius, and submatrix bounds. -/
theorem exists_energy_surplus_witness_fin_three :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.IsHermitian) (f : Fin 2 ↪ Fin 3),
      (∀ i, A i i = 0) ∧ A.trace = 0 ∧ hA.energy = 4 ∧ ‖A‖ = 2 ∧
        ∑ i, ∑ j, A i j ^ 2 = 6 ∧ A.cutSurplus = 1 ∧ 3 / 2 ≤ A.sdpSurplus ∧
        (1 / 4 : ℝ) * hA.energy ≤ A.sdpSurplus ∧
        (1 / 240 : ℝ) * (hA.energy / Real.log (Fintype.card (Fin 3))) ≤ A.cutSurplus ∧
        (A.submatrix f f).cutSurplus ≤ A.cutSurplus ∧
        ∑ i, ∑ j, A i j ^ 2 ≤ ‖A‖ * hA.energy ∧
        ‖A.submatrix f f‖ ≤ ‖A‖ := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if (i : ℕ) = j then 0 else 1
  have hA : A.IsHermitian := by
    ext i j
    simp only [A, Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply, eq_comm]
  let f : Fin 2 ↪ Fin 3 := ⟨Fin.castSucc, Fin.castSucc_injective 2⟩
  have hdiag : ∀ i, A i i = 0 := fun i ↦ by simp [A]
  have htr : A.trace = 0 := by simp [Matrix.trace, hdiag]
  have h0 : ((0 : Fin 3) : ℕ) = 0 := rfl
  have h1 : ((1 : Fin 3) : ℕ) = 1 := rfl
  have h2 : ((2 : Fin 3) : ℕ) = 2 := rfl
  have hcp : A.charpoly =
      (Polynomial.X - Polynomial.C (2 : ℝ)) * (Polynomial.X - Polynomial.C (-1 : ℝ)) *
        (Polynomial.X - Polynomial.C (-1 : ℝ)) := by
    rw [Matrix.charpoly, Matrix.det_fin_three]
    simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Matrix.of_apply,
      A, h0, h1, h2, map_ofNat, map_neg, map_one]
    norm_num [Polynomial.C_0, Polynomial.C_1]
    ring
  have henergy : hA.energy = 4 := by
    rw [hA.energy_eq_charpolyEnergy,
      charpolyEnergy_eq_two_mul_sub_sum_of_charpoly_eq_cubic hcp
        (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hroots : A.charpoly.roots = {(2 : ℝ), -1, -1} := by
    have h12 : (Polynomial.X - Polynomial.C (2 : ℝ)) * (Polynomial.X - Polynomial.C (-1 : ℝ)) ≠ 0 :=
      mul_ne_zero (Polynomial.X_sub_C_ne_zero 2) (Polynomial.X_sub_C_ne_zero (-1))
    rw [hcp, Polynomial.roots_mul (mul_ne_zero h12 (Polynomial.X_sub_C_ne_zero (-1))),
      Polynomial.roots_mul h12, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    ext r
    simp
  have hnorm : ‖A‖ = 2 := by
    rw [hA.l2_opNorm_eq_norm_eigenvalues]
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_
      have hi : hA.eigenvalues i ∈ A.charpoly.roots := by
        rw [hA.roots_charpoly_eq_eigenvalues]
        exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
      rw [hroots] at hi
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hi
      rcases hi with hi | hi | hi <;> rw [hi] <;> norm_num
    · have hmem : (2 : ℝ) ∈ A.charpoly.roots := by rw [hroots]; simp
      rw [hA.roots_charpoly_eq_eigenvalues] at hmem
      obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hmem
      have hi' : hA.eigenvalues i = 2 := by simpa using hi
      have hnorm_i : (2 : ℝ) = ‖hA.eigenvalues i‖ := by simp [hi']
      exact hnorm_i ▸ norm_le_pi_norm hA.eigenvalues i
  have hfrob : ∑ i, ∑ j, A i j ^ 2 = 6 := by
    simp only [A, Fin.sum_univ_three, Matrix.of_apply, h0, h1, h2]
    norm_num
  have hcut_le : A.cutSurplus ≤ 1 := by
    rw [cutSurplus_le_iff]
    intro x hx
    have hsq : ∀ i, x i * x i = 1 := fun i ↦ by
      have hi := hx i
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
      rcases hi with h | h <;> rw [h] <;> norm_num
    have hval : -(1 / 2 : ℝ) * ∑ i, ∑ j, A i j * x i * x j =
        (3 - (x 0 + x 1 + x 2) ^ 2) / 2 := by
      simp only [A, Fin.sum_univ_three, Matrix.of_apply, h0, h1, h2]
      norm_num
      linarith [hsq 0, hsq 1, hsq 2]
    have hsum_abs : 1 ≤ |x 0 + x 1 + x 2| := by
      have hx0 := hx 0
      have hx1 := hx 1
      have hx2 := hx 2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx0 hx1 hx2
      rcases hx0 with h0' | h0' <;> rcases hx1 with h1' | h1' <;>
        rcases hx2 with h2' | h2' <;> simp only [h0', h1', h2'] <;> norm_num
    have hsum_sq : 1 ≤ (x 0 + x 1 + x 2) ^ 2 := by
      simpa only [one_pow, sq_abs] using pow_le_pow_left₀ zero_le_one hsum_abs 2
    rw [hval]
    linarith
  have hcut_ge : 1 ≤ A.cutSurplus := by
    let x : Fin 3 → ℝ := ![1, 1, -1]
    have hx : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦ by
      fin_cases i <;> simp [x]
    have hval : ∑ i, ∑ j, ((-1 / 2 : ℝ) • A) i j * x i * x j = 1 := by
      simp only [A, x, Fin.sum_univ_three, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
        h0, h1, h2, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rw [cutSurplus_eq_symmQuadCubeSup A hdiag]
    calc (1 : ℝ) = ∑ i, ∑ j, ((-1 / 2 : ℝ) • A) i j * x i * x j := hval.symm
      _ ≤ ((-1 / 2 : ℝ) • A).symmQuadCubeSup :=
          sum_sum_mul_mul_le_symmQuadCubeSup ((-1 / 2 : ℝ) • A) hx
  have hcut_eq : A.cutSurplus = 1 := le_antisymm hcut_le hcut_ge
  have hsdp_ge : 3 / 2 ≤ A.sdpSurplus := by
    let X : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if (i : ℕ) = j then 1 else -(1 / 2 : ℝ)
    let B : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun r i ↦
      if (r : ℕ) = 0 then
        (if (i : ℕ) = 0 then 1 else -(1 / 2 : ℝ))
      else
        (if (i : ℕ) = 0 then 0 else if (i : ℕ) = 1 then Real.sqrt 3 / 2 else -(Real.sqrt 3 / 2))
    have hb0 : ((0 : Fin 2) : ℕ) = 0 := rfl
    have hb1 : ((1 : Fin 2) : ℕ) = 1 := rfl
    have hX_eq : X = Bᴴ * B := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      fin_cases i <;> fin_cases j <;>
        simp only [X, B, Matrix.of_apply, Matrix.conjTranspose_apply, star_trivial, hb0, hb1] <;>
        norm_num <;>
        linarith
    have hX_psd : X.PosSemidef := hX_eq ▸ posSemidef_conjTranspose_mul_self B
    have hX_diag : ∀ i, X i i ≤ 1 := fun i ↦ by simp [X]
    have hval : ∑ i, ∑ j, ((-1 / 2 : ℝ) • A) i j * X i j = 3 / 2 := by
      simp only [A, X, Fin.sum_univ_three, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
        h0, h1, h2]
      norm_num
    rw [sdpSurplus_eq_symmQuadSDPSup]
    exact hval ▸ sum_sum_mul_le_symmQuadSDPSup ((-1 / 2 : ℝ) • A) hX_psd hX_diag
  exact ⟨A, hA, f, hdiag, htr, henergy, hnorm, hfrob, hcut_eq, hsdp_ge,
    hA.energy_div_four_le_sdpSurplus htr,
    hA.energy_div_log_le_cutSurplus hdiag (by decide),
    A.cutSurplus_submatrix_le hdiag f,
    hA.sum_sq_le_l2_opNorm_mul_energy,
    hA.l2_opNorm_submatrix_le f⟩

/-- Sharpness counterexample for the zero-diagonal hypothesis of `Matrix.cutSurplus_submatrix_le`:
for the positive `1 × 1` symmetric matrix `[[10]]` (`A 0 0 ≠ 0`) and `f : Empty ↪ Fin 1`,
`(A.submatrix f f).cutSurplus = 0` while `A.cutSurplus = -5`, so
`(A.submatrix f f).cutSurplus ≤ A.cutSurplus` fails. -/
theorem not_cutSurplus_submatrix_le_of_diag_ne_zero :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (f : Empty ↪ Fin 1),
      A.IsSymm ∧ A 0 0 ≠ 0 ∧ (A.submatrix f f).cutSurplus = 0 ∧
        A.cutSurplus = -5 ∧ ¬ ((A.submatrix f f).cutSurplus ≤ A.cutSurplus) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 10
  let f : Empty ↪ Fin 1 := Function.Embedding.ofIsEmpty
  have hsymm : A.IsSymm := by ext i j; rfl
  have hne0 : A 0 0 ≠ 0 := by norm_num [A]
  have hsub0 : (A.submatrix f f).cutSurplus = 0 :=
    le_antisymm ((cutSurplus_le_iff _).mpr fun _ _ ↦ by simp)
      (cutSurplus_nonneg _ fun i ↦ Empty.elim i)
  have hset : { -(1 / 2 : ℝ) * ∑ i, ∑ j, A i j * x i * x j |
      (x : Fin 1 → ℝ) (_ : ∀ i, x i ∈ ({-1, 1} : Set ℝ)) } = {(-5 : ℝ)} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx0 := hx 0
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx0
      rcases hx0 with h | h <;> simp [A, h] <;> norm_num
    · rintro rfl
      refine ⟨fun _ ↦ 1, fun _ ↦ Or.inr rfl, ?_⟩
      simp [A]
      norm_num
  have hA_neg5 : A.cutSurplus = -5 := by
    rw [cutSurplus_def, hset, csSup_singleton]
  refine ⟨A, f, hsymm, hne0, hsub0, hA_neg5, ?_⟩
  rw [hsub0, hA_neg5]
  norm_num

end Witnesses

end Matrix
