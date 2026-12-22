module

public import PaperLib.Analysis.OperatorAlgebraClassification.DixmierAverage
public import PaperLib.Analysis.OperatorAlgebraClassification.ProjectionPartition

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Matrix-Unit Embeddings and Conditional Expectations

This module proves:
1. Pure finite-dimensional Hilbert–Schmidt matrix perturbation lemmas
   (`exists_hermitian_rank_proj_approx`, `exists_matrix_unitary_polar_approx`).
2. Abstract matrix-unit embeddings `matrixUnitsMap`, conditional expectations `condExpMatrix`,
   best $L^2$-approximation `norm_toGNS_sub_condExp_le`, and polar partial-isometry $L^2$ bounds.
3. Concrete `matrixUnitsStarAlgHom` and operator-norm contractivity `norm_condExpMatrix_le`.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder ENNReal NNReal Matrix

namespace VonNeumannAlgebra

section PureMatrixPerturbation

private lemma complex_star_mul_self_re (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

lemma matrix_trace_conjTranspose_mul_self_re {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    ((Aᴴ * A).trace).re = ∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ ^ 2 := by
  change (∑ j : Fin N, (Aᴴ * A) j j).re = _
  rw [Complex.re_sum]
  calc ∑ j : Fin N, ((Aᴴ * A) j j).re
      = ∑ j : Fin N, ∑ i : Fin N, ‖A i j‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.mul_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.conjTranspose_apply, complex_star_mul_self_re]
    _ = ∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ ^ 2 := Finset.sum_comm

lemma matrix_hs_nonneg {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ ((Aᴴ * A).trace).re := by
  rw [matrix_trace_conjTranspose_mul_self_re]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma matrix_trace_conj_unitary {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (B : Matrix (Fin N) (Fin N) ℂ) :
    (U.val * B * U.valᴴ).trace = B.trace := by
  calc (U.val * B * U.valᴴ).trace
      = (U.valᴴ * U.val * B).trace := by rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    _ = B.trace := by rw [show U.valᴴ =
        star U.val from rfl, Unitary.coe_star_mul_self, Matrix.one_mul]

lemma matrix_hs_conj_unitary {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    (((U.val * A * U.valᴴ)ᴴ * (U.val * A * U.valᴴ)).trace).re = ((Aᴴ * A).trace).re := by
  have h1 : (U.val * A * U.valᴴ)ᴴ * (U.val * A * U.valᴴ) = U.val * (Aᴴ * A) * U.valᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc U.val * (Aᴴ * U.valᴴ) * (U.val * A * U.valᴴ)
        = U.val * Aᴴ * (U.valᴴ * U.val) * A * U.valᴴ := by simp only [Matrix.mul_assoc]
      _ = U.val * Aᴴ * 1 * A * U.valᴴ := by
          rw [show U.valᴴ = star U.val from rfl, Unitary.coe_star_mul_self]
      _ = U.val * (Aᴴ * A) * U.valᴴ := by simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [h1, matrix_trace_conj_unitary]

lemma matrix_hs_diagonal {N : ℕ} (d : Fin N → ℂ) :
    (((Matrix.diagonal d)ᴴ * Matrix.diagonal d).trace).re = ∑ k : Fin N, ‖d k‖ ^ 2 := by
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
    Complex.re_sum]
  exact Finset.sum_congr rfl fun k _ ↦ complex_star_mul_self_re (d k)

private def permMatrixMat {N : ℕ} (σ : Equiv.Perm (Fin N)) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ if i = σ j then 1 else 0

private lemma permMatrixMat_mem_unitary {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    permMatrixMat σ ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  change ∑ k : Fin N, (if i = σ k then (1 : ℂ) else 0) *
      star (if j = σ k then (1 : ℂ) else 0) = if i = j then 1 else 0
  rw [Finset.sum_eq_single (σ.symm i)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
  · intro k _ hk
    have hne : i ≠ σ k := fun h ↦ hk (σ.injective (by simpa using h.symm))
    simp [hne]
  · intro hi; exact absurd (Finset.mem_univ _) hi

private def permMatrix {N : ℕ} (σ : Equiv.Perm (Fin N)) : Matrix.unitaryGroup (Fin N) ℂ :=
  ⟨permMatrixMat σ, permMatrixMat_mem_unitary σ⟩

private lemma permMatrix_conj_diagonal {N : ℕ} (σ : Equiv.Perm (Fin N)) (d : Fin N → ℂ) :
    (permMatrix σ).val * Matrix.diagonal d * (permMatrix σ).valᴴ =
      Matrix.diagonal (fun k ↦ d (σ.symm k)) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  have hmul : ∀ k : Fin N, ((permMatrix σ).val * Matrix.diagonal d) i k =
      if i = σ k then d k else 0 := fun k ↦ by
    rw [Matrix.mul_diagonal]
    change (if i = σ k then (1 : ℂ) else 0) * d k = _
    split_ifs <;> simp
  simp_rw [hmul, Matrix.conjTranspose_apply]
  change ∑ k : Fin N, (if i = σ k then d k else 0) *
      star (if j = σ k then (1 : ℂ) else 0) = if i = j then d (σ.symm i) else 0
  rw [Finset.sum_eq_single (σ.symm i)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
  · intro k _ hk
    have hne : i ≠ σ k := fun h ↦ hk (σ.injective (by simpa using h.symm))
    simp [hne]
  · intro hi; exact absurd (Finset.mem_univ _) hi

private lemma exists_perm_unitary_conj_subset_diagonal {N : ℕ} (S₀ T₀ : Finset (Fin N))
    (hcard : S₀.card = T₀.card) :
    ∃ W : Matrix.unitaryGroup (Fin N) ℂ,
      W.val * Matrix.diagonal (fun k ↦ if k ∈ T₀ then (1 : ℂ) else 0) * W.valᴴ =
        Matrix.diagonal (fun k ↦ if k ∈ S₀ then (1 : ℂ) else 0) := by
  have e₁ : ↥T₀ ≃ ↥S₀ := Fintype.equivOfCardEq (by simp [hcard])
  have e₂ : ↥T₀ᶜ ≃ ↥S₀ᶜ := Fintype.equivOfCardEq (by simp [hcard])
  let σ : Equiv.Perm (Fin N) :=
    { toFun := fun k ↦ if h : k ∈ T₀ then (e₁ ⟨k, h⟩).val else (e₂ ⟨k, Finset.mem_compl.mpr h⟩).val
      invFun := fun k ↦ if h : k ∈ S₀ then (e₁.symm ⟨k, h⟩).val else
        (e₂.symm ⟨k, Finset.mem_compl.mpr h⟩).val
      left_inv := fun k ↦ by
        by_cases h : k ∈ T₀
        · simp only [h, ↓reduceDIte, (e₁ ⟨k, h⟩).property]
          exact congrArg Subtype.val (e₁.symm_apply_apply ⟨k, h⟩)
        · have hne : (e₂ ⟨k, Finset.mem_compl.mpr h⟩).val ∉ S₀ :=
            Finset.mem_compl.mp (e₂ ⟨k, Finset.mem_compl.mpr h⟩).property
          simp only [h, ↓reduceDIte, hne]
          exact congrArg Subtype.val (e₂.symm_apply_apply ⟨k, Finset.mem_compl.mpr h⟩)
      right_inv := fun k ↦ by
        by_cases h : k ∈ S₀
        · simp only [h, ↓reduceDIte, (e₁.symm ⟨k, h⟩).property]
          exact congrArg Subtype.val (e₁.apply_symm_apply ⟨k, h⟩)
        · have hne : (e₂.symm ⟨k, Finset.mem_compl.mpr h⟩).val ∉ T₀ :=
            Finset.mem_compl.mp (e₂.symm ⟨k, Finset.mem_compl.mpr h⟩).property
          simp only [h, ↓reduceDIte, hne]
          exact congrArg Subtype.val (e₂.apply_symm_apply ⟨k, Finset.mem_compl.mpr h⟩) }
  refine ⟨permMatrix σ, ?_⟩
  rw [permMatrix_conj_diagonal]
  congr 1; ext k
  by_cases h : k ∈ S₀
  · have hmem : σ.symm k ∈ T₀ := by
      change (if h' : k ∈ S₀ then (e₁.symm ⟨k, h'⟩).val else _) ∈ T₀
      simp only [h, ↓reduceDIte, (e₁.symm ⟨k, h⟩).property]
    simp only [h, hmem, ↓reduceIte]
  · have hmem : σ.symm k ∉ T₀ := by
      change (if h' : k ∈ S₀ then (e₁.symm ⟨k, h'⟩).val else _) ∉ T₀
      simp only [h, ↓reduceDIte]
      exact Finset.mem_compl.mp (e₂.symm ⟨k, Finset.mem_compl.mpr h⟩).property
    simp only [h, hmem, ↓reduceIte]

/-- Spectral rank-`#T₀` projection approximation for a Hermitian matrix `H`. -/
lemma exists_hermitian_rank_proj_approx {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ)
    (hH : H.IsHermitian) (T₀ : Finset (Fin N)) :
    ∃ (Q₀ : Matrix.unitaryGroup (Fin N) ℂ) (P_hi : Matrix (Fin N) (Fin N) ℂ),
      let P₀ := Q₀.val * Matrix.diagonal (fun k ↦ if k ∈ T₀ then (1 : ℂ) else 0) * Q₀.valᴴ
      P₀ * P₀ = P₀ ∧ P₀ᴴ = P₀ ∧ P_hi * P_hi = P_hi ∧ P_hiᴴ = P_hi ∧
      (((P_hi - H)ᴴ * (P_hi - H)).trace).re ≤ 4 * (((H * H - H)ᴴ * (H * H - H)).trace).re ∧
      (((P₀ - P_hi)ᴴ * (P₀ - P_hi)).trace).re = |(P_hi.trace).re - (T₀.card : ℝ)| := by
  let U : Matrix.unitaryGroup (Fin N) ℂ := hH.eigenvectorUnitary
  let lam : Fin N → ℝ := hH.eigenvalues
  have hH_diag : H = U.val * Matrix.diagonal (fun k ↦ (lam k : ℂ)) * U.valᴴ := by
    have hs := hH.spectral_theorem
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hs
  let S_hi : Finset (Fin N) := Finset.univ.filter (fun k ↦ (1 / 2 : ℝ) ≤ lam k)
  let d_hi : Fin N → ℂ := fun k ↦ if k ∈ S_hi then 1 else 0
  let P_hi : Matrix (Fin N) (Fin N) ℂ := U.val * Matrix.diagonal d_hi * U.valᴴ
  have hS₀_ex : ∃ S₀ : Finset (Fin N), S₀.card = T₀.card ∧ (S₀ ⊆ S_hi ∨ S_hi ⊆ S₀) := by
    by_cases hle : T₀.card ≤ S_hi.card
    · obtain ⟨S₀, hsub, hcard⟩ := Finset.exists_subset_card_eq hle
      exact ⟨S₀, hcard, Or.inl hsub⟩
    · have hlt : S_hi.card < T₀.card := Nat.lt_of_not_ge hle
      have hrem : T₀.card - S_hi.card ≤ S_hiᶜ.card := by
        rw [Finset.card_compl, Fintype.card_fin]
        have hTle : T₀.card ≤ N := by
          simpa using Finset.card_le_univ T₀
        omega
      obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hrem
      have hdisj : Disjoint S_hi R := Finset.disjoint_left.mpr fun x hx hR ↦
        (Finset.mem_compl.mp (hRsub hR)) hx
      refine ⟨S_hi ∪ R, ?_, Or.inr Finset.subset_union_left⟩
      rw [Finset.card_union_of_disjoint hdisj, hRcard]; omega
  obtain ⟨S₀, hS₀_card, hS₀_cmp⟩ := hS₀_ex
  obtain ⟨W, hW⟩ := exists_perm_unitary_conj_subset_diagonal S₀ T₀ hS₀_card
  let Q₀ : Matrix.unitaryGroup (Fin N) ℂ := U * W
  let d₀ : Fin N → ℂ := fun k ↦ if k ∈ S₀ then 1 else 0
  have hP₀_eq : Q₀.val * Matrix.diagonal (fun k ↦ if k ∈ T₀ then (1 : ℂ) else 0) * Q₀.valᴴ =
      U.val * Matrix.diagonal d₀ * U.valᴴ := by
    change (U.val * W.val) * Matrix.diagonal (fun k ↦ if k ∈ T₀ then (1 : ℂ) else 0) *
      (U.val * W.val)ᴴ = U.val * Matrix.diagonal d₀ * U.valᴴ
    rw [Matrix.conjTranspose_mul]
    calc U.val * W.val * Matrix.diagonal (fun k ↦ if k ∈ T₀ then (1 : ℂ) else 0) * (W.valᴴ * U.valᴴ)
        = U.val * (W.val * Matrix.diagonal (fun k ↦ if k ∈ T₀ then (1 : ℂ) else 0) * W.valᴴ) *
            U.valᴴ := by simp only [Matrix.mul_assoc]
      _ = U.val * Matrix.diagonal d₀ * U.valᴴ := by rw [hW]
  refine ⟨Q₀, P_hi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hP₀_eq]
    have hd0_sq : Matrix.diagonal d₀ * Matrix.diagonal d₀ = Matrix.diagonal d₀ := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; ext k; dsimp only [d₀]; split_ifs <;> simp
    calc U.val * Matrix.diagonal d₀ * U.valᴴ * (U.val * Matrix.diagonal d₀ * U.valᴴ)
        = U.val * Matrix.diagonal d₀ * (U.valᴴ * U.val) * Matrix.diagonal d₀ * U.valᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U.val * (Matrix.diagonal d₀ * Matrix.diagonal d₀) * U.valᴴ := by
          rw [show U.valᴴ = star U.val from rfl, Unitary.coe_star_mul_self]
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = U.val * Matrix.diagonal d₀ * U.valᴴ := by rw [hd0_sq]
  · rw [hP₀_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    have hsd : star d₀ = d₀ := by ext k; dsimp only [d₀, Pi.star_apply]; split_ifs <;> simp
    rw [hsd]
  · have hd_sq : Matrix.diagonal d_hi * Matrix.diagonal d_hi = Matrix.diagonal d_hi := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; ext k; dsimp only [d_hi]; split_ifs <;> simp
    calc P_hi * P_hi
        = U.val * Matrix.diagonal d_hi * (U.valᴴ * U.val) * Matrix.diagonal d_hi * U.valᴴ := by
          dsimp only [P_hi]; simp only [Matrix.mul_assoc]
      _ = U.val * (Matrix.diagonal d_hi * Matrix.diagonal d_hi) * U.valᴴ := by
          rw [show U.valᴴ = star U.val from rfl, Unitary.coe_star_mul_self]
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = P_hi := by rw [hd_sq]
  · dsimp only [P_hi]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    have hsd : star d_hi = d_hi := by ext k; dsimp only [d_hi, Pi.star_apply]; split_ifs <;> simp
    rw [hsd]
  · have hsub1 : P_hi - H = U.val * Matrix.diagonal (fun k ↦ d_hi k - (lam k : ℂ)) * U.valᴴ := by
      conv_lhs => rw [hH_diag]
      dsimp only [P_hi]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
    have hsub2 : H * H - H =
        U.val * Matrix.diagonal (fun k ↦ ((lam k ^ 2 - lam k : ℝ) : ℂ)) * U.valᴴ := by
      have hHsq : H * H = U.val * Matrix.diagonal (fun k ↦ ((lam k ^ 2 : ℝ) : ℂ)) * U.valᴴ := by
        conv_lhs => rw [hH_diag]
        calc U.val * Matrix.diagonal (fun k ↦ (lam k : ℂ)) * U.valᴴ *
              (U.val * Matrix.diagonal (fun k ↦ (lam k : ℂ)) * U.valᴴ)
            = U.val * Matrix.diagonal (fun k ↦ (lam k : ℂ)) * (U.valᴴ * U.val) *
                Matrix.diagonal (fun k ↦ (lam k : ℂ)) * U.valᴴ := by simp only [Matrix.mul_assoc]
          _ = U.val * (Matrix.diagonal (fun k ↦ (lam k : ℂ)) *
                Matrix.diagonal (fun k ↦ (lam k : ℂ))) * U.valᴴ := by
              rw [show U.valᴴ = star U.val from rfl, Unitary.coe_star_mul_self]
              simp only [Matrix.mul_one, Matrix.mul_assoc]
          _ = _ := by
              rw [Matrix.diagonal_mul_diagonal]
              congr 2; ext k; simp [sq]
      rw [hHsq]; conv_lhs => rw [hH_diag]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub,
        show (Matrix.diagonal (fun k ↦ ((lam k ^ 2 : ℝ) : ℂ)) -
            Matrix.diagonal (fun k ↦ (lam k : ℂ))) =
          Matrix.diagonal (fun k ↦ ((lam k ^ 2 - lam k : ℝ) : ℂ)) by
          rw [Matrix.diagonal_sub]; congr 1; ext k; simp]
    rw [hsub1, hsub2, matrix_hs_conj_unitary, matrix_hs_conj_unitary, matrix_hs_diagonal,
      matrix_hs_diagonal, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    dsimp only [d_hi, S_hi]
    by_cases hk : (1 / 2 : ℝ) ≤ lam k
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hk, ↓reduceIte]
      have h1 : ‖(1 : ℂ) - (lam k : ℂ)‖ ^ 2 = (1 - lam k) ^ 2 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [h1]
      nlinarith [sq_nonneg ((1 - lam k) * (2 * lam k - 1)), sq_nonneg (1 - lam k)]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hk, ↓reduceIte, zero_sub, norm_neg,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hlt : lam k < 1 / 2 := lt_of_not_ge hk
      nlinarith [sq_nonneg (lam k * (1 - 2 * lam k)), sq_nonneg (lam k)]
  · have htr_hi : (P_hi.trace).re = (S_hi.card : ℝ) := by
      dsimp only [P_hi]
      rw [matrix_trace_conj_unitary, Matrix.trace_diagonal, Complex.re_sum]
      have hterm : ∀ k : Fin N, (d_hi k).re = if k ∈ S_hi then (1 : ℝ) else 0 := fun k ↦ by
        dsimp only [d_hi]; split_ifs <;> simp
      simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hP₀_eq, htr_hi]
    have hdiff : U.val * Matrix.diagonal d₀ * U.valᴴ - P_hi =
        U.val * Matrix.diagonal (fun k ↦ d₀ k - d_hi k) * U.valᴴ := by
      dsimp only [P_hi]; rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
    rw [hdiff, matrix_hs_conj_unitary, matrix_hs_diagonal]
    rcases hS₀_cmp with hsub | hsub
    · have hle : (T₀.card : ℝ) ≤ (S_hi.card : ℝ) :=
        Nat.cast_le.mpr (hS₀_card ▸ Finset.card_le_card hsub)
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      have hterm : ∀ k : Fin N, ‖d₀ k - d_hi k‖ ^ 2 =
          if k ∈ S_hi \ S₀ then (1 : ℝ) else 0 := fun k ↦ by
        dsimp only [d₀, d_hi]
        by_cases h1 : k ∈ S₀
        · have h2 : k ∈ S_hi := hsub h1
          simp [h1, h2]
        · by_cases h2 : k ∈ S_hi
          · simp [h1, h2]
          · simp [h1, h2]
      simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub), hS₀_card]
    · have hle : (S_hi.card : ℝ) ≤ (T₀.card : ℝ) :=
        Nat.cast_le.mpr (hS₀_card ▸ Finset.card_le_card hsub)
      rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      have hterm : ∀ k : Fin N, ‖d₀ k - d_hi k‖ ^ 2 =
          if k ∈ S₀ \ S_hi then (1 : ℝ) else 0 := fun k ↦ by
        dsimp only [d₀, d_hi]
        by_cases h1 : k ∈ S_hi
        · have h2 : k ∈ S₀ := hsub h1
          simp [h1, h2]
        · by_cases h2 : k ∈ S₀
          · simp [h1, h2]
          · simp [h1, h2]
      simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub), hS₀_card]

/-- Finite-dimensional unitary polar approximation in Hilbert–Schmidt norm:
for any `Y : Matrix (Fin N) (Fin N) ℂ`, there exists a unitary `V` with
`‖Y - V‖_HS² ≤ ‖Yᴴ * Y - 1‖_HS²`. -/
lemma exists_matrix_unitary_polar_approx {N : ℕ} (Y : Matrix (Fin N) (Fin N) ℂ) :
    ∃ V : Matrix.unitaryGroup (Fin N) ℂ,
      (((Y - V.val)ᴴ * (Y - V.val)).trace).re ≤
        (((Yᴴ * Y - 1)ᴴ * (Yᴴ * Y - 1)).trace).re := by
  let H : Matrix (Fin N) (Fin N) ℂ := Yᴴ * Y
  have hH : H.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self Y
  let U : Matrix.unitaryGroup (Fin N) ℂ := hH.eigenvectorUnitary
  let u : Fin N → EuclideanSpace ℂ (Fin N) := fun k ↦ hH.eigenvectorBasis k
  let μ : Fin N → ℝ := hH.eigenvalues
  have hμ_eq : ∀ k : Fin N, μ k = ‖WithLp.toLp 2 (Y *ᵥ ⇑(u k))‖ ^ 2 := fun k ↦ by
    have h1 := hH.eigenvalues_eq k
    have hdot : dotProduct (star ⇑(u k)) (H *ᵥ ⇑(u k)) =
        dotProduct (Y *ᵥ ⇑(u k)) (star (Y *ᵥ ⇑(u k))) := by
      dsimp only [H]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
        star_star, dotProduct_comm]
    rw [hdot, ← EuclideanSpace.inner_eq_star_dotProduct (x := WithLp.toLp 2 (Y *ᵥ ⇑(u k)))
      (y := WithLp.toLp 2 (Y *ᵥ ⇑(u k))), inner_self_eq_norm_sq (𝕜 := ℂ)] at h1
    exact h1
  have hμ_nn : ∀ k : Fin N, 0 ≤ μ k := fun k ↦ by rw [hμ_eq k]; positivity
  let s : Set (Fin N) := {k | μ k ≠ 0}
  let w : Fin N → EuclideanSpace ℂ (Fin N) := fun k ↦
    (((Real.sqrt (μ k))⁻¹ : ℝ) : ℂ) • WithLp.toLp 2 (Y *ᵥ ⇑(u k))
  have hw_orth : Orthonormal ℂ (s.domRestrict w) := by
    have hinner : ∀ j k : Fin N,
        ⟪WithLp.toLp 2 (Y *ᵥ ⇑(u j)), WithLp.toLp 2 (Y *ᵥ ⇑(u k))⟫_ℂ =
          (μ k : ℂ) * ⟪u j, u k⟫_ℂ := fun j k ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      have hdot : dotProduct (star (Y *ᵥ ⇑(u j))) (Y *ᵥ ⇑(u k)) =
          dotProduct (star ⇑(u j)) (H *ᵥ ⇑(u k)) := by
        symm
        dsimp only [H]
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
          star_star]
      rw [show (WithLp.toLp 2 (Y *ᵥ ⇑(u j))).ofLp = Y *ᵥ ⇑(u j) from rfl,
        show (WithLp.toLp 2 (Y *ᵥ ⇑(u k))).ofLp = Y *ᵥ ⇑(u k) from rfl,
        hdot, hH.mulVec_eigenvectorBasis k, dotProduct_smul,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, Complex.real_smul]
    rw [orthonormal_iff_ite]
    intro ⟨j, hj⟩ ⟨k, hk⟩
    dsimp only [Set.domRestrict_apply, w]
    rw [inner_smul_left, inner_smul_right, hinner j k, Complex.conj_ofReal]
    have hj_pos : 0 < μ j := lt_of_le_of_ne (hμ_nn j) (Ne.symm hj)
    have hk_pos : 0 < μ k := lt_of_le_of_ne (hμ_nn k) (Ne.symm hk)
    by_cases hjk : j = k
    · subst hjk
      have hu1 : ⟪u j, u j⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hH.eigenvectorBasis.orthonormal.1 j]; simp
      rw [hu1, mul_one]
      have hsq : (((Real.sqrt (μ j))⁻¹ : ℝ) : ℂ) *
          ((((Real.sqrt (μ j))⁻¹ : ℝ) : ℂ) * (μ j : ℂ)) = 1 := by
        rw [← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_inv,
          Real.mul_self_sqrt (hμ_nn j), inv_mul_cancel₀ hj_pos.ne', Complex.ofReal_one]
      simpa using hsq
    · have hu0 : ⟪u j, u k⟫_ℂ = 0 := hH.eigenvectorBasis.orthonormal.2 hjk
      have hne : (⟨j, hj⟩ : ↥s) ≠ ⟨k, hk⟩ := fun h ↦ hjk (congrArg Subtype.val h)
      simp [hu0, hne]
  have hfinrank : Module.finrank ℂ (EuclideanSpace ℂ (Fin N)) = Fintype.card (Fin N) := by
    simp
  obtain ⟨b, hb⟩ := hw_orth.exists_orthonormalBasis_extension_of_card_eq hfinrank
  let W : Matrix.unitaryGroup (Fin N) ℂ :=
    ⟨(EuclideanSpace.basisFun (Fin N) ℂ).toBasis.toMatrix b.toBasis,
      (EuclideanSpace.basisFun (Fin N) ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩
  let V : Matrix.unitaryGroup (Fin N) ℂ := W * star U
  refine ⟨V, ?_⟩
  have hW_col : ∀ k : Fin N, W.val *ᵥ Pi.single k 1 = ⇑(b k) := fun k ↦ by
    ext i
    rw [Matrix.mulVec_single_one]
    change ((EuclideanSpace.basisFun (Fin N) ℂ).toBasis.toMatrix b.toBasis) i k = b k i
    rw [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  have hV_mul : ∀ k : Fin N, V.val *ᵥ ⇑(u k) = ⇑(b k) := fun k ↦ by
    change (W.val * (star U : Matrix (Fin N) (Fin N) ℂ)) *ᵥ ⇑(u k) = ⇑(b k)
    rw [← Matrix.mulVec_mulVec, hH.star_eigenvectorUnitary_mulVec k, hW_col k]
  have hLHS : (((Y - V.val)ᴴ * (Y - V.val)).trace).re =
      ∑ k : Fin N, ‖WithLp.toLp 2 ((Y - V.val) *ᵥ ⇑(u k))‖ ^ 2 := by
    have hconj : (((Y - V.val) * U.val)ᴴ * ((Y - V.val) * U.val)).trace =
        ((Y - V.val)ᴴ * (Y - V.val)).trace := by
      calc (((Y - V.val) * U.val)ᴴ * ((Y - V.val) * U.val)).trace
          = (U.valᴴ * ((Y - V.val)ᴴ * (Y - V.val)) * U.val).trace := by
            rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = ((Y - V.val)ᴴ * (Y - V.val)).trace := by
            rw [Matrix.trace_mul_cycle, show U.valᴴ = (star U).val from rfl, ← Matrix.mul_assoc,
              Unitary.coe_mul_star_self, Matrix.one_mul]
    rw [← hconj, matrix_trace_conjTranspose_mul_self_re, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcol : ((Y - V.val) * U.val) i k = ((Y - V.val) *ᵥ ⇑(u k)) i := by
      have h := congrFun (Matrix.mulVec_single_one ((Y - V.val) * U.val) k) i
      rw [← Matrix.mulVec_mulVec, hH.eigenvectorUnitary_mulVec k] at h
      exact h.symm
    rw [hcol]
  have hRHS : (((H - 1)ᴴ * (H - 1)).trace).re = ∑ k : Fin N, (μ k - 1) ^ 2 := by
    have hH_diag : H = U.val * Matrix.diagonal (fun k ↦ (μ k : ℂ)) * U.valᴴ := by
      have hs := hH.spectral_theorem
      simpa [U, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Function.comp_def] using hs
    have h1_diag : (1 : Matrix (Fin N) (Fin N) ℂ) =
        U.val * Matrix.diagonal (fun _ : Fin N ↦ (1 : ℂ)) * U.valᴴ := by
      rw [Matrix.diagonal_one, Matrix.mul_one,
        show U.valᴴ = (star U).val from rfl, Unitary.coe_mul_star_self]
    have hsub : H - 1 = U.val * Matrix.diagonal (fun k ↦ ((μ k - 1 : ℝ) : ℂ)) * U.valᴴ := by
      conv_lhs => rw [hH_diag, h1_diag]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub,
        show (Matrix.diagonal (fun k ↦ (μ k : ℂ)) - Matrix.diagonal (fun _ : Fin N ↦ (1 : ℂ))) =
          Matrix.diagonal (fun k ↦ ((μ k - 1 : ℝ) : ℂ)) by
          rw [Matrix.diagonal_sub]; congr 1; ext k; simp]
    rw [hsub, matrix_hs_conj_unitary, matrix_hs_diagonal]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hLHS, show Yᴴ * Y = H from rfl, hRHS]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [Matrix.sub_mulVec, hV_mul k]
  by_cases hk : μ k = 0
  · have hY0 : WithLp.toLp 2 (Y *ᵥ ⇑(u k)) = 0 := by
      have hsq : ‖WithLp.toLp 2 (Y *ᵥ ⇑(u k))‖ ^ 2 = 0 := by rw [← hμ_eq k, hk]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hY0' : Y *ᵥ ⇑(u k) = 0 := congrArg WithLp.ofLp hY0
    rw [hY0', zero_sub, WithLp.toLp_neg, norm_neg, show WithLp.toLp 2 ⇑(b k) = b k from rfl,
      b.orthonormal.1 k, hk]
    norm_num
  · have hmem : k ∈ s := hk
    have hbk : b k = w k := hb k hmem
    have hpos : 0 < μ k := lt_of_le_of_ne (hμ_nn k) (Ne.symm hk)
    have hsq_pos : 0 < Real.sqrt (μ k) := Real.sqrt_pos.mpr hpos
    have hY_eq : WithLp.toLp 2 (Y *ᵥ ⇑(u k)) = ((Real.sqrt (μ k) : ℝ) : ℂ) • b k := by
      rw [hbk]; dsimp only [w]
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hsq_pos.ne', Complex.ofReal_one,
        one_smul]
    have hdiff : WithLp.toLp 2 (Y *ᵥ ⇑(u k) - ⇑(b k)) =
        (((Real.sqrt (μ k) - 1 : ℝ) : ℂ)) • b k := by
      rw [WithLp.toLp_sub, hY_eq, show WithLp.toLp 2 ⇑(b k) = b k from rfl, Complex.ofReal_sub,
        Complex.ofReal_one, sub_smul, one_smul]
    rw [hdiff, norm_smul, Complex.norm_real, Real.norm_eq_abs, b.orthonormal.1 k, mul_one, sq_abs]
    have hge : 1 ≤ Real.sqrt (μ k) + 1 := by linarith
    have hfac : (Real.sqrt (μ k) - 1) * (Real.sqrt (μ k) + 1) = μ k - 1 := by
      nlinarith [Real.mul_self_sqrt (hμ_nn k)]
    nlinarith [sq_nonneg (Real.sqrt (μ k) - 1)]

end PureMatrixPerturbation

section AbstractMatrixEmbedding

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

omit [PartialOrder A] [StarOrderedRing A] in
/-- Norm bound `‖x‖ ≤ 1` for any partial isometry `(star x * x) ^ 2 = star x * x`. -/
lemma norm_le_one_of_partialIsometry {x : A} (hx : (star x * x) * (star x * x) = star x * x) :
    ‖x‖ ≤ 1 := by
  set p : A := star x * x
  have hp_sa : star p = p := by dsimp only [p]; rw [star_mul, star_star]
  have hp_norm_sq : ‖p‖ * ‖p‖ = ‖p‖ := by
    calc ‖p‖ * ‖p‖ = ‖star p * p‖ := (CStarRing.norm_star_mul_self).symm
      _ = ‖p * p‖ := by rw [hp_sa]
      _ = ‖p‖ := by rw [hx]
  have hp_le : ‖p‖ ≤ 1 := by nlinarith [norm_nonneg p]
  have hx_sq : ‖x‖ * ‖x‖ = ‖p‖ := (CStarRing.norm_star_mul_self).symm
  nlinarith [norm_nonneg x]

omit [PartialOrder A] [StarOrderedRing A] in
/-- Linear map sending a matrix `B : Matrix (Fin N) (Fin N) ℂ` to `∑ i j, B i j • E i j`. -/
def matrixUnitsMap {N : ℕ} (E : Fin N → Fin N → A) (B : Matrix (Fin N) (Fin N) ℂ) : A :=
  ∑ i : Fin N, ∑ j : Fin N, B i j • E i j

omit [PartialOrder A] [StarOrderedRing A] in
lemma matrixUnitsMap_eq {N : ℕ} (E : Fin N → Fin N → A) (B : Matrix (Fin N) (Fin N) ℂ) :
    matrixUnitsMap E B = ∑ i : Fin N, ∑ j : Fin N, B i j • E i j := rfl

omit [PartialOrder A] [StarOrderedRing A] in
@[simp] lemma matrixUnitsMap_zero {N : ℕ} (E : Fin N → Fin N → A) :
    matrixUnitsMap E 0 = 0 := by
  simp [matrixUnitsMap]

omit [PartialOrder A] [StarOrderedRing A] in
lemma matrixUnitsMap_add {N : ℕ} (E : Fin N → Fin N → A)
    (B C : Matrix (Fin N) (Fin N) ℂ) :
    matrixUnitsMap E (B + C) = matrixUnitsMap E B + matrixUnitsMap E C := by
  simp only [matrixUnitsMap, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

omit [PartialOrder A] [StarOrderedRing A] in
lemma matrixUnitsMap_sub {N : ℕ} (E : Fin N → Fin N → A)
    (B C : Matrix (Fin N) (Fin N) ℂ) :
    matrixUnitsMap E (B - C) = matrixUnitsMap E B - matrixUnitsMap E C := by
  simp only [matrixUnitsMap, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]

omit [PartialOrder A] [StarOrderedRing A] in
lemma matrixUnitsMap_smul {N : ℕ} (E : Fin N → Fin N → A)
    (c : ℂ) (B : Matrix (Fin N) (Fin N) ℂ) :
    matrixUnitsMap E (c • B) = c • matrixUnitsMap E B := by
  simp only [matrixUnitsMap, Matrix.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

omit [PartialOrder A] [StarOrderedRing A] in
lemma matrixUnitsMap_one {N : ℕ} (E : Fin N → Fin N → A) {one : A}
    (hE_sum : ∑ i : Fin N, E i i = one) :
    matrixUnitsMap E 1 = one := by
  dsimp only [matrixUnitsMap]
  have h1 : ∀ i : Fin N, ∑ j : Fin N, (1 : Matrix (Fin N) (Fin N) ℂ) i j • E i j = E i i :=
    fun i ↦ by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [h1, hE_sum]

omit [PartialOrder A] [StarOrderedRing A] in
@[simp] lemma matrixUnitsMap_single {N : ℕ} (E : Fin N → Fin N → A) (i j : Fin N) (c : ℂ) :
    matrixUnitsMap E (Matrix.single i j c) = c • E i j := by
  dsimp only [matrixUnitsMap]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Ne.symm hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro k _ hki
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    simp [Ne.symm hki]
  · intro hi; exact absurd (Finset.mem_univ i) hi

omit [PartialOrder A] [StarOrderedRing A] in
lemma matrixUnitsMap_star {N : ℕ} {E : Fin N → Fin N → A}
    (hE_star : ∀ i j, star (E i j) = E j i) (B : Matrix (Fin N) (Fin N) ℂ) :
    matrixUnitsMap E Bᴴ = star (matrixUnitsMap E B) := by
  dsimp only [matrixUnitsMap]
  rw [star_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.conjTranspose_apply, star_smul, hE_star]

omit [PartialOrder A] [StarOrderedRing A] in
lemma matrixUnitsMap_mul {N : ℕ} {E : Fin N → Fin N → A}
    (hE_mul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0)
    (B C : Matrix (Fin N) (Fin N) ℂ) :
    matrixUnitsMap E (B * C) = matrixUnitsMap E B * matrixUnitsMap E C := by
  dsimp only [matrixUnitsMap]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  calc ∑ j : Fin N, (B * C) i j • E i j
      = ∑ j : Fin N, ∑ k : Fin N, (B i k * C k j) • E i j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.mul_apply, Finset.sum_smul]
    _ = ∑ k : Fin N, ∑ j : Fin N, (B i k * C k j) • E i j := Finset.sum_comm
    _ = ∑ k : Fin N, B i k • E i k * ∑ l : Fin N, ∑ j : Fin N, C l j • E l j := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        symm
        rw [Finset.mul_sum, Finset.sum_eq_single k]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_mul_smul_comm, hE_mul i k k j]; simp only [↓reduceIte]
        · intro l _ hlk
          rw [Finset.mul_sum]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [smul_mul_smul_comm, hE_mul i k l j]; simp [Ne.symm hlk]
        · intro hk; exact absurd (Finset.mem_univ k) hk

omit [StarOrderedRing A] in
lemma tau_matrixUnits_eq {N : ℕ} (hN : 0 < N) {τ : A →ₚ[ℂ] ℂ}
    (hτ_comm : ∀ x y : A, τ (x * y) = τ (y * x))
    {one : A} (hτ1 : τ one = 1)
    {E : Fin N → Fin N → A}
    (hE_mul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0)
    (hE_sum : ∑ i : Fin N, E i i = one) (i j : Fin N) :
    τ (E i j) = if i = j then (N : ℂ)⁻¹ else 0 := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hsame : ∀ k : Fin N, τ (E k k) = τ (E i i) := fun k ↦ by
      calc τ (E k k) = τ (E k i * E i k) := by rw [hE_mul k i i k]; simp only [↓reduceIte]
        _ = τ (E i k * E k i) := hτ_comm _ _
        _ = τ (E i i) := by rw [hE_mul i k k i]; simp only [↓reduceIte]
    have hsum : (N : ℂ) * τ (E i i) = 1 := by
      calc (N : ℂ) * τ (E i i) = ∑ _k : Fin N, τ (E i i) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ∑ k : Fin N, τ (E k k) := Finset.sum_congr rfl fun k _ ↦ (hsame k).symm
        _ = τ (∑ k : Fin N, E k k) := (map_sum _ _ _).symm
        _ = 1 := by rw [hE_sum, hτ1]
    exact eq_inv_of_mul_eq_one_right (by linear_combination hsum)
  · simp only [hij, ↓reduceIte]
    calc τ (E i j) = τ (E i i * E i j) := by rw [hE_mul i i i j]; simp only [↓reduceIte]
      _ = τ (E i j * E i i) := hτ_comm _ _
      _ = 0 := by rw [hE_mul i j i i]; simp [Ne.symm hij]

omit [StarOrderedRing A] in
lemma tau_matrixUnitsMap {N : ℕ} (hN : 0 < N) {τ : A →ₚ[ℂ] ℂ}
    (hτ_comm : ∀ x y : A, τ (x * y) = τ (y * x))
    {one : A} (hτ1 : τ one = 1)
    {E : Fin N → Fin N → A}
    (hE_mul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0)
    (hE_sum : ∑ i : Fin N, E i i = one) (B : Matrix (Fin N) (Fin N) ℂ) :
    τ (matrixUnitsMap E B) = (N : ℂ)⁻¹ * B.trace := by
  dsimp only [matrixUnitsMap]
  change τ (∑ i : Fin N, ∑ j : Fin N, B i j • E i j) = (N : ℂ)⁻¹ * ∑ i : Fin N, B i i
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum, Finset.sum_eq_single i]
  · rw [map_smul, smul_eq_mul, tau_matrixUnits_eq hN hτ_comm hτ1 hE_mul hE_sum i i]
    simp [mul_comm]
  · intro j _ hji
    rw [map_smul, smul_eq_mul, tau_matrixUnits_eq hN hτ_comm hτ1 hE_mul hE_sum i j]
    simp [Ne.symm hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma norm_toGNS_matrixUnitsMap_sq {N : ℕ} (hN : 0 < N) {τ : A →ₚ[ℂ] ℂ}
    (hτ_comm : ∀ x y : A, τ (x * y) = τ (y * x))
    {one : A} (hτ1 : τ one = 1)
    {E : Fin N → Fin N → A}
    (hE_star : ∀ i j, star (E i j) = E j i)
    (hE_mul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0)
    (hE_sum : ∑ i : Fin N, E i i = one) (B : Matrix (Fin N) (Fin N) ℂ) :
    ‖τ.toGNS (matrixUnitsMap E B)‖ ^ 2 = (N : ℝ)⁻¹ * ((Bᴴ * B).trace).re := by
  rw [norm_toGNS_sq_eq_re_nu, ← matrixUnitsMap_star hE_star, ← matrixUnitsMap_mul hE_mul,
    tau_matrixUnitsMap hN hτ_comm hτ1 hE_mul hE_sum, ← Complex.ofReal_natCast,
    ← Complex.ofReal_inv, Complex.re_ofReal_mul]

/-- Matrix coefficients of the trace-preserving conditional expectation onto `span {E i j}`. -/
def condExpMatrixCoeff {N : ℕ} (E : Fin N → Fin N → A) (τ : A →ₚ[ℂ] ℂ) (x : A) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ (N : ℂ) * τ (E j i * x)

/-- Trace-preserving conditional expectation onto the matrix subalgebra `span {E i j}`. -/
def condExpMatrix {N : ℕ} (E : Fin N → Fin N → A) (τ : A →ₚ[ℂ] ℂ) (x : A) : A :=
  matrixUnitsMap E (condExpMatrixCoeff E τ x)

lemma inner_toGNS_matrixUnitsMap_sub_condExp {N : ℕ} (hN : 0 < N) {τ : A →ₚ[ℂ] ℂ}
    (hτ_comm : ∀ x y : A, τ (x * y) = τ (y * x))
    {one : A} (hτ1 : τ one = 1)
    {E : Fin N → Fin N → A}
    (hE_star : ∀ i j, star (E i j) = E j i)
    (hE_mul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0)
    (hE_sum : ∑ i : Fin N, E i i = one) (x : A) (B : Matrix (Fin N) (Fin N) ℂ) :
    ⟪τ.toGNS (matrixUnitsMap E B), τ.toGNS (x - condExpMatrix E τ x)⟫_ℂ = 0 := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [inner_toGNS_nu, mul_sub, map_sub, sub_eq_zero]
  dsimp only [condExpMatrix, matrixUnitsMap]
  rw [star_sum, Finset.sum_mul, Finset.sum_mul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [star_sum, Finset.sum_mul, Finset.sum_mul, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [star_smul, hE_star, smul_mul_assoc, smul_mul_assoc, map_smul, map_smul]
  congr 1
  rw [Finset.mul_sum, map_sum, Finset.sum_eq_single i]
  · rw [Finset.mul_sum, map_sum, Finset.sum_eq_single j]
    · rw [mul_smul_comm, map_smul, smul_eq_mul, hE_mul j i i j]
      simp only [↓reduceIte]
      rw [tau_matrixUnits_eq hN hτ_comm hτ1 hE_mul hE_sum j j]
      simp only [↓reduceIte, condExpMatrixCoeff, Matrix.of_apply]
      field_simp
    · intro l _ hlj
      rw [mul_smul_comm, map_smul, smul_eq_mul, hE_mul j i i l]
      simp only [↓reduceIte]
      rw [tau_matrixUnits_eq hN hτ_comm hτ1 hE_mul hE_sum j l]
      simp [Ne.symm hlj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro k _ hki
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [mul_smul_comm, map_smul, smul_eq_mul, hE_mul j i k l]
    simp [Ne.symm hki]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma norm_toGNS_sub_condExp_le {N : ℕ} (hN : 0 < N) {τ : A →ₚ[ℂ] ℂ}
    (hτ_comm : ∀ x y : A, τ (x * y) = τ (y * x))
    {one : A} (hτ1 : τ one = 1)
    {E : Fin N → Fin N → A}
    (hE_star : ∀ i j, star (E i j) = E j i)
    (hE_mul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0)
    (hE_sum : ∑ i : Fin N, E i i = one) (x : A) (B : Matrix (Fin N) (Fin N) ℂ) :
    ‖τ.toGNS (x - condExpMatrix E τ x)‖ ≤ ‖τ.toGNS (x - matrixUnitsMap E B)‖ := by
  have hsplit : x - matrixUnitsMap E B =
      (x - condExpMatrix E τ x) + matrixUnitsMap E (condExpMatrixCoeff E τ x - B) := by
    rw [matrixUnitsMap_sub]; dsimp only [condExpMatrix]; abel
  have horth : ⟪τ.toGNS (matrixUnitsMap E (condExpMatrixCoeff E τ x - B)),
      τ.toGNS (x - condExpMatrix E τ x)⟫_ℂ = 0 :=
    inner_toGNS_matrixUnitsMap_sub_condExp hN hτ_comm hτ1 hE_star hE_mul hE_sum x _
  have hpyth : ‖τ.toGNS (x - matrixUnitsMap E B)‖ ^ 2 =
      ‖τ.toGNS (x - condExpMatrix E τ x)‖ ^ 2 +
        ‖τ.toGNS (matrixUnitsMap E (condExpMatrixCoeff E τ x - B))‖ ^ 2 := by
    rw [hsplit, map_add]
    have h1 := norm_add_sq (𝕜 := ℂ) (τ.toGNS (x - condExpMatrix E τ x))
      (τ.toGNS (matrixUnitsMap E (condExpMatrixCoeff E τ x - B)))
    have hsym : ⟪τ.toGNS (x - condExpMatrix E τ x),
        τ.toGNS (matrixUnitsMap E (condExpMatrixCoeff E τ x - B))⟫_ℂ = 0 := by
      rw [← inner_conj_symm, horth, map_zero]
    rw [RCLike.re_eq_complex_re, hsym, Complex.zero_re] at h1
    linarith
  nlinarith [norm_nonneg (τ.toGNS (x - condExpMatrix E τ x)),
    norm_nonneg (τ.toGNS (x - matrixUnitsMap E B)),
    sq_nonneg ‖τ.toGNS (matrixUnitsMap E (condExpMatrixCoeff E τ x - B))‖]

omit [StarOrderedRing A] in
lemma condExpMatrixCoeff_self {N : ℕ} (hN : 0 < N) {τ : A →ₚ[ℂ] ℂ}
    (hτ_comm : ∀ x y : A, τ (x * y) = τ (y * x))
    {one : A} (hτ1 : τ one = 1)
    {E : Fin N → Fin N → A}
    (hE_mul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0)
    (hE_sum : ∑ i : Fin N, E i i = one) (B : Matrix (Fin N) (Fin N) ℂ) :
    condExpMatrixCoeff E τ (matrixUnitsMap E B) = B := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  ext i j
  dsimp only [condExpMatrixCoeff, Matrix.of_apply, matrixUnitsMap]
  rw [Finset.mul_sum, map_sum, Finset.sum_eq_single i]
  · rw [Finset.mul_sum, map_sum, Finset.sum_eq_single j]
    · rw [mul_smul_comm, map_smul, smul_eq_mul, hE_mul j i i j]
      simp only [↓reduceIte]
      rw [tau_matrixUnits_eq hN hτ_comm hτ1 hE_mul hE_sum j j]
      simp only [↓reduceIte]; field_simp
    · intro l _ hlj
      rw [mul_smul_comm, map_smul, smul_eq_mul, hE_mul j i i l]
      simp only [↓reduceIte]
      rw [tau_matrixUnits_eq hN hτ_comm hτ1 hE_mul hE_sum j l]
      simp [Ne.symm hlj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro k _ hki
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [mul_smul_comm, map_smul, smul_eq_mul, hE_mul j i k l]
    simp [Ne.symm hki]
  · intro hi; exact absurd (Finset.mem_univ i) hi


/-- Abstract eigenvalue bound for `(condExpMatrixCoeff E τ x)ᴴ * condExpMatrixCoeff E τ x`:
every eigenvalue `μ k` satisfies `0 ≤ μ k ≤ ‖x‖ ^ 2`. -/
lemma condExpMatrixCoeff_eigenvalue_bound {N : ℕ} (hN : 0 < N) {τ : A →ₚ[ℂ] ℂ}
    (hτ_comm : ∀ a b : A, τ (a * b) = τ (b * a))
    {one : A} (hτ1 : τ one = 1)
    (hml : ∀ a b : A, ‖τ.toGNS (a * b)‖ ≤ ‖a‖ * ‖τ.toGNS b‖)
    {E : Fin N → Fin N → A}
    (hE_star : ∀ i j, star (E i j) = E j i)
    (hE_mul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0)
    (hE_sum : ∑ i : Fin N, E i i = one) (x : A)
    (k : Fin N) :
    let hHm := Matrix.isHermitian_conjTranspose_mul_self (condExpMatrixCoeff E τ x)
    0 ≤ hHm.eigenvalues k ∧ hHm.eigenvalues k ≤ ‖x‖ ^ 2 := by
  intro hHm
  let Hm := (condExpMatrixCoeff E τ x)ᴴ * condExpMatrixCoeff E τ x
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_neC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let A_mat : Matrix (Fin N) (Fin N) ℂ := condExpMatrixCoeff E τ x
  let a₀ : Fin N := ⟨0, hN⟩
  let u : EuclideanSpace ℂ (Fin N) := hHm.eigenvectorBasis k
  let v : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 (A_mat *ᵥ ⇑u)
  have hμ_eq : hHm.eigenvalues k = ‖v‖ ^ 2 := by
    have h1 := hHm.eigenvalues_eq k
    have hdot : dotProduct (star ⇑u) (Hm *ᵥ ⇑u) =
        dotProduct (A_mat *ᵥ ⇑u) (star (A_mat *ᵥ ⇑u)) := by
      dsimp only [Hm, A_mat]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
        star_star, dotProduct_comm]
    rw [hdot, ← EuclideanSpace.inner_eq_star_dotProduct (x := v) (y := v),
      inner_self_eq_norm_sq (𝕜 := ℂ)] at h1
    exact h1
  refine ⟨by rw [hμ_eq]; positivity, ?_⟩
  let bv : A := ∑ i : Fin N, v i • E i a₀
  let bu : A := ∑ j : Fin N, u j • E j a₀
  have hbv_sq : ‖τ.toGNS bv‖ ^ 2 = (N : ℝ)⁻¹ * ‖v‖ ^ 2 := by
    let Bv : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j ↦ if j = a₀ then v i else 0
    have hBv_eq : matrixUnitsMap E Bv = bv := by
      dsimp only [matrixUnitsMap, Bv, bv]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single a₀]
      · simp
      · intro j _ hja; simp [hja]
      · intro ha; exact absurd (Finset.mem_univ a₀) ha
    rw [← hBv_eq,
      norm_toGNS_matrixUnitsMap_sq hN hτ_comm hτ1 hE_star hE_mul hE_sum,
      matrix_trace_conjTranspose_mul_self_re, PiLp.norm_sq_eq_of_L2]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single a₀]
    · simp [Bv]
    · intro j _ hja; simp [Bv, hja]
    · intro ha; exact absurd (Finset.mem_univ a₀) ha
  have hbu_sq : ‖τ.toGNS bu‖ ^ 2 = (N : ℝ)⁻¹ := by
    let Bu : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun j l ↦ if l = a₀ then u j else 0
    have hBu_eq : matrixUnitsMap E Bu = bu := by
      dsimp only [matrixUnitsMap, Bu, bu]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single a₀]
      · simp
      · intro l _ hla; simp [hla]
      · intro ha; exact absurd (Finset.mem_univ a₀) ha
    have hu_norm : ‖u‖ ^ 2 = 1 := by rw [hHm.eigenvectorBasis.orthonormal.1 k]; norm_num
    rw [← hBu_eq,
      norm_toGNS_matrixUnitsMap_sq hN hτ_comm hτ1 hE_star hE_mul hE_sum,
      matrix_trace_conjTranspose_mul_self_re]
    have hsum : ∑ i : Fin N, ∑ j : Fin N, ‖Bu i j‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single a₀]
      · simp [Bu]
      · intro l _ hla; simp [Bu, hla]
      · intro ha; exact absurd (Finset.mem_univ a₀) ha
    rw [hsum, hu_norm, mul_one]
  have hpair : (N : ℂ) * τ (star bv * (x * bu)) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [bv, bu]
    rw [star_sum, Finset.mul_sum, Finset.sum_mul, map_sum, Finset.mul_sum]
    have hterm : ∀ i : Fin N,
        (N : ℂ) * τ (star (v i • E i a₀) * ∑ j : Fin N, x * (u j • E j a₀)) =
          star (v i) * v i := fun i ↦ by
      rw [Finset.mul_sum, map_sum, Finset.mul_sum]
      have hv_i : v i = ∑ j : Fin N, A_mat i j * u j := rfl
      rw [hv_i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [star_smul, hE_star, mul_smul_comm, smul_mul_smul_comm, map_smul, smul_eq_mul]
      have htr : τ (E a₀ i * (x * E j a₀)) = (N : ℂ)⁻¹ * A_mat i j := by
        calc τ (E a₀ i * (x * E j a₀))
            = τ (E j a₀ * E a₀ i * x) := by
              rw [← mul_assoc, hτ_comm _ (E j a₀), ← mul_assoc]
          _ = τ (E j i * x) := by rw [hE_mul j a₀ a₀ i]; simp only [↓reduceIte]
          _ = (N : ℂ)⁻¹ * A_mat i j := by
              dsimp only [A_mat, condExpMatrixCoeff, Matrix.of_apply]; field_simp
      rw [htr]; field_simp
    simp_rw [hterm]
    rw [PiLp.norm_sq_eq_of_L2, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hcs : ‖v‖ ^ 2 ≤ ‖v‖ * ‖x‖ := by
    have h1 : ‖v‖ ^ 2 = (N : ℝ) * ‖τ (star bv * (x * bu))‖ := by
      have h := congrArg norm hpair
      rw [norm_mul, Complex.norm_natCast, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg _)] at h
      exact h.symm
    have h2 : ‖τ (star bv * (x * bu))‖ ≤ ‖τ.toGNS bv‖ * (‖x‖ * ‖τ.toGNS bu‖) :=
      (norm_apply_star_mul_le τ bv (x * bu)).trans
        (mul_le_mul_of_nonneg_left (hml x bu) (norm_nonneg _))
    have h3 : (‖τ.toGNS bv‖ * ‖τ.toGNS bu‖) ^ 2 = ((N : ℝ)⁻¹ * ‖v‖) ^ 2 := by
      rw [mul_pow, hbv_sq, hbu_sq]; ring
    have h4 : ‖τ.toGNS bv‖ * ‖τ.toGNS bu‖ = (N : ℝ)⁻¹ * ‖v‖ := by
      have hnn1 : 0 ≤ ‖τ.toGNS bv‖ * ‖τ.toGNS bu‖ := by positivity
      have hnn2 : 0 ≤ (N : ℝ)⁻¹ * ‖v‖ := by positivity
      nlinarith
    calc ‖v‖ ^ 2 = (N : ℝ) * ‖τ (star bv * (x * bu))‖ := h1
      _ ≤ (N : ℝ) * (‖τ.toGNS bv‖ * (‖x‖ * ‖τ.toGNS bu‖)) :=
          mul_le_mul_of_nonneg_left h2 hN_posR.le
      _ = (N : ℝ) * (‖τ.toGNS bv‖ * ‖τ.toGNS bu‖) * ‖x‖ := by ring
      _ = (N : ℝ) * ((N : ℝ)⁻¹ * ‖v‖) * ‖x‖ := by rw [h4]
      _ = ‖v‖ * ‖x‖ := by field_simp
  rw [hμ_eq]
  have hvle : ‖v‖ ≤ ‖x‖ := by nlinarith [norm_nonneg v, norm_nonneg x]
  nlinarith [norm_nonneg v, norm_nonneg x]

/-- Abstract $L^2$ perturbation bound for a polar completion `u` of `P * Q` between projections
`P, Q`: `‖u - Q‖₂ ≤ 2 ‖P - Q‖₂`. -/
lemma polar_partialIsometry_norm_le {τ : A →ₚ[ℂ] ℂ}
    (hml : ∀ a b : A, ‖τ.toGNS (a * b)‖ ≤ ‖a‖ * ‖τ.toGNS b‖)
    (hmr : ∀ a b : A, ‖τ.toGNS (a * b)‖ ≤ ‖τ.toGNS a‖ * ‖b‖)
    {P Q u B : A} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hB_nn : 0 ≤ B) (hB_sq : B * B = star (P * Q) * (P * Q))
    (hBQ : B * Q = B) (hQB : Q * B = B)
    (hu_src : star u * u = Q) (huQ : u * Q = u) (huB : u * B = P * Q) :
    ‖τ.toGNS (u - Q)‖ ≤ 2 * ‖τ.toGNS (P - Q)‖ := by
  let X : A := P * Q
  have hB_sa : IsSelfAdjoint B := hB_nn.isSelfAdjoint
  have huX_le : ‖τ.toGNS (u - X)‖ ≤ ‖τ.toGNS (star X * X - Q)‖ := by
    have hsq1 : ‖τ.toGNS (u - X)‖ ^ 2 = (τ ((Q - B) * (Q - B))).re := by
      rw [show u - X = u * (Q - B) by rw [mul_sub, huQ, huB], norm_toGNS_sq_eq_re_nu, star_mul,
        star_sub, hQ.isSelfAdjoint.star_eq, hB_sa.star_eq]
      have h1 : (Q - B) * star u * (u * (Q - B)) = (Q - B) * (Q - B) := by
        calc (Q - B) * star u * (u * (Q - B))
            = (Q - B) * (star u * u) * (Q - B) := by simp only [mul_assoc]
          _ = ((Q - B) * Q) * (Q - B) := by rw [hu_src]
          _ = (Q - B) * (Q - B) := by rw [sub_mul, hQ.isIdempotentElem.eq, hBQ]
      rw [h1]
    have hsq2 : ‖τ.toGNS (star X * X - Q)‖ ^ 2 = (τ ((Q - B * B) * (Q - B * B))).re := by
      rw [show star X * X - Q = -(Q - B * B) by rw [hB_sq]; abel, norm_toGNS_sq_eq_re_nu,
        star_neg, neg_mul_neg, star_sub, hQ.isSelfAdjoint.star_eq, star_mul, hB_sa.star_eq]
    have hdiff_nn : 0 ≤ (Q - B * B) * (Q - B * B) - (Q - B) * (Q - B) := by
      have hfac1 : (Q - B) * (Q + B) = Q - B * B := by
        rw [sub_mul, mul_add, mul_add, hQ.isIdempotentElem.eq, hQB, hBQ]; abel
      have hfac2 : (Q + B) * (Q - B) = Q - B * B := by
        rw [add_mul, mul_sub, mul_sub, hQ.isIdempotentElem.eq, hQB, hBQ]; abel
      have hmid : (Q + B) * (Q + B) - Q = (2 : ℝ) • B + star B * B := by
        rw [add_mul, mul_add, mul_add, hQ.isIdempotentElem.eq, hQB, hBQ, hB_sa.star_eq, two_smul]
        abel
      have hident : (Q - B * B) * (Q - B * B) - (Q - B) * (Q - B) =
          star (Q - B) * ((2 : ℝ) • B + star B * B) * (Q - B) := by
        have hQB_Q : (Q - B) * Q * (Q - B) = (Q - B) * (Q - B) := by
          rw [sub_mul, hQ.isIdempotentElem.eq, hBQ]
        symm
        rw [← hmid, star_sub, hQ.isSelfAdjoint.star_eq, hB_sa.star_eq]
        calc (Q - B) * ((Q + B) * (Q + B) - Q) * (Q - B)
            = ((Q - B) * ((Q + B) * (Q + B)) - (Q - B) * Q) * (Q - B) := by
              rw [mul_sub (Q - B) ((Q + B) * (Q + B)) Q]
          _ = (Q - B) * ((Q + B) * (Q + B)) * (Q - B) - (Q - B) * Q * (Q - B) := by rw [sub_mul]
          _ = ((Q - B) * (Q + B)) * ((Q + B) * (Q - B)) - (Q - B) * (Q - B) := by
              rw [hQB_Q]; simp only [mul_assoc]
          _ = (Q - B * B) * (Q - B * B) - (Q - B) * (Q - B) := by rw [hfac1, hfac2]
      rw [hident]
      exact star_left_conjugate_nonneg
        (add_nonneg (smul_nonneg (by positivity) hB_nn) (star_mul_self_nonneg B)) (Q - B)
    have hτ_le : (τ ((Q - B) * (Q - B))).re ≤ (τ ((Q - B * B) * (Q - B * B))).re := by
      have hnn := map_nonneg τ hdiff_nn
      rw [map_sub] at hnn
      have hre := (Complex.nonneg_iff.mp hnn).1
      rw [Complex.sub_re] at hre; linarith
    nlinarith [norm_nonneg (τ.toGNS (u - X)), norm_nonneg (τ.toGNS (star X * X - Q))]
  have hQ_norm : ‖Q‖ ≤ 1 :=
    norm_le_one_of_partialIsometry (by rw [hQ.isSelfAdjoint.star_eq, hQ.isIdempotentElem.eq,
      hQ.isIdempotentElem.eq])
  have hXX_Q : star X * X - Q = Q * (P - Q) * Q := by
    dsimp only [X]
    rw [star_mul, hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq, mul_sub, sub_mul,
      hQ.isIdempotentElem.eq, hQ.isIdempotentElem.eq, mul_assoc, ← mul_assoc P,
      hP.isIdempotentElem.eq, ← mul_assoc]
  have h1 : ‖τ.toGNS (star X * X - Q)‖ ≤ ‖τ.toGNS (P - Q)‖ := by
    rw [hXX_Q]
    calc ‖τ.toGNS (Q * (P - Q) * Q)‖
        ≤ ‖τ.toGNS (Q * (P - Q))‖ * ‖Q‖ := hmr _ _
      _ ≤ (‖Q‖ * ‖τ.toGNS (P - Q)‖) * ‖Q‖ :=
          mul_le_mul_of_nonneg_right (hml _ _) (norm_nonneg _)
      _ ≤ (1 * ‖τ.toGNS (P - Q)‖) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hQ_norm (norm_nonneg _)) hQ_norm
            (norm_nonneg Q) (by positivity)
      _ = ‖τ.toGNS (P - Q)‖ := by ring
  have h2 : ‖τ.toGNS (X - Q)‖ ≤ ‖τ.toGNS (P - Q)‖ := by
    have hXQ_sub : X - Q = (P - Q) * Q := by
      dsimp only [X]; rw [sub_mul, hQ.isIdempotentElem.eq]
    rw [hXQ_sub]
    exact (hmr _ _).trans (by nlinarith [norm_nonneg (τ.toGNS (P - Q))])
  have hsplit : u - Q = (u - X) + (X - Q) := by abel
  rw [hsplit, map_add]
  linarith [norm_add_le (τ.toGNS (u - X)) (τ.toGNS (X - Q))]

/-- Abstract diamond-free GNS star-invariance for a tracial positive functional `τ`. -/
lemma norm_toGNS_star_nu {τ : A →ₚ[ℂ] ℂ} (hτ_comm : ∀ x y : A, τ (x * y) = τ (y * x)) (a : A) :
    ‖τ.toGNS (star a)‖ = ‖τ.toGNS a‖ := by
  have hsq : ‖τ.toGNS (star a)‖ ^ 2 = ‖τ.toGNS a‖ ^ 2 := by
    rw [norm_toGNS_sq_eq_re_nu, norm_toGNS_sq_eq_re_nu, star_star, hτ_comm]
  nlinarith [norm_nonneg (τ.toGNS (star a)), norm_nonneg (τ.toGNS a)]

/-- Abstract diamond-free GNS left-multiplication operator-norm bound. -/
lemma norm_toGNS_mul_left_nu (τ : A →ₚ[ℂ] ℂ) {one : A}
    (h_le1 : ∀ x : A, star x * x ≤ ((‖x‖ ^ 2 : ℝ) : ℂ) • one)
    (hmul1 : ∀ x : A, one * x = x) (a b : A) :
    ‖τ.toGNS (a * b)‖ ≤ ‖a‖ * ‖τ.toGNS b‖ := by
  have h2 : 0 ≤ ((‖a‖ ^ 2 : ℝ) : ℂ) • (star b * b) - star (a * b) * (a * b) := by
    have h := star_left_conjugate_nonneg (sub_nonneg.mpr (h_le1 a)) b
    simpa only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, star_mul, mul_assoc, hmul1] using h
  have hnn := map_nonneg τ h2
  rw [map_sub, map_smul, smul_eq_mul] at hnn
  have hre := (Complex.nonneg_iff.mp hnn).1
  rw [Complex.sub_re, Complex.re_ofReal_mul] at hre
  have hsq : ‖τ.toGNS (a * b)‖ ^ 2 ≤ (‖a‖ * ‖τ.toGNS b‖) ^ 2 := by
    rw [norm_toGNS_sq_eq_re_nu, mul_pow, norm_toGNS_sq_eq_re_nu]; linarith
  have hnn_rhs : 0 ≤ ‖a‖ * ‖τ.toGNS b‖ := by positivity
  nlinarith [norm_nonneg (τ.toGNS (a * b))]

/-- Abstract diamond-free GNS right-multiplication operator-norm bound. -/
lemma norm_toGNS_mul_right_nu {τ : A →ₚ[ℂ] ℂ}
    (hτ_comm : ∀ x y : A, τ (x * y) = τ (y * x))
    (hml : ∀ x y : A, ‖τ.toGNS (x * y)‖ ≤ ‖x‖ * ‖τ.toGNS y‖) (a b : A) :
    ‖τ.toGNS (a * b)‖ ≤ ‖τ.toGNS a‖ * ‖b‖ := by
  rw [← norm_toGNS_star_nu hτ_comm (a * b), star_mul, mul_comm]
  calc ‖τ.toGNS (star b * star a)‖ ≤ ‖star b‖ * ‖τ.toGNS (star a)‖ := hml _ _
    _ = ‖b‖ * ‖τ.toGNS a‖ := by rw [norm_star, norm_toGNS_star_nu hτ_comm a]

/-- Abstract diamond-free bound `‖τ a‖ ≤ ‖τ.toGNS a‖`. -/
lemma norm_apply_le_toGNS_nu {τ : A →ₚ[ℂ] ℂ} {one : A} (h1_star : star one = one)
    (h1_mul : ∀ x : A, one * x = x) (hτ1 : τ one = 1) (a : A) :
    ‖τ a‖ ≤ ‖τ.toGNS a‖ := by
  have h1 := norm_apply_star_mul_le τ one a
  have hnorm1 : ‖τ.toGNS one‖ = 1 := by
    have hsq : ‖τ.toGNS one‖ ^ 2 = 1 := by
      rw [norm_toGNS_sq_eq_re_nu, h1_star, h1_mul, hτ1, Complex.one_re]
    nlinarith [norm_nonneg (τ.toGNS one)]
  simpa only [h1_star, h1_mul, hnorm1, one_mul] using h1

end AbstractMatrixEmbedding

section ConcreteMatrixEmbedding

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

/-- Diamond-free concrete GNS star-invariance on a von Neumann algebra `M`. -/
lemma norm_toGNS_star_vn {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (a : M) :
    ‖τ.toGNS (star a)‖ = ‖τ.toGNS a‖ :=
  norm_toGNS_star_nu hτ.map_mul_comm a

/-- Diamond-free concrete GNS left-multiplication operator-norm bound on `M`. -/
lemma norm_toGNS_mul_left_vn (τ : M →ₚ[ℂ] ℂ) (a b : M) :
    ‖τ.toGNS (a * b)‖ ≤ ‖a‖ * ‖τ.toGNS b‖ :=
  norm_toGNS_mul_left_nu τ (one := (1 : M))
    (fun x ↦ by
      have h := le_norm_smul_one_of_nonneg (star_mul_self_nonneg x)
      rwa [CStarRing.norm_star_mul_self, ← sq] at h)
    one_mul a b

/-- Diamond-free concrete GNS right-multiplication operator-norm bound on `M`. -/
lemma norm_toGNS_mul_right_vn {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (a b : M) :
    ‖τ.toGNS (a * b)‖ ≤ ‖τ.toGNS a‖ * ‖b‖ :=
  norm_toGNS_mul_right_nu hτ.map_mul_comm (norm_toGNS_mul_left_vn τ) a b

/-- Diamond-free concrete bound `‖τ a‖ ≤ ‖τ.toGNS a‖` for a tracial state `τ` on `M`. -/
lemma norm_apply_le_toGNS_vn {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (a : M) :
    ‖τ a‖ ≤ ‖τ.toGNS a‖ :=
  norm_apply_le_toGNS_nu (one := (1 : M)) (star_one M) one_mul hτ.map_one a

/-- Unital `★`-algebra homomorphism `Matrix (Fin N) (Fin N) ℂ →⋆ₐ[ℂ] M` from unital matrix units. -/
noncomputable def matrixUnitsStarAlgHom {N : ℕ} (E : Fin N → Fin N → M)
    (hE_star : ∀ i j, star (E i j) = E j i)
    (hE_mul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0)
    (hE_sum : ∑ i : Fin N, E i i = 1) :
    Matrix (Fin N) (Fin N) ℂ →⋆ₐ[ℂ] M where
  toFun := matrixUnitsMap E
  map_one' := matrixUnitsMap_one E hE_sum
  map_mul' := matrixUnitsMap_mul hE_mul
  map_zero' := matrixUnitsMap_zero E
  map_add' := matrixUnitsMap_add E
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, matrixUnitsMap_smul,
      matrixUnitsMap_one E hE_sum]
  map_star' := matrixUnitsMap_star hE_star

/-- Operator-norm contractivity of the matrix conditional expectation:
`‖condExpMatrix E τ x‖ ≤ ‖x‖`. -/
theorem norm_condExpMatrix_le {N : ℕ} (hN : 0 < N) {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    {E : Fin N → Fin N → M}
    (hE_star : ∀ i j, star (E i j) = E j i)
    (hE_mul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0)
    (hE_sum : ∑ i : Fin N, E i i = 1) (x : M) :
    ‖condExpMatrix E τ x‖ ≤ ‖x‖ := by
  let A : Matrix (Fin N) (Fin N) ℂ := condExpMatrixCoeff E τ x
  let Hm : Matrix (Fin N) (Fin N) ℂ := Aᴴ * A
  have hHm : Hm.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
  let U : Matrix.unitaryGroup (Fin N) ℂ := hHm.eigenvectorUnitary
  let μ : Fin N → ℝ := hHm.eigenvalues
  have hμ_bound : ∀ k : Fin N, 0 ≤ μ k ∧ μ k ≤ ‖x‖ ^ 2 := fun k ↦
    condExpMatrixCoeff_eigenvalue_bound hN hτ.map_mul_comm hτ.map_one
      (norm_toGNS_mul_left_vn τ) hE_star hE_mul hE_sum x k
  have hdiag_norm : ‖matrixUnitsMap E (Matrix.diagonal (fun k ↦ (μ k : ℂ)))‖ ≤ ‖x‖ ^ 2 := by
    have hdiag_eq : matrixUnitsMap E (Matrix.diagonal (fun k ↦ (μ k : ℂ))) =
        ∑ k : Fin N, (μ k : ℂ) • E k k := by
      dsimp only [matrixUnitsMap]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [Ne.symm hjk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hdiag_eq]
    change ‖(∑ k : Fin N, (μ k : ℂ) • E k k : M).val‖ ≤ ‖x‖ ^ 2
    refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _) fun ξ ↦ ?_
    have horth : ∀ i ∈ (Finset.univ : Finset (Fin N)), ∀ j ∈ (Finset.univ : Finset (Fin N)),
        i ≠ j → ⟪((μ i : ℂ) • E i i : M).val ξ, ((μ j : ℂ) • E j j : M).val ξ⟫_ℂ = 0 :=
      fun i _ j _ hij ↦ by
        have h1 : (((μ i : ℂ) • E i i : M).val ξ) = (μ i : ℂ) • (E i i).val ξ := rfl
        have h2 : (((μ j : ℂ) • E j j : M).val ξ) = (μ j : ℂ) • (E j j).val ξ := rfl
        rw [h1, h2, inner_smul_left, inner_smul_right,
          ← ContinuousLinearMap.adjoint_inner_right]
        have h0 : ((E i i).val.adjoint ∘L (E j j).val) = 0 := by
          have h := congrArg Subtype.val (show star (E i i) * E j j = 0 by
            rw [hE_star, hE_mul i i j j]; simp [hij])
          exact h
        rw [show (E i i).val.adjoint ((E j j).val ξ) =
            ((E i i).val.adjoint ∘L (E j j).val) ξ from rfl,
          h0, zero_apply, inner_zero_right, mul_zero, mul_zero]
    have horth1 : ∀ i ∈ (Finset.univ : Finset (Fin N)), ∀ j ∈ (Finset.univ : Finset (Fin N)),
        i ≠ j → ⟪(E i i).val ξ, (E j j).val ξ⟫_ℂ = 0 := fun i _ j _ hij ↦ by
      rw [← ContinuousLinearMap.adjoint_inner_right]
      have h0 : ((E i i).val.adjoint ∘L (E j j).val) = 0 := by
        have h := congrArg Subtype.val (show star (E i i) * E j j = 0 by
          rw [hE_star, hE_mul i i j j]; simp [hij])
        exact h
      rw [show (E i i).val.adjoint ((E j j).val ξ) =
          ((E i i).val.adjoint ∘L (E j j).val) ξ from rfl,
        h0, zero_apply, inner_zero_right]
    have hsum_ξ : ∑ k : Fin N, (E k k).val ξ = ξ := by
      have h := congrArg (fun S : M ↦ S.val ξ) hE_sum
      have hcoe : (∑ k : Fin N, E k k : M).val = ∑ k : Fin N, (E k k).val :=
        map_sum M.subtype _ _
      rw [hcoe, FunLike.coe_sum, Finset.sum_apply] at h
      exact h
    have hnorm_sum_ξ : ∑ k : Fin N, ‖(E k k).val ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
      rw [← norm_sum_sq_of_orth Finset.univ (fun k ↦ (E k k).val ξ) horth1, hsum_ξ]
    have hsq : ‖(∑ k : Fin N, (μ k : ℂ) • E k k : M).val ξ‖ ^ 2 ≤ (‖x‖ ^ 2 * ‖ξ‖) ^ 2 := by
      have hcoe : (∑ k : Fin N, (μ k : ℂ) • E k k : M).val ξ =
          ∑ k : Fin N, ((μ k : ℂ) • E k k : M).val ξ := by
        have h1 : (∑ k : Fin N, (μ k : ℂ) • E k k : M).val =
            ∑ k : Fin N, ((μ k : ℂ) • E k k : M).val := map_sum M.subtype _ _
        rw [h1, FunLike.coe_sum, Finset.sum_apply]
      rw [hcoe, norm_sum_sq_of_orth Finset.univ _ horth]
      calc ∑ k : Fin N, ‖((μ k : ℂ) • E k k : M).val ξ‖ ^ 2
          = ∑ k : Fin N, (μ k) ^ 2 * ‖(E k k).val ξ‖ ^ 2 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            change ‖(μ k : ℂ) • (E k k).val ξ‖ ^ 2 = _
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        _ ≤ ∑ k : Fin N, (‖x‖ ^ 2) ^ 2 * ‖(E k k).val ξ‖ ^ 2 :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (hμ_bound k).1 (hμ_bound k).2 2) (sq_nonneg _)
        _ = (‖x‖ ^ 2 * ‖ξ‖) ^ 2 := by rw [← Finset.mul_sum, hnorm_sum_ξ, mul_pow]
    have hnn_rhs : 0 ≤ ‖x‖ ^ 2 * ‖ξ‖ := by positivity
    nlinarith [norm_nonneg ((∑ k : Fin N, (μ k : ℂ) • E k k : M).val ξ)]
  have hHm_norm : ‖matrixUnitsMap E Hm‖ ≤ ‖x‖ ^ 2 := by
    have hspec : Hm = U.val * Matrix.diagonal (fun k ↦ (μ k : ℂ)) * U.valᴴ := by
      have hs := hHm.spectral_theorem
      simpa [U, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Function.comp_def] using hs
    have hU_norm : ‖matrixUnitsMap E U.val‖ ≤ 1 := by
      apply norm_le_one_of_partialIsometry
      rw [← matrixUnitsMap_star hE_star, ← matrixUnitsMap_mul hE_mul,
        show U.valᴴ = (star U : Matrix (Fin N) (Fin N) ℂ) from rfl, Unitary.coe_star_mul_self,
        ← matrixUnitsMap_mul hE_mul, Matrix.mul_one]
    rw [hspec, matrixUnitsMap_mul hE_mul, matrixUnitsMap_mul hE_mul, matrixUnitsMap_star hE_star]
    have h1 := norm_mul_le (matrixUnitsMap E U.val * matrixUnitsMap E (Matrix.diagonal (fun k ↦
      (μ k : ℂ)))) (star (matrixUnitsMap E U.val))
    have h2 := norm_mul_le (matrixUnitsMap E U.val) (matrixUnitsMap E (Matrix.diagonal (fun k ↦
      (μ k : ℂ))))
    rw [norm_star] at h1
    nlinarith [norm_nonneg (matrixUnitsMap E U.val),
      norm_nonneg (matrixUnitsMap E (Matrix.diagonal (fun k ↦ (μ k : ℂ)))),
      norm_nonneg (matrixUnitsMap E U.val * matrixUnitsMap E (Matrix.diagonal (fun k ↦ (μ k : ℂ))))]
  have hsq : ‖condExpMatrix E τ x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    calc ‖condExpMatrix E τ x‖ ^ 2
        = ‖star (condExpMatrix E τ x) * condExpMatrix E τ x‖ := by
          rw [sq, CStarRing.norm_star_mul_self]
      _ = ‖matrixUnitsMap E Hm‖ := by
          dsimp only [condExpMatrix, Hm, A]
          rw [← matrixUnitsMap_star hE_star, ← matrixUnitsMap_mul hE_mul]
      _ ≤ ‖x‖ ^ 2 := hHm_norm
  nlinarith [norm_nonneg (condExpMatrix E τ x), norm_nonneg x]

end ConcreteMatrixEmbedding

end VonNeumannAlgebra
