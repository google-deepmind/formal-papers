/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Lebesgue

import PaperLib.LinearAlgebra.Matrix.SubmatrixCramer
import TauCeti.Analysis.Calculus.Sard.LowDimension
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Inv

/-!
# Lebesgue Nullity of Low-Rank Symmetric Matrices Plus Low-Dimensional Subspaces

This module proves that the set of real `n × n` symmetric matrices lying within a subspace `W` of
symmetric matrices of rank at most `k` has additive Haar measure zero (in particular, Frobenius
volume zero and `TauCeti.symmetricLebesgue` measure zero) whenever
`Module.finrank ℝ W < (n - k) * (n - k + 1) / 2`.

## Main declarations

- `Matrix.IsSymm.exists_invertible_principal_submatrix`: every rank-`r` symmetric matrix over a
  field admits a strictly monotone `r`-element index embedding `ι : Fin r → Fin n` with
  invertible principal submatrix `A.submatrix ι ι` and exact Schur reconstruction
  `A = (A.submatrix id ι) * (A.submatrix ι ι)⁻¹ * (A.submatrix ι id)`.
- `Matrix.addHaar_symmRankLe_add_subspace_eq_zero`,
  `Matrix.volume_symmRankLe_add_subspace_eq_zero`,
  `TauCeti.symmetricLebesgue_symmRankLe_add_subspace_eq_zero`: if `W` is a subspace of
  `selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)` with
  `Module.finrank ℝ W < (n - k) * (n - k + 1) / 2`, then
  `{C | ∃ w ∈ W, (C + w).rank ≤ k}` has measure zero for every additive Haar measure, for
  `MeasureTheory.volume`, and for `TauCeti.symmetricLebesgue n`.
- `Matrix.volume_symmRankLe_eq_zero`, `TauCeti.symmetricLebesgue_symmRankLe_eq_zero`:
  for `k < n`, the rank-`≤ k` symmetric matrices themselves have measure zero.
- `Matrix.volume_symmRankLe_fin_two_eq_zero`,
  `Matrix.setOf_exists_add_symmRankLe_top_fin_two_eq_univ`,
  `Matrix.volume_symmRankLe_add_top_fin_two_ne_zero`: nontrivial `n = 2` positive and sharpness
  witnesses.

## References

* Tianyun Tang, Kim-Chuan Toh, *A feasible method for solving an SDP relaxation of the quadratic
  knapsack problem*, arXiv:2303.06599 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Module

namespace Matrix

/-! ### 1. Invertible Principal Submatrix and Schur Reconstruction -/

section PrincipalSubmatrix

/-- **Invertible principal submatrix and Schur reconstruction for symmetric matrices.** Over any
field `K`, if `A : Matrix (Fin n) (Fin n) K` is symmetric and has rank `r`, then there exists a
strictly monotone embedding `ι : Fin r → Fin n` such that `A.submatrix ι ι` has unit determinant
and `A = (A.submatrix id ι) * (A.submatrix ι ι)⁻¹ * (A.submatrix ι id)`. -/
theorem IsSymm.exists_invertible_principal_submatrix
    {n r : ℕ} {K : Type*} [Field K] {A : Matrix (Fin n) (Fin n) K}
    (hA : A.IsSymm) (hr : A.rank = r) :
    ∃ ι : Fin r → Fin n, StrictMono ι ∧ IsUnit (A.submatrix ι ι).det ∧
      A = (A.submatrix id ι) * (A.submatrix ι ι)⁻¹ * (A.submatrix ι id) := by
  classical
  obtain ⟨T₀, hT₀⟩ := exists_col_basis_submatrix A
  let S : Finset (Fin n) := Finset.univ.image T₀
  have hScard : S.card = r := by
    rw [Finset.card_image_of_injective _ T₀.injective, Finset.card_fin, hr]
  let ιEmb : Fin r ↪o Fin n := S.orderEmbOfFin hScard
  have hmem : ∀ a : Fin r, ιEmb a ∈ Set.range T₀ := by
    intro a
    have ha : ιEmb a ∈ S := Finset.orderEmbOfFin_mem S hScard a
    simpa [S] using ha
  choose e₀ he₀ using hmem
  have he₀_inj : Function.Injective e₀ := by
    intro a b hab
    apply ιEmb.injective
    rw [← he₀ a, ← he₀ b, hab]
  let e : Fin r ≃ Fin A.rank :=
    Equiv.ofBijective e₀ ((Fintype.bijective_iff_injective_and_card e₀).mpr ⟨he₀_inj, by simp [hr]⟩)
  have hιT₀ : (ιEmb : Fin r → Fin n) = T₀ ∘ e := by
    funext a
    exact (he₀ a).symm
  have hcol_rank : (A.submatrix id (ιEmb : Fin r → Fin n)).rank = A.rank := by
    have hsub : A.submatrix id (ιEmb : Fin r → Fin n) =
        (A.submatrix id T₀).submatrix (Equiv.refl (Fin n)) e := by
      ext i a
      simp [hιT₀]
    rw [hsub, Matrix.rank_submatrix, hT₀]
  have hrow_rank : (A.submatrix (ιEmb : Fin r → Fin n) id).rank = A.rank := by
    have htr :
        (A.submatrix (ιEmb : Fin r → Fin n) id)ᵀ = A.submatrix id (ιEmb : Fin r → Fin n) := by
      ext i a
      simp [hA.apply]
    rw [← Matrix.rank_transpose, htr, hcol_rank]
  have hdet : IsUnit (A.submatrix (ιEmb : Fin r → Fin n) (ιEmb : Fin r → Fin n)).det :=
    isUnit_det_submatrix_of_rank_eq (by rw [Fintype.card_fin, hr]) hrow_rank hcol_rank
  refine ⟨ιEmb, ιEmb.strictMono, hdet, ?_⟩
  rw [Matrix.mul_assoc]
  exact (submatrix_col_mul_inv_mul_submatrix_eq (by rw [Fintype.card_fin, hr]) hdet).symm

end PrincipalSubmatrix

/-! ### 2. Local Smooth Charts and Measure-Zero Proof -/

section MeasureZero

private noncomputable def complEquiv {n r : ℕ} (ι : Fin r → Fin n)
    (hι : Function.Injective ι) :
    Fin r ⊕ {j : Fin n // j ∉ Set.range ι} ≃ Fin n :=
  Equiv.ofBijective (Sum.elim ι Subtype.val)
    ⟨by
      rintro (a | ⟨j, hj⟩) (b | ⟨k, hk⟩) h
      · exact congrArg Sum.inl (hι h)
      · exact (hk ⟨a, h⟩).elim
      · exact (hj ⟨b, h.symm⟩).elim
      · exact congrArg Sum.inr (Subtype.ext h),
     fun i ↦ by
      by_cases hi : i ∈ Set.range ι
      · obtain ⟨a, rfl⟩ := hi
        exact ⟨Sum.inl a, rfl⟩
      · exact ⟨Sum.inr ⟨i, hi⟩, rfl⟩⟩

private noncomputable def chartCol {n r : ℕ} (ι : Fin r → Fin n) (hι : Function.Injective ι)
    (B₁ : Matrix (Fin r) (Fin r) ℝ)
    (B₂ : Fin r → {j : Fin n // j ∉ Set.range ι} → ℝ) :
    Matrix (Fin n) (Fin r) ℝ :=
  Matrix.of fun i a ↦
    match (complEquiv ι hι).symm i with
    | Sum.inl b => B₁ b a
    | Sum.inr j => B₂ a j

private lemma chartCol_apply_inl {n r : ℕ} (ι : Fin r → Fin n) (hι : Function.Injective ι)
    (B₁ : Matrix (Fin r) (Fin r) ℝ)
    (B₂ : Fin r → {j : Fin n // j ∉ Set.range ι} → ℝ) (b a : Fin r) :
    chartCol ι hι B₁ B₂ (ι b) a = B₁ b a := by
  have he : (complEquiv ι hι).symm (ι b) = Sum.inl b :=
    (complEquiv ι hι).symm_apply_eq.mpr rfl
  simp [chartCol, he]

private lemma chartCol_apply_inr {n r : ℕ} (ι : Fin r → Fin n) (hι : Function.Injective ι)
    (B₁ : Matrix (Fin r) (Fin r) ℝ)
    (B₂ : Fin r → {j : Fin n // j ∉ Set.range ι} → ℝ)
    (j : {j : Fin n // j ∉ Set.range ι}) (a : Fin r) :
    chartCol ι hι B₁ B₂ j.val a = B₂ a j := by
  have he : (complEquiv ι hι).symm j.val = Sum.inr j :=
    (complEquiv ι hι).symm_apply_eq.mpr rfl
  simp [chartCol, he]

private lemma chartCol_self {n r : ℕ} (ι : Fin r → Fin n) (hι : Function.Injective ι)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm) :
    chartCol ι hι (S.submatrix ι ι) (fun a j ↦ S (ι a) j.val) = S.submatrix id ι := by
  ext i a
  by_cases hi : i ∈ Set.range ι
  · obtain ⟨b, rfl⟩ := hi
    rw [chartCol_apply_inl]
    rfl
  · rw [chartCol_apply_inr ι hι _ _ ⟨i, hi⟩ a]
    exact hS.apply i (ι a)

private noncomputable def chartMatrix {n r : ℕ} (ι : Fin r → Fin n) (hι : Function.Injective ι)
    (B₁ : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ))
    (B₂ : Fin r → {j : Fin n // j ∉ Set.range ι} → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  chartCol ι hι (B₁ : Matrix (Fin r) (Fin r) ℝ) B₂ *
    (TauCeti.symmetricInv B₁ : Matrix (Fin r) (Fin r) ℝ) *
    (chartCol ι hι (B₁ : Matrix (Fin r) (Fin r) ℝ) B₂)ᵀ

private lemma isHermitian_chartMatrix {n r : ℕ} (ι : Fin r → Fin n) (hι : Function.Injective ι)
    (B₁ : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ))
    (B₂ : Fin r → {j : Fin n // j ∉ Set.range ι} → ℝ) :
    (chartMatrix ι hι B₁ B₂).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
  simp only [chartMatrix, Matrix.transpose_mul, Matrix.transpose_transpose,
    selfAdjoint.transpose_coe, Matrix.mul_assoc]

private noncomputable def chartMap {n r : ℕ} (ι : Fin r → Fin n) (hι : Function.Injective ι)
    (W : Submodule ℝ (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)))
    (p : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ) ×
      (Fin r → {j : Fin n // j ∉ Set.range ι} → ℝ) × W) :
    selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  ⟨chartMatrix ι hι p.1 p.2.1,
    Matrix.isHermitian_iff_isSelfAdjoint.mp (isHermitian_chartMatrix ι hι p.1 p.2.1)⟩ -
    (p.2.2 : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ))

private noncomputable def chartColEntryCLM {n r : ℕ} (ι : Fin r → Fin n)
    (hι : Function.Injective ι)
    (W : Submodule ℝ (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)))
    (i : Fin n) (a : Fin r) :
    (selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ) ×
      (Fin r → {j : Fin n // j ∉ Set.range ι} → ℝ) × W) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ chartCol ι hι (p.1 : Matrix (Fin r) (Fin r) ℝ) p.2.1 i a
      map_add' := fun p q ↦ by
        simp only [chartCol, Matrix.of_apply, Prod.fst_add, Submodule.coe_add,
          Matrix.add_apply, Prod.snd_add, Pi.add_apply]
        cases (complEquiv ι hι).symm i <;> rfl
      map_smul' := fun c p ↦ by
        simp only [chartCol, Matrix.of_apply, Prod.smul_fst, SetLike.val_smul, Matrix.smul_apply,
          smul_eq_mul, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply]
        cases (complEquiv ι hι).symm i <;> rfl }

private noncomputable def symmEntryCLM (r : ℕ) (a b : Fin r) :
    selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ (X : Matrix (Fin r) (Fin r) ℝ) a b
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private noncomputable def subspaceEntryCLM {n : ℕ}
    (W : Submodule ℝ (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)))
    (i j : Fin n) : W →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ ((w : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
        Matrix (Fin n) (Fin n) ℝ) i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma differentiableOn_chartMap {n r : ℕ} (ι : Fin r → Fin n) (hι : Function.Injective ι)
    (W : Submodule ℝ (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ))) :
    DifferentiableOn ℝ (chartMap ι hι W)
      {p | IsUnit (p.1 : Matrix (Fin r) (Fin r) ℝ).det} := by
  intro p hp
  refine DifferentiableAt.differentiableWithinAt ?_
  have hcoord : DifferentiableAt ℝ (TauCeti.symmetricCoordinates n ∘ chartMap ι hι W) p := by
    rw [differentiableAt_pi]
    intro kl
    have heq : (fun q ↦ (TauCeti.symmetricCoordinates n ∘ chartMap ι hι W) q kl) =
        fun q ↦ (∑ a : Fin r, ∑ b : Fin r,
          chartColEntryCLM ι hι W kl.val.1 a q *
            symmEntryCLM r a b (TauCeti.symmetricInv q.1) *
            chartColEntryCLM ι hι W kl.val.2 b q) -
          subspaceEntryCLM W kl.val.1 kl.val.2 q.2.2 := by
      ext q
      have hcol : ∀ i a, chartColEntryCLM ι hι W i a q =
          chartCol ι hι (q.1 : Matrix (Fin r) (Fin r) ℝ) q.2.1 i a := fun _ _ ↦ rfl
      have hsymm : ∀ a b, symmEntryCLM r a b (TauCeti.symmetricInv q.1) =
          (TauCeti.symmetricInv q.1 : Matrix (Fin r) (Fin r) ℝ) a b := fun _ _ ↦ rfl
      have hsub : ∀ i j, subspaceEntryCLM W i j q.2.2 =
          ((q.2.2 : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :
            Matrix (Fin n) (Fin n) ℝ) i j := fun _ _ ↦ rfl
      rw [Function.comp_apply, TauCeti.symmetricCoordinates_apply]
      dsimp only [chartMap, chartMatrix]
      simp only [hcol, hsymm, hsub, Submodule.coe_sub, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Finset.sum_mul, TauCeti.coe_symmetricInv]
      rw [Finset.sum_comm]
    rw [heq]
    refine DifferentiableAt.sub ?_ ?_
    · refine DifferentiableAt.fun_sum fun a _ ↦ DifferentiableAt.fun_sum fun b _ ↦ ?_
      refine ((chartColEntryCLM ι hι W kl.val.1 a).differentiableAt.mul ?_).mul
        (chartColEntryCLM ι hι W kl.val.2 b).differentiableAt
      have hinv : DifferentiableAt ℝ TauCeti.symmetricInv p.1 :=
        (TauCeti.hasFDerivAt_symmetricInv hp).differentiableAt
      exact (symmEntryCLM r a b).differentiableAt.comp p
        (hinv.comp p differentiableAt_fst)
    · exact (subspaceEntryCLM W kl.val.1 kl.val.2).differentiableAt.comp p
        (differentiableAt_snd.comp p differentiableAt_snd)
  have hcomp : chartMap ι hι W =
      (TauCeti.symmetricCoordinates n).symm ∘
        (TauCeti.symmetricCoordinates n ∘ chartMap ι hι W) := by
    funext q
    simp
  rw [hcomp]
  exact (TauCeti.symmetricCoordinates n).symm.differentiableAt.comp p hcoord

private lemma finrank_chart_lt {n k r : ℕ} (hrk : r ≤ k)
    (ι : Fin r → Fin n) (hι : Function.Injective ι)
    (W : Submodule ℝ (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)))
    (hW : Module.finrank ℝ W < (n - k) * (n - k + 1) / 2) :
    Module.finrank ℝ (selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ) ×
      (Fin r → {j : Fin n // j ∉ Set.range ι} → ℝ) × W) <
      Module.finrank ℝ (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) := by
  have hnk_pos : 0 < (n - k) * (n - k + 1) / 2 := Nat.zero_lt_of_lt hW
  have hkn : k < n := by
    by_contra hle
    have hzero : n - k = 0 := Nat.sub_eq_zero_of_le (not_lt.mp hle)
    simp [hzero] at hnk_pos
  have hrn : r ≤ n := hrk.trans hkn.le
  have hcompl_card : Fintype.card {j : Fin n // j ∉ Set.range ι} = n - r := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Set.card_range_of_injective hι,
      Fintype.card_fin]
  rw [Module.finrank_prod, Module.finrank_prod, TauCeti.finrank_symmetricMatrix,
    TauCeti.finrank_symmetricMatrix, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_fin, smul_eq_mul, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, hcompl_card, smul_eq_mul, Module.finrank_self, mul_one]
  set d := n - r
  have hkd : n - k ≤ d := Nat.sub_le_sub_left hrk n
  have hmono : (n - k) * (n - k + 1) / 2 ≤ d * (d + 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hkd (Nat.add_le_add_right hkd 1))
  have hW_lt : Module.finrank ℝ W < d * (d + 1) / 2 := hW.trans_le hmono
  have hr_even : 2 ∣ r * (r + 1) := (Nat.even_mul_succ_self r).two_dvd
  have hd_even : 2 ∣ d * (d + 1) := (Nat.even_mul_succ_self d).two_dvd
  have hn_eq : n = r + d := (Nat.add_sub_cancel' hrn).symm
  have hn_even : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd
  have hsum_id : r * (r + 1) / 2 + r * d + d * (d + 1) / 2 = n * (n + 1) / 2 := by
    obtain ⟨a, ha⟩ := hr_even
    obtain ⟨b, hb⟩ := hd_even
    obtain ⟨c, hc⟩ := hn_even
    have h2 : 2 * c = 2 * a + 2 * (r * d) + 2 * b := by
      rw [← hc, ← ha, ← hb, hn_eq]
      ring
    omega
  omega

/-- **General additive Haar nullity of low-rank symmetric matrices plus a low-dimensional
subspace.** For any additive Haar measure `ν` on the space of `n × n` real symmetric matrices,
any `k : ℕ`, and any subspace `W` with `Module.finrank ℝ W < (n - k) * (n - k + 1) / 2`, the
set `{C | ∃ w ∈ W, (C + w).rank ≤ k}` has `ν`-measure zero. -/
theorem addHaar_symmRankLe_add_subspace_eq_zero {n : ℕ}
    (ν : Measure (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)))
    [ν.IsAddHaarMeasure] (k : ℕ)
    (W : Submodule ℝ (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)))
    (hW : Module.finrank ℝ W < (n - k) * (n - k + 1) / 2) :
    ν {C : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) |
      ∃ w ∈ W, ((C : Matrix (Fin n) (Fin n) ℝ) + (w : Matrix (Fin n) (Fin n) ℝ)).rank ≤ k} =
      0 := by
  let S := {C : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) |
    ∃ w ∈ W, ((C : Matrix (Fin n) (Fin n) ℝ) + (w : Matrix (Fin n) (Fin n) ℝ)).rank ≤ k}
  let Chart (r : Fin (k + 1)) (ι : {f : Fin r.val → Fin n // StrictMono f}) :=
    chartMap ι.val ι.property.injective W ''
      {p | IsUnit (p.1 : Matrix (Fin r.val) (Fin r.val) ℝ).det}
  have hcover : S ⊆ ⋃ (r : Fin (k + 1)) (ι : {f : Fin r.val →
      Fin n // StrictMono f}), Chart r ι := by
    intro C hC
    obtain ⟨w, hw, hrank⟩ := hC
    set A : Matrix (Fin n) (Fin n) ℝ :=
      (C : Matrix (Fin n) (Fin n) ℝ) + (w : Matrix (Fin n) (Fin n) ℝ)
    have hAsymm : A.IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_add, selfAdjoint.transpose_coe, selfAdjoint.transpose_coe]
    obtain ⟨ι, hι_mono, hdet, hrecon⟩ := hAsymm.exists_invertible_principal_submatrix rfl
    have hr_lt : A.rank < k + 1 := Nat.lt_succ_of_le hrank
    let r : Fin (k + 1) := ⟨A.rank, hr_lt⟩
    let B₁ : selfAdjoint.submodule ℝ (Matrix (Fin r.val) (Fin r.val) ℝ) :=
      ⟨A.submatrix ι ι, Matrix.isHermitian_iff_isSelfAdjoint.mp <|
        Matrix.isHermitian_iff_isSymm.mpr (hAsymm.submatrix ι)⟩
    let B₂ : Fin r.val → {j : Fin n // j ∉ Set.range ι} → ℝ :=
      fun a j ↦ A (ι a) j.val
    refine Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨⟨ι, hι_mono⟩,
      ⟨(B₁, B₂, ⟨w, hw⟩), hdet, ?_⟩⟩⟩
    refine Subtype.ext ?_
    change (chartMatrix ι hι_mono.injective B₁ B₂) - (w : Matrix (Fin n) (Fin n) ℝ) =
      (C : Matrix (Fin n) (Fin n) ℝ)
    have hcol : chartCol ι hι_mono.injective (B₁ : Matrix (Fin r.val) (Fin r.val) ℝ) B₂ =
        A.submatrix id ι :=
      chartCol_self ι hι_mono.injective hAsymm
    have htr : (A.submatrix id ι)ᵀ = A.submatrix ι id := by
      ext a j
      simp [hAsymm.apply]
    have hmat : chartMatrix ι hι_mono.injective B₁ B₂ = A := by
      rw [chartMatrix, hcol, htr, TauCeti.coe_symmetricInv]
      exact hrecon.symm
    rw [hmat]
    simp [A]
  refine measure_mono_null hcover ?_
  refine measure_iUnion_null fun r ↦ measure_iUnion_null fun ι ↦ ?_
  exact (differentiableOn_chartMap ι.val ι.property.injective
      W).addHaar_image_eq_zero_of_finrank_lt_finrank
    ν (finrank_chart_lt (Nat.lt_succ_iff.mp r.isLt) ι.val ι.property.injective W hW)

/-- **Volume nullity of low-rank symmetric matrices plus a low-dimensional subspace.** For any
`k : ℕ` and any subspace `W` of `selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)` with
`Module.finrank ℝ W < (n - k) * (n - k + 1) / 2`, the set `{C | ∃ w ∈ W, (C + w).rank ≤ k}`
has Frobenius `volume` zero. -/
theorem volume_symmRankLe_add_subspace_eq_zero {n : ℕ} (k : ℕ)
    (W : Submodule ℝ (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)))
    (hW : Module.finrank ℝ W < (n - k) * (n - k + 1) / 2) :
    volume
      {C : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) |
        ∃ w ∈ W, ((C : Matrix (Fin n) (Fin n) ℝ) + (w : Matrix (Fin n) (Fin n) ℝ)).rank ≤ k} =
      0 :=
  addHaar_symmRankLe_add_subspace_eq_zero volume k W hW

/-- For `k < n`, the real `n × n` symmetric matrices of rank at most `k` have Frobenius `volume`
zero. -/
theorem volume_symmRankLe_eq_zero {n k : ℕ} (hk : k < n) :
    volume
      {C : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) |
        (C : Matrix (Fin n) (Fin n) ℝ).rank ≤ k} = 0 := by
  have hW : Module.finrank ℝ
      (⊥ : Submodule ℝ (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ))) <
      (n - k) * (n - k + 1) / 2 := by
    rw [finrank_bot]
    have hnk : 1 ≤ n - k := Nat.sub_pos_of_lt hk
    have hmul : 2 ≤ (n - k) * (n - k + 1) := by nlinarith
    omega
  have h := volume_symmRankLe_add_subspace_eq_zero k ⊥ hW
  simpa using h

end MeasureZero

end Matrix

namespace TauCeti

/-! ### 3. `TauCeti.symmetricLebesgue` Specializations -/

/-- **Symmetric Lebesgue nullity of low-rank symmetric matrices plus a low-dimensional subspace.**
For any `k : ℕ` and any subspace `W` of `selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)` with
`Module.finrank ℝ W < (n - k) * (n - k + 1) / 2`, `{C | ∃ w ∈ W, (C + w).rank ≤ k}` has
`TauCeti.symmetricLebesgue n` measure zero. -/
theorem symmetricLebesgue_symmRankLe_add_subspace_eq_zero {n : ℕ} (k : ℕ)
    (W : Submodule ℝ (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)))
    (hW : Module.finrank ℝ W < (n - k) * (n - k + 1) / 2) :
    symmetricLebesgue n
      {C : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) |
        ∃ w ∈ W, ((C : Matrix (Fin n) (Fin n) ℝ) + (w : Matrix (Fin n) (Fin n) ℝ)).rank ≤ k} =
      0 :=
  Matrix.addHaar_symmRankLe_add_subspace_eq_zero (symmetricLebesgue n) k W hW

/-- For `k < n`, the real `n × n` symmetric matrices of rank at most `k` have
`TauCeti.symmetricLebesgue n` measure zero. -/
theorem symmetricLebesgue_symmRankLe_eq_zero {n k : ℕ} (hk : k < n) :
    symmetricLebesgue n
      {C : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) |
        (C : Matrix (Fin n) (Fin n) ℝ).rank ≤ k} = 0 := by
  have hW : Module.finrank ℝ
      (⊥ : Submodule ℝ (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ))) <
      (n - k) * (n - k + 1) / 2 := by
    rw [finrank_bot]
    have hnk : 1 ≤ n - k := Nat.sub_pos_of_lt hk
    have hmul : 2 ≤ (n - k) * (n - k + 1) := by nlinarith
    omega
  have h := symmetricLebesgue_symmRankLe_add_subspace_eq_zero k ⊥ hW
  simpa using h

end TauCeti

namespace Matrix

/-! ### 4. Nontrivial `n = 2` Positive and Sharpness Witnesses -/

section Witnesses

/-- **Positive `n = 2` witness**: the `2 × 2` real symmetric matrices of rank at most `1` have
Frobenius `volume` zero. -/
theorem volume_symmRankLe_fin_two_eq_zero :
    volume
      {C : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) |
        (C : Matrix (Fin 2) (Fin 2) ℝ).rank ≤ 1} = 0 :=
  volume_symmRankLe_eq_zero (by decide)

/-- **Sharpness `n = 2` witness (set identity)**: for `k = 1` and `W = ⊤` (where
`Module.finrank ℝ ⊤ = 3` violates `< (2 - 1) * (2 - 1 + 1) / 2 = 1`), every `2 × 2` symmetric
matrix lies in the rank-`≤ 1` locus shifted by `⊤`. -/
theorem setOf_exists_add_symmRankLe_top_fin_two_eq_univ :
    {C : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) |
      ∃ w ∈ (⊤ : Submodule ℝ (selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ))),
        ((C : Matrix (Fin 2) (Fin 2) ℝ) + (w : Matrix (Fin 2) (Fin 2) ℝ)).rank ≤ 1} =
      Set.univ := by
  ext C
  simp only [Set.mem_ofPred_eq, Submodule.mem_top, true_and, Set.mem_univ, iff_true]
  refine ⟨-C, ?_⟩
  simp

/-- **Sharpness `n = 2` witness (nonzero volume)**: for `k = 1` and `W = ⊤`, the set of
`2 × 2` symmetric matrices whose translate into `W` has rank at most `1` has nonzero Frobenius
`volume`. -/
theorem volume_symmRankLe_add_top_fin_two_ne_zero :
    volume
      {C : selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) |
        ∃ w ∈ (⊤ : Submodule ℝ (selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ))),
          ((C : Matrix (Fin 2) (Fin 2) ℝ) + (w : Matrix (Fin 2) (Fin 2) ℝ)).rank ≤ 1} ≠
      0 := by
  rw [setOf_exists_add_symmRankLe_top_fin_two_eq_univ]
  exact (isOpen_univ.measure_pos volume Set.univ_nonempty).ne'

end Witnesses

end Matrix
