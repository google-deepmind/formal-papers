/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.SpectralPartition.Basic

import PaperLib.Analysis.Matrix.SpectralPartition.IsotropicPartition
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Srivastava's Spectral Partition Theorem and Kadison–Singer Foundations

Constructive spectral partition base cases and sharpness obstructions together with Srivastava's
Loewner spectral partition theorem (derived under standard Lean axioms from the
Marcus–Spielman–Srivastava two-part Kadison–Singer discrepancy bound via eigenvector-basis
compression) and its coordinate quadratic-form, nonempty maximum-leverage, and resistor-network
edge-bipartition corollaries.

## Main declarations

* `Matrix.exists_partition_sumVecMulVec_eq_half_sum`,
  `Matrix.exists_partition_sumVecMulVec_of_one_hundredth_le`: zero-discrepancy bipartition for
  duplicated vector families on `ι ⊕ ι` and unconditional `(1 / 2 ± 5 * √α)` Loewner bipartition
  in the large-leverage regime `1 / 100 ≤ α`.
* `Matrix.sumVecMulVec_fin_one_unit_leverage`,
  `Matrix.not_exists_partition_sumVecMulVec_fin_one`: `1 × 1` unit-leverage witness and sharpness
  obstruction refuting any universal two-sided `(1 / 2 ± η)` Loewner bipartition for `η < 1 / 2`.
* `Matrix.srivastava_spectral_partition`: Srivastava's unnormalized Loewner spectral partition
  theorem controlled by leverage scores `v i ⬝ᵥ A⁺ *ᵥ v i ≤ α` (Marcus, Spielman, and
  Srivastava, *Ann. of Math.* 182 (2015), 327–350; Srivastava, *Asia Pacific Math. Newsletter* 3(4)
  (2013), 15–20), proved under standard Lean axioms.
* `Matrix.srivastava_spectral_partition_union`, `Matrix.srivastava_spectral_partition_quadForm`,
  `Matrix.srivastava_spectral_partition_maxLeverage`: `Finset`-union, scalar quadratic-form, and
  nonempty maximum-leverage specializations.
* `ElectricalNetwork.ResistorNetwork.exists_spectral_bipartition`,
  `ElectricalNetwork.ResistorNetwork.exists_spectral_bipartition_resistance_bounds`: spectral edge
  bipartition of finite undirected resistor networks controlled by Foster leverage scores
  `c_e * R_eff(N; e) ≤ α`, together with Laplacian kernel preservation and two-sided Moore–Penrose
  effective-resistance bounds when `0 ≤ α < 1 / 100`.

## References

* Phevos Paschalidis, Ashley Zhuang, *Linear-Sized Spectral Sparsifiers and the Kadison-Singer
  Problem*, arXiv:2308.12483 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped MatrixOrder

namespace Matrix

private lemma dotProduct_mulVec_le_of_le {d : Type*} [Fintype d] {A B : Matrix d d ℝ}
    (hle : A ≤ B) (x : d → ℝ) :
    x ⬝ᵥ A *ᵥ x ≤ x ⬝ᵥ B *ᵥ x := by
  have hq := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg x
  simpa only [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg] using hq

/-! ### 1. Spectral Partition Regimes (under standard Lean axioms) -/

section StandardLeanAxiomsFoundations

/-- **Exact `(1 / 2)` spectral bipartition for duplicated vector families.** Given any finite index
type `ι` and family `v : ι → d → ℝ`, the duplicated family `Sum.elim v v` on `ι ⊕ ι` admits a
disjoint partition into `T₁` and `T₂` each achieving exact equality `(1 / 2) • sumVecMulVec`
without requiring decidable equality on `ι` or `d`. -/
theorem exists_partition_sumVecMulVec_eq_half_sum {ι d : Type*} [Fintype ι] (v : ι → d → ℝ) :
    ∃ T₁ T₂ : Finset (ι ⊕ ι), Disjoint T₁ T₂ ∧ (∀ k : ι ⊕ ι, k ∈ T₁ ∨ k ∈ T₂) ∧
      finsetSumVecMulVec T₁ (Sum.elim v v) = (1 / 2 : ℝ) • sumVecMulVec (Sum.elim v v) ∧
      finsetSumVecMulVec T₂ (Sum.elim v v) = (1 / 2 : ℝ) • sumVecMulVec (Sum.elim v v) := by
  let T₁ : Finset (ι ⊕ ι) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  let T₂ : Finset (ι ⊕ ι) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hT₁ : finsetSumVecMulVec T₁ (Sum.elim v v) = sumVecMulVec v := by
    rw [finsetSumVecMulVec_def, sumVecMulVec_def, Finset.sum_map]
    rfl
  have hT₂ : finsetSumVecMulVec T₂ (Sum.elim v v) = sumVecMulVec v := by
    rw [finsetSumVecMulVec_def, sumVecMulVec_def, Finset.sum_map]
    rfl
  have hsum : sumVecMulVec (Sum.elim v v) = (2 : ℝ) • sumVecMulVec v := by
    rw [sumVecMulVec_def, Fintype.sum_sum_type, sumVecMulVec_def]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [two_smul]
  have hhalf : (1 / 2 : ℝ) • sumVecMulVec (Sum.elim v v) = sumVecMulVec v := by
    rw [hsum, smul_smul]
    norm_num
  refine ⟨T₁, T₂, Finset.disjoint_left.mpr ?_, ?_, hT₁.trans hhalf.symm, hT₂.trans hhalf.symm⟩
  · intro k hk₁ hk₂
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hk₁
    obtain ⟨j, -, hj⟩ := Finset.mem_map.mp hk₂
    exact nomatch hj
  · rintro (i | i)
    · exact Or.inl (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    · exact Or.inr (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)

/-- **Unconditional spectral bipartition in the large-leverage regime `1 / 100 ≤ α`.** Whenever
`1 / 100 ≤ α`, we have `1 / 2 ≤ 5 * √α`, so the trivial partition `T₁ = Finset.univ`, `T₂ = ∅`
satisfies the two-sided `(1 / 2 ± 5 * √α)` Loewner bounds unconditionally for any finite family
`v : ι → d → ℝ`. -/
theorem exists_partition_sumVecMulVec_of_one_hundredth_le {ι d : Type*} [Fintype ι]
    (v : ι → d → ℝ) {α : ℝ} (hα : 1 / 100 ≤ α) :
    ∃ T₁ T₂ : Finset ι, Disjoint T₁ T₂ ∧ (∀ i : ι, i ∈ T₁ ∨ i ∈ T₂) ∧
      ((1 / 2 - 5 * Real.sqrt α) • sumVecMulVec v ≤ finsetSumVecMulVec T₁ v ∧
        finsetSumVecMulVec T₁ v ≤ (1 / 2 + 5 * Real.sqrt α) • sumVecMulVec v) ∧
      ((1 / 2 - 5 * Real.sqrt α) • sumVecMulVec v ≤ finsetSumVecMulVec T₂ v ∧
        finsetSumVecMulVec T₂ v ≤ (1 / 2 + 5 * Real.sqrt α) • sumVecMulVec v) := by
  have hsqrt : (1 / 10 : ℝ) ≤ Real.sqrt α :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hA : (sumVecMulVec v).PosSemidef := posSemidef_sumVecMulVec v
  have hlo0 : (1 / 2 - 5 * Real.sqrt α) • sumVecMulVec v ≤ 0 := by
    rw [Matrix.le_iff, zero_sub, ← neg_smul]
    exact hA.smul (by linarith)
  have h0A : (0 : Matrix d d ℝ) ≤ sumVecMulVec v := hA.nonneg
  have hAhi : sumVecMulVec v ≤ (1 / 2 + 5 * Real.sqrt α) • sumVecMulVec v := by
    rw [Matrix.le_iff]
    have hsub : (1 / 2 + 5 * Real.sqrt α) • sumVecMulVec v - sumVecMulVec v =
        (1 / 2 + 5 * Real.sqrt α - 1) • sumVecMulVec v := by
      rw [sub_smul, one_smul]
    rw [hsub]
    exact hA.smul (by linarith)
  refine ⟨Finset.univ, ∅, Finset.disjoint_empty_right _, fun i ↦ Or.inl (Finset.mem_univ i),
    ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [finsetSumVecMulVec_univ]
    exact hlo0.trans h0A
  · rw [finsetSumVecMulVec_univ]
    exact hAhi
  · rw [finsetSumVecMulVec_empty]
    exact hlo0
  · rw [finsetSumVecMulVec_empty]
    exact h0A.trans hAhi

end StandardLeanAxiomsFoundations

/-! ### 2. One-Dimensional Sharpness Obstruction (under standard Lean axioms) -/

section StandardLeanAxiomsSharpness

/-- **One-dimensional unit-leverage identity.** For the singleton unit vector family
`u : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1`, the outer-product sum `sumVecMulVec u` equals the `1 × 1`
identity matrix and has leverage score `u 0 ⬝ᵥ (sumVecMulVec u)⁺ *ᵥ u 0 = 1`. -/
theorem sumVecMulVec_fin_one_unit_leverage :
    let u : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    sumVecMulVec u = (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      u 0 ⬝ᵥ (sumVecMulVec u).hermitianPseudoInverse *ᵥ u 0 = 1 := by
  dsimp only
  set u : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  have hu : sumVecMulVec u = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, sumVecMulVec_apply]
    simp [u]
  refine ⟨hu, ?_⟩
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).hermitianPseudoInverse = 1 := by
    rw [hermitianPseudoInverse_of_posDef PosDef.one, inv_one]
  rw [hu, h1, one_mulVec]
  simp [dotProduct]

/-- **One-dimensional sharpness obstruction at leverage `α = 1`.** For every `η < 1 / 2`, the
singleton unit vector family `u : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1` admits no disjoint partition
`T₁, T₂` of `Fin 1` whose partial sums both lie in the Loewner interval
`[(1 / 2 - η) • sumVecMulVec u, (1 / 2 + η) • sumVecMulVec u]`. -/
theorem not_exists_partition_sumVecMulVec_fin_one {η : ℝ} (hη : η < 1 / 2) :
    let u : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    ¬ ∃ T₁ T₂ : Finset (Fin 1), Disjoint T₁ T₂ ∧ (∀ i : Fin 1, i ∈ T₁ ∨ i ∈ T₂) ∧
      ((1 / 2 - η) • sumVecMulVec u ≤ finsetSumVecMulVec T₁ u ∧
        finsetSumVecMulVec T₁ u ≤ (1 / 2 + η) • sumVecMulVec u) ∧
      ((1 / 2 - η) • sumVecMulVec u ≤ finsetSumVecMulVec T₂ u ∧
        finsetSumVecMulVec T₂ u ≤ (1 / 2 + η) • sumVecMulVec u) := by
  dsimp only
  set u : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  rintro ⟨T₁, T₂, hdisj, hrest⟩
  have hu : sumVecMulVec u = (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    sumVecMulVec_fin_one_unit_leverage.1
  let e : Fin 1 → ℝ := fun _ ↦ 1
  have hempty_contra {T : Finset (Fin 1)} (h0 : (0 : Fin 1) ∉ T)
      (hlo : (1 / 2 - η) • sumVecMulVec u ≤ finsetSumVecMulVec T u) : False := by
    have hTe : T = ∅ := by
      ext i
      rw [Subsingleton.elim i 0]
      simp [h0]
    have hq := dotProduct_mulVec_le_of_le hlo e
    rw [hu, hTe, finsetSumVecMulVec_empty, smul_mulVec, one_mulVec, zero_mulVec,
      dotProduct_smul, dotProduct_zero, smul_eq_mul] at hq
    have he1 : e ⬝ᵥ e = 1 := by simp [e, dotProduct]
    rw [he1, mul_one] at hq
    linarith
  by_cases h0 : (0 : Fin 1) ∈ T₁
  · exact hempty_contra (Finset.disjoint_left.mp hdisj h0) hrest.2.2.1
  · exact hempty_contra h0 hrest.2.1.1

end StandardLeanAxiomsSharpness

/-! ### 3. Srivastava's Spectral Partition Theorem and Matrix Corollaries -/

section KadisonSingerPartition

/-- **Srivastava's spectral partition theorem** (Marcus, Spielman, and Srivastava, 2015;
Srivastava, 2013). Let `v : ι → d → ℝ` be a finite family of vectors in `ℝ^d` with outer-product
sum `A = sumVecMulVec v`, and suppose `0 ≤ α` bounds every leverage score
`v i ⬝ᵥ A⁺ *ᵥ v i ≤ α`. Then `ι` admits a disjoint bipartition into `T₁` and `T₂` such that both
partial outer-product sums `finsetSumVecMulVec T_j v` satisfy the two-sided Loewner sandwich
`(1 / 2 - 5 * √α) • A ≤ finsetSumVecMulVec T_j v ≤ (1 / 2 + 5 * √α) • A`. -/
theorem srivastava_spectral_partition
    {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]
    (v : ι → d → ℝ) {α : ℝ} (hα : 0 ≤ α)
    (hlev : ∀ i : ι,
      v i ⬝ᵥ (sumVecMulVec v).hermitianPseudoInverse *ᵥ v i ≤ α) :
    ∃ T₁ T₂ : Finset ι, Disjoint T₁ T₂ ∧ (∀ i : ι, i ∈ T₁ ∨ i ∈ T₂) ∧
      ((1 / 2 - 5 * Real.sqrt α) • sumVecMulVec v ≤ finsetSumVecMulVec T₁ v ∧
        finsetSumVecMulVec T₁ v ≤ (1 / 2 + 5 * Real.sqrt α) • sumVecMulVec v) ∧
      ((1 / 2 - 5 * Real.sqrt α) • sumVecMulVec v ≤ finsetSumVecMulVec T₂ v ∧
        finsetSumVecMulVec T₂ v ≤ (1 / 2 + 5 * Real.sqrt α) • sumVecMulVec v) := by
  classical
  by_cases hα_large : 1 / 100 ≤ α
  · exact exists_partition_sumVecMulVec_of_one_hundredth_le v hα_large
  have hα_lt : α < 1 / 100 := lt_of_not_ge hα_large
  set A : Matrix d d ℝ := sumVecMulVec v
  have hA_psd : A.PosSemidef := posSemidef_sumVecMulVec v
  have hA : A.IsHermitian := hA_psd.isHermitian
  set U : Matrix d d ℝ := (hA.eigenvectorUnitary : Matrix d d ℝ)
  set lam : d → ℝ := hA.eigenvalues
  have hUU : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hUU' : Uᴴ * U = 1 := by
    simpa [U, star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hvecMul_U (z : d → ℝ) : z ᵥ* U = Uᴴ *ᵥ z := by
    ext j
    simp only [vecMul, mulVec, dotProduct, conjTranspose_apply, star_trivial]
    exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
  have hspec : A = U * diagonal lam * Uᴴ := by
    have h0 := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] at h0
    simpa only [U, lam, RCLike.ofReal_real_eq_id, Function.comp_def, id_eq] using h0
  have hlam_nn (j : d) : 0 ≤ lam j := hA_psd.eigenvalues_nonneg j
  let D : Matrix d d ℝ := U * diagonal (fun j ↦ (lam j)⁻¹) * Uᴴ
  have hmul_diag (f g : d → ℝ) :
      (U * diagonal f * Uᴴ) * (U * diagonal g * Uᴴ) = U * diagonal (fun j ↦ f j * g j) * Uᴴ := by
    calc (U * diagonal f * Uᴴ) * (U * diagonal g * Uᴴ)
        = U * diagonal f * (Uᴴ * U) * diagonal g * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (diagonal f * diagonal g) * Uᴴ := by
          rw [hUU', Matrix.mul_one, Matrix.mul_assoc U (diagonal f) (diagonal g)]
      _ = U * diagonal (fun j ↦ f j * g j) * Uᴴ := by rw [diagonal_mul_diagonal]
  have hconj_herm (s : d → ℝ) : (U * diagonal s * Uᴴ).IsHermitian := by
    have hdiag_h : (diagonal s)ᴴ = diagonal s := by
      ext i j
      by_cases h : i = j <;> simp [h, eq_comm]
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hdiag_h]
    simp only [Matrix.mul_assoc]
  have hpinv : A.hermitianPseudoInverse = D := by
    symm
    refine eq_hermitianPseudoInverse_of_penrose hA ?_ ?_ ?_ ?_
    · rw [hspec]
      dsimp [D]
      rw [hmul_diag, hmul_diag]
      congr 2
      exact congrArg diagonal (funext fun j ↦ mul_inv_mul_cancel (lam j))
    · rw [hspec]
      dsimp [D]
      rw [hmul_diag, hmul_diag]
      congr 2
      exact congrArg diagonal (funext fun j ↦ by
        simpa only [inv_inv] using mul_inv_mul_cancel (lam j)⁻¹)
    · rw [hspec]
      dsimp [D]
      rw [hmul_diag]
      exact hconj_herm _
    · rw [hspec]
      dsimp [D]
      rw [hmul_diag]
      exact hconj_herm _
  let y : ι → d → ℝ := fun i ↦ Uᴴ *ᵥ v i
  have hU_vec (i : ι) :
      Matrix.vecMulVec (y i) (y i) = Uᴴ * Matrix.vecMulVec (v i) (v i) * U := by
    ext a b
    simp only [y, Matrix.vecMulVec_apply, Matrix.mul_apply, conjTranspose_apply, star_trivial,
      mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  have hy_sum : sumVecMulVec y = diagonal lam := by
    calc sumVecMulVec y
        = ∑ i : ι, Uᴴ * Matrix.vecMulVec (v i) (v i) * U := by
            rw [sumVecMulVec_def]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simpa only [star_trivial] using hU_vec i
      _ = Uᴴ * A * U := by
            rw [← Matrix.sum_mul, ← Matrix.mul_sum]
            simp only [A, sumVecMulVec_def, star_trivial]
      _ = Uᴴ * (U * diagonal lam * Uᴴ) * U := by rw [hspec]
      _ = (Uᴴ * U) * diagonal lam * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = diagonal lam := by rw [hUU', Matrix.one_mul, Matrix.mul_one]
  have hy_zero {j : d} (hj : ¬ 0 < lam j) (i : ι) : y i j = 0 := by
    have hlam0 : lam j = 0 := le_antisymm (not_lt.mp hj) (hlam_nn j)
    have hsum0 : ∑ r : ι, (y r j) ^ 2 = 0 := by
      have hjj := congrFun₂ hy_sum j j
      simpa only [sumVecMulVec_apply, star_trivial, diagonal_apply_eq, ← sq, hlam0] using hjj
    have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ sq_nonneg (y r j)).mp hsum0 i
      (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hsq0
  let k := {j : d // 0 < lam j}
  let u : ι → k → ℝ := fun i j ↦ (Real.sqrt (lam j.val))⁻¹ * y i j.val
  have hiso_u : sumVecMulVec u = (1 : Matrix k k ℝ) := by
    ext a b
    rw [sumVecMulVec_apply]
    have hsum_y : ∑ i : ι, y i a.val * y i b.val = diagonal lam a.val b.val := by
      have hab := congrFun₂ hy_sum a.val b.val
      simpa only [sumVecMulVec_apply, star_trivial] using hab
    calc ∑ i : ι, u i a * star (u i b)
        = (Real.sqrt (lam a.val))⁻¹ * (Real.sqrt
            (lam b.val))⁻¹ * ∑ i : ι, y i a.val * y i b.val := by
            simp only [u, star_trivial, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
      _ = (Real.sqrt (lam a.val))⁻¹ * (Real.sqrt (lam b.val))⁻¹ * diagonal lam a.val b.val := by
            rw [hsum_y]
      _ = (1 : Matrix k k ℝ) a b := by
            by_cases hab : a = b
            · subst hab
              have ha_pos : 0 < lam a.val := a.property
              calc (Real.sqrt (lam a.val))⁻¹ * (Real.sqrt (lam a.val))⁻¹ * diagonal lam a.val a.val
                  = ((Real.sqrt (lam a.val))⁻¹ * (Real.sqrt (lam a.val))⁻¹) * lam a.val := by
                      rw [diagonal_apply_eq]
                _ = (lam a.val)⁻¹ * lam a.val := by rw [← mul_inv, Real.mul_self_sqrt ha_pos.le]
                _ = (1 : Matrix k k ℝ) a a := by
                    rw [inv_mul_cancel₀ ha_pos.ne', Matrix.one_apply_eq]
            · have hne : a.val ≠ b.val := fun h ↦ hab (Subtype.ext h)
              rw [diagonal_apply_ne _ hne, mul_zero, Matrix.one_apply_ne hab]
  have hy_dot_x (i : ι) (x : d → ℝ) : v i ⬝ᵥ x = y i ⬝ᵥ (Uᴴ *ᵥ x) := by
    calc v i ⬝ᵥ x
        = v i ⬝ᵥ (U * Uᴴ) *ᵥ x := by rw [hUU, one_mulVec]
      _ = v i ⬝ᵥ U *ᵥ (Uᴴ *ᵥ x) := by rw [mulVec_mulVec]
      _ = (Uᴴ *ᵥ v i) ⬝ᵥ (Uᴴ *ᵥ x) := by rw [dotProduct_mulVec, hvecMul_U]
  have hnorm_u (i : ι) : u i ⬝ᵥ u i ≤ α := by
    have hquad_D : v i ⬝ᵥ D *ᵥ v i = ∑ j : d, (lam j)⁻¹ * (y i j) ^ 2 := by
      have h1 : v i ⬝ᵥ D *ᵥ v i = y i ⬝ᵥ (diagonal (fun j ↦ (lam j)⁻¹) *ᵥ y i) := by
        calc v i ⬝ᵥ (U * diagonal (fun j ↦ (lam j)⁻¹) * Uᴴ) *ᵥ v i
            = v i ⬝ᵥ (U *ᵥ (diagonal (fun j ↦ (lam j)⁻¹) *ᵥ y i)) := by
                simp only [y, Matrix.mul_assoc, ← mulVec_mulVec]
          _ = (Uᴴ *ᵥ v i) ⬝ᵥ (diagonal (fun j ↦ (lam j)⁻¹) *ᵥ y i) := by
                rw [dotProduct_mulVec, hvecMul_U]
      rw [h1]
      simp only [dotProduct, mulVec_diagonal]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hsplit_k :
        ∑ j : d, (lam j)⁻¹ * (y i j) ^ 2 = ∑ j : k, (lam j.val)⁻¹ * (y i j.val) ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : d ↦ 0 < lam j)]
      have hzero : ∑ j ∈ Finset.univ.filter (fun j : d ↦ ¬ 0 < lam j),
          (lam j)⁻¹ * (y i j) ^ 2 = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [hy_zero (Finset.mem_filter.mp hj).2 i]
          simp
      rw [hzero, add_zero]
      exact Finset.sum_subtype (Finset.univ.filter fun j : d ↦ 0 < lam j)
        (fun j ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ j)))
        (fun j ↦ (lam j)⁻¹ * (y i j) ^ 2)
    have hu_eq : u i ⬝ᵥ u i = ∑ j : k, (lam j.val)⁻¹ * (y i j.val) ^ 2 := by
      simp only [dotProduct, u]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      calc ((Real.sqrt (lam j.val))⁻¹ * y i j.val) * ((Real.sqrt (lam j.val))⁻¹ * y i j.val)
          = ((Real.sqrt (lam j.val))⁻¹ * (Real.sqrt (lam j.val))⁻¹) * (y i j.val) ^ 2 := by ring
        _ = (lam j.val)⁻¹ * (y i j.val) ^ 2 := by
            rw [← mul_inv, Real.mul_self_sqrt j.property.le]
    rw [hu_eq, ← hsplit_k, ← hquad_D, ← hpinv]
    exact hlev i
  obtain ⟨T₁, T₂, hdisj, hcov, hb₁_u, hb₂_u⟩ :=
    exists_bipartition_sumVecMulVec_le_of_isotropic u hiso_u hα hnorm_u
  have hconst_le : (1 / Real.sqrt 2 + Real.sqrt α) ^ 2 ≤ 1 / 2 + 5 * Real.sqrt α := by
    have hsq2_pos : 0 < Real.sqrt 2 := by positivity
    have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq2_lt : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hsqa_lt : Real.sqrt α < 1 / 10 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
    have hsqa_nn : 0 ≤ Real.sqrt α := Real.sqrt_nonneg α
    have hrecip : 2 / Real.sqrt 2 = Real.sqrt 2 := by
      rw [div_eq_iff hsq2_pos.ne', ← sq, hsq2_sq]
    have hexp : (1 / Real.sqrt 2 + Real.sqrt α) ^ 2 =
        1 / 2 + (Real.sqrt 2 + Real.sqrt α) * Real.sqrt α := by
      calc (1 / Real.sqrt 2 + Real.sqrt α) ^ 2
          = (1 / Real.sqrt 2) ^ 2 + (2 / Real.sqrt 2 + Real.sqrt α) * Real.sqrt α := by ring
        _ = 1 / 2 + (Real.sqrt 2 + Real.sqrt α) * Real.sqrt α := by
            rw [div_pow, one_pow, hsq2_sq, hrecip]
    rw [hexp]
    have hlin : Real.sqrt 2 + Real.sqrt α ≤ 5 := by linarith
    linarith [mul_le_mul_of_nonneg_right hlin hsqa_nn]
  have hconst_nn : 0 ≤ 1 / 2 + 5 * Real.sqrt α := by positivity
  have hlift (T : Finset ι)
      (hT : finsetSumVecMulVec T u ≤ (1 / Real.sqrt 2 + Real.sqrt α) ^ 2 • (1 : Matrix k k ℝ)) :
      finsetSumVecMulVec T v ≤ (1 / 2 + 5 * Real.sqrt α) • A := by
    rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
    refine ⟨(hA_psd.smul hconst_nn).isHermitian.sub (posSemidef_finsetSumVecMulVec T v).isHermitian,
      fun x ↦ ?_⟩
    simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul,
      sub_nonneg]
    let w : d → ℝ := Uᴴ *ᵥ x
    let wk : k → ℝ := fun j ↦ Real.sqrt (lam j.val) * w j.val
    have hvi_x (i : ι) : v i ⬝ᵥ x = u i ⬝ᵥ wk := by
      rw [hy_dot_x i x]
      change y i ⬝ᵥ w = u i ⬝ᵥ wk
      simp only [dotProduct]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : d ↦ 0 < lam j)]
      have hzero : ∑ j ∈ Finset.univ.filter (fun j : d ↦ ¬ 0 < lam j), y i j * w j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [hy_zero (Finset.mem_filter.mp hj).2 i, zero_mul]
      rw [hzero, add_zero, Finset.sum_subtype (Finset.univ.filter fun j : d ↦ 0 < lam j)
        (fun j ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ j)))
        (fun j ↦ y i j * w j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsq_ne : Real.sqrt (lam j.val) ≠ 0 := (Real.sqrt_pos.mpr j.property).ne'
      dsimp [u, wk]
      field_simp [hsq_ne]
    have hlhs : x ⬝ᵥ finsetSumVecMulVec T v *ᵥ x = wk ⬝ᵥ finsetSumVecMulVec T u *ᵥ wk := by
      rw [dotProduct_finsetSumVecMulVec_mulVec, dotProduct_finsetSumVecMulVec_mulVec]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hvi_x i]
    have hwk_bound : wk ⬝ᵥ finsetSumVecMulVec T u *ᵥ wk ≤
        (1 / 2 + 5 * Real.sqrt α) * (wk ⬝ᵥ wk) := by
      have hq := dotProduct_mulVec_le_of_le hT wk
      rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at hq
      exact hq.trans (mul_le_mul_of_nonneg_right hconst_le (dotProduct_self_star_nonneg wk))
    have hwk_norm : wk ⬝ᵥ wk ≤ x ⬝ᵥ A *ᵥ x := by
      have hsub : wk ⬝ᵥ wk = ∑ j : k, lam j.val * (w j.val) ^ 2 := by
        simp only [dotProduct, wk]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        calc (Real.sqrt (lam j.val) * w j.val) * (Real.sqrt (lam j.val) * w j.val)
            = (Real.sqrt (lam j.val) * Real.sqrt (lam j.val)) * (w j.val) ^ 2 := by ring
          _ = lam j.val * (w j.val) ^ 2 := by rw [Real.mul_self_sqrt j.property.le]
      have hle_sum : ∑ j : k, lam j.val * (w j.val) ^ 2 ≤ ∑ j : d, lam j * (w j) ^ 2 := by
        rw [← Finset.sum_subtype (Finset.univ.filter fun j : d ↦ 0 < lam j)
          (fun j ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ j)))
          (fun j ↦ lam j * (w j) ^ 2)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ ↦
          mul_nonneg (hlam_nn j) (sq_nonneg (w j))
      have hquad_A : ∑ j : d, lam j * (w j) ^ 2 = x ⬝ᵥ A *ᵥ x := by
        have h1 : x ⬝ᵥ A *ᵥ x = w ⬝ᵥ (diagonal lam *ᵥ w) := by
          calc x ⬝ᵥ A *ᵥ x
              = x ⬝ᵥ (U * diagonal lam * Uᴴ) *ᵥ x := by rw [hspec]
            _ = x ⬝ᵥ (U *ᵥ (diagonal lam *ᵥ w)) := by
                simp only [w, Matrix.mul_assoc, ← mulVec_mulVec]
            _ = (x ᵥ* U) ⬝ᵥ (diagonal lam *ᵥ w) := dotProduct_mulVec _ _ _
            _ = w ⬝ᵥ (diagonal lam *ᵥ w) := by rw [hvecMul_U]
        rw [h1]
        simp only [dotProduct, mulVec_diagonal]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      exact hsub ▸ hle_sum.trans_eq hquad_A
    calc x ⬝ᵥ finsetSumVecMulVec T v *ᵥ x
        = wk ⬝ᵥ finsetSumVecMulVec T u *ᵥ wk := hlhs
      _ ≤ (1 / 2 + 5 * Real.sqrt α) * (wk ⬝ᵥ wk) := hwk_bound
      _ ≤ (1 / 2 + 5 * Real.sqrt α) * (x ⬝ᵥ A *ᵥ x) :=
          mul_le_mul_of_nonneg_left hwk_norm hconst_nn
  have h1hi : finsetSumVecMulVec T₁ v ≤ (1 / 2 + 5 * Real.sqrt α) • A := hlift T₁ hb₁_u
  have h2hi : finsetSumVecMulVec T₂ v ≤ (1 / 2 + 5 * Real.sqrt α) • A := hlift T₂ hb₂_u
  have hT₂_eq : T₂ = Finset.univ \ T₁ := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact ⟨fun hi2 hi1 ↦ Finset.disjoint_left.mp hdisj hi1 hi2,
      fun hi1 ↦ (hcov i).resolve_left hi1⟩
  have hsum12 : finsetSumVecMulVec T₁ v + finsetSumVecMulVec T₂ v = A := by
    rw [hT₂_eq, finsetSumVecMulVec_add_sdiff (Finset.subset_univ T₁) v, finsetSumVecMulVec_univ]
  have hlo_of_hi {S T : Matrix d d ℝ} (hsum : S + T = A)
      (hT : T ≤ (1 / 2 + 5 * Real.sqrt α) • A) :
      (1 / 2 - 5 * Real.sqrt α) • A ≤ S := by
    rw [Matrix.le_iff] at hT ⊢
    have hdiff : S - (1 / 2 - 5 * Real.sqrt α) • A = (1 / 2 + 5 * Real.sqrt α) • A - T := by
      have hS : S = A - T := eq_sub_of_add_eq hsum
      calc S - (1 / 2 - 5 * Real.sqrt α) • A
          = (A - T) - (1 / 2 - 5 * Real.sqrt α) • A := by rw [hS]
        _ = (A - (1 / 2 - 5 * Real.sqrt α) • A) - T := sub_right_comm _ _ _
        _ = ((1 : ℝ) • A - (1 / 2 - 5 * Real.sqrt α) • A) - T := by rw [one_smul]
        _ = (1 / 2 + 5 * Real.sqrt α) • A - T := by
            rw [← sub_smul, show (1 : ℝ) - (1 / 2 - 5 * Real.sqrt α) = 1 / 2 + 5 * Real.sqrt α by
              ring]
    rwa [hdiff]
  refine ⟨T₁, T₂, hdisj, hcov, ⟨hlo_of_hi hsum12 h2hi, h1hi⟩,
    ⟨hlo_of_hi (add_comm _ _ |>.trans hsum12) h1hi, h2hi⟩⟩

/-- `Finset`-union formulation of `Matrix.srivastava_spectral_partition` under `[DecidableEq ι]`,
expressing the exhaustive bipartition as `Disjoint T₁ T₂ ∧ T₁ ∪ T₂ = Finset.univ`. -/
theorem srivastava_spectral_partition_union
    {ι d : Type*} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]
    (v : ι → d → ℝ) {α : ℝ} (hα : 0 ≤ α)
    (hlev : ∀ i : ι,
      v i ⬝ᵥ (sumVecMulVec v).hermitianPseudoInverse *ᵥ v i ≤ α) :
    ∃ T₁ T₂ : Finset ι, Disjoint T₁ T₂ ∧ T₁ ∪ T₂ = Finset.univ ∧
      ((1 / 2 - 5 * Real.sqrt α) • sumVecMulVec v ≤ finsetSumVecMulVec T₁ v ∧
        finsetSumVecMulVec T₁ v ≤ (1 / 2 + 5 * Real.sqrt α) • sumVecMulVec v) ∧
      ((1 / 2 - 5 * Real.sqrt α) • sumVecMulVec v ≤ finsetSumVecMulVec T₂ v ∧
        finsetSumVecMulVec T₂ v ≤ (1 / 2 + 5 * Real.sqrt α) • sumVecMulVec v) := by
  obtain ⟨T₁, T₂, hdisj, hcov, hb₁, hb₂⟩ := srivastava_spectral_partition v hα hlev
  refine ⟨T₁, T₂, hdisj, ?_, hb₁, hb₂⟩
  ext i
  simp only [Finset.mem_union, Finset.mem_univ, iff_true]
  exact hcov i

/-- Scalar quadratic-form formulation of `Matrix.srivastava_spectral_partition`: for every
`x : d → ℝ`, both partial sums `∑ i ∈ T_j, (v i ⬝ᵥ x) ^ 2` are sandwiched between
`(1 / 2 - 5 * √α) * (x ⬝ᵥ sumVecMulVec v *ᵥ x)` and
`(1 / 2 + 5 * √α) * (x ⬝ᵥ sumVecMulVec v *ᵥ x)`. -/
theorem srivastava_spectral_partition_quadForm
    {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]
    (v : ι → d → ℝ) {α : ℝ} (hα : 0 ≤ α)
    (hlev : ∀ i : ι,
      v i ⬝ᵥ (sumVecMulVec v).hermitianPseudoInverse *ᵥ v i ≤ α) :
    ∃ T₁ T₂ : Finset ι, Disjoint T₁ T₂ ∧ (∀ i : ι, i ∈ T₁ ∨ i ∈ T₂) ∧
      (∀ x : d → ℝ,
        ((1 / 2 - 5 * Real.sqrt α) * (x ⬝ᵥ sumVecMulVec v *ᵥ x) ≤ ∑ i ∈ T₁, (v i ⬝ᵥ x) ^ 2 ∧
          ∑ i ∈ T₁, (v i ⬝ᵥ x) ^ 2 ≤ (1 / 2 + 5 * Real.sqrt α) * (x ⬝ᵥ sumVecMulVec v *ᵥ x)) ∧
        ((1 / 2 - 5 * Real.sqrt α) * (x ⬝ᵥ sumVecMulVec v *ᵥ x) ≤ ∑ i ∈ T₂, (v i ⬝ᵥ x) ^ 2 ∧
          ∑ i ∈ T₂, (v i ⬝ᵥ x) ^ 2 ≤ (1 / 2 + 5 * Real.sqrt α) * (x ⬝ᵥ sumVecMulVec v *ᵥ x))) := by
  obtain ⟨T₁, T₂, hdisj, hcov, ⟨h1lo, h1hi⟩, ⟨h2lo, h2hi⟩⟩ :=
    srivastava_spectral_partition v hα hlev
  have hquad {T : Finset ι}
      (hlo : (1 / 2 - 5 * Real.sqrt α) • sumVecMulVec v ≤ finsetSumVecMulVec T v)
      (hhi : finsetSumVecMulVec T v ≤ (1 / 2 + 5 * Real.sqrt α) • sumVecMulVec v)
      (x : d → ℝ) :
      (1 / 2 - 5 * Real.sqrt α) * (x ⬝ᵥ sumVecMulVec v *ᵥ x) ≤ ∑ i ∈ T, (v i ⬝ᵥ x) ^ 2 ∧
        ∑ i ∈ T, (v i ⬝ᵥ x) ^ 2 ≤ (1 / 2 + 5 * Real.sqrt α) * (x ⬝ᵥ sumVecMulVec v *ᵥ x) := by
    refine ⟨?_, ?_⟩
    · simpa only [smul_mulVec, dotProduct_smul, smul_eq_mul,
        dotProduct_finsetSumVecMulVec_mulVec] using dotProduct_mulVec_le_of_le hlo x
    · simpa only [smul_mulVec, dotProduct_smul, smul_eq_mul,
        dotProduct_finsetSumVecMulVec_mulVec] using dotProduct_mulVec_le_of_le hhi x
  exact ⟨T₁, T₂, hdisj, hcov, fun x ↦ ⟨hquad h1lo h1hi x, hquad h2lo h2hi x⟩⟩

/-- Nonempty maximum-leverage specialization of `Matrix.srivastava_spectral_partition`: for a
nonempty finite index type `ι`, the maximum leverage score `α = max_i v i ⬝ᵥ A⁺ *ᵥ v i` lies in
`[0, 1]` and controls a two-sided `(1 / 2 ± 5 * √α)` Loewner bipartition of `v`. -/
theorem srivastava_spectral_partition_maxLeverage
    {ι d : Type*} [Fintype ι] [Nonempty ι] [Fintype d] [DecidableEq d]
    (v : ι → d → ℝ) :
    let α := Finset.univ.sup' Finset.univ_nonempty
      (fun i ↦ v i ⬝ᵥ (sumVecMulVec v).hermitianPseudoInverse *ᵥ v i)
    0 ≤ α ∧ α ≤ 1 ∧
      ∃ T₁ T₂ : Finset ι, Disjoint T₁ T₂ ∧ (∀ i : ι, i ∈ T₁ ∨ i ∈ T₂) ∧
        ((1 / 2 - 5 * Real.sqrt α) • sumVecMulVec v ≤ finsetSumVecMulVec T₁ v ∧
          finsetSumVecMulVec T₁ v ≤ (1 / 2 + 5 * Real.sqrt α) • sumVecMulVec v) ∧
        ((1 / 2 - 5 * Real.sqrt α) • sumVecMulVec v ≤ finsetSumVecMulVec T₂ v ∧
          finsetSumVecMulVec T₂ v ≤ (1 / 2 + 5 * Real.sqrt α) • sumVecMulVec v) := by
  dsimp only
  set α := Finset.univ.sup' Finset.univ_nonempty
    (fun i ↦ v i ⬝ᵥ (sumVecMulVec v).hermitianPseudoInverse *ᵥ v i)
  have hv_le (i : ι) : Matrix.vecMulVec (v i) (v i) ≤ sumVecMulVec v := by
    simpa only [star_trivial] using vecMulVec_le_sumVecMulVec i v
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hα_nonneg : 0 ≤ α :=
    (dotProduct_hermitianPseudoInverse_mulVec_nonneg_of_vecMulVec_le (hv_le i₀)).trans
      (Finset.le_sup' (fun i ↦ v i ⬝ᵥ (sumVecMulVec v).hermitianPseudoInverse *ᵥ v i)
        (Finset.mem_univ i₀))
  have hα_le_one : α ≤ 1 :=
    Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
      dotProduct_hermitianPseudoInverse_mulVec_le_one_of_vecMulVec_le (hv_le i)
  have hlev (i : ι) : v i ⬝ᵥ (sumVecMulVec v).hermitianPseudoInverse *ᵥ v i ≤ α :=
    Finset.le_sup' (fun j ↦ v j ⬝ᵥ (sumVecMulVec v).hermitianPseudoInverse *ᵥ v j)
      (Finset.mem_univ i)
  exact ⟨hα_nonneg, hα_le_one, srivastava_spectral_partition v hα_nonneg hlev⟩

end KadisonSingerPartition

end Matrix

/-! ### 4. Spectral Edge Bipartition of Finite Resistor Networks -/

namespace ElectricalNetwork.ResistorNetwork

private lemma ker_eq_and_mpEffectiveResistanceSym2_bounds_of_laplacianMatrix_sandwich
    {V : Type*} [Fintype V] [DecidableEq V] (N : ResistorNetwork V) (E : Finset (Sym2 V))
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hlo : c • N.laplacianMatrix ≤ (N.restrictEdges E).laplacianMatrix)
    (hhi : (N.restrictEdges E).laplacianMatrix ≤ C • N.laplacianMatrix) :
    LinearMap.ker (N.restrictEdges E).laplacianMatrix.toEuclideanLin =
        LinearMap.ker N.laplacianMatrix.toEuclideanLin ∧
      ∀ e : Sym2 V,
        C⁻¹ * N.mpEffectiveResistanceSym2 e ≤ (N.restrictEdges E).mpEffectiveResistanceSym2 e ∧
        (N.restrictEdges E).mpEffectiveResistanceSym2 e ≤ c⁻¹ * N.mpEffectiveResistanceSym2 e := by
  have hA : N.laplacianMatrix.PosSemidef := N.posSemidef_laplacianMatrix
  have hB : (N.restrictEdges E).laplacianMatrix.PosSemidef :=
    (N.restrictEdges E).posSemidef_laplacianMatrix
  have hrange : LinearMap.range (N.restrictEdges E).laplacianMatrix.toEuclideanLin =
      LinearMap.range N.laplacianMatrix.toEuclideanLin :=
    hA.range_toEuclideanLin_eq_of_smul_le_of_le hc hlo hhi
  have hker : LinearMap.ker (N.restrictEdges E).laplacianMatrix.toEuclideanLin =
      LinearMap.ker N.laplacianMatrix.toEuclideanLin :=
    (hB.isHermitian.range_toEuclideanLin_eq_iff_ker_eq hA.isHermitian).mp hrange
  obtain ⟨hpinv_lo, hpinv_hi⟩ :=
    hA.hermitianPseudoInverse_bounds_of_smul_le_of_le hB hc hC hlo hhi
  refine ⟨hker, fun e ↦ ?_⟩
  induction e using Sym2.ind with
  | _ s t =>
    rw [mpEffectiveResistanceSym2_mk, mpEffectiveResistanceSym2_mk,
      mpEffectiveResistance_def, mpEffectiveResistance_def]
    refine ⟨?_, ?_⟩
    · simpa only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using
        Matrix.dotProduct_mulVec_le_of_le hpinv_lo (unitDemand s t)
    · simpa only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using
        Matrix.dotProduct_mulVec_le_of_le hpinv_hi (unitDemand s t)

/-- **Spectral edge bipartition of a finite resistor network.** If every active edge
`e ∈ N.supportGraph.edgeFinset` of a finite undirected resistor network `N` has leverage score
`N.conductanceSym2 e * N.mpEffectiveResistanceSym2 e ≤ α` with `0 ≤ α`, then the active edge set
`N.supportGraph.edgeFinset` splits into disjoint subsets `E₁` and `E₂` whose restricted networks
`N.restrictEdges E_j` both satisfy the two-sided Laplacian Loewner sandwich
`(1 / 2 - 5 * √α) • N.laplacianMatrix ≤ (N.restrictEdges E_j).laplacianMatrix ≤
  (1 / 2 + 5 * √α) • N.laplacianMatrix`. -/
theorem exists_spectral_bipartition
    {V : Type*} [Fintype V] [DecidableEq V]
    (N : ResistorNetwork V) [Fintype N.supportGraph.edgeSet]
    {α : ℝ} (hα : 0 ≤ α)
    (hlev : ∀ e ∈ N.supportGraph.edgeFinset,
      N.conductanceSym2 e * N.mpEffectiveResistanceSym2 e ≤ α) :
    ∃ E₁ E₂ : Finset (Sym2 V),
      Disjoint E₁ E₂ ∧ E₁ ∪ E₂ = N.supportGraph.edgeFinset ∧
      ((1 / 2 - 5 * Real.sqrt α) • N.laplacianMatrix ≤ (N.restrictEdges E₁).laplacianMatrix ∧
        (N.restrictEdges E₁).laplacianMatrix ≤ (1 / 2 + 5 * Real.sqrt α) • N.laplacianMatrix) ∧
      ((1 / 2 - 5 * Real.sqrt α) • N.laplacianMatrix ≤ (N.restrictEdges E₂).laplacianMatrix ∧
        (N.restrictEdges E₂).laplacianMatrix ≤ (1 / 2 + 5 * Real.sqrt α) • N.laplacianMatrix) := by
  let ι : Type _ := {e : Sym2 V // e ∈ N.supportGraph.edgeFinset}
  let w : ι → V → ℝ := fun x ↦
    Real.sqrt (N.conductanceSym2 x.val) • unitDemand x.val.out.1 x.val.out.2
  have hs_out (e : Sym2 V) : s(e.out.1, e.out.2) = e := Sym2.mk_fst_out_snd_out e
  have hw_outer (x : ι) :
      Matrix.vecMulVec (w x) (star (w x)) = N.conductanceSym2 x.val • rankOnePairSym2 x.val := by
    have hsq : Real.sqrt (N.conductanceSym2 x.val) * Real.sqrt (N.conductanceSym2 x.val) =
        N.conductanceSym2 x.val :=
      Real.mul_self_sqrt (N.conductanceSym2_nonneg x.val)
    have hsmul : Matrix.vecMulVec (w x) (star (w x)) =
        N.conductanceSym2 x.val • Matrix.vecMulVec
          (unitDemand x.val.out.1 x.val.out.2) (unitDemand x.val.out.1 x.val.out.2) := by
      ext i j
      simp only [w, star_trivial, Matrix.vecMulVec_apply, Pi.smul_apply, Matrix.smul_apply,
        smul_eq_mul]
      calc Real.sqrt (N.conductanceSym2 x.val) * unitDemand x.val.out.1 x.val.out.2 i *
            (Real.sqrt (N.conductanceSym2 x.val) * unitDemand x.val.out.1 x.val.out.2 j)
          = (Real.sqrt (N.conductanceSym2 x.val) * Real.sqrt (N.conductanceSym2 x.val)) *
            (unitDemand x.val.out.1 x.val.out.2 i * unitDemand x.val.out.1 x.val.out.2 j) := by ring
        _ = N.conductanceSym2 x.val *
            (unitDemand x.val.out.1 x.val.out.2 i * unitDemand x.val.out.1 x.val.out.2 j) := by
                rw [hsq]
        _ = _ := by ring
    rw [hsmul, ← rankOnePair_eq_vecMulVec_unitDemand, ← rankOnePairSym2_mk, hs_out]
  have hsum_w : Matrix.sumVecMulVec w = N.laplacianMatrix := by
    rw [Matrix.sumVecMulVec_def, N.laplacianMatrix_eq_sum_supportGraph_edgeFinset]
    simp_rw [hw_outer]
    exact Finset.sum_coe_sort N.supportGraph.edgeFinset
      (fun e ↦ N.conductanceSym2 e • rankOnePairSym2 e)
  have hlev_w (x : ι) :
      w x ⬝ᵥ (Matrix.sumVecMulVec w).hermitianPseudoInverse.mulVec (w x) ≤ α := by
    have hsq : Real.sqrt (N.conductanceSym2 x.val) * Real.sqrt (N.conductanceSym2 x.val) =
        N.conductanceSym2 x.val :=
      Real.mul_self_sqrt (N.conductanceSym2_nonneg x.val)
    rw [hsum_w]
    dsimp only [w]
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, hsq, ← N.mpEffectiveResistance_def, ← N.mpEffectiveResistanceSym2_mk, hs_out]
    exact hlev x.val x.property
  obtain ⟨T₁, T₂, hdisj, hunion, hb₁, hb₂⟩ :=
    Matrix.srivastava_spectral_partition_union w hα hlev_w
  let emb : ι ↪ Sym2 V := Function.Embedding.subtype _
  have hrestrict (T : Finset ι) :
      (N.restrictEdges (T.map emb)).laplacianMatrix = Matrix.finsetSumVecMulVec T w := by
    rw [N.laplacianMatrix_restrictEdges, Finset.sum_map, Matrix.finsetSumVecMulVec_def]
    exact Finset.sum_congr rfl fun x _ ↦ (hw_outer x).symm
  refine ⟨T₁.map emb, T₂.map emb, (Finset.disjoint_map emb).mpr hdisj, ?_, ?_, ?_⟩
  · rw [← Finset.map_union, hunion]
    ext e
    simp [emb, ι]
  · simpa only [hsum_w, hrestrict T₁] using hb₁
  · simpa only [hsum_w, hrestrict T₂] using hb₂

/-- **Spectral edge bipartition with kernel preservation and effective-resistance bounds.** When
`0 ≤ α < 1 / 100` bounds every active edge leverage score
`N.conductanceSym2 e * N.mpEffectiveResistanceSym2 e ≤ α`, the disjoint edge bipartition
`E₁ ∪ E₂ = N.supportGraph.edgeFinset` satisfies `(1 / 2 - 5 * √α) > 0`, preserves the Euclidean
Laplacian kernel on both subnetworks `N.restrictEdges E_j`, and sandwiches all pairwise
Moore–Penrose effective resistances within `(1 / 2 ± 5 * √α)⁻¹` of those of `N`. -/
theorem exists_spectral_bipartition_resistance_bounds
    {V : Type*} [Fintype V] [DecidableEq V]
    (N : ResistorNetwork V) [Fintype N.supportGraph.edgeSet]
    {α : ℝ} (hα : 0 ≤ α) (hα_lt : α < 1 / 100)
    (hlev : ∀ e ∈ N.supportGraph.edgeFinset,
      N.conductanceSym2 e * N.mpEffectiveResistanceSym2 e ≤ α) :
    ∃ E₁ E₂ : Finset (Sym2 V),
      Disjoint E₁ E₂ ∧ E₁ ∪ E₂ = N.supportGraph.edgeFinset ∧
      ((1 / 2 - 5 * Real.sqrt α) • N.laplacianMatrix ≤ (N.restrictEdges E₁).laplacianMatrix ∧
        (N.restrictEdges E₁).laplacianMatrix ≤ (1 / 2 + 5 * Real.sqrt α) • N.laplacianMatrix) ∧
      ((1 / 2 - 5 * Real.sqrt α) • N.laplacianMatrix ≤ (N.restrictEdges E₂).laplacianMatrix ∧
        (N.restrictEdges E₂).laplacianMatrix ≤ (1 / 2 + 5 * Real.sqrt α) • N.laplacianMatrix) ∧
      LinearMap.ker (N.restrictEdges E₁).laplacianMatrix.toEuclideanLin =
        LinearMap.ker N.laplacianMatrix.toEuclideanLin ∧
      LinearMap.ker (N.restrictEdges E₂).laplacianMatrix.toEuclideanLin =
        LinearMap.ker N.laplacianMatrix.toEuclideanLin ∧
      (∀ e : Sym2 V,
        (1 / 2 + 5 * Real.sqrt α)⁻¹ * N.mpEffectiveResistanceSym2 e ≤
          (N.restrictEdges E₁).mpEffectiveResistanceSym2 e ∧
        (N.restrictEdges E₁).mpEffectiveResistanceSym2 e ≤
          (1 / 2 - 5 * Real.sqrt α)⁻¹ * N.mpEffectiveResistanceSym2 e) ∧
      (∀ e : Sym2 V,
        (1 / 2 + 5 * Real.sqrt α)⁻¹ * N.mpEffectiveResistanceSym2 e ≤
          (N.restrictEdges E₂).mpEffectiveResistanceSym2 e ∧
        (N.restrictEdges E₂).mpEffectiveResistanceSym2 e ≤
          (1 / 2 - 5 * Real.sqrt α)⁻¹ * N.mpEffectiveResistanceSym2 e) := by
  obtain ⟨E₁, E₂, hdisj, hunion, hb₁, hb₂⟩ := exists_spectral_bipartition N hα hlev
  have hsqrt_lt : Real.sqrt α < 1 / 10 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  have hsqrt_nonneg : 0 ≤ Real.sqrt α := Real.sqrt_nonneg α
  have hc : 0 < 1 / 2 - 5 * Real.sqrt α := by linarith
  have hC : 0 < 1 / 2 + 5 * Real.sqrt α := by linarith
  obtain ⟨hker₁, hres₁⟩ :=
    ker_eq_and_mpEffectiveResistanceSym2_bounds_of_laplacianMatrix_sandwich N E₁ hc hC hb₁.1 hb₁.2
  obtain ⟨hker₂, hres₂⟩ :=
    ker_eq_and_mpEffectiveResistanceSym2_bounds_of_laplacianMatrix_sandwich N E₂ hc hC hb₂.1 hb₂.2
  exact ⟨E₁, E₂, hdisj, hunion, hb₁, hb₂, hker₁, hker₂, hres₁, hres₂⟩

end ElectricalNetwork.ResistorNetwork

end
