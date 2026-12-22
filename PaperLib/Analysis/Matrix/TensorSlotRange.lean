/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.MaximalNumericalRange
public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import PaperLib.Analysis.Matrix.JointNumericalRange
public import PaperLib.Analysis.Matrix.TensorSlotMatrix
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Joint Numerical Ranges of Commuting 2x2 Matrices, Tensor-Slot Tuples, and Block Sums

This module establishes simultaneous unit eigenvectors for finite pairwise commuting families of
complex linear operators and matrices, convexity of the joint numerical range for commuting
$2 \times 2$ complex matrices, Dash's product formula for tensor-slot matrix tuples, and unitary
conjugation, reindexing, and block-diagonal convexity / convex-hull identities for matrix joint
numerical ranges under standard Lean axioms.

## Main declarations

* `ContinuousLinearMap.exists_common_unit_eigenvector_of_commute`,
  `Matrix.exists_common_unit_eigenvector_of_commute`: simultaneous unit eigenvectors for finite
  pairwise commuting families of complex operators and square matrices.
* `Matrix.image_ofLp_jointNumericalRange_toEuclideanCLM`,
  `Matrix.convex_jointNumericalRange_fin_two_of_commute`,
  `Matrix.convex_matrixJointNumericalRange_fin_two_of_commute`: projection bridge between operator
  and matrix joint numerical ranges and convexity of the joint numerical range for commuting
  $2 \times 2$ complex matrices.
* `Matrix.jointNumericalRange_tensorSlotMatrix`,
  `Matrix.convex_jointNumericalRange_tensorSlotMatrix`: Dash's Cartesian product formula and
  convexity for tensor-slot matrix tuples.
* `Matrix.jointNumericalRange_toEuclideanCLM_conj_unitary`,
  `Matrix.jointNumericalRange_toEuclideanCLM_reindex`,
  `Matrix.convex_jointNumericalRange_toEuclideanCLM_blockDiagonal'`,
  `Matrix.jointNumericalRange_toEuclideanCLM_blockDiagonal'_of_convex`: unitary conjugation and
  reindexing invariance, plus block-diagonal convexity and convex-hull characterization.

## References

* Priyanka Grover, Sushil Singla, *A distance formula for tuples of operators*, arXiv:2206.01503
  (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace Matrix ComplexConjugate

/-! ### Section 1: Simultaneous Unit Eigenvectors and `2 × 2` Commuting Convexity -/

namespace ContinuousLinearMap

private lemma exists_common_eigenvector_fin :
    ∀ (m : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
      (T : Fin m → Module.End ℂ V), (∀ i j, T i * T j = T j * T i) →
      ∃ v : V, v ≠ 0 ∧ ∀ i, ∃ μ : ℂ, T i v = μ • v
  | 0, V, _, _, _, _, _, _ =>
    let ⟨v, hv⟩ := exists_ne (0 : V)
    ⟨v, hv, fun i ↦ Fin.elim0 i⟩
  | m + 1, V, _, _, _, _, T, hcomm => by
    obtain ⟨μ₀, hμ₀⟩ := Module.End.exists_eigenvalue (T 0)
    let E : Submodule ℂ V := (T 0).eigenspace μ₀
    have : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr (Module.End.hasEigenvalue_iff.mp hμ₀)
    have hinv : ∀ j : Fin m, ∀ x ∈ E, T j.succ x ∈ E := fun j x hx ↦ by
      rw [Module.End.mem_eigenspace_iff] at hx ⊢
      calc T 0 (T j.succ x) = (T j.succ * T 0) x := by rw [← hcomm 0 j.succ]; rfl
        _ = μ₀ • T j.succ x := by rw [mul_apply_eq_comp, hx, map_smul]
    let T' : Fin m → Module.End ℂ E := fun j ↦ (T j.succ).restrict (hinv j)
    have hcomm' : ∀ i j : Fin m, T' i * T' j = T' j * T' i := fun i j ↦ by
      ext x; exact DFunLike.congr_fun (hcomm i.succ j.succ) (x : V)
    obtain ⟨w, hw_ne, hw_eig⟩ := exists_common_eigenvector_fin m T' hcomm'
    refine ⟨(w : V), Submodule.coe_eq_zero.not.mpr hw_ne, Fin.cases
      ⟨μ₀, Module.End.mem_eigenspace_iff.mp w.property⟩ fun j ↦ ?_⟩
    obtain ⟨μ, hμ⟩ := hw_eig j
    exact ⟨μ, congrArg Subtype.val hμ⟩

/-- Any finite pairwise commuting family of continuous linear operators on a nontrivial
finite-dimensional complex inner product space admits a common unit eigenvector. -/
theorem exists_common_unit_eigenvector_of_commute {ι H : Type*} [Finite ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Nontrivial H]
    {T : ι → H →L[ℂ] H} (hcomm : ∀ i j, T i ∘L T j = T j ∘L T i) :
    ∃ v : H, ‖v‖ = 1 ∧ ∀ i, ∃ μ : ℂ, T i v = μ • v := by
  cases nonempty_fintype ι
  let e := Fintype.equivFin ι
  let L : Fin (Fintype.card ι) → Module.End ℂ H := fun k ↦ (T (e.symm k)).toLinearMap
  have hL : ∀ k₁ k₂, L k₁ * L k₂ = L k₂ * L k₁ := fun k₁ k₂ ↦ by
    ext x; exact DFunLike.congr_fun (hcomm (e.symm k₁) (e.symm k₂)) x
  obtain ⟨v, hv_ne, hv_eig⟩ := exists_common_eigenvector_fin (Fintype.card ι) L hL
  have hv_norm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv_ne
  refine ⟨((‖v‖ : ℂ)⁻¹) • v, ?_, fun i ↦ ?_⟩
  · simp [norm_smul, Complex.norm_real, inv_mul_cancel₀ hv_norm]
  · obtain ⟨μ, hμ⟩ := hv_eig (e i)
    have hTi : T i v = μ • v := by simpa [L] using hμ
    exact ⟨μ, by rw [map_smul, hTi, smul_comm]⟩

end ContinuousLinearMap

namespace Matrix

/-- Any finite pairwise commuting family of complex square matrices on a nonempty finite index
type admits a common unit eigenvector in `EuclideanSpace ℂ n`. -/
theorem exists_common_unit_eigenvector_of_commute {ι n : Type*} [Finite ι] [Fintype n]
    [DecidableEq n] [Nonempty n] {A : ι → Matrix n n ℂ}
    (hcomm : ∀ i j, A i * A j = A j * A i) :
    ∃ v : EuclideanSpace ℂ n, ‖v‖ = 1 ∧
      ∀ i, ∃ μ : ℂ, Matrix.toEuclideanCLM (𝕜 := ℂ) (A i) v = μ • v := by
  let i₀ : n := Classical.arbitrary n
  have : Nontrivial (EuclideanSpace ℂ n) :=
    ⟨0, EuclideanSpace.single i₀ 1, fun h ↦ by
      simpa using congrFun (congrArg WithLp.ofLp h) i₀⟩
  refine ContinuousLinearMap.exists_common_unit_eigenvector_of_commute fun i j ↦ ?_
  change Matrix.toEuclideanCLM (𝕜 := ℂ) (A i) * Matrix.toEuclideanCLM (𝕜 := ℂ) (A j) =
    Matrix.toEuclideanCLM (𝕜 := ℂ) (A j) * Matrix.toEuclideanCLM (𝕜 := ℂ) (A i)
  rw [← map_mul, ← map_mul, hcomm i j]

/-- Projecting `ContinuousLinearMap.jointNumericalRange` of `(A i).toEuclideanCLM` via
`WithLp.ofLp` recovers `Matrix.jointNumericalRange A`. -/
theorem image_ofLp_jointNumericalRange_toEuclideanCLM {ι n : Type*} [Fintype n] [DecidableEq n]
    (A : ι → Matrix n n ℂ) :
    WithLp.ofLp '' ContinuousLinearMap.jointNumericalRange
      (fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (A i)) = Matrix.jointNumericalRange A := by
  ext w
  simp only [Set.mem_image, ContinuousLinearMap.mem_jointNumericalRange_iff,
    Matrix.mem_jointNumericalRange_iff, Matrix.toEuclideanCLM_apply]
  refine ⟨fun ⟨u, ⟨x, hx, hu⟩, hwu⟩ ↦ ⟨x, hx, fun i ↦ by rw [← hwu, ← hu i]⟩,
    fun ⟨x, hx, hw⟩ ↦ ⟨WithLp.toLp 2 w, ⟨x, hx, fun i ↦ (hw i).symm⟩, rfl⟩⟩

private lemma comm_fin_two_eq_smul_one_add_smul {B X : Matrix (Fin 2) (Fin 2) ℂ}
    (hB : ∀ c : ℂ, B ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (hcomm : X * B = B * X) :
    ∃ α β : ℂ, X = α • (1 : Matrix (Fin 2) (Fin 2) ℂ) + β • B := by
  have h00 : X 0 0 * B 0 0 + X 0 1 * B 1 0 = B 0 0 * X 0 0 + B 0 1 * X 1 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hcomm 0) 0
  have h01 : X 0 0 * B 0 1 + X 0 1 * B 1 1 = B 0 0 * X 0 1 + B 0 1 * X 1 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hcomm 0) 1
  have h10 : X 1 0 * B 0 0 + X 1 1 * B 1 0 = B 1 0 * X 0 0 + B 1 1 * X 1 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hcomm 1) 0
  by_cases hb01 : B 0 1 ≠ 0
  · refine ⟨X 0 0 - (X 0 1 / B 0 1) * B 0 0, X 0 1 / B 0 1, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, ↓reduceIte, Fin.zero_ne_one, one_ne_zero, mul_zero, zero_add, mul_one] <;>
      field_simp [hb01]
    · ring
    · linear_combination -h00
    · linear_combination -h01
  · push Not at hb01
    by_cases hb10 : B 1 0 ≠ 0
    · refine ⟨X 0 0 - (X 1 0 / B 1 0) * B 0 0, X 1 0 / B 1 0, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, ↓reduceIte, Fin.zero_ne_one, one_ne_zero, hb01, mul_zero, add_zero,
          mul_one]
      · ring
      · apply mul_right_cancel₀ hb10; linear_combination h00 + X 1 0 * hb01
      · simp [hb10]
      · field_simp [hb10]; linear_combination h10
    · push Not at hb10
      have hdiff : B 0 0 - B 1 1 ≠ 0 := fun hsub ↦ hB (B 0 0) <| by
        have hdiag : B 0 0 = B 1 1 := sub_eq_zero.mp hsub
        ext i j; fin_cases i <;> fin_cases j <;> simp [hb01, hb10, hdiag]
      have hx01 : X 0 1 = 0 := mul_left_cancel₀ hdiff <| by
        linear_combination -h01 + X 0 0 * hb01 - X 1 1 * hb01
      have hx10 : X 1 0 = 0 := mul_left_cancel₀ hdiff <| by
        linear_combination h10 - X 1 1 * hb10 + X 0 0 * hb10
      refine ⟨X 0 0 - ((X 0 0 - X 1 1) / (B 0 0 - B 1 1)) * B 0 0,
        (X 0 0 - X 1 1) / (B 0 0 - B 1 1), ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, ↓reduceIte, Fin.zero_ne_one, one_ne_zero, hb01, hb10, hx01, hx10,
          mul_zero, add_zero, mul_one] <;>
        field_simp [hdiff] <;> ring

/-- **Lau–Li–Poon convexity for commuting `2 × 2` matrices**: for any pairwise commuting family
`A : ι → Matrix (Fin 2) (Fin 2) ℂ`, `ContinuousLinearMap.jointNumericalRange` of the induced
operators on `EuclideanSpace ℂ (Fin 2)` is convex. -/
theorem convex_jointNumericalRange_fin_two_of_commute {ι : Type*}
    {A : ι → Matrix (Fin 2) (Fin 2) ℂ} (hcomm : ∀ i j, A i * A j = A j * A i) :
    Convex ℝ (ContinuousLinearMap.jointNumericalRange
      (fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (A i))) := by
  by_cases hscal : ∀ i : ι, ∃ c : ℂ, A i = c • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  · choose c hc using hscal
    have hsub : ContinuousLinearMap.jointNumericalRange
        (fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (A i)) = {WithLp.toLp 2 c} := by
      ext w
      simp only [ContinuousLinearMap.mem_jointNumericalRange_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨x, hx, hw⟩ ↦ ?_, fun hw ↦ ?_⟩
      · ext i
        rw [hw i, hc i, map_smul, map_one, smul_apply, one_apply_eq_self, inner_smul_right,
          inner_self_eq_norm_sq_to_K, hx]
        simp
      · refine ⟨EuclideanSpace.single 0 1, by simp, fun i ↦ ?_⟩
        rw [hw, hc i, map_smul, map_one, smul_apply, one_apply_eq_self, inner_smul_right,
          inner_self_eq_norm_sq_to_K]
        simp
    rw [hsub]
    exact convex_singleton _
  · push Not at hscal
    obtain ⟨i₀, hi₀⟩ := hscal
    set B := A i₀
    choose α β hAB using fun i ↦ comm_fin_two_eq_smul_one_add_smul hi₀ (hcomm i i₀)
    have hinner : ∀ (x : EuclideanSpace ℂ (Fin 2)), ‖x‖ = 1 → ∀ i : ι,
        ⟪x, Matrix.toEuclideanCLM (𝕜 := ℂ) (A i) x⟫_ℂ =
          α i + β i * ⟪x, Matrix.toEuclideanCLM (𝕜 := ℂ) B x⟫_ℂ := fun x hx i ↦ by
      rw [hAB i, map_add, map_smul, map_smul, map_one, add_apply, smul_apply, smul_apply,
        one_apply_eq_self, inner_add_right, inner_smul_right, inner_smul_right,
        inner_self_eq_norm_sq_to_K, hx]
      simp
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    obtain ⟨x₁, hx₁, hw₁_eq⟩ := ContinuousLinearMap.mem_jointNumericalRange_iff.mp hw₁
    obtain ⟨x₂, hx₂, hw₂_eq⟩ := ContinuousLinearMap.mem_jointNumericalRange_iff.mp hw₂
    let TB := Matrix.toEuclideanCLM (𝕜 := ℂ) B
    have hz₁ : ⟪x₁, TB x₁⟫_ℂ ∈ TB.numericalRange := TB.inner_apply_self_mem_numericalRange hx₁
    have hz₂ : ⟪x₂, TB x₂⟫_ℂ ∈ TB.numericalRange := TB.inner_apply_self_mem_numericalRange hx₂
    obtain ⟨x, hx, hx_eq⟩ := ContinuousLinearMap.mem_numericalRange_iff.mp
      (TB.convex_numericalRange hz₁ hz₂ ha hb hab)
    refine ContinuousLinearMap.mem_jointNumericalRange_iff.mpr ⟨x, hx, fun i ↦ ?_⟩
    change (a : ℂ) * w₁ i + (b : ℂ) * w₂ i = ⟪x, Matrix.toEuclideanCLM (𝕜 := ℂ) (A i) x⟫_ℂ
    rw [hw₁_eq i, hw₂_eq i, hinner x₁ hx₁ i, hinner x₂ hx₂ i, hinner x hx i, hx_eq]
    have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    calc (a : ℂ) * (α i + β i * ⟪x₁, TB x₁⟫_ℂ) + (b : ℂ) * (α i + β i * ⟪x₂, TB x₂⟫_ℂ)
        = ((a : ℂ) + (b : ℂ)) * α i + β i * ((a : ℂ) * ⟪x₁, TB x₁⟫_ℂ + (b : ℂ) * ⟪x₂, TB x₂⟫_ℂ) :=
          by ring
      _ = α i + β i * (a • ⟪x₁, TB x₁⟫_ℂ + b • ⟪x₂, TB x₂⟫_ℂ) := by
          rw [habC, one_mul, Complex.real_smul, Complex.real_smul]

/-- `Matrix.jointNumericalRange` of any pairwise commuting family of `2 × 2` complex matrices is
convex. -/
theorem convex_matrixJointNumericalRange_fin_two_of_commute {ι : Type*}
    {A : ι → Matrix (Fin 2) (Fin 2) ℂ} (hcomm : ∀ i j, A i * A j = A j * A i) :
    Convex ℝ (Matrix.jointNumericalRange A) := by
  rw [← image_ofLp_jointNumericalRange_toEuclideanCLM]
  exact (convex_jointNumericalRange_fin_two_of_commute hcomm).linear_image
    (WithLp.linearEquiv 2 ℝ (ι → ℂ)).toLinearMap

/-! ### Section 2: Joint Numerical Range of Tensor-Slot, Unitary, Reindexed, and Block Matrices -/

/-- **Dash's product formula for tensor-slot matrices**: the joint numerical range of a
tensor-slot matrix tuple `(tensorSlotMatrix p X j)_{j : Fin d}` equals the Cartesian product of
the single-operator numerical ranges `(X j).toEuclideanCLM.numericalRange`. -/
theorem jointNumericalRange_tensorSlotMatrix {d : ℕ} (p : Fin d → ℕ)
    (X : ∀ j, Matrix (Fin (p j)) (Fin (p j)) ℂ) :
    ContinuousLinearMap.jointNumericalRange
        (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (tensorSlotMatrix p X j)) =
      {w : EuclideanSpace ℂ (Fin d) |
        ∀ j, w j ∈ (Matrix.toEuclideanCLM (𝕜 := ℂ) (X j)).numericalRange} := by
  ext w
  simp only [ContinuousLinearMap.mem_jointNumericalRange_iff, Set.mem_ofPred]
  refine ⟨fun ⟨u, hu, hw⟩ j ↦ ?_, fun hw ↦ ?_⟩
  · set Tj := Matrix.toEuclideanCLM (𝕜 := ℂ) (X j)
    let s := fun α' ↦ tensorSliceVec u j α'
    have hsum_sq : ∑ α', ‖s α'‖ ^ 2 = 1 := by
      simpa [s, hu] using sum_norm_tensorSliceVec_sq u j
    have hex_ne : ∃ α'₀, s α'₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      simp [hall] at hsum_sq
    obtain ⟨α'₀, hα'₀⟩ := hex_ne
    let v₀ : EuclideanSpace ℂ (Fin (p j)) := ((‖s α'₀‖ : ℂ)⁻¹) • s α'₀
    have hv₀ : ‖v₀‖ = 1 := by
      simp [v₀, norm_smul, Complex.norm_real, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hα'₀)]
    let z₀ : ℂ := ⟪v₀, Tj v₀⟫_ℂ
    have hz₀ : z₀ ∈ Tj.numericalRange := Tj.inner_apply_self_mem_numericalRange hv₀
    let c := fun α' ↦ ‖s α'‖ ^ 2
    let z := fun α' ↦ if s α' = 0 then z₀
      else ⟪((‖s α'‖ : ℂ)⁻¹) • s α', Tj (((‖s α'‖ : ℂ)⁻¹) • s α')⟫_ℂ
    have hz_mem : ∀ α', z α' ∈ Tj.numericalRange := fun α' ↦ by
      dsimp only [z]
      split_ifs with hs
      · exact hz₀
      · refine Tj.inner_apply_self_mem_numericalRange ?_
        simp [norm_smul, Complex.norm_real, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hs)]
    have hcz_sum : ∑ α', c α' • z α' = w j := by
      rw [hw j, inner_tensorSlotMatrix_eq_sum_tensorSliceVec p X u j]
      refine Finset.sum_congr rfl fun α' _ ↦ ?_
      dsimp only [c, z, s]
      split_ifs with hs
      · simp [hs]
      · have hn : (‖tensorSliceVec u j α'‖ : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hs)
        rw [map_smul, inner_smul_left, inner_smul_right, Complex.real_smul]
        push_cast
        rw [map_inv₀, Complex.conj_ofReal]
        field_simp [hn]
        rfl
    rw [← hcz_sum]
    exact Tj.convex_numericalRange.sum_mem (fun α' _ ↦ sq_nonneg _) hsum_sq fun α' _ ↦ hz_mem α'
  · choose x hx1 hxw using fun j ↦ ContinuousLinearMap.mem_numericalRange_iff.mp (hw j)
    refine ⟨pureTensorVec x, norm_pureTensorVec_eq_one hx1, fun j ↦ ?_⟩
    rw [inner_tensorSlotMatrix_pureTensorVec p X hx1 j, hxw j]

/-- The joint numerical range of any tensor-slot matrix tuple is convex. -/
theorem convex_jointNumericalRange_tensorSlotMatrix {d : ℕ} (p : Fin d → ℕ)
    (X : ∀ j, Matrix (Fin (p j)) (Fin (p j)) ℂ) :
    Convex ℝ (ContinuousLinearMap.jointNumericalRange
      (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (tensorSlotMatrix p X j))) := by
  rw [jointNumericalRange_tensorSlotMatrix]
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  rw [Set.mem_ofPred] at hw₁ hw₂ ⊢
  intro j
  exact (Matrix.toEuclideanCLM (𝕜 := ℂ) (X j)).convex_numericalRange (hw₁ j) (hw₂ j) ha hb hab

/-- Simultaneous conjugation by a unitary matrix `U ∈ Matrix.unitaryGroup n ℂ` preserves
`ContinuousLinearMap.jointNumericalRange`. -/
theorem jointNumericalRange_toEuclideanCLM_conj_unitary {ι n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) (A : ι → Matrix n n ℂ) :
    ContinuousLinearMap.jointNumericalRange
        (fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (U * A i * Uᴴ)) =
      ContinuousLinearMap.jointNumericalRange
        (fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (A i)) := by
  have hU₁ : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
  have hU₂ : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hU
  set TU := Matrix.toEuclideanCLM (𝕜 := ℂ) U
  set TUs := Matrix.toEuclideanCLM (𝕜 := ℂ) Uᴴ
  have hnorm_U : ∀ x : EuclideanSpace ℂ n, ‖TU x‖ = ‖x‖ := fun x ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have h1 : ⟪TU x, TU x⟫_ℂ = ⟪x, x⟫_ℂ := by
      calc ⟪TU x, TU x⟫_ℂ = ⟪x, TU.adjoint (TU x)⟫_ℂ := (TU.adjoint_inner_right x _).symm
        _ = ⟪x, (TUs * TU) x⟫_ℂ := by rw [Matrix.adjoint_toEuclideanCLM]; rfl
        _ = ⟪x, Matrix.toEuclideanCLM (𝕜 := ℂ) (Uᴴ * U) x⟫_ℂ := by rw [← map_mul]
        _ = ⟪x, x⟫_ℂ := by rw [hU₁, map_one, one_apply_eq_self]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    exact_mod_cast h1
  have hnorm_Us : ∀ y : EuclideanSpace ℂ n, ‖TUs y‖ = ‖y‖ := fun y ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have h1 : ⟪TUs y, TUs y⟫_ℂ = ⟪y, y⟫_ℂ := by
      calc ⟪TUs y, TUs y⟫_ℂ = ⟪y, TUs.adjoint (TUs y)⟫_ℂ := (TUs.adjoint_inner_right y _).symm
        _ = ⟪y, (TU * TUs) y⟫_ℂ := by
            rw [Matrix.adjoint_toEuclideanCLM, conjTranspose_conjTranspose]; rfl
        _ = ⟪y, Matrix.toEuclideanCLM (𝕜 := ℂ) (U * Uᴴ) y⟫_ℂ := by rw [← map_mul]
        _ = ⟪y, y⟫_ℂ := by rw [hU₂, map_one, one_apply_eq_self]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    exact_mod_cast h1
  have hinner : ∀ (y : EuclideanSpace ℂ n) (i : ι),
      ⟪y, Matrix.toEuclideanCLM (𝕜 := ℂ) (U * A i * Uᴴ) y⟫_ℂ =
        ⟪TUs y, Matrix.toEuclideanCLM (𝕜 := ℂ) (A i) (TUs y)⟫_ℂ := fun y i ↦ by
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
    change ⟪y, TU (Matrix.toEuclideanCLM (𝕜 := ℂ) (A i) (TUs y))⟫_ℂ = _
    rw [← TU.adjoint_inner_left, show TU.adjoint = TUs from Matrix.adjoint_toEuclideanCLM U]
  ext w
  simp only [ContinuousLinearMap.mem_jointNumericalRange_iff]
  refine ⟨fun ⟨y, hy, hw⟩ ↦ ⟨TUs y, (hnorm_Us y).trans hy, fun i ↦ by rw [hw i, hinner]⟩,
    fun ⟨x, hx, hw⟩ ↦ ⟨TU x, (hnorm_U x).trans hx, fun i ↦ ?_⟩⟩
  have hcancel : TUs (TU x) = x := by
    change (TUs * TU) x = x
    rw [← map_mul, hU₁, map_one, one_apply_eq_self]
  rw [hinner, hcancel, hw i]

/-- Simultaneous row and column reindexing along `e : m ≃ n` preserves
`ContinuousLinearMap.jointNumericalRange`. -/
theorem jointNumericalRange_toEuclideanCLM_reindex {ι m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) (A : ι → Matrix m m ℂ) :
    ContinuousLinearMap.jointNumericalRange
        (fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.reindex e e (A i))) =
      ContinuousLinearMap.jointNumericalRange
        (fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (A i)) := by
  let pull : EuclideanSpace ℂ n → EuclideanSpace ℂ m :=
    fun y ↦ WithLp.toLp 2 (fun a ↦ y (e a))
  let push : EuclideanSpace ℂ m → EuclideanSpace ℂ n :=
    fun x ↦ WithLp.toLp 2 (fun b ↦ x (e.symm b))
  have hnorm_pull : ∀ y : EuclideanSpace ℂ n, ‖pull y‖ = ‖y‖ := fun y ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [EuclideanSpace.norm_sq_eq, pull]
    exact Equiv.sum_comp e fun b ↦ ‖y b‖ ^ 2
  have hnorm_push : ∀ x : EuclideanSpace ℂ m, ‖push x‖ = ‖x‖ := fun x ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [EuclideanSpace.norm_sq_eq, push]
    exact Equiv.sum_comp e.symm fun a ↦ ‖x a‖ ^ 2
  have hinner : ∀ (y : EuclideanSpace ℂ n) (i : ι),
      ⟪y, Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.reindex e e (A i)) y⟫_ℂ =
        ⟪pull y, Matrix.toEuclideanCLM (𝕜 := ℂ) (A i) (pull y)⟫_ℂ := fun y i ↦ by
    simp only [PiLp.inner_apply, Matrix.toEuclideanCLM_apply_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, RCLike.inner_apply, pull]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Equiv.symm_apply_apply]
    congr 1
    rw [← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun a' _ ↦ by simp
  ext w
  simp only [ContinuousLinearMap.mem_jointNumericalRange_iff]
  refine ⟨fun ⟨y, hy, hw⟩ ↦ ⟨pull y, (hnorm_pull y).trans hy, fun i ↦ by rw [hw i, hinner]⟩,
    fun ⟨x, hx, hw⟩ ↦ ⟨push x, (hnorm_push x).trans hx, fun i ↦ ?_⟩⟩
  have hcancel : pull (push x) = x := by ext a; simp [pull, push]
  rw [hinner, hcancel, hw i]

private def blockSlice {κ : Type*} {s : κ → Type*} (x : EuclideanSpace ℂ (Σ k, s k)) (k : κ) :
    EuclideanSpace ℂ (s k) :=
  WithLp.toLp 2 (fun q ↦ x ⟨k, q⟩)

private lemma sum_norm_blockSlice_sq {κ : Type*} [Fintype κ] {s : κ → Type*}
    [∀ k, Fintype (s k)] (x : EuclideanSpace ℂ (Σ k, s k)) :
    ∑ k : κ, ‖blockSlice x k‖ ^ 2 = ‖x‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, blockSlice]
  exact (Fintype.sum_sigma (f := fun p : Σ k, s k ↦ ‖x p‖ ^ 2)).symm

private lemma inner_blockDiagonal'_eq_sum_blockSlice {κ : Type*} [Fintype κ] [DecidableEq κ]
    {s : κ → Type*} [∀ k, Fintype (s k)] [∀ k, DecidableEq (s k)]
    (M : ∀ k : κ, Matrix (s k) (s k) ℂ) (x : EuclideanSpace ℂ (Σ k, s k)) :
    ⟪x, Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.blockDiagonal' M) x⟫_ℂ =
      ∑ k : κ, ⟪blockSlice x k, Matrix.toEuclideanCLM (𝕜 := ℂ) (M k) (blockSlice x k)⟫_ℂ := by
  simp only [PiLp.inner_apply, Matrix.toEuclideanCLM_apply_apply, RCLike.inner_apply, blockSlice]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  congr 1
  rw [Fintype.sum_sigma, Finset.sum_eq_single k]
  · exact Finset.sum_congr rfl fun q' _ ↦ by simp [Matrix.blockDiagonal'_apply]
  · intro k' _ hk'
    exact Finset.sum_eq_zero fun q' _ ↦ by simp [Matrix.blockDiagonal'_apply, hk'.symm]
  · exact fun h ↦ (h (Finset.mem_univ k)).elim

/-- If every diagonal block family `i ↦ B i k` has convex joint numerical range, then the
block-diagonal family `i ↦ Matrix.blockDiagonal' (B i)` also has convex joint numerical range. -/
theorem convex_jointNumericalRange_toEuclideanCLM_blockDiagonal' {ι κ : Type*} [Fintype κ]
    [DecidableEq κ] {s : κ → Type*} [∀ k, Fintype (s k)] [∀ k, DecidableEq (s k)]
    {B : ι → ∀ k : κ, Matrix (s k) (s k) ℂ}
    (hconv : ∀ k : κ, Convex ℝ (ContinuousLinearMap.jointNumericalRange
      (fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (B i k)))) :
    Convex ℝ (ContinuousLinearMap.jointNumericalRange
      (fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.blockDiagonal' (B i)))) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  obtain ⟨x, hx, hw₁_eq⟩ := ContinuousLinearMap.mem_jointNumericalRange_iff.mp hw₁
  obtain ⟨y, hy, hw₂_eq⟩ := ContinuousLinearMap.mem_jointNumericalRange_iff.mp hw₂
  have hblock : ∀ k : κ, ∃ z : EuclideanSpace ℂ (s k),
      ‖z‖ ^ 2 = a * ‖blockSlice x k‖ ^ 2 + b * ‖blockSlice y k‖ ^ 2 ∧
      ∀ i : ι, ⟪z, Matrix.toEuclideanCLM (𝕜 := ℂ) (B i k) z⟫_ℂ =
        (a : ℂ) * ⟪blockSlice x k, Matrix.toEuclideanCLM (𝕜 := ℂ) (B i k) (blockSlice x k)⟫_ℂ +
          (b : ℂ) *
            ⟪blockSlice y k, Matrix.toEuclideanCLM (𝕜 := ℂ) (B i k) (blockSlice y k)⟫_ℂ := by
    intro k
    set xk := blockSlice x k
    set yk := blockSlice y k
    by_cases hxk : xk = 0
    · refine ⟨(Real.sqrt b : ℂ) • yk, ?_, fun i ↦ ?_⟩
      · rw [hxk, norm_zero, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg b),
          mul_pow, Real.sq_sqrt hb]
        ring
      · rw [hxk, map_zero, inner_zero_left, mul_zero, zero_add, map_smul, inner_smul_left,
          inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
          Real.mul_self_sqrt hb]
    · by_cases hyk : yk = 0
      · refine ⟨(Real.sqrt a : ℂ) • xk, ?_, fun i ↦ ?_⟩
        · rw [hyk, norm_zero, norm_smul, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg a), mul_pow, Real.sq_sqrt ha]
          ring
        · rw [hyk, map_zero, inner_zero_left, mul_zero, add_zero, map_smul, inner_smul_left,
            inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
            Real.mul_self_sqrt ha]
      · have hxk_pos : 0 < ‖xk‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hxk)
        have hyk_pos : 0 < ‖yk‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hyk)
        set ck : ℝ := a * ‖xk‖ ^ 2 + b * ‖yk‖ ^ 2
        have hck_pos : 0 < ck := by
          dsimp only [ck]
          rcases eq_or_lt_of_le ha with rfl | ha'
          · have hb1 : b = 1 := by linarith
            simpa [hb1] using hyk_pos
          · exact add_pos_of_pos_of_nonneg (mul_pos ha' hxk_pos) (mul_nonneg hb hyk_pos.le)
        let ux : EuclideanSpace ℂ (s k) := ((‖xk‖ : ℂ)⁻¹) • xk
        let uy : EuclideanSpace ℂ (s k) := ((‖yk‖ : ℂ)⁻¹) • yk
        have hux : ‖ux‖ = 1 := by
          simp [ux, norm_smul, Complex.norm_real, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hxk)]
        have huy : ‖uy‖ = 1 := by
          simp [uy, norm_smul, Complex.norm_real, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hyk)]
        let px : EuclideanSpace ℂ ι :=
          WithLp.toLp 2 (fun i ↦ ⟪ux, Matrix.toEuclideanCLM (𝕜 := ℂ) (B i k) ux⟫_ℂ)
        let py : EuclideanSpace ℂ ι :=
          WithLp.toLp 2 (fun i ↦ ⟪uy, Matrix.toEuclideanCLM (𝕜 := ℂ) (B i k) uy⟫_ℂ)
        have hpx : px ∈ ContinuousLinearMap.jointNumericalRange
            (fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (B i k)) :=
          ContinuousLinearMap.mem_jointNumericalRange_iff.mpr ⟨ux, hux, fun _ ↦ rfl⟩
        have hpy : py ∈ ContinuousLinearMap.jointNumericalRange
            (fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (B i k)) :=
          ContinuousLinearMap.mem_jointNumericalRange_iff.mpr ⟨uy, huy, fun _ ↦ rfl⟩
        set t₁ : ℝ := a * ‖xk‖ ^ 2 / ck
        set t₂ : ℝ := b * ‖yk‖ ^ 2 / ck
        have ht₁ : 0 ≤ t₁ := div_nonneg (mul_nonneg ha hxk_pos.le) hck_pos.le
        have ht₂ : 0 ≤ t₂ := div_nonneg (mul_nonneg hb hyk_pos.le) hck_pos.le
        have ht12 : t₁ + t₂ = 1 := by rw [← add_div, div_self hck_pos.ne']
        obtain ⟨u, hu, hu_eq⟩ := ContinuousLinearMap.mem_jointNumericalRange_iff.mp
          (hconv k hpx hpy ht₁ ht₂ ht12)
        refine ⟨(Real.sqrt ck : ℂ) • u, ?_, fun i ↦ ?_⟩
        · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg ck), hu,
            mul_one, Real.sq_sqrt hck_pos.le]
        · rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
            ← Complex.ofReal_mul, Real.mul_self_sqrt hck_pos.le, ← hu_eq i]
          change (ck : ℂ) * ((t₁ : ℂ) * px i + (t₂ : ℂ) * py i) = _
          have hpx_i : ((‖xk‖ : ℂ) ^ 2) * px i =
              ⟪xk, Matrix.toEuclideanCLM (𝕜 := ℂ) (B i k) xk⟫_ℂ := by
            have hn : (‖xk‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hxk)
            dsimp only [px, ux]
            rw [map_smul, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal]
            field_simp [hn]
          have hpy_i : ((‖yk‖ : ℂ) ^ 2) * py i =
              ⟪yk, Matrix.toEuclideanCLM (𝕜 := ℂ) (B i k) yk⟫_ℂ := by
            have hn : (‖yk‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hyk)
            dsimp only [py, uy]
            rw [map_smul, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal]
            field_simp [hn]
          have hckC : (ck : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hck_pos.ne'
          have ht₁C : (ck : ℂ) * (t₁ : ℂ) = (a : ℂ) * ((‖xk‖ : ℂ) ^ 2) := by
            dsimp only [t₁]; push_cast; exact mul_div_cancel₀ _ hckC
          have ht₂C : (ck : ℂ) * (t₂ : ℂ) = (b : ℂ) * ((‖yk‖ : ℂ) ^ 2) := by
            dsimp only [t₂]; push_cast; exact mul_div_cancel₀ _ hckC
          calc (ck : ℂ) * ((t₁ : ℂ) * px i + (t₂ : ℂ) * py i)
              = ((ck : ℂ) * (t₁ : ℂ)) * px i + ((ck : ℂ) * (t₂ : ℂ)) * py i := by ring
            _ = (a : ℂ) * (((‖xk‖ : ℂ) ^ 2) * px i) + (b : ℂ) * (((‖yk‖ : ℂ) ^ 2) * py i) := by
                rw [ht₁C, ht₂C]; ring
            _ = (a : ℂ) * ⟪xk, Matrix.toEuclideanCLM (𝕜 := ℂ) (B i k) xk⟫_ℂ +
                (b : ℂ) * ⟪yk, Matrix.toEuclideanCLM (𝕜 := ℂ) (B i k) yk⟫_ℂ := by
                rw [hpx_i, hpy_i]
  choose z hz_norm hz_inner using hblock
  let Z : EuclideanSpace ℂ (Σ k, s k) := WithLp.toLp 2 (fun p ↦ z p.1 p.2)
  have hslice_Z : ∀ k : κ, blockSlice Z k = z k := fun k ↦ by ext q; rfl
  have hZ_norm : ‖Z‖ = 1 := by
    have hZ_sq : ‖Z‖ ^ 2 = 1 := by
      rw [← sum_norm_blockSlice_sq Z]
      simp_rw [hslice_Z, hz_norm, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_norm_blockSlice_sq, hx, hy, one_pow, mul_one]
      exact hab
    nlinarith [norm_nonneg Z]
  refine ContinuousLinearMap.mem_jointNumericalRange_iff.mpr ⟨Z, hZ_norm, fun i ↦ ?_⟩
  change (a : ℂ) * w₁ i + (b : ℂ) * w₂ i = _
  rw [hw₁_eq i, hw₂_eq i, inner_blockDiagonal'_eq_sum_blockSlice,
    inner_blockDiagonal'_eq_sum_blockSlice, inner_blockDiagonal'_eq_sum_blockSlice]
  simp_rw [hslice_Z, hz_inner, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- When every diagonal block family `i ↦ B i k` has convex joint numerical range, the joint
numerical range of `i ↦ Matrix.blockDiagonal' (B i)` equals the convex hull of the union of the
block joint numerical ranges. -/
theorem jointNumericalRange_toEuclideanCLM_blockDiagonal'_of_convex {ι κ : Type*} [Fintype κ]
    [DecidableEq κ] {s : κ → Type*} [∀ k, Fintype (s k)] [∀ k, DecidableEq (s k)]
    {B : ι → ∀ k : κ, Matrix (s k) (s k) ℂ}
    (hconv : ∀ k : κ, Convex ℝ (ContinuousLinearMap.jointNumericalRange
      (fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (B i k)))) :
    ContinuousLinearMap.jointNumericalRange
        (fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.blockDiagonal' (B i))) =
      convexHull ℝ (⋃ k : κ, ContinuousLinearMap.jointNumericalRange
        (fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (B i k))) := by
  refine Set.Subset.antisymm ?_
    (convexHull_min ?_ (convex_jointNumericalRange_toEuclideanCLM_blockDiagonal' hconv))
  · intro w hw_mem
    obtain ⟨x, hx, hw⟩ := ContinuousLinearMap.mem_jointNumericalRange_iff.mp hw_mem
    let S : Finset κ := Finset.univ.filter (fun k ↦ blockSlice x k ≠ 0)
    have hsum_S : ∑ k ∈ S, ‖blockSlice x k‖ ^ 2 = 1 := by
      have h1 : ∑ k : κ, ‖blockSlice x k‖ ^ 2 = 1 := by rw [sum_norm_blockSlice_sq, hx, one_pow]
      rw [← h1]
      refine Finset.sum_subset (Finset.subset_univ S) fun k _ hk ↦ ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
      simp [hk]
    let u := fun k : κ ↦ ((‖blockSlice x k‖ : ℂ)⁻¹) • blockSlice x k
    let p := fun k : κ ↦
      WithLp.toLp 2 (fun i ↦ ⟪u k, Matrix.toEuclideanCLM (𝕜 := ℂ) (B i k) (u k)⟫_ℂ)
    have hp_mem : ∀ k ∈ S, p k ∈ convexHull ℝ (⋃ k' : κ,
        ContinuousLinearMap.jointNumericalRange
          (fun i ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (B i k'))) := fun k hk ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have huk : ‖u k‖ = 1 := by
        simp [u, norm_smul, Complex.norm_real, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hk)]
      exact subset_convexHull ℝ _ (Set.mem_iUnion.mpr ⟨k,
        ContinuousLinearMap.mem_jointNumericalRange_iff.mpr ⟨u k, huk, fun _ ↦ rfl⟩⟩)
    have hw_eq : ∑ k ∈ S, (‖blockSlice x k‖ ^ 2) • p k = w := by
      ext i
      rw [hw i, inner_blockDiagonal'_eq_sum_blockSlice]
      have happly : (∑ k ∈ S, (‖blockSlice x k‖ ^ 2 : ℝ) • p k) i =
          ∑ k ∈ S, ((‖blockSlice x k‖ ^ 2 : ℝ) : ℂ) * p k i := by
        simp [WithLp.ofLp_sum, Finset.sum_apply, Complex.real_smul]
      rw [happly]
      refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans
        (Finset.sum_subset (Finset.subset_univ S) fun k _ hk ↦ ?_)
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have hn : (‖blockSlice x k‖ : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)
        dsimp only [p, u]
        rw [map_smul, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal]
        push_cast
        field_simp [hn]
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
        simp [hk]
    rw [← hw_eq]
    exact (convex_convexHull ℝ _).sum_mem (fun k _ ↦ sq_nonneg _) hsum_S hp_mem
  · refine Set.iUnion_subset fun k w hw_k ↦ ?_
    obtain ⟨uk, huk, hw⟩ := ContinuousLinearMap.mem_jointNumericalRange_iff.mp hw_k
    let x : EuclideanSpace ℂ (Σ k', s k') :=
      WithLp.toLp 2 (fun p ↦ if h : p.1 = k then uk (h ▸ p.2) else 0)
    have hslice_eq : blockSlice x k = uk := by ext q; simp [blockSlice, x]
    have hslice_ne : ∀ k' : κ, k' ≠ k → blockSlice x k' = 0 := fun k' hk' ↦ by
      ext q; simp [blockSlice, x, hk']
    have hx_norm : ‖x‖ = 1 := by
      have hsq : ‖x‖ ^ 2 = 1 := by
        rw [← sum_norm_blockSlice_sq x, Finset.sum_eq_single k]
        · rw [hslice_eq, huk, one_pow]
        · intro k' _ hk'; simp [hslice_ne k' hk']
        · exact fun h ↦ (h (Finset.mem_univ k)).elim
      nlinarith [norm_nonneg x]
    refine ContinuousLinearMap.mem_jointNumericalRange_iff.mpr ⟨x, hx_norm, fun i ↦ ?_⟩
    rw [hw i, inner_blockDiagonal'_eq_sum_blockSlice, Finset.sum_eq_single k]
    · rw [hslice_eq]
    · intro k' _ hk'; simp [hslice_ne k' hk']
    · exact fun h ↦ (h (Finset.mem_univ k)).elim

end Matrix
