module

public import PaperLib.LinearAlgebra.Matrix.MMatrixInverse
public import PaperLib.LinearAlgebra.NonnegativeTensor.Primitivity
public import PaperLib.LinearAlgebra.NonnegativeTensor.ZEigenvalue

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Tensor Reindexing, Zero-Based Reducibility, Left/Right Inverses, and M-Tensors

Reusable algebraic and spectral infrastructure for `Hypermatrix m V R := (Fin m → V) → R`:
principal subtensors and index reindexing, Shao permutation similarity `P A Pᵀ = permute σ A`,
zero-based reducibility and weak reducibility, row-diagonal product representations, Liu–Li
left/right `k`-inverses over fields, `Z`- and `M`-tensors, nonsingular `M`-tensors, row-diagonal
matrix equivalences, Neumann-series inverse nonnegativity, nonnegative left inverses, and `Fin 2`/
`Fin 3` witnesses.

## Main declarations

* `Hypermatrix.subtensor`, `Hypermatrix.reindex`, `Hypermatrix.generalMulTensor_permMatrix_conj`.
* `Hypermatrix.IsReducibleOn`, `Hypermatrix.IsWeaklyReducible`,
  `Hypermatrix.IsWeaklyIrreducibleZero`.
* `Hypermatrix.generalMulTensor_ofMatrix_unitTensor`,
  `Hypermatrix.generalMulTensor_unitTensor_ofMatrix_apply`.
* `Hypermatrix.IsLeftInverse`, `Hypermatrix.isLeftInverse_iff`,
  `Hypermatrix.exists_isLeftInverse_iff`, `Hypermatrix.exists_isRightInverse_iff`.
* `Hypermatrix.IsZTensor`, `Hypermatrix.IsMTensor`, `Hypermatrix.IsNonsingularMTensor`,
  `Hypermatrix.isNonsingularMTensor_iff_isUnit_and_inv_nonneg`,
  `Hypermatrix.pos_of_isLeftInverse_of_isWeaklyIrreducibleZero_of_isNonsingularMTensor`,
  `Hypermatrix.isNonsingularMTensor_iff_exists_isLeftInverse_nonneg_of_odd`.

## References

* Jiayu Shao, Lihua You, *On some properties of three different types of triangular blocked
  tensors*, arXiv:1604.08442 (2016) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter
open scoped BigOperators ENNReal Matrix Topology

namespace Hypermatrix
/-! ### Section 1: Principal subtensors, reindexing, and Shao permutation similarity -/

section SubtensorAndReindex
variable {m : ℕ} {U V W R : Type*}
/-- Principal subtensor obtained by restricting all `m` modes of `A` to `I : Set V`. -/
def subtensor (A : Hypermatrix m V R) (I : Set V) : Hypermatrix m I R :=
  fun idx ↦ A (Subtype.val ∘ idx)
theorem subtensor_def (A : Hypermatrix m V R) (I : Set V) :
    subtensor A I = fun idx ↦ A (Subtype.val ∘ idx) := rfl
@[simp, grind =] theorem subtensor_apply (A : Hypermatrix m V R) (I : Set V) (idx : Fin m → I) :
    subtensor A I idx = A (Subtype.val ∘ idx) := rfl
theorem IsSymmetric.subtensor {A : Hypermatrix m V R} (hA : A.IsSymmetric) (I : Set V) :
    (subtensor A I).IsSymmetric := fun σ idx ↦ by
  simpa [subtensor_apply, Function.comp_assoc] using hA σ (Subtype.val ∘ idx)
theorem IsNonneg.subtensor [Zero R] [LE R] {A : Hypermatrix m V R} (hA : A.IsNonneg) (I : Set V) :
    (subtensor A I).IsNonneg := fun idx ↦ hA (Subtype.val ∘ idx)
/-- Reindexing an order-`m` hypermatrix along an equivalence `e : W ≃ V`. -/
def reindex (e : W ≃ V) (A : Hypermatrix m V R) : Hypermatrix m W R := fun idx ↦ A (e ∘ idx)
theorem reindex_def (e : W ≃ V) (A : Hypermatrix m V R) :
    reindex e A = fun idx ↦ A (e ∘ idx) := rfl
@[simp, grind =] theorem reindex_apply (e : W ≃ V) (A : Hypermatrix m V R) (idx : Fin m → W) :
    reindex e A idx = A (e ∘ idx) := rfl
@[simp] theorem reindex_refl (A : Hypermatrix m V R) : reindex (Equiv.refl V) A = A := rfl
theorem reindex_trans (e₁ : U ≃ W) (e₂ : W ≃ V) (A : Hypermatrix m V R) :
    reindex (e₁.trans e₂) A = reindex e₁ (reindex e₂ A) := rfl
@[simp] theorem reindex_symm_reindex (e : W ≃ V) (A : Hypermatrix m V R) :
    reindex e.symm (reindex e A) = A := by ext; simp [Function.comp_def]
@[simp] theorem reindex_reindex_symm (e : W ≃ V) (A : Hypermatrix m W R) :
    reindex e (reindex e.symm A) = A := by ext; simp [Function.comp_def]
theorem reindex_eq_permute (σ : Equiv.Perm V) (A : Hypermatrix m V R) :
    reindex σ A = permute σ A := rfl
theorem isSymmetric_reindex_iff (e : W ≃ V) (A : Hypermatrix m V R) :
    (reindex e A).IsSymmetric ↔ A.IsSymmetric :=
  ⟨fun h σ idx ↦ by simpa [reindex_apply, Function.comp_def] using h σ (e.symm ∘ idx),
   fun h σ idx ↦ h σ (e ∘ idx)⟩
theorem isNonneg_reindex_iff [Zero R] [LE R] (e : W ≃ V) (A : Hypermatrix m V R) :
    (reindex e A).IsNonneg ↔ A.IsNonneg :=
  ⟨fun h idx ↦ by simpa [reindex_apply, Function.comp_def] using h (e.symm ∘ idx),
   fun h idx ↦ h (e ∘ idx)⟩
/-- Reindexing commutes with `(m - 1)`-fold vector contraction. -/
theorem contract_reindex [Fintype V] [Fintype W] [CommSemiring R] (e : W ≃ V)
    (A : Hypermatrix m V R) (x : V → R) :
    contract (reindex e A) (x ∘ e) = (contract A x) ∘ e := by
  cases m with
  | zero => ext; simp
  | succ k =>
    ext w; simp only [contract_apply_succ, reindex_apply, Function.comp_apply]
    let E : (Fin k → W) ≃ (Fin k → V) := Equiv.arrowCongr (Equiv.refl (Fin k)) e
    rw [← Equiv.sum_comp E.symm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hc : e ∘ Fin.cons w (E.symm t) = Fin.cons (e w) t := by
      ext j; cases j using Fin.cases with | zero => rfl | succ l => simp [E]
    have hp : (∏ j : Fin k, x (e (E.symm t j))) = ∏ j : Fin k, x (t j) :=
      Finset.prod_congr rfl fun j _ ↦ by simp [E]
    rw [hc, hp]
/-- Reindexing commutes with Shao's general product. -/
theorem generalMulTensor_reindex [Fintype V] [Fintype W] [CommSemiring R] {r k : ℕ}
    (e : W ≃ V) (A : Hypermatrix (r + 1) V R) (B : Hypermatrix (k + 1) V R) :
    generalMulTensor (reindex e A) (reindex e B) = reindex e (generalMulTensor A B) := by
  ext idx; simp only [generalMulTensor_apply, generalMul_def, reindex_apply, Function.comp_apply]
  let E : (Fin r → W) ≃ (Fin r → V) := Equiv.arrowCongr (Equiv.refl (Fin r)) e
  rw [← Equiv.sum_comp E.symm]; refine Finset.sum_congr rfl fun m' _ ↦ ?_
  have hh : e ∘ Fin.cons (idx 0) (E.symm m') = Fin.cons (e (idx 0)) m' := by
    ext j; cases j using Fin.cases with | zero => rfl | succ l => simp [E]
  have ht : (∏ j : Fin r,
      B (e ∘ Fin.cons (E.symm m' j) fun l ↦ idx (finProdFinEquiv (j, l)).succ)) =
      ∏ j : Fin r, B (Fin.cons (m' j) fun l ↦ e (idx (finProdFinEquiv (j, l)).succ)) :=
    Finset.prod_congr rfl fun j _ ↦ congrArg B <| by
      ext a; cases a using Fin.cases with | zero => simp [E] | succ l => rfl
  rw [hh, ht]
/-- Reindexing `diagonalTensor r d` composes `d` with `e`. -/
theorem diagonalTensor_reindex [DecidableEq V] [DecidableEq W] [Zero R] (e : W ≃ V) (r : ℕ)
    (d : V → R) : reindex e (diagonalTensor r d) = diagonalTensor r (d ∘ e) := by
  ext idx; cases r with
  | zero => simp [diagonalTensor_def]
  | succ k =>
    simp only [reindex_apply, diagonalTensor_apply_of_pos (Nat.succ_pos k), Function.comp_apply,
      e.injective.eq_iff]
/-- Reindexing preserves `unitTensor`. -/
theorem unitTensor_reindex [DecidableEq V] [DecidableEq W] [Zero R] [One R] (e : W ≃ V) (r : ℕ) :
    reindex e (unitTensor r V : Hypermatrix r V R) = unitTensor r W := by
  rw [unitTensor_def, unitTensor_def, diagonalTensor_reindex]; rfl
/-- Eigenpair characterization under reindexing `e : W ≃ V`. -/
theorem isEigenvector_reindex_iff [Fintype V] [Fintype W] [CommSemiring R] (e : W ≃ V)
    (A : Hypermatrix m V R) (μ : R) (x : V → R) :
    (reindex e A).IsEigenvector μ (x ∘ e) ↔ A.IsEigenvector μ x := by
  refine ⟨fun ⟨hne, heq⟩ ↦ ⟨fun hx0 ↦ hne (by rw [hx0]; ext; simp), ?_⟩,
    fun ⟨hne, heq⟩ ↦ ⟨fun hxe0 ↦ hne (funext fun v ↦ by simpa using congrFun hxe0 (e.symm v)), ?_⟩⟩
  · ext v; have hv := congrFun heq (e.symm v); rw [contract_reindex] at hv
    simpa [Function.comp_def, powVec_apply] using hv
  · rw [contract_reindex, heq]; ext w; simp [powVec_apply]
/-- Eigenvalues are invariant under reindexing. -/
theorem isEigenvalue_reindex_iff [Fintype V] [Fintype W] [CommSemiring R] (e : W ≃ V)
    (A : Hypermatrix m V R) (μ : R) : (reindex e A).IsEigenvalue μ ↔ A.IsEigenvalue μ :=
  ⟨fun ⟨y, hy⟩ ↦ ⟨y ∘ e.symm, (isEigenvector_reindex_iff e A μ (y ∘ e.symm)).mp <| by
    have hcomp : (y ∘ e.symm) ∘ e = y := by ext; simp
    rwa [hcomp]⟩,
   fun ⟨x, hx⟩ ↦ ⟨x ∘ e, (isEigenvector_reindex_iff e A μ x).mpr hx⟩⟩
/-- Reindexing along any equivalence preserves the spectral radius. -/
theorem spectralRadius_reindex [Fintype V] [Fintype W] (e : W ≃ V) (A : Hypermatrix m V ℝ) :
    (reindex e A).spectralRadius = A.spectralRadius := by
  simp only [spectralRadius_def]; congr 1; ext t
  exact exists_congr fun μ ↦ and_congr_left fun _ ↦ isEigenvalue_reindex_iff e (toComplex A) μ
end SubtensorAndReindex

section PermutationSimilarity
variable {V R : Type*}
private lemma permMatrix_apply_ite [DecidableEq V] [Zero R] [One R] (σ : Equiv.Perm V)
    (i j : V) : σ.permMatrix R i j = if σ i = j then 1 else 0 := by
  rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  by_cases h : σ i = j <;> simp [h]
private lemma cast_finProdFinEquiv_zero {d : ℕ} (h : d + 1 = 1 * d + 1) (l : Fin d) :
    Fin.cast h l.succ = (finProdFinEquiv ((0 : Fin 1), l)).succ := by ext; simp [finProdFinEquiv]
private lemma cast_finProdFinEquiv_one {d : ℕ} (h : d + 1 = d * 1 + 1) (j : Fin d) :
    Fin.cast h j.succ = (finProdFinEquiv (j, (0 : Fin 1))).succ := by ext; simp [finProdFinEquiv]
/-- Left multiplication of an order-`(d + 1)` hypermatrix `A` by `ofMatrix P`. -/
theorem generalMulTensor_ofMatrix_left [Fintype V] [CommSemiring R] {d : ℕ} (P : Matrix V V R)
    (A : Hypermatrix (d + 1) V R) (idx : Fin (1 * d + 1) → V) :
    generalMulTensor (ofMatrix P) A idx = ∑ v : V, P (idx 0) v *
      A (Fin.cons v (Fin.tail (idx ∘ Fin.cast (by omega : d + 1 = 1 * d + 1)))) := by
  rw [generalMulTensor_apply, generalMul_def, ← (Equiv.funUnique (Fin 1) V).symm.sum_comp]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hL : ofMatrix P (Fin.cons (idx 0) ((Equiv.funUnique (Fin 1) V).symm v)) = P (idx 0) v := by
    simp [ofMatrix_apply]
  have hR : (∏ j : Fin 1, A (Fin.cons (((Equiv.funUnique (Fin 1) V).symm v) j)
      fun l : Fin d ↦ idx (finProdFinEquiv (j, l)).succ)) =
      A (Fin.cons v (Fin.tail (idx ∘ Fin.cast (by omega : d + 1 = 1 * d + 1)))) := by
    rw [Fin.prod_univ_one]; congr 1
  rw [hL, hR]
variable [DecidableEq V] [Fintype V] [CommSemiring R]
/-- Left Shao multiplication of `A` by `ofMatrix (σ.permMatrix R)` applies `σ` to mode `0`. -/
theorem generalMulTensor_ofMatrix_permMatrix_left {d : ℕ} (σ : Equiv.Perm V)
    (A : Hypermatrix (d + 1) V R) :
    generalMulTensor (ofMatrix (σ.permMatrix R)) A =
      castOrder (by omega : d + 1 = 1 * d + 1)
        (fun idx : Fin (d + 1) → V ↦ A (Fin.cons (σ (idx 0)) (Fin.tail idx))) := by
  ext idx; rw [generalMulTensor_ofMatrix_left, castOrder_apply, Finset.sum_eq_single (σ (idx 0))]
  · rw [permMatrix_apply_ite]; simp
  · intro v _ hv
    rw [permMatrix_apply_ite, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hv, zero_mul]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim
/-- Right Shao multiplication of `A` by `ofMatrix (σ.permMatrix R)ᵀ` applies `σ` to modes `1..d`. -/
theorem generalMulTensor_ofMatrix_permMatrix_right {d : ℕ} (σ : Equiv.Perm V)
    (A : Hypermatrix (d + 1) V R) :
    generalMulTensor A (ofMatrix (σ.permMatrix R)ᵀ) =
      castOrder (by omega : d + 1 = d * 1 + 1)
        (fun idx : Fin (d + 1) → V ↦ A (Fin.cons (idx 0) (σ ∘ Fin.tail idx))) := by
  ext idx; rw [generalMulTensor_apply, generalMul_def, castOrder_apply]
  let m₀ : Fin d → V := fun j ↦ σ (idx (finProdFinEquiv (j, (0 : Fin 1))).succ)
  rw [Finset.sum_eq_single m₀]
  · have hprod : (∏ j : Fin d, ofMatrix (σ.permMatrix R)ᵀ
        (Fin.cons (m₀ j) fun l : Fin 1 ↦ idx (finProdFinEquiv (j, l)).succ)) = 1 :=
      Finset.prod_eq_one fun j _ ↦ by
        rw [ofMatrix_apply, Matrix.transpose_apply, permMatrix_apply_ite]; simp [m₀]
    rw [hprod, mul_one]; congr 1; ext a; cases a using Fin.cases with
    | zero => rfl
    | succ j =>
      simp only [Fin.cons_succ, Function.comp_apply, Fin.tail, m₀]
      rw [cast_finProdFinEquiv_one (by omega : d + 1 = d * 1 + 1) j]
  · intro m _ hm
    obtain ⟨j₀, hj₀⟩ : ∃ j : Fin d, m j ≠ m₀ j := by
      by_contra hall; push Not at hall; exact hm (funext hall)
    have hzero : (∏ j : Fin d, ofMatrix (σ.permMatrix R)ᵀ
        (Fin.cons (m j) fun l : Fin 1 ↦ idx (finProdFinEquiv (j, l)).succ)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      have h1 : (1 : Fin 2) = Fin.succ (0 : Fin 1) := rfl
      rw [ofMatrix_apply, Matrix.transpose_apply, permMatrix_apply_ite, h1, Fin.cons_succ]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hj₀
    rw [hzero, mul_zero]
  · intro hmem; exact (hmem (Finset.mem_univ m₀)).elim
/-- **Shao permutation similarity formula**: `P A Pᵀ = permute σ A` for `P = σ.permMatrix R`. -/
theorem generalMulTensor_permMatrix_conj {d : ℕ} (σ : Equiv.Perm V) (A : Hypermatrix (d + 1) V R) :
    castOrder (by omega : 1 * d * 1 + 1 = d + 1)
        (generalMulTensor (generalMulTensor (ofMatrix (σ.permMatrix R)) A)
          (ofMatrix (σ.permMatrix R)ᵀ)) = permute σ A := by
  rw [generalMulTensor_ofMatrix_permMatrix_left]; ext idx
  rw [castOrder_apply, generalMulTensor_ofMatrix_permMatrix_right, castOrder_apply, castOrder_apply,
    permute_apply]
  congr 1; ext a; cases a using Fin.cases with | zero => rfl | succ j => rfl

/-- Simultaneous mode permutation `B = permute σ A` is equivalent to conjugation `B = P A Pᵀ`. -/
theorem exists_perm_permute_iff_exists_permMatrix {d : ℕ} (A B : Hypermatrix (d + 1) V R) :
    (∃ σ : Equiv.Perm V, B = permute σ A) ↔
      ∃ P : Matrix V V R, P.IsPermutationMatrix ∧
        B = castOrder (by omega : 1 * d * 1 + 1 = d + 1)
          (generalMulTensor (generalMulTensor (ofMatrix P) A) (ofMatrix Pᵀ)) :=
  ⟨by rintro ⟨σ, rfl⟩
      exact ⟨σ.permMatrix R, ⟨σ, rfl⟩, (generalMulTensor_permMatrix_conj σ A).symm⟩,
   by rintro ⟨_, ⟨σ, rfl⟩, rfl⟩
      exact ⟨σ, generalMulTensor_permMatrix_conj σ A⟩⟩
end PermutationSimilarity

/-! ### Section 2: Zero-based reducibility and weak reducibility -/

section WeakReducibility
variable {m : ℕ} {V W R : Type*}

/-- `A` is Chang–Pearson–Zhang reducible on `I : Set V`. -/
def IsReducibleOn [Zero R] (A : Hypermatrix m V R) (I : Set V) : Prop :=
  ∃ hm : 0 < m, I.Nonempty ∧ I ≠ Set.univ ∧
    ∀ idx : Fin m → V, idx ⟨0, hm⟩ ∈ I → (∀ k : Fin m, k ≠ ⟨0, hm⟩ → idx k ∉ I) → A idx = 0
theorem isReducibleOn_def [Zero R] (A : Hypermatrix m V R) (I : Set V) :
    A.IsReducibleOn I ↔ ∃ hm : 0 < m, I.Nonempty ∧ I ≠ Set.univ ∧
      ∀ idx : Fin m → V, idx ⟨0, hm⟩ ∈ I → (∀ k : Fin m, k ≠ ⟨0, hm⟩ → idx k ∉ I) → A idx = 0 :=
  Iff.rfl
@[simp, grind =] theorem isReducibleOn_iff [Zero R] (A : Hypermatrix m V R) (I : Set V) :
    A.IsReducibleOn I ↔ ∃ hm : 0 < m, I.Nonempty ∧ I ≠ Set.univ ∧
      ∀ idx : Fin m → V, idx ⟨0, hm⟩ ∈ I → (∀ k : Fin m, k ≠ ⟨0, hm⟩ → idx k ∉ I) → A idx = 0 :=
  Iff.rfl
/-- `A.IsReducible` holds iff `A.IsReducibleOn I` holds for some `I : Set V`. -/
theorem isReducible_iff_exists_isReducibleOn [Zero R] (A : Hypermatrix m V R) :
    A.IsReducible ↔ ∃ I : Set V, A.IsReducibleOn I :=
  ⟨fun ⟨hm, I, hne, hu, h0⟩ ↦ ⟨I, hm, hne, hu, h0⟩, fun ⟨I, hm, hne, hu, h0⟩ ↦ ⟨hm, I, hne, hu, h0⟩⟩
/-- `A` is weakly reducible on `I : Set V` (`A idx = 0` if `idx 0 ∈ I` and some `idx k ∉ I`). -/
def IsWeaklyReducibleOn [Zero R] (A : Hypermatrix m V R) (I : Set V) : Prop :=
  ∃ hm : 0 < m, I.Nonempty ∧ I ≠ Set.univ ∧
    ∀ idx : Fin m → V, idx ⟨0, hm⟩ ∈ I → (∃ k : Fin m, k ≠ ⟨0, hm⟩ ∧ idx k ∉ I) → A idx = 0
theorem isWeaklyReducibleOn_def [Zero R] (A : Hypermatrix m V R) (I : Set V) :
    A.IsWeaklyReducibleOn I ↔ ∃ hm : 0 < m, I.Nonempty ∧ I ≠ Set.univ ∧
      ∀ idx : Fin m → V, idx ⟨0, hm⟩ ∈ I → (∃ k : Fin m, k ≠ ⟨0, hm⟩ ∧ idx k ∉ I) → A idx = 0 :=
  Iff.rfl
@[simp, grind =] theorem isWeaklyReducibleOn_iff [Zero R] (A : Hypermatrix m V R) (I : Set V) :
    A.IsWeaklyReducibleOn I ↔ ∃ hm : 0 < m, I.Nonempty ∧ I ≠ Set.univ ∧
      ∀ idx : Fin m → V, idx ⟨0, hm⟩ ∈ I → (∃ k : Fin m, k ≠ ⟨0, hm⟩ ∧ idx k ∉ I) → A idx = 0 :=
  Iff.rfl
/-- `A` is weakly reducible over `[Zero R]` if `A.IsWeaklyReducibleOn I` for some `I`. -/
def IsWeaklyReducible [Zero R] (A : Hypermatrix m V R) : Prop :=
  ∃ I : Set V, A.IsWeaklyReducibleOn I
theorem isWeaklyReducible_def [Zero R] (A : Hypermatrix m V R) :
    A.IsWeaklyReducible ↔ ∃ I : Set V, A.IsWeaklyReducibleOn I := Iff.rfl
@[simp, grind =] theorem isWeaklyReducible_iff [Zero R] (A : Hypermatrix m V R) :
    A.IsWeaklyReducible ↔ ∃ I : Set V, A.IsWeaklyReducibleOn I := Iff.rfl
/-- `A` is zero-based weakly irreducible over `[Zero R]` if `A` is not weakly reducible. -/
def IsWeaklyIrreducibleZero [Zero R] (A : Hypermatrix m V R) : Prop := ¬ A.IsWeaklyReducible
theorem isWeaklyIrreducibleZero_def [Zero R] (A : Hypermatrix m V R) :
    A.IsWeaklyIrreducibleZero ↔ ¬ A.IsWeaklyReducible := Iff.rfl
@[simp, grind =] theorem isWeaklyIrreducibleZero_iff [Zero R] (A : Hypermatrix m V R) :
    A.IsWeaklyIrreducibleZero ↔ ¬ A.IsWeaklyReducible := Iff.rfl
/-- Positive-order characterization of `Hypermatrix.IsWeaklyIrreducibleZero`. -/
theorem isWeaklyIrreducibleZero_iff_of_pos [Zero R] (hm : 0 < m) (A : Hypermatrix m V R) :
    A.IsWeaklyIrreducibleZero ↔ ∀ I : Set V, I.Nonempty → I ≠ Set.univ →
      ∃ idx : Fin m → V, idx ⟨0, hm⟩ ∈ I ∧ (∃ k : Fin m, k ≠ ⟨0, hm⟩ ∧ idx k ∉ I) ∧ A idx ≠ 0 := by
  constructor
  · intro h I hne hu; by_contra hno; apply h
    refine ⟨I, hm, hne, hu, fun idx h0 ⟨k, hk, hnk⟩ ↦ ?_⟩
    by_contra hne0; exact hno ⟨idx, h0, ⟨k, hk, hnk⟩, hne0⟩
  · rintro h ⟨I, _, hne, hu, hzero⟩
    obtain ⟨idx, h0, ⟨k, hk, hnk⟩, hne0⟩ := h I hne hu; exact hne0 (hzero idx h0 ⟨k, hk, hnk⟩)
/-- For `2 ≤ m`, weak reducibility on `I` implies Chang–Pearson–Zhang reducibility on `I`. -/
theorem IsWeaklyReducibleOn.isReducibleOn [Zero R] (hm : 2 ≤ m) {A : Hypermatrix m V R}
    {I : Set V} (h : A.IsWeaklyReducibleOn I) : A.IsReducibleOn I := by
  obtain ⟨hm0, hne, hu, hzero⟩ := h
  refine ⟨hm0, hne, hu, fun idx h0 hall ↦ hzero idx h0 ⟨⟨1, by omega⟩, ?_, hall _ ?_⟩⟩ <;>
    exact fun heq ↦ by have := congrArg Fin.val heq; simp at this
/-- For `2 ≤ m`, every weakly reducible hypermatrix is reducible. -/
theorem IsWeaklyReducible.isReducible [Zero R] (hm : 2 ≤ m) {A : Hypermatrix m V R}
    (h : A.IsWeaklyReducible) : A.IsReducible :=
  let ⟨I, hI⟩ := h; (isReducible_iff_exists_isReducibleOn A).mpr ⟨I, hI.isReducibleOn hm⟩
/-- For `2 ≤ m`, every irreducible hypermatrix is zero-based weakly irreducible. -/
theorem IsIrreducible.isWeaklyIrreducibleZero [Zero R] (hm : 2 ≤ m) {A : Hypermatrix m V R}
    (h : A.IsIrreducible) : A.IsWeaklyIrreducibleZero := fun hwr ↦ h (hwr.isReducible hm)
/-- On nonnegative tensors of positive order, `IsWeaklyIrreducibleZero ↔ IsWeaklyIrreducible`. -/
theorem isWeaklyIrreducibleZero_iff_isWeaklyIrreducible [Zero R] [PartialOrder R] (hm : 0 < m)
    {A : Hypermatrix m V R} (hA : A.IsNonneg) :
    A.IsWeaklyIrreducibleZero ↔ A.IsWeaklyIrreducible := by
  rw [isWeaklyIrreducibleZero_iff_of_pos hm, isWeaklyIrreducible_iff_of_pos hm]
  refine forall₃_congr fun I _ _ ↦ ⟨fun ⟨idx, h0, ⟨k, _, hnk⟩, hne⟩ ↦
    ⟨idx, lt_of_le_of_ne (hA idx) hne.symm, h0, k, hnk⟩, fun ⟨idx, hpos, h0, k, hnk⟩ ↦
    ⟨idx, h0, ⟨k, fun h ↦ hnk (h ▸ h0), hnk⟩, ne_of_gt hpos⟩⟩
/-- Every hypermatrix on a subsingleton index type is irreducible. -/
theorem isIrreducible_of_subsingleton [Subsingleton V] [Zero R] (A : Hypermatrix m V R) :
    A.IsIrreducible := by
  rw [isIrreducible_iff, isReducible_iff]; rintro ⟨_, I, ⟨a, ha⟩, hu, _⟩
  exact hu (Set.eq_univ_iff_forall.mpr fun b ↦ Subsingleton.elim b a ▸ ha)
/-- Every hypermatrix on a subsingleton index type is zero-based weakly irreducible. -/
theorem isWeaklyIrreducibleZero_of_subsingleton [Subsingleton V] [Zero R] (A : Hypermatrix m V R) :
    A.IsWeaklyIrreducibleZero := by
  rintro ⟨I, _, ⟨a, ha⟩, hu, _⟩
  exact hu (Set.eq_univ_iff_forall.mpr fun b ↦ Subsingleton.elim b a ▸ ha)
private lemma image_nonempty_iff {e : W ≃ V} {I : Set W} : (e '' I).Nonempty ↔ I.Nonempty :=
  ⟨fun ⟨_, w, hw, _⟩ ↦ ⟨w, hw⟩, fun ⟨w, hw⟩ ↦ ⟨e w, w, hw, rfl⟩⟩
private lemma image_ne_univ_iff {e : W ≃ V} {I : Set W} : e '' I ≠ Set.univ ↔ I ≠ Set.univ := by
  refine not_congr ⟨fun h ↦ Set.eq_univ_iff_forall.mpr fun w ↦ ?_,
    fun h ↦ Set.eq_univ_iff_forall.mpr fun v ↦ ⟨e.symm v, h ▸ Set.mem_univ _, e.apply_symm_apply v⟩⟩
  rcases (h ▸ Set.mem_univ (e w) : e w ∈ e '' I) with ⟨w', hw', hw'e⟩; rwa [← e.injective hw'e]
private lemma image_symm_image {e : W ≃ V} (J : Set V) : e '' (e.symm '' J) = J := by
  ext v; exact ⟨fun ⟨_, ⟨_, hu, hu'⟩, hv⟩ ↦ by simpa [← hv, ← hu'] using hu,
    fun hv ↦ ⟨e.symm v, ⟨v, hv, rfl⟩, e.apply_symm_apply v⟩⟩
/-- Reindexing along `e : W ≃ V` transforms `IsReducibleOn I` to `IsReducibleOn (e '' I)`. -/
theorem isReducibleOn_reindex_iff [Zero R] (e : W ≃ V) (A : Hypermatrix m V R) (I : Set W) :
    (reindex e A).IsReducibleOn I ↔ A.IsReducibleOn (e '' I) := by
  refine exists_congr fun hm ↦ and_congr image_nonempty_iff.symm
    (and_congr image_ne_univ_iff.symm ⟨fun h idx h0 hall ↦ ?_, fun h idx h0 hall ↦ ?_⟩)
  · rcases h0 with ⟨w, hwI, hwe⟩
    simpa [reindex_apply, Function.comp_def] using h (e.symm ∘ idx) (by simpa [← hwe] using hwI)
      fun k hk hmem ↦ hall k hk ⟨_, hmem, e.apply_symm_apply _⟩
  · exact h (e ∘ idx) ⟨idx ⟨0, hm⟩, h0, rfl⟩
      fun k hk ⟨u, huI, hue⟩ ↦ hall k hk (e.injective hue ▸ huI)
/-- Reindexing along `e` transforms `IsWeaklyReducibleOn I` to `IsWeaklyReducibleOn (e '' I)`. -/
theorem isWeaklyReducibleOn_reindex_iff [Zero R] (e : W ≃ V) (A : Hypermatrix m V R) (I : Set W) :
    (reindex e A).IsWeaklyReducibleOn I ↔ A.IsWeaklyReducibleOn (e '' I) := by
  refine exists_congr fun hm ↦ and_congr image_nonempty_iff.symm
    (and_congr image_ne_univ_iff.symm ⟨fun h idx h0 ⟨k, hk, hnk⟩ ↦ ?_,
      fun h idx h0 ⟨k, hk, hnk⟩ ↦ ?_⟩)
  · rcases h0 with ⟨w, hwI, hwe⟩
    simpa [reindex_apply, Function.comp_def] using h (e.symm ∘ idx) (by simpa [← hwe] using hwI)
      ⟨k, hk, fun hmem ↦ hnk ⟨_, hmem, e.apply_symm_apply _⟩⟩
  · exact h (e ∘ idx) ⟨idx ⟨0, hm⟩, h0, rfl⟩
      ⟨k, hk, fun ⟨u, huI, hue⟩ ↦ hnk (e.injective hue ▸ huI)⟩
/-- Reindexing preserves and reflects reducibility. -/
theorem isReducible_reindex_iff [Zero R] (e : W ≃ V) (A : Hypermatrix m V R) :
    (reindex e A).IsReducible ↔ A.IsReducible := by
  rw [isReducible_iff_exists_isReducibleOn, isReducible_iff_exists_isReducibleOn]
  exact ⟨fun ⟨I, hI⟩ ↦ ⟨e '' I, (isReducibleOn_reindex_iff e A I).mp hI⟩,
    fun ⟨J, hJ⟩ ↦ ⟨e.symm '' J, (isReducibleOn_reindex_iff e A (e.symm '' J)).mpr
      (by rwa [image_symm_image])⟩⟩
/-- Reindexing preserves and reflects Chang–Pearson–Zhang irreducibility. -/
theorem isIrreducible_reindex_iff [Zero R] (e : W ≃ V) (A : Hypermatrix m V R) :
    (reindex e A).IsIrreducible ↔ A.IsIrreducible := by
  rw [isIrreducible_iff, isIrreducible_iff, isReducible_reindex_iff]
/-- Reindexing preserves and reflects weak reducibility. -/
theorem isWeaklyReducible_reindex_iff [Zero R] (e : W ≃ V) (A : Hypermatrix m V R) :
    (reindex e A).IsWeaklyReducible ↔ A.IsWeaklyReducible :=
  ⟨fun ⟨I, hI⟩ ↦ ⟨e '' I, (isWeaklyReducibleOn_reindex_iff e A I).mp hI⟩,
   fun ⟨J, hJ⟩ ↦ ⟨e.symm '' J, (isWeaklyReducibleOn_reindex_iff e A (e.symm '' J)).mpr
     (by rwa [image_symm_image])⟩⟩
/-- Reindexing preserves and reflects zero-based weak irreducibility. -/
theorem isWeaklyIrreducibleZero_reindex_iff [Zero R] (e : W ≃ V) (A : Hypermatrix m V R) :
    (reindex e A).IsWeaklyIrreducibleZero ↔ A.IsWeaklyIrreducibleZero := by
  rw [isWeaklyIrreducibleZero_iff, isWeaklyIrreducibleZero_iff, isWeaklyReducible_reindex_iff]
/-- Reindexing preserves and reflects `Hypermatrix.IsWeaklyIrreducible`. -/
theorem isWeaklyIrreducible_reindex_iff [Zero R] [LT R] (e : W ≃ V) (A : Hypermatrix m V R) :
    (reindex e A).IsWeaklyIrreducible ↔ A.IsWeaklyIrreducible := by
  refine ⟨fun h J hne hu ↦ ?_, fun h I hne hu ↦ ?_⟩
  · obtain ⟨idx, hidx, ⟨hm, h0⟩, k, hnk⟩ := h (e.symm '' J)
      (image_nonempty_iff.mpr hne) (image_ne_univ_iff.mpr hu)
    refine ⟨e ∘ idx, hidx, ⟨hm, ?_⟩, k, fun hm ↦ hnk ⟨e (idx k), hm, e.symm_apply_apply _⟩⟩
    rcases h0 with ⟨v, hv, hve⟩
    have hev : e (idx ⟨0, hm⟩) = v := by simpa using congrArg e hve.symm
    simpa [hev] using hv
  · obtain ⟨idx, hidx, ⟨hm, h0⟩, k, hnk⟩ := h (e '' I)
      (image_nonempty_iff.mpr hne) (image_ne_univ_iff.mpr hu)
    refine ⟨e.symm ∘ idx, by simpa [reindex_apply, Function.comp_def] using hidx, ⟨hm, ?_⟩, k,
      fun hm ↦ hnk ⟨e.symm (idx k), hm, e.apply_symm_apply _⟩⟩
    rcases h0 with ⟨w, hw, hwe⟩; simpa [← hwe] using hw
/-- Permutation invariance of `IsReducibleOn`, `IsWeaklyReducibleOn`, and global properties. -/
theorem isReducibleOn_permute_iff [Zero R] (σ : Equiv.Perm V) (A : Hypermatrix m V R) (I : Set V) :
    (permute σ A).IsReducibleOn I ↔ A.IsReducibleOn (σ '' I) := isReducibleOn_reindex_iff σ A I
theorem isWeaklyReducibleOn_permute_iff [Zero R] (σ : Equiv.Perm V) (A : Hypermatrix m V R)
    (I : Set V) : (permute σ A).IsWeaklyReducibleOn I ↔ A.IsWeaklyReducibleOn (σ '' I) :=
  isWeaklyReducibleOn_reindex_iff σ A I
theorem isReducible_permute_iff [Zero R] (σ : Equiv.Perm V) (A : Hypermatrix m V R) :
    (permute σ A).IsReducible ↔ A.IsReducible := isReducible_reindex_iff σ A
theorem isIrreducible_permute_iff [Zero R] (σ : Equiv.Perm V) (A : Hypermatrix m V R) :
    (permute σ A).IsIrreducible ↔ A.IsIrreducible := isIrreducible_reindex_iff σ A
theorem isWeaklyReducible_permute_iff [Zero R] (σ : Equiv.Perm V) (A : Hypermatrix m V R) :
    (permute σ A).IsWeaklyReducible ↔ A.IsWeaklyReducible := isWeaklyReducible_reindex_iff σ A
theorem isWeaklyIrreducibleZero_permute_iff [Zero R] (σ : Equiv.Perm V) (A : Hypermatrix m V R) :
    (permute σ A).IsWeaklyIrreducibleZero ↔ A.IsWeaklyIrreducibleZero :=
  isWeaklyIrreducibleZero_reindex_iff σ A
theorem isWeaklyIrreducible_permute_iff [Zero R] [LT R] (σ : Equiv.Perm V)
    (A : Hypermatrix m V R) : (permute σ A).IsWeaklyIrreducible ↔ A.IsWeaklyIrreducible :=
  isWeaklyIrreducible_reindex_iff σ A
end WeakReducibility

/-! ### Section 3: Row-diagonal product representation and `unitTensor * ofMatrix` -/

section RowDiagonalRepresentation
variable {V R : Type*}
private lemma ofMajorizationMatrix_apply_of_tail_eq [Zero R] {m : ℕ} (hm : 2 ≤ m)
    (M : Matrix V V R) (idx : Fin m → V)
    (htail : ∀ j k : Fin m, (j : ℕ) ≠ 0 → (k : ℕ) ≠ 0 → idx j = idx k) :
    ofMajorizationMatrix m M idx = M (idx ⟨0, by omega⟩) (idx ⟨1, by omega⟩) := by
  classical
  rw [ofMajorizationMatrix_apply]; split_ifs <;> first | rfl | omega
private lemma ofMajorizationMatrix_apply_of_tail_ne [Zero R] {m : ℕ} (M : Matrix V V R)
    (idx : Fin m → V) (htail : ¬ ∀ j k : Fin m, (j : ℕ) ≠ 0 → (k : ℕ) ≠ 0 → idx j = idx k) :
    ofMajorizationMatrix m M idx = 0 := by
  classical
  rw [ofMajorizationMatrix_apply]; split_ifs <;> rfl
/-- Any majorization-supported tensor (`2 ≤ m`) equals
`ofMajorizationMatrix m (majorizationMatrix A)`. -/
theorem eq_ofMajorizationMatrix_of_isMajorizationSupported {m : ℕ} [Zero R] (hm : 2 ≤ m)
    {A : Hypermatrix m V R} (hsupp : A.IsMajorizationSupported) :
    A = ofMajorizationMatrix m (majorizationMatrix A) := by
  ext idx; have h0 : 0 < m := by omega
  have h1 : 1 < m := by omega
  by_cases htail : ∀ j k : Fin m, (j : ℕ) ≠ 0 → (k : ℕ) ≠ 0 → idx j = idx k
  · have hidx : idx = majorizationIdx m (idx ⟨0, h0⟩) (idx ⟨1, h1⟩) := by
      ext j; by_cases hj : (j : ℕ) = 0
      · rw [show j = ⟨0, h0⟩ from Fin.ext hj]; simp
      · simp [hj, htail j ⟨1, h1⟩ hj Nat.one_ne_zero]
    rw [ofMajorizationMatrix_apply_of_tail_eq hm _ _ htail, majorizationMatrix_apply, ← hidx]
  · rw [ofMajorizationMatrix_apply_of_tail_ne _ _ htail, hsupp idx]
    push Not at htail; rcases htail with ⟨j, k, hj, hk, hjk⟩; exact ⟨j, k, hj, hk, hjk⟩
variable [Fintype V] [DecidableEq V] [CommSemiring R]
/-- Left multiplication of `unitTensor (d + 1) V` by `ofMatrix P` (`1 ≤ d`) yields
`ofMajorizationMatrix (d + 1) P`. -/
theorem generalMulTensor_ofMatrix_unitTensor {d : ℕ} (hd : 1 ≤ d) (P : Matrix V V R) :
    generalMulTensor (ofMatrix P) (unitTensor (d + 1) V) =
      castOrder (by omega : d + 1 = 1 * d + 1) (ofMajorizationMatrix (d + 1) P) := by
  ext idx; rw [generalMulTensor_ofMatrix_left, castOrder_apply]
  let idx' : Fin (d + 1) → V := idx ∘ Fin.cast (by omega : d + 1 = 1 * d + 1)
  have h1 : 1 < d + 1 := by omega
  change (∑ v : V, P (idx 0) v * unitTensor (d + 1) V (Fin.cons v (Fin.tail idx'))) =
    ofMajorizationMatrix (d + 1) P idx'
  by_cases htail : ∀ j k : Fin (d + 1), (j : ℕ) ≠ 0 → (k : ℕ) ≠ 0 → idx' j = idx' k
  · have hconst : ∀ l : Fin d, Fin.tail idx' l = idx' ⟨1, h1⟩ := fun l ↦
      htail l.succ ⟨1, h1⟩ (Nat.succ_ne_zero l) Nat.one_ne_zero
    rw [Finset.sum_eq_single (idx' ⟨1, h1⟩)]
    · have hu : (unitTensor (d + 1) V : Hypermatrix (d + 1) V R)
          (Fin.cons (idx' ⟨1, h1⟩) (Fin.tail idx')) = 1 := by
        rw [unitTensor_apply_of_pos (Nat.succ_pos d)]; split_ifs with h
        · rfl
        · exact absurd (fun j ↦ by
            cases j using Fin.cases with | zero => rfl | succ l => exact hconst l) h
      rw [hu, mul_one, ofMajorizationMatrix_apply_of_tail_eq (by omega) _ _ htail]; rfl
    · intro v _ hv
      have hne : Fin.cons v (Fin.tail idx') (0 : Fin (d + 1)) ≠
          Fin.cons v (Fin.tail idx') (Fin.succ ⟨0, hd⟩) := by
        simp only [Fin.cons_zero, Fin.cons_succ, hconst ⟨0, hd⟩]; exact hv
      rw [unitTensor_def, diagonalTensor_apply_of_ne (fun _ ↦ (1 : R)) hne, mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · rw [ofMajorizationMatrix_apply_of_tail_ne _ _ htail]
    refine Finset.sum_eq_zero fun v _ ↦ ?_; push Not at htail; rcases htail with ⟨j, k, hj, hk, hjk⟩
    cases j using Fin.cases with
    | zero => exact absurd rfl hj
    | succ j' => cases k using Fin.cases with
      | zero => exact absurd rfl hk
      | succ k' =>
        rw [unitTensor_def, diagonalTensor_apply_of_ne (fun _ ↦ (1 : R))
          (j := j'.succ) (k := k'.succ) (by simpa [Fin.cons_succ, Fin.tail] using hjk), mul_zero]
/-- `ofMajorizationMatrix (d + 1) P` (`1 ≤ d`) equals `ofMatrix P * unitTensor (d + 1) V`. -/
theorem ofMajorizationMatrix_eq_generalMulTensor {d : ℕ} (hd : 1 ≤ d) (P : Matrix V V R) :
    ofMajorizationMatrix (d + 1) P =
      castOrder (by omega : 1 * d + 1 = d + 1)
        (generalMulTensor (ofMatrix P) (unitTensor (d + 1) V)) := by
  rw [generalMulTensor_ofMatrix_unitTensor hd P, castOrder_castOrder, castOrder_rfl]
/-- For `1 ≤ d`, `A` is majorization-supported iff `A = ofMatrix P * unitTensor (d + 1) V`. -/
theorem isMajorizationSupported_iff_exists_matrix_mul_unitTensor {d : ℕ} (hd : 1 ≤ d)
    (A : Hypermatrix (d + 1) V R) :
    A.IsMajorizationSupported ↔ ∃ P : Matrix V V R,
      A = castOrder (by omega : 1 * d + 1 = d + 1)
        (generalMulTensor (ofMatrix P) (unitTensor (d + 1) V)) :=
  ⟨fun h ↦ ⟨majorizationMatrix A,
      (eq_ofMajorizationMatrix_of_isMajorizationSupported (by omega) h).trans
        (ofMajorizationMatrix_eq_generalMulTensor hd _)⟩,
   fun ⟨P, h⟩ ↦ by
    rw [h, ← ofMajorizationMatrix_eq_generalMulTensor hd]
    exact isMajorizationSupported_ofMajorizationMatrix _ _⟩
/-- Recovering `P` as the majorization matrix of `ofMatrix P * unitTensor (d + 1) V` (`1 ≤ d`). -/
theorem majorizationMatrix_castOrder_generalMulTensor_ofMatrix_unitTensor {d : ℕ} (hd : 1 ≤ d)
    (P : Matrix V V R) :
    majorizationMatrix (castOrder (by omega : 1 * d + 1 = d + 1)
      (generalMulTensor (ofMatrix P) (unitTensor (d + 1) V))) = P := by
  rw [← ofMajorizationMatrix_eq_generalMulTensor hd]
  exact majorizationMatrix_ofMajorizationMatrix (by omega) P
/-- Exact entry formula for `unitTensor (k + 1) V * ofMatrix Q` (`k : ℕ`). -/
theorem generalMulTensor_unitTensor_ofMatrix_apply (k : ℕ) (Q : Matrix V V R) (i : V)
    (t : Fin k → V) :
    (castOrder (by omega : k * 1 + 1 = k + 1)
      (generalMulTensor (unitTensor (k + 1) V) (ofMatrix Q))) (Fin.cons i t) =
      ∏ j : Fin k, Q i (t j) := by
  have h0 : (Fin.cons i t ∘ Fin.cast (by omega : k * 1 + 1 = k + 1)) 0 = i := by
    simp only [Function.comp_apply, Fin.cast_zero, Fin.cons_zero]
  rw [castOrder_apply, generalMulTensor_apply, generalMul_def,
    Finset.sum_eq_single (fun _ : Fin k ↦ i)]
  · have hu : (unitTensor (k + 1) V : Hypermatrix (k + 1) V R) (Fin.cons i fun _ : Fin k ↦ i) =
        1 := by
      rw [unitTensor_apply_of_pos (Nat.succ_pos k)]; split_ifs with h
      · rfl
      · exact absurd (fun a ↦ by cases a using Fin.cases <;> rfl) h
    rw [h0, hu, one_mul]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    have h1 : (1 : Fin 2) = Fin.succ 0 := rfl
    have hidx_eq : Fin.cast (by omega : k * 1 + 1 = k + 1)
        (finProdFinEquiv (j, (0 : Fin 1))).succ = j.succ := by ext; simp [finProdFinEquiv]
    rw [ofMatrix_apply, Fin.cons_zero, h1, Fin.cons_succ, Function.comp_apply, hidx_eq,
      Fin.cons_succ]
  · intro m _ hm; obtain ⟨j₀, hj₀⟩ : ∃ j : Fin k, m j ≠ i := by
      by_contra hall; push Not at hall; exact hm (funext hall)
    rw [h0, unitTensor_def,
      diagonalTensor_apply_of_ne (fun _ ↦ (1 : R)) (j := j₀.succ) (k := 0) (by simpa using hj₀),
      zero_mul]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim
end RowDiagonalRepresentation

/-! ### Section 4: Left and right `k`-inverses of tensors (Bu et al. 2014; Liu–Li 2016) -/

section TensorInverses
variable {V R K : Type*} [Fintype V]

/-- `B` is a left `(k + 1)`-inverse of `A` if `generalMulTensor B A = unitTensor (k * m + 1) V`. -/
def IsLeftInverse [DecidableEq V] [CommSemiring R] {k m : ℕ} (B : Hypermatrix (k + 1) V R)
    (A : Hypermatrix (m + 1) V R) : Prop :=
  generalMulTensor B A = unitTensor (k * m + 1) V
theorem isLeftInverse_def [DecidableEq V] [CommSemiring R] {k m : ℕ} (B : Hypermatrix (k + 1) V R)
    (A : Hypermatrix (m + 1) V R) :
    IsLeftInverse B A ↔ generalMulTensor B A = unitTensor (k * m + 1) V := Iff.rfl

private def multilinEval [CommSemiring R] (k : ℕ) (B : Hypermatrix (k + 1) V R) (i : V)
    (v : Fin k → V → R) : R :=
  ∑ w : Fin k → V, B (Fin.cons i w) * ∏ s : Fin k, v s (w s)

private lemma multilinEval_update_sum [CommSemiring R] {ι : Type*} [Fintype ι] (k : ℕ)
    (B : Hypermatrix (k + 1) V R) (i : V) (v : Fin k → V → R) (s₀ : Fin k) (c : ι → R)
    (f : ι → V → R) :
    multilinEval k B i (Function.update v s₀ (∑ a : ι, c a • f a)) =
      ∑ a : ι, c a * multilinEval k B i (Function.update v s₀ (f a)) := by
  classical
  simp only [multilinEval]
  have hexp (w : Fin k → V) :
      B (Fin.cons i w) * ∏ s : Fin k, Function.update v s₀ (∑ a : ι, c a • f a) s (w s) =
      ∑ a : ι, c a * (B (Fin.cons i w) * ∏ s : Fin k, Function.update v s₀ (f a) s (w s)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀), Function.update_self]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hrest : (∏ s ∈ Finset.univ.erase s₀, Function.update v s₀ (∑ x, c x • f x) s (w s)) =
        ∏ s ∈ Finset.univ.erase s₀, Function.update v s₀ (f a) s (w s) :=
      Finset.prod_congr rfl fun s hs ↦ by simp [Function.update_of_ne (Finset.mem_erase.mp hs).1]
    rw [hrest, ← Finset.mul_prod_erase Finset.univ (fun s ↦ Function.update v s₀ (f a) s (w s))
      (Finset.mem_univ s₀), Function.update_self]; ring
  simp_rw [hexp]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm

private lemma multilinEval_eq_generalMulTensor [CommSemiring R] {k m : ℕ}
    (B : Hypermatrix (k + 1) V R) (A : Hypermatrix (m + 1) V R) (i : V) (α : Fin k → Fin m → V) :
    multilinEval k B i (fun s j ↦ A (Fin.cons j (α s))) =
      generalMulTensor B A (Fin.cons i fun p ↦ α (finProdFinEquiv.symm p).1
        (finProdFinEquiv.symm p).2) := by
  rw [generalMulTensor_apply, generalMul_def, multilinEval]
  refine Finset.sum_congr rfl fun w _ ↦ congrArg (B (Fin.cons i w) * ·) <|
    Finset.prod_congr rfl fun s _ ↦ congrArg A <| by
      ext a; cases a using Fin.cases with
      | zero => rfl | succ l => simp only [Fin.cons_succ]; rw [finProdFinEquiv.symm_apply_apply]

variable [DecidableEq V]

/-- Forward construction of left `(k + 1)`-inverses over any commutative semiring. -/
theorem isLeftInverse_of_mul_eq_one [CommSemiring R] {k m : ℕ} (hm : 1 ≤ m)
    {P Q : Matrix V V R} (hQP : Q * P = 1) :
    IsLeftInverse
      (castOrder (by omega : k * 1 + 1 = k + 1)
        (generalMulTensor (unitTensor (k + 1) V) (ofMatrix Q)))
      (castOrder (by omega : 1 * m + 1 = m + 1)
        (generalMulTensor (ofMatrix P) (unitTensor (m + 1) V))) := by
  let A : Hypermatrix (m + 1) V R :=
    castOrder (by omega : 1 * m + 1 = m + 1) (generalMulTensor (ofMatrix P) (unitTensor (m + 1) V))
  let B : Hypermatrix (k + 1) V R :=
    castOrder (by omega : k * 1 + 1 = k + 1) (generalMulTensor (unitTensor (k + 1) V) (ofMatrix Q))
  have hA_eq : A = ofMajorizationMatrix (m + 1) P :=
    (ofMajorizationMatrix_eq_generalMulTensor hm P).symm
  rw [isLeftInverse_def]; ext idx; rw [generalMulTensor_apply, generalMul_def]
  let α : Fin k → Fin m → V := fun s j ↦ idx (finProdFinEquiv (s, j)).succ
  have hsum : (∑ w : Fin k → V, B (Fin.cons (idx 0) w) * ∏ s : Fin k, A (Fin.cons (w s) (α s))) =
      ∏ s : Fin k, ∑ v : V, Q (idx 0) v * A (Fin.cons v (α s)) := by
    rw [Fintype.prod_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    dsimp only [B]; rw [generalMulTensor_unitTensor_ofMatrix_apply, ← Finset.prod_mul_distrib]
  change (∑ w : Fin k → V, B (Fin.cons (idx 0) w) * ∏ s : Fin k, A (Fin.cons (w s) (α s))) =
    unitTensor (k * m + 1) V idx
  rw [hsum]
  have hconst_entry (v y : V) : A (Fin.cons v (fun _ : Fin m ↦ y)) = P v y := by
    rw [hA_eq, ofMajorizationMatrix_apply_of_tail_eq (by omega)]
    · have h1 : (⟨1, by omega⟩ : Fin (m + 1)) = Fin.succ ⟨0, hm⟩ := rfl
      rw [h1, Fin.cons_succ]; rfl
    · intro j₁ j₂ hj₁ hj₂; cases j₁ using Fin.cases with
      | zero => exact absurd rfl hj₁
      | succ _ => cases j₂ using Fin.cases with | zero => exact absurd rfl hj₂ | succ _ => rfl
  by_cases hconst : ∀ a : Fin (k * m + 1), idx a = idx 0
  · rw [unitTensor_apply_of_pos (Nat.succ_pos _)]; split_ifs with h
    · refine Finset.prod_eq_one fun s _ ↦ ?_
      have hαs : α s = fun _ ↦ idx 0 := funext fun j ↦ hconst _
      rw [hαs]; simp_rw [hconst_entry]; change (Q * P) (idx 0) (idx 0) = 1
      rw [hQP, Matrix.one_apply_eq]
    · exact absurd (fun j ↦ hconst j) h
  · obtain ⟨a, ha⟩ : ∃ a : Fin (k * m + 1), idx a ≠ idx 0 := by
      by_contra hall; push Not at hall; exact hconst hall
    cases a using Fin.cases with
    | zero => exact absurd rfl ha
    | succ p =>
      obtain ⟨⟨s₀, j₀⟩, hp_eq⟩ := finProdFinEquiv.surjective p
      have hα0 : α s₀ j₀ ≠ idx 0 := by simpa [α, hp_eq] using ha
      rw [unitTensor_def, diagonalTensor_apply_of_ne _ (j := p.succ) (k := 0) ha]
      refine Finset.prod_eq_zero (Finset.mem_univ s₀) ?_
      by_cases htail : ∀ j₁ j₂ : Fin m, α s₀ j₁ = α s₀ j₂
      · let y₀ : V := α s₀ j₀
        have hα_eq : α s₀ = fun _ ↦ y₀ := funext fun j ↦ htail j j₀
        rw [hα_eq]; simp_rw [hconst_entry]; change (Q * P) (idx 0) y₀ = 0
        rw [hQP, Matrix.one_apply_ne hα0.symm]
      · have hzero : ∀ v : V, A (Fin.cons v (α s₀)) = 0 := fun v ↦ by
          rw [hA_eq, ofMajorizationMatrix_apply_of_tail_ne]
          intro hall
          exact htail fun j₁ j₂ ↦ hall j₁.succ j₂.succ (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)
        simp [hzero]

private lemma multilinEval_col_of_isLeftInverse [CommSemiring R] {k m : ℕ} (hm : 1 ≤ m)
    {B : Hypermatrix (k + 1) V R} {A : Hypermatrix (m + 1) V R} (hinv : IsLeftInverse B A)
    (i : V) (u : Fin k → V) :
    multilinEval k B i (fun s j ↦ majorizationMatrix A j (u s)) =
      if ∀ s : Fin k, u s = i then 1 else 0 := by
  let α : Fin k → Fin m → V := fun s _ ↦ u s
  have hcol : (fun s j ↦ majorizationMatrix A j (u s)) = fun s j ↦ A (Fin.cons j (α s)) := by
    ext s j; rw [majorizationMatrix_apply, majorizationIdx_succ]
  rw [hcol, multilinEval_eq_generalMulTensor, hinv]
  by_cases hu : ∀ s : Fin k, u s = i
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hu).elim, unitTensor_apply_of_pos (Nat.succ_pos _),
      ite_eq_left_iff.mpr fun h ↦ absurd (fun a ↦ by cases a using Fin.cases with
        | zero => rfl | succ p => simp [α, hu]) h]
  · obtain ⟨s₀, hs₀⟩ : ∃ s, u s ≠ i := by push Not at hu; exact hu
    rw [ite_eq_right_iff.mpr fun h ↦ absurd (h s₀) hs₀, unitTensor_def]
    refine diagonalTensor_apply_of_ne _ (j := (finProdFinEquiv (s₀, ⟨0, hm⟩)).succ) (k := 0) ?_
    simp only [Fin.cons_succ, Fin.cons_zero]; rw [finProdFinEquiv.symm_apply_apply]; exact hs₀

private lemma multilinEval_update_col [CommSemiring R] {k m : ℕ} (hm : 1 ≤ m)
    {B : Hypermatrix (k + 1) V R} {A : Hypermatrix (m + 1) V R} (hinv : IsLeftInverse B A)
    (s₀ : Fin k) (u₀ u : V) :
    multilinEval k B u₀ (Function.update (fun _ : Fin k ↦ (majorizationMatrix A).col u₀) s₀
        ((majorizationMatrix A).col u)) = if u = u₀ then 1 else 0 := by
  have hupd : Function.update (fun _ : Fin k ↦ (majorizationMatrix A).col u₀) s₀
      ((majorizationMatrix A).col u) =
      fun s j ↦ majorizationMatrix A j (Function.update (fun _ : Fin k ↦ u₀) s₀ u s) := by
    ext s j; by_cases hs : s = s₀ <;> simp [hs, Matrix.col]
  rw [hupd, multilinEval_col_of_isLeftInverse hm hinv u₀]
  by_cases hu : u = u₀
  · subst hu; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (by simpa using h s₀) hu,
      ite_eq_right_iff.mpr fun h ↦ absurd h hu]

private lemma isUnit_of_linearIndependent_cols [Field K] {P : Matrix V V K}
    (hlin : LinearIndependent K P.col) : IsUnit P := by
  have hinj : Function.Injective P.mulVecLin := Matrix.mulVec_injective_iff.mpr hlin
  let e : (V → K) ≃ₗ[K] (V → K) :=
    LinearEquiv.ofBijective P.mulVecLin ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hPQ : P * LinearMap.toMatrix' e.symm.toLinearMap = 1 := by
    have hP : LinearMap.toMatrix' P.mulVecLin = P := Matrix.toMatrix'_mulVecLin P
    have hcomp : P.mulVecLin ∘ₗ e.symm.toLinearMap = LinearMap.id := by
      ext x i; exact congrFun (e.apply_symm_apply (Pi.single x 1)) i
    rw [← hP, ← LinearMap.toMatrix'_comp, hcomp, LinearMap.toMatrix'_id]
  exact (Matrix.isUnit_iff_isUnit_det P).mpr (Matrix.isUnit_det_of_right_inverse hPQ)

/-- **Liu–Li characterization of left `k`-inverses**: over a field `K` (`1 ≤ k`, `1 ≤ m`), `B` is
a left `(k + 1)`-inverse of `A` iff `A = ofMatrix P * unitTensor (m + 1) V` and
`B = unitTensor (k + 1) V * ofMatrix P⁻¹` for some invertible matrix `P`. -/
theorem isLeftInverse_iff [Field K] {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (B : Hypermatrix (k + 1) V K) (A : Hypermatrix (m + 1) V K) :
    IsLeftInverse B A ↔ ∃ P : Matrix V V K, IsUnit P ∧
      A = castOrder (by omega : 1 * m + 1 = m + 1)
        (generalMulTensor (ofMatrix P) (unitTensor (m + 1) V)) ∧
      B = castOrder (by omega : k * 1 + 1 = k + 1)
        (generalMulTensor (unitTensor (k + 1) V) (ofMatrix P⁻¹)) := by
  constructor
  · intro hinv
    let P : Matrix V V K := majorizationMatrix A
    have hcol_lin : LinearIndependent K P.col := by
      rw [Fintype.linearIndependent_iff]; intro c hc u₀; let s₀ : Fin k := ⟨0, hk⟩
      have hzero_eval : multilinEval k B u₀ (Function.update (fun _ ↦ P.col u₀) s₀ 0) = 0 :=
        Finset.sum_eq_zero fun w _ ↦ by
          rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp), mul_zero]
      have hsum_eval := multilinEval_update_sum k B u₀ (fun _ ↦ P.col u₀) s₀ c P.col
      rw [hc, hzero_eval] at hsum_eval; dsimp only [P] at hsum_eval
      simp_rw [multilinEval_update_col hm hinv s₀ u₀] at hsum_eval; simpa using hsum_eval.symm
    have hP_unit : IsUnit P := isUnit_of_linearIndependent_cols hcol_lin
    have hPPinv : P * P⁻¹ = 1 :=
      Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hP_unit)
    have hB_eq : B = castOrder (by omega : k * 1 + 1 = k + 1)
        (generalMulTensor (unitTensor (k + 1) V) (ofMatrix P⁻¹)) := by
      ext idx; cases idx using Fin.consCases with | cons i w =>
      rw [generalMulTensor_unitTensor_ofMatrix_apply]
      let e (v : V) : V → K := Pi.single v 1
      have hsingle (v : V) : e v = ∑ u : V, P⁻¹ u v • P.col u := by
        ext j; simp only [e, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply]
        have hsum : (∑ u : V, P⁻¹ u v * P j u) = (P * P⁻¹) j v := by
          rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun u _ ↦ mul_comm _ _
        rw [hsum, hPPinv, Matrix.one_apply, Pi.single_apply]
      have hLHS : multilinEval k B i (fun s ↦ e (w s)) = B (Fin.cons i w) := by
        rw [multilinEval, Finset.sum_eq_single w]
        · rw [Finset.prod_eq_one fun s _ ↦ by simp [e], mul_one]
        · intro w' _ hw'; obtain ⟨s, hs⟩ : ∃ s, w' s ≠ w s := by
            by_contra hall; push Not at hall; exact hw' (funext hall)
          rw [Finset.prod_eq_zero (Finset.mem_univ s) (by simp [e, hs]), mul_zero]
        · intro hmem; exact (hmem (Finset.mem_univ w)).elim
      have hRHS : multilinEval k B i (fun s ↦ ∑ u : V, P⁻¹ u (w s) • P.col u) =
          ∏ s : Fin k, P⁻¹ i (w s) := by
        rw [multilinEval]
        have hstep (w' : Fin k → V) :
            B (Fin.cons i w') * ∏ s : Fin k, (∑ u : V, P⁻¹ u (w s) • P.col u) (w' s) =
            ∑ u : Fin k → V, (∏ s : Fin k, P⁻¹ (u s) (w s)) *
              (B (Fin.cons i w') * ∏ s : Fin k, P.col (u s) (w' s)) := by
          simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.prod_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ ↦ by rw [Finset.prod_mul_distrib]; ring
        simp_rw [hstep]; rw [Finset.sum_comm]
        have hcol (u : Fin k → V) :
            (∑ w' : Fin k → V, (∏ s : Fin k, P⁻¹ (u s) (w s)) *
              (B (Fin.cons i w') * ∏ s : Fin k, P.col (u s) (w' s))) =
            (∏ s : Fin k, P⁻¹ (u s) (w s)) * (if ∀ s : Fin k, u s = i then 1 else 0) := by
          rw [← Finset.mul_sum]; exact congrArg _ (multilinEval_col_of_isLeftInverse hm hinv i u)
        simp_rw [hcol]; rw [Finset.sum_eq_single (fun _ : Fin k ↦ i)]
        · simp
        · intro u _ hu; obtain ⟨s, hs⟩ : ∃ s, u s ≠ i := by
            by_contra hall; push Not at hall; exact hu (funext hall)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd (h s) hs, mul_zero]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      rw [← hLHS, show (fun s : Fin k ↦ e (w s)) = fun s : Fin k ↦ ∑ u : V, P⁻¹ u (w s) • P.col u
        from funext fun s ↦ hsingle (w s), hRHS]
    have hsupp : A.IsMajorizationSupported := by
      rw [isMajorizationSupported_def]; rintro idx ⟨j, k', hj, hk', hjk⟩
      cases idx using Fin.consCases with | cons j₀ β =>
      have hnonconst : ∃ a b : Fin m, β a ≠ β b := by
        cases j using Fin.cases with
        | zero => exact absurd rfl hj
        | succ a => cases k' using Fin.cases with
          | zero => exact absurd rfl hk' | succ b => exact ⟨a, b, hjk⟩
      let c_β : V → K := fun j ↦ A (Fin.cons j β); let μ : V → K := P⁻¹ *ᵥ c_β
      have hc_eq : c_β = ∑ u : V, μ u • P.col u := by
        ext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply]
        have hmul : (∑ u : V, μ u * P j u) = (P *ᵥ μ) j := by
          simp only [Matrix.mulVec, dotProduct]; exact Finset.sum_congr rfl fun u _ ↦ mul_comm _ _
        rw [hmul]; dsimp only [μ]; rw [Matrix.mulVec_mulVec, hPPinv, Matrix.one_mulVec]
      have hμ_zero (v : V) : μ v = 0 := by
        let s₀ : Fin k := ⟨0, hk⟩
        let α : Fin k → Fin m → V := Function.update (fun _ _ ↦ v) s₀ β
        have hslot : Function.update (fun _ : Fin k ↦ P.col v) s₀ c_β =
            fun s j ↦ A (Fin.cons j (α s)) := by
          ext s j; by_cases hs : s = s₀
          · subst hs; simp [α, c_β]
          · simp [α, hs, Matrix.col_apply, P, majorizationMatrix_apply, majorizationIdx_succ]
        have heval1 :
            multilinEval k B v (Function.update (fun _ : Fin k ↦ P.col v) s₀ c_β) = 0 := by
          rw [hslot, multilinEval_eq_generalMulTensor, hinv, unitTensor_def]
          rcases hnonconst with ⟨a, b, hab⟩
          let γ : Fin (k * m) → V :=
            fun p ↦ α (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
          have ha' : (Fin.cons v γ : Fin (k * m + 1) → V) (finProdFinEquiv (s₀, a)).succ =
              β a := by
            rw [Fin.cons_succ]; dsimp only [γ]; rw [finProdFinEquiv.symm_apply_apply]; simp [α]
          have hb' : (Fin.cons v γ : Fin (k * m + 1) → V) (finProdFinEquiv (s₀, b)).succ =
              β b := by
            rw [Fin.cons_succ]; dsimp only [γ]; rw [finProdFinEquiv.symm_apply_apply]; simp [α]
          exact diagonalTensor_apply_of_ne _ (j := (finProdFinEquiv (s₀, a)).succ)
            (k := (finProdFinEquiv (s₀, b)).succ) (by rw [ha', hb']; exact hab)
        have heval2 :
            multilinEval k B v (Function.update (fun _ : Fin k ↦ P.col v) s₀ c_β) = μ v := by
          rw [hc_eq, multilinEval_update_sum]; dsimp only [P]
          simp_rw [multilinEval_update_col hm hinv s₀ v]; simp
        exact heval2.symm.trans heval1
      change c_β j₀ = 0; rw [hc_eq]; simp [hμ_zero]
    refine ⟨P, hP_unit, ?_, hB_eq⟩
    rw [← ofMajorizationMatrix_eq_generalMulTensor hm P]
    exact eq_ofMajorizationMatrix_of_isMajorizationSupported (by omega) hsupp
  · rintro ⟨P, hP, rfl, rfl⟩
    exact isLeftInverse_of_mul_eq_one hm
      (Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hP))

/-- Uniqueness of left `(k + 1)`-inverses over a field (`1 ≤ k`, `1 ≤ m`). -/
theorem eq_of_isLeftInverse [Field K] {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    {B₁ B₂ : Hypermatrix (k + 1) V K} {A : Hypermatrix (m + 1) V K}
    (h₁ : IsLeftInverse B₁ A) (h₂ : IsLeftInverse B₂ A) : B₁ = B₂ := by
  obtain ⟨P₁, _, hA₁, rfl⟩ := (isLeftInverse_iff hk hm B₁ A).mp h₁
  obtain ⟨P₂, _, hA₂, rfl⟩ := (isLeftInverse_iff hk hm B₂ A).mp h₂
  have hP₁ : majorizationMatrix A = P₁ := by
    rw [hA₁]; exact majorizationMatrix_castOrder_generalMulTensor_ofMatrix_unitTensor hm P₁
  have hP₂ : majorizationMatrix A = P₂ := by
    rw [hA₂]; exact majorizationMatrix_castOrder_generalMulTensor_ofMatrix_unitTensor hm P₂
  rw [← hP₁, ← hP₂]
/-- Every hypermatrix admitting a left `(k + 1)`-inverse is majorization-supported. -/
theorem isMajorizationSupported_of_isLeftInverse [Field K] {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    {B : Hypermatrix (k + 1) V K} {A : Hypermatrix (m + 1) V K} (h : IsLeftInverse B A) :
    A.IsMajorizationSupported := by
  obtain ⟨P, _, rfl, _⟩ := (isLeftInverse_iff hk hm B A).mp h
  rw [← ofMajorizationMatrix_eq_generalMulTensor hm]
  exact isMajorizationSupported_ofMajorizationMatrix _ _
/-- Every hypermatrix admitting a left `(k + 1)`-inverse has an invertible majorization matrix. -/
theorem isUnit_majorizationMatrix_of_isLeftInverse [Field K] {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    {B : Hypermatrix (k + 1) V K} {A : Hypermatrix (m + 1) V K} (h : IsLeftInverse B A) :
    IsUnit (majorizationMatrix A) := by
  obtain ⟨P, hP, rfl, _⟩ := (isLeftInverse_iff hk hm B A).mp h
  rwa [majorizationMatrix_castOrder_generalMulTensor_ofMatrix_unitTensor hm P]
/-- **Liu–Li left-inverse existence criterion**: `A` admits a left `(k + 1)`-inverse iff
`A = ofMatrix P * unitTensor (m + 1) V` for an invertible matrix `P`. -/
theorem exists_isLeftInverse_iff [Field K] {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (A : Hypermatrix (m + 1) V K) :
    (∃ B : Hypermatrix (k + 1) V K, IsLeftInverse B A) ↔
      ∃ P : Matrix V V K, IsUnit P ∧
        A = castOrder (by omega : 1 * m + 1 = m + 1)
          (generalMulTensor (ofMatrix P) (unitTensor (m + 1) V)) :=
  ⟨fun ⟨B, hB⟩ ↦ let ⟨P, hP, hA, _⟩ := (isLeftInverse_iff hk hm B A).mp hB; ⟨P, hP, hA⟩,
   fun ⟨P, hP, hA⟩ ↦ ⟨_, (isLeftInverse_iff hk hm _ A).mpr ⟨P, hP, hA, rfl⟩⟩⟩
/-- Left-inverse criterion via `IsMajorizationSupported` and `IsUnit (majorizationMatrix A)`. -/
theorem exists_isLeftInverse_iff_isMajorizationSupported_and_isUnit [Field K] {k m : ℕ}
    (hk : 1 ≤ k) (hm : 1 ≤ m) (A : Hypermatrix (m + 1) V K) :
    (∃ B : Hypermatrix (k + 1) V K, IsLeftInverse B A) ↔
      A.IsMajorizationSupported ∧ IsUnit (majorizationMatrix A) :=
  ⟨fun ⟨_, hB⟩ ↦ ⟨isMajorizationSupported_of_isLeftInverse hk hm hB,
      isUnit_majorizationMatrix_of_isLeftInverse hk hm hB⟩,
   fun ⟨hsupp, hunit⟩ ↦ (exists_isLeftInverse_iff hk hm A).mpr ⟨majorizationMatrix A, hunit, by
      rw [← ofMajorizationMatrix_eq_generalMulTensor hm]
      exact eq_ofMajorizationMatrix_of_isMajorizationSupported (by omega) hsupp⟩⟩
/-- **Liu–Li right-inverse existence criterion**: `A` admits a right `(k + 1)`-inverse `B`
(`IsLeftInverse A B`) iff `A = unitTensor (m + 1) V * ofMatrix Q` for an invertible matrix `Q`. -/
theorem exists_isRightInverse_iff [Field K] {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (A : Hypermatrix (m + 1) V K) :
    (∃ B : Hypermatrix (k + 1) V K, IsLeftInverse A B) ↔
      ∃ Q : Matrix V V K, IsUnit Q ∧
        A = castOrder (by omega : m * 1 + 1 = m + 1)
          (generalMulTensor (unitTensor (m + 1) V) (ofMatrix Q)) := by
  constructor
  · rintro ⟨B, hAB⟩; obtain ⟨P, hP, _, hA⟩ := (isLeftInverse_iff hm hk A B).mp hAB
    have : Invertible P := hP.nonempty_invertible.some; exact ⟨P⁻¹, isUnit_of_invertible P⁻¹, hA⟩
  · rintro ⟨Q, hQ, hA⟩; have : Invertible Q := hQ.nonempty_invertible.some
    refine ⟨_, (isLeftInverse_iff hm hk A _).mpr
      ⟨Q⁻¹, isUnit_of_invertible Q⁻¹, rfl, by simpa [Matrix.inv_inv_of_invertible] using hA⟩⟩
end TensorInverses

/-! ### Section 5: `Z`-tensors, `M`-tensors, nonsingular `M`-tensors, and equivalences -/

section ZAndMTensors
variable {m : ℕ} {V : Type*}
/-- A real hypermatrix `A` is a **`Z`-tensor** if all off-diagonal entries are nonpositive. -/
def IsZTensor (A : Hypermatrix m V ℝ) : Prop :=
  ∀ idx : Fin m → V, ¬ (∀ j k : Fin m, idx j = idx k) → A idx ≤ 0
theorem isZTensor_def (A : Hypermatrix m V ℝ) :
    A.IsZTensor ↔ ∀ idx : Fin m → V, ¬ (∀ j k : Fin m, idx j = idx k) → A idx ≤ 0 := Iff.rfl
@[simp, grind =] theorem isZTensor_iff (A : Hypermatrix m V ℝ) :
    A.IsZTensor ↔ ∀ idx : Fin m → V, ¬ (∀ j k : Fin m, idx j = idx k) → A idx ≤ 0 := Iff.rfl
private lemma unitTensor_apply_eq_zero_of_not_const [DecidableEq V] {R : Type*} [Zero R] [One R]
    {idx : Fin m → V} (hall : ¬ (∀ j k : Fin m, idx j = idx k)) :
    (unitTensor m V : Hypermatrix m V R) idx = 0 := by
  obtain ⟨j, k, hjk⟩ : ∃ j k : Fin m, idx j ≠ idx k := by push Not at hall; exact hall
  rw [unitTensor_def]; exact diagonalTensor_apply_of_ne _ hjk
/-- Shift characterization of `Z`-tensors (`1 ≤ m`):
`A = s • unitTensor m V - B` (`0 ≤ s`, `B ≥ 0`). -/
theorem isZTensor_iff_exists_smul_unitTensor_sub [Finite V] [DecidableEq V] (hm : 1 ≤ m)
    (A : Hypermatrix m V ℝ) :
    A.IsZTensor ↔ ∃ (s : ℝ) (B : Hypermatrix m V ℝ), 0 ≤ s ∧ B.IsNonneg ∧
      A = s • unitTensor m V - B := by
  let : Fintype V := Fintype.ofFinite V; constructor
  · intro hA
    let s : ℝ := ∑ v : V, max (A fun _ ↦ v) 0
    let B : Hypermatrix m V ℝ := s • unitTensor m V - A
    refine ⟨s, B, Finset.sum_nonneg fun v _ ↦ le_max_right _ _, fun idx ↦ ?_, by ext; simp [B]⟩
    by_cases hall : ∀ j k : Fin m, idx j = idx k
    · let i : V := idx ⟨0, hm⟩; have hidx : idx = fun _ ↦ i := funext fun j ↦ hall j ⟨0, hm⟩
      have hle : A (fun _ ↦ i) ≤ s := (le_max_left _ _).trans
        (Finset.single_le_sum (fun v _ ↦ le_max_right (A fun _ ↦ v) 0) (Finset.mem_univ i))
      have hu : (unitTensor m V : Hypermatrix m V ℝ) (fun _ ↦ i) = 1 := by
        rw [unitTensor_apply_of_pos hm, ite_eq_left_iff.mpr fun h ↦ absurd (fun _ ↦ rfl) h]
      rw [hidx]
      simp only [B, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hu, mul_one, sub_nonneg, hle]
    · have hu : (unitTensor m V : Hypermatrix m V ℝ) idx = 0 :=
        unitTensor_apply_eq_zero_of_not_const hall
      dsimp only [B]; rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hu, mul_zero, zero_sub,
        neg_nonneg]; exact hA idx hall
  · rintro ⟨_, B, _, hB, rfl⟩ idx hall
    have hu : (unitTensor m V : Hypermatrix m V ℝ) idx = 0 :=
      unitTensor_apply_eq_zero_of_not_const hall
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hu, mul_zero, zero_sub, neg_nonpos, hB idx]
/-- Unconstrained-shift variant of `isZTensor_iff_exists_smul_unitTensor_sub`. -/
theorem isZTensor_iff_exists_smul_unitTensor_sub_of_nonneg [Finite V] [DecidableEq V] (hm : 1 ≤ m)
    (A : Hypermatrix m V ℝ) :
    A.IsZTensor ↔ ∃ (s : ℝ) (B : Hypermatrix m V ℝ), B.IsNonneg ∧ A = s • unitTensor m V - B :=
  ⟨fun h ↦ let ⟨s, B, _, hB, hEq⟩ := (isZTensor_iff_exists_smul_unitTensor_sub hm A).mp h
    ⟨s, B, hB, hEq⟩,
   fun ⟨_, B, hB, hEq⟩ idx hall ↦ by
    have hu : (unitTensor m V : Hypermatrix m V ℝ) idx = 0 :=
      unitTensor_apply_eq_zero_of_not_const hall
    rw [hEq]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hu, mul_zero, zero_sub,
      neg_nonpos, hB idx]⟩
/-- A real hypermatrix `A` is an **`M`-tensor** if `A = s • unitTensor m V - B`
(`B ≥ 0`, `ρ(B) ≤ s`). -/
def IsMTensor [Fintype V] [DecidableEq V] (A : Hypermatrix m V ℝ) : Prop :=
  ∃ (s : ℝ) (B : Hypermatrix m V ℝ), B.IsNonneg ∧ B.spectralRadius ≤ s ∧ A = s • unitTensor m V - B
theorem isMTensor_def [Fintype V] [DecidableEq V] (A : Hypermatrix m V ℝ) :
    A.IsMTensor ↔ ∃ (s : ℝ) (B : Hypermatrix m V ℝ),
      B.IsNonneg ∧ B.spectralRadius ≤ s ∧ A = s • unitTensor m V - B := Iff.rfl
@[simp, grind =] theorem isMTensor_iff [Fintype V] [DecidableEq V] (A : Hypermatrix m V ℝ) :
    A.IsMTensor ↔ ∃ (s : ℝ) (B : Hypermatrix m V ℝ),
      B.IsNonneg ∧ B.spectralRadius ≤ s ∧ A = s • unitTensor m V - B := Iff.rfl
/-- Every `M`-tensor is a `Z`-tensor. -/
theorem IsMTensor.isZTensor [Fintype V] [DecidableEq V] {A : Hypermatrix m V ℝ}
    (hA : A.IsMTensor) : A.IsZTensor := by
  obtain ⟨_, B, hB, _, rfl⟩ := hA; intro idx hall
  have hu : (unitTensor m V : Hypermatrix m V ℝ) idx = 0 :=
    unitTensor_apply_eq_zero_of_not_const hall
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hu, mul_zero, zero_sub, neg_nonpos, hB idx]
/-- A real hypermatrix `A` is a **nonsingular `M`-tensor** if `A = s • unitTensor m V - B`
(`B ≥ 0`, `ρ(B) < s`). -/
def IsNonsingularMTensor [Fintype V] [DecidableEq V] (A : Hypermatrix m V ℝ) : Prop :=
  ∃ (s : ℝ) (B : Hypermatrix m V ℝ), B.IsNonneg ∧ B.spectralRadius < s ∧ A = s • unitTensor m V - B
theorem isNonsingularMTensor_def [Fintype V] [DecidableEq V] (A : Hypermatrix m V ℝ) :
    A.IsNonsingularMTensor ↔ ∃ (s : ℝ) (B : Hypermatrix m V ℝ),
      B.IsNonneg ∧ B.spectralRadius < s ∧ A = s • unitTensor m V - B := Iff.rfl
@[simp, grind =] theorem isNonsingularMTensor_iff [Fintype V] [DecidableEq V]
    (A : Hypermatrix m V ℝ) :
    A.IsNonsingularMTensor ↔ ∃ (s : ℝ) (B : Hypermatrix m V ℝ),
      B.IsNonneg ∧ B.spectralRadius < s ∧ A = s • unitTensor m V - B := Iff.rfl
theorem IsNonsingularMTensor.isMTensor [Fintype V] [DecidableEq V] {A : Hypermatrix m V ℝ}
    (hA : A.IsNonsingularMTensor) : A.IsMTensor :=
  let ⟨s, B, hB, hlt, hEq⟩ := hA; ⟨s, B, hB, hlt.le, hEq⟩
theorem IsNonsingularMTensor.isZTensor [Fintype V] [DecidableEq V] {A : Hypermatrix m V ℝ}
    (hA : A.IsNonsingularMTensor) : A.IsZTensor := hA.isMTensor.isZTensor
/-- For `2 ≤ m` and `M : Matrix V V ℂ`, `μ` is an eigenvalue of `ofMajorizationMatrix m M` iff
`μ` is an eigenvalue of `M`. -/
theorem isEigenvalue_ofMajorizationMatrix_iff [Fintype V] (hm : 2 ≤ m) (M : Matrix V V ℂ)
    (μ : ℂ) : (ofMajorizationMatrix m M).IsEigenvalue μ ↔ ∃ w : V → ℂ, w ≠ 0 ∧ M *ᵥ w = μ • w := by
  have hcontract (z : V → ℂ) : contract (ofMajorizationMatrix m M) z = M *ᵥ powVec (m - 1) z := by
    ext i
    rw [contract_eq_of_isMajorizationSupported hm
        (isMajorizationSupported_ofMajorizationMatrix m M),
      majorizationMatrix_ofMajorizationMatrix hm M]
    simp [Matrix.mulVec, dotProduct, powVec_apply]
  constructor
  · rintro ⟨z, hz, heq⟩
    refine ⟨powVec (m - 1) z, fun hw0 ↦ hz (funext fun i ↦
      eq_zero_of_pow_eq_zero (congrFun hw0 i)), ?_⟩
    rwa [← hcontract]
  · rintro ⟨w, hw, hMw⟩
    choose z hz using fun v : V ↦ IsAlgClosed.exists_pow_nat_eq (w v) (by omega : 0 < m - 1)
    have hpow : powVec (m - 1) z = w := funext hz
    refine ⟨z, fun hz0 ↦ hw (by rw [← hpow, hz0]; ext; simp [zero_pow (by omega : m - 1 ≠ 0)]), ?_⟩
    rw [hcontract, hpow, hMw]
private lemma toComplex_ofMajorizationMatrix (hm : 2 ≤ m) (N : Matrix V V ℝ) :
    toComplex (ofMajorizationMatrix m N) = ofMajorizationMatrix m (N.map Complex.ofReal) := by
  ext idx; by_cases htail : ∀ j k : Fin m, (j : ℕ) ≠ 0 → (k : ℕ) ≠ 0 → idx j = idx k
  · rw [toComplex_apply, ofMajorizationMatrix_apply_of_tail_eq hm _ _ htail,
      ofMajorizationMatrix_apply_of_tail_eq hm _ _ htail, Matrix.map_apply]
  · rw [toComplex_apply, ofMajorizationMatrix_apply_of_tail_ne _ _ htail,
      ofMajorizationMatrix_apply_of_tail_ne _ _ htail, Complex.ofReal_zero]
/-- For `2 ≤ m` and `N : Matrix V V ℝ`,
`(ofMajorizationMatrix m N).spectralRadius = N.perronRoot`. -/
theorem spectralRadius_ofMajorizationMatrix [Fintype V] (hm : 2 ≤ m) (N : Matrix V V ℝ) :
    (ofMajorizationMatrix m N).spectralRadius = Matrix.perronRoot N := by
  let : DecidableEq V := Classical.decEq V
  have heig_iff (μ : ℂ) : IsEigenvalue (R := ℂ) (toComplex (ofMajorizationMatrix m N)) μ ↔
      μ ∈ spectrum ℂ (N.map Complex.ofReal) := by
    rw [toComplex_ofMajorizationMatrix hm N, isEigenvalue_ofMajorizationMatrix_iff hm,
      Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
  apply le_antisymm
  · rw [spectralRadius_def]; refine Real.sSup_le ?_ (Matrix.perronRoot_nonneg N)
    rintro _ ⟨μ, hμ, rfl⟩
    have hle : (‖μ‖₊ : ℝ≥0∞) ≤ _root_.spectralRadius ℂ (N.map Complex.ofReal) := by
      rw [_root_.spectralRadius_eq_of_unital]; exact le_iSup₂_of_le μ ((heig_iff μ).mp hμ) le_rfl
    rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot N,
      ← ENNReal.ofReal_coe_nnreal, coe_nnNorm] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg N)).mp hle
  · have hle : _root_.spectralRadius ℂ (N.map Complex.ofReal) ≤
        ENNReal.ofReal (ofMajorizationMatrix m N).spectralRadius := by
      rw [_root_.spectralRadius_eq_of_unital]; refine iSup₂_le fun μ hμ ↦ ?_
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (norm_le_spectralRadius (by omega) ((heig_iff μ).mpr hμ))
    rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot N] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (spectralRadius_nonneg _)).mp hle
private lemma ofMajorizationMatrix_smul_one_sub [DecidableEq V] (hm : 2 ≤ m) (s : ℝ)
    (N : Matrix V V ℝ) :
    ofMajorizationMatrix m (s • (1 : Matrix V V ℝ) - N) =
      s • unitTensor m V - ofMajorizationMatrix m N := by
  ext idx; by_cases htail : ∀ j k : Fin m, (j : ℕ) ≠ 0 → (k : ℕ) ≠ 0 → idx j = idx k
  · have h0 : 0 < m := by omega
    have h1 : 1 < m := by omega
    rw [ofMajorizationMatrix_apply_of_tail_eq hm _ _ htail, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, ofMajorizationMatrix_apply_of_tail_eq hm _ _ htail, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]
    by_cases h01 : idx ⟨0, h0⟩ = idx ⟨1, h1⟩
    · have hu : (unitTensor m V : Hypermatrix m V ℝ) idx = 1 := by
        rw [unitTensor_apply_of_pos h0, ite_eq_left_iff.mpr fun h ↦ absurd (fun j ↦ ?_) h]
        by_cases hj : (j : ℕ) = 0
        · rw [show j = ⟨0, h0⟩ from Fin.ext hj]
        · exact (htail j ⟨1, h1⟩ hj Nat.one_ne_zero).trans h01.symm
      rw [h01, Matrix.one_apply_eq, hu]
    · have hu : (unitTensor m V : Hypermatrix m V ℝ) idx = 0 := by
        rw [unitTensor_def]; exact diagonalTensor_apply_of_ne _ (j := ⟨0, h0⟩) (k := ⟨1, h1⟩) h01
      rw [Matrix.one_apply_ne h01, hu]
  · rw [ofMajorizationMatrix_apply_of_tail_ne _ _ htail, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      ofMajorizationMatrix_apply_of_tail_ne _ _ htail]
    push Not at htail; rcases htail with ⟨j, k, _, _, hjk⟩
    have hu : (unitTensor m V : Hypermatrix m V ℝ) idx = 0 := by
      rw [unitTensor_def]; exact diagonalTensor_apply_of_ne _ hjk
    rw [hu, mul_zero, sub_zero]
/-- Row-diagonal `Z`-matrix equivalence (`2 ≤ m`):
`(ofMajorizationMatrix m P).IsZTensor ↔ P.IsZMatrix`. -/
theorem isZTensor_ofMajorizationMatrix_iff (hm : 2 ≤ m) (P : Matrix V V ℝ) :
    (ofMajorizationMatrix m P).IsZTensor ↔ P.IsZMatrix := by
  have h0 : 0 < m := by omega
  have h1 : 1 < m := by omega
  constructor
  · intro h; rw [Matrix.isZMatrix_iff]; intro i j hij
    have hne : ¬ (∀ a b : Fin m, majorizationIdx m i j a = majorizationIdx m i j b) := fun hall ↦ by
      have h01 := hall ⟨0, h0⟩ ⟨1, h1⟩; simp only [majorizationIdx_apply] at h01; exact hij h01
    have hval : majorizationMatrix (ofMajorizationMatrix m P) i j ≤ 0 :=
      h (majorizationIdx m i j) hne
    rwa [majorizationMatrix_ofMajorizationMatrix hm P] at hval
  · intro h idx hall; by_cases htail : ∀ j k : Fin m, (j : ℕ) ≠ 0 → (k : ℕ) ≠ 0 → idx j = idx k
    · have h01 : idx ⟨0, h0⟩ ≠ idx ⟨1, h1⟩ := fun heq ↦ hall fun a b ↦ by
        have hv (c : Fin m) : idx c = idx ⟨0, h0⟩ := by
          by_cases hc : (c : ℕ) = 0
          · rw [show c = ⟨0, h0⟩ from Fin.ext hc]
          · exact (htail c ⟨1, h1⟩ hc Nat.one_ne_zero).trans heq.symm
        exact (hv a).trans (hv b).symm
      rw [ofMajorizationMatrix_apply_of_tail_eq hm _ _ htail]; exact h.offDiag_nonpos h01
    · rw [ofMajorizationMatrix_apply_of_tail_ne _ _ htail]
/-- Row-diagonal weak reducibility equivalence over `[Zero R]` (`2 ≤ m`). -/
theorem isWeaklyReducible_ofMajorizationMatrix_iff {R : Type*} [Fintype V] [Zero R] (hm : 2 ≤ m)
    (P : Matrix V V R) : (ofMajorizationMatrix m P).IsWeaklyReducible ↔ P.IsBlockReducible := by
  classical
  have h0 : 0 < m := by omega
  have h1 : 1 < m := by omega
  constructor
  · rintro ⟨I, _, ⟨x, hx⟩, hIuniv, hzero⟩
    let s : Finset V := Finset.univ.filter fun y ↦ y ∉ I
    have hs : s.Nonempty := by
      obtain ⟨y, hy⟩ : ∃ y, y ∉ I := by
        by_contra hall; push Not at hall; exact hIuniv (Set.eq_univ_iff_forall.mpr hall)
      exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩
    have hs_univ : s ≠ Finset.univ := fun hu ↦
      (Finset.mem_filter.mp (hu ▸ Finset.mem_univ x : x ∈ s)).2 hx
    refine ⟨s, hs, hs_univ, fun i hi j hj ↦ ?_⟩
    have hiI : i ∈ I := by simpa [s] using hi
    have hjI : j ∉ I := (Finset.mem_filter.mp hj).2
    have hspec : majorizationMatrix (ofMajorizationMatrix m P) i j = 0 :=
      hzero (majorizationIdx m i j) (by simpa using hiI)
        ⟨⟨1, h1⟩, fun heq ↦ by simp [Fin.ext_iff] at heq, by simpa using hjI⟩
    rwa [majorizationMatrix_ofMajorizationMatrix hm P] at hspec
  · rintro ⟨s, ⟨x₀, hx₀⟩, hs_univ, hzero⟩
    let I : Set V := { x : V | x ∉ s }
    obtain ⟨y₀, hy₀⟩ : ∃ y, y ∉ s := by
      by_contra hall; push Not at hall; exact hs_univ (Finset.eq_univ_iff_forall.mpr hall)
    refine ⟨I, h0, ⟨y₀, hy₀⟩, fun hu ↦ (hu ▸ Set.mem_univ x₀ : x₀ ∈ I) hx₀,
      fun idx hidx0 ⟨k, hk, hnk⟩ ↦ ?_⟩
    by_cases htail : ∀ a b : Fin m, (a : ℕ) ≠ 0 → (b : ℕ) ≠ 0 → idx a = idx b
    · have hk0 : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
      have hj1 : idx ⟨1, h1⟩ ∈ s := by
        have hks : idx k ∈ s := by simpa [I] using hnk
        rwa [← htail k ⟨1, h1⟩ hk0 Nat.one_ne_zero]
      rw [ofMajorizationMatrix_apply_of_tail_eq hm _ _ htail]
      exact hzero (idx ⟨0, h0⟩) hidx0 (idx ⟨1, h1⟩) hj1
    · rw [ofMajorizationMatrix_apply_of_tail_ne _ _ htail]
/-- Row-diagonal weak irreducibility equivalence over `[Zero R]` (`2 ≤ m`, `[Nonempty V]`). -/
theorem isWeaklyIrreducibleZero_ofMajorizationMatrix_iff {R : Type*} [Fintype V] [Nonempty V]
    [Zero R] (hm : 2 ≤ m) (P : Matrix V V R) :
    (ofMajorizationMatrix m P).IsWeaklyIrreducibleZero ↔ P.IsBlockIrreducible := by
  rw [isWeaklyIrreducibleZero_iff, Matrix.isBlockIrreducible_iff,
    isWeaklyReducible_ofMajorizationMatrix_iff hm P]
  exact ⟨fun h ↦ ⟨‹Nonempty V›, h⟩, fun h ↦ h.2⟩
private lemma majorizationMatrix_of_ofMajorizationMatrix_eq_sub [DecidableEq V] (hm : 2 ≤ m)
    {P : Matrix V V ℝ} {s : ℝ} {B : Hypermatrix m V ℝ} (hB : B.IsNonneg)
    (hEq : ofMajorizationMatrix m P = s • unitTensor m V - B) :
    B = ofMajorizationMatrix m (majorizationMatrix B) ∧
      (majorizationMatrix B).IsEntrywiseNonneg ∧ P = s • 1 - majorizationMatrix B := by
  have hBsupp : B.IsMajorizationSupported := by
    rw [isMajorizationSupported_def]; intro idx hne
    have hEq_idx := congrFun hEq idx; rcases hne with ⟨j, k, hj, hk, hjk⟩
    have htail_ne : ¬ ∀ j k : Fin m, (j : ℕ) ≠ 0 → (k : ℕ) ≠ 0 → idx j = idx k :=
      fun h ↦ hjk (h j k hj hk)
    have hu : (unitTensor m V : Hypermatrix m V ℝ) idx = 0 := by
      rw [unitTensor_def]; exact diagonalTensor_apply_of_ne _ hjk
    rw [ofMajorizationMatrix_apply_of_tail_ne _ _ htail_ne, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, hu, mul_zero, zero_sub] at hEq_idx
    linarith
  have hBeq := eq_ofMajorizationMatrix_of_isMajorizationSupported hm hBsupp
  refine ⟨hBeq, fun i j ↦ hB (majorizationIdx m i j), ?_⟩
  rw [hBeq, ← ofMajorizationMatrix_smul_one_sub hm s (majorizationMatrix B)] at hEq
  simpa [majorizationMatrix_ofMajorizationMatrix hm] using congrArg majorizationMatrix hEq
/-- Row-diagonal `M`-tensor equivalence (`2 ≤ m`):
`(ofMajorizationMatrix m P).IsMTensor ↔ P.IsMMatrix`. -/
theorem isMTensor_ofMajorizationMatrix_iff [Fintype V] [DecidableEq V] (hm : 2 ≤ m)
    (P : Matrix V V ℝ) : (ofMajorizationMatrix m P).IsMTensor ↔ P.IsMMatrix := by
  constructor
  · rintro ⟨s, B, hB, hρ, hEq⟩
    obtain ⟨hBeq, hNnn, hPeq⟩ := majorizationMatrix_of_ofMajorizationMatrix_eq_sub hm hB hEq
    exact ⟨s, majorizationMatrix B, (spectralRadius_nonneg B).trans hρ, hNnn,
      by rwa [← spectralRadius_ofMajorizationMatrix hm, ← hBeq], hPeq⟩
  · rintro ⟨s, N, _, hN, hρ, rfl⟩
    refine ⟨s, ofMajorizationMatrix m N, (isNonneg_ofMajorizationMatrix_iff hm N).mpr hN.apply,
      ?_, ofMajorizationMatrix_smul_one_sub hm s N⟩
    rwa [spectralRadius_ofMajorizationMatrix hm N]
/-- Row-diagonal nonsingular `M`-tensor equivalence (`2 ≤ m`). -/
theorem isNonsingularMTensor_ofMajorizationMatrix_iff [Fintype V] [DecidableEq V] (hm : 2 ≤ m)
    (P : Matrix V V ℝ) :
    (ofMajorizationMatrix m P).IsNonsingularMTensor ↔ P.IsNonsingularMMatrix := by
  constructor
  · rintro ⟨s, B, hB, hρ, hEq⟩
    obtain ⟨hBeq, hNnn, hPeq⟩ := majorizationMatrix_of_ofMajorizationMatrix_eq_sub hm hB hEq
    exact ⟨s, majorizationMatrix B, (spectralRadius_nonneg B).trans hρ.le, hNnn,
      by rwa [← spectralRadius_ofMajorizationMatrix hm, ← hBeq], hPeq⟩
  · rintro ⟨s, N, _, hN, hρ, rfl⟩
    refine ⟨s, ofMajorizationMatrix m N, (isNonneg_ofMajorizationMatrix_iff hm N).mpr hN.apply,
      ?_, ofMajorizationMatrix_smul_one_sub hm s N⟩
    rwa [spectralRadius_ofMajorizationMatrix hm N]

/-- **Ostrowski / Fiedler–Pták inverse-positivity characterization**: a Z-matrix `P` is a
nonsingular M-matrix iff `IsUnit P` and `(P⁻¹).IsEntrywiseNonneg`. -/
theorem isNonsingularMMatrix_iff_isZMatrix_and_isUnit_inv_nonneg [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} :
    P.IsNonsingularMMatrix ↔ P.IsZMatrix ∧ IsUnit P ∧ (P⁻¹).IsEntrywiseNonneg := by
  refine ⟨fun hP ↦ ⟨hP.isZMatrix, hP.isUnit, hP.isEntrywiseNonneg_inv⟩, ?_⟩
  rintro ⟨hZ, hunit, hinv⟩; rcases isEmpty_or_nonempty V with hEmpty | _
  · exact ⟨1, 0, zero_le_one, Matrix.isEntrywiseNonneg_zero, by
      have hspec : spectrum ℂ ((0 : Matrix V V ℝ).map Complex.ofReal) = ∅ := by
        ext μ; simp [Subsingleton.elim _ (1 : Matrix V V ℂ)]
      rw [Matrix.perronRoot_def, _root_.spectralRadius_eq_of_unital, hspec]; simp,
      Subsingleton.elim _ _⟩
  · let α : ℝ := 1 + ∑ i : V, max (P i i) 0
    have hα_pos : 0 < α := by
      have hsum : 0 ≤ ∑ i : V, max (P i i) 0 := Finset.sum_nonneg fun i _ ↦ le_max_right _ _
      linarith
    let N : Matrix V V ℝ := α • (1 : Matrix V V ℝ) - P
    have hN : N.IsEntrywiseNonneg := by
      rw [Matrix.isEntrywiseNonneg_iff]; intro i j; change 0 ≤ α * (1 : Matrix V V ℝ) i j - P i j
      by_cases hij : i = j
      · subst hij
        have hle : P i i ≤ ∑ k : V, max (P k k) 0 := (le_max_left _ _).trans
          (Finset.single_le_sum (fun k _ ↦ le_max_right (P k k) 0) (Finset.mem_univ i))
        rw [Matrix.one_apply_eq, mul_one]; linarith
      · rw [Matrix.one_apply_ne hij, mul_zero, zero_sub, neg_nonneg]; exact hZ.offDiag_nonpos hij
    obtain ⟨r, hr0, hspec, v, hv0, hvne, hNv⟩ :=
      Matrix.exists_mulVec_eq_smul_of_nonneg (fun i j ↦ hN.apply i j)
    have hρeq : Matrix.perronRoot N = r := by
      rw [Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
    have hPv : P *ᵥ v = (α - r) • v := by
      have hPN : P = α • (1 : Matrix V V ℝ) - N := by simp [N]
      rw [hPN, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hNv, sub_smul]
    have hv_eq : v = (α - r) • (P⁻¹ *ᵥ v) := by
      rw [← Matrix.mulVec_smul, ← hPv, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hunit), Matrix.one_mulVec]
    obtain ⟨i₀, hi₀_ne⟩ := Function.ne_iff.mp hvne
    have hi₀_pos : 0 < v i₀ := lt_of_le_of_ne (hv0 i₀) hi₀_ne.symm
    have hlt : r < α := by
      by_contra hle; push Not at hle
      have hnonpos : (α - r) * (P⁻¹ *ᵥ v) i₀ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (hinv.mulVec_nonneg hv0 i₀)
      have hvi : v i₀ = (α - r) * (P⁻¹ *ᵥ v) i₀ := by simpa using congrFun hv_eq i₀
      linarith
    exact ⟨α, N, hα_pos.le, hN, hρeq ▸ hlt, by simp [N]⟩

/-- For majorization-supported `A` (`2 ≤ m`),
`A.IsNonsingularMTensor ↔ (majorizationMatrix A).IsNonsingularMMatrix`. -/
theorem isNonsingularMTensor_iff_isNonsingularMMatrix_majorizationMatrix [Fintype V] [DecidableEq V]
    (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hsupp : A.IsMajorizationSupported) :
    A.IsNonsingularMTensor ↔ (majorizationMatrix A).IsNonsingularMMatrix := by
  have hA := eq_ofMajorizationMatrix_of_isMajorizationSupported hm hsupp
  conv_lhs => rw [hA]
  exact isNonsingularMTensor_ofMajorizationMatrix_iff hm _
/-- For majorization-supported `Z`-tensors (`2 ≤ m`),
`A.IsNonsingularMTensor ↔ (majorizationMatrix A).IsPMatrix`. -/
theorem isNonsingularMTensor_iff_isPMatrix_majorizationMatrix [Fintype V] [DecidableEq V]
    (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hZ : A.IsZTensor) (hsupp : A.IsMajorizationSupported) :
    A.IsNonsingularMTensor ↔ (majorizationMatrix A).IsPMatrix := by
  have hPZ : (majorizationMatrix A).IsZMatrix := by
    rw [← isZTensor_ofMajorizationMatrix_iff hm,
      ← eq_ofMajorizationMatrix_of_isMajorizationSupported hm hsupp]; exact hZ
  rw [isNonsingularMTensor_iff_isNonsingularMMatrix_majorizationMatrix hm hsupp,
    Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hPZ, h⟩⟩
/-- For majorization-supported `Z`-tensors (`2 ≤ m`), `A.IsNonsingularMTensor` iff
`IsUnit (majorizationMatrix A) ∧ ((majorizationMatrix A)⁻¹).IsEntrywiseNonneg`. -/
theorem isNonsingularMTensor_iff_isUnit_and_inv_nonneg [Fintype V] [DecidableEq V]
    (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hZ : A.IsZTensor) (hsupp : A.IsMajorizationSupported) :
    A.IsNonsingularMTensor ↔
      IsUnit (majorizationMatrix A) ∧ ((majorizationMatrix A)⁻¹).IsEntrywiseNonneg := by
  have hPZ : (majorizationMatrix A).IsZMatrix := by
    rw [← isZTensor_ofMajorizationMatrix_iff hm,
      ← eq_ofMajorizationMatrix_of_isMajorizationSupported hm hsupp]; exact hZ
  rw [isNonsingularMTensor_iff_isNonsingularMMatrix_majorizationMatrix hm hsupp,
    isNonsingularMMatrix_iff_isZMatrix_and_isUnit_inv_nonneg]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hPZ, h⟩⟩
/-- Every majorization-supported nonsingular `M`-tensor (`m + 1 ≥ 2`) admits a nonnegative left
`(k + 1)`-inverse for every `k : ℕ`. -/
theorem exists_isLeftInverse_nonneg_of_isNonsingularMTensor [Fintype V] [DecidableEq V]
    {k m : ℕ} (hm : 1 ≤ m) {A : Hypermatrix (m + 1) V ℝ}
    (hA : A.IsNonsingularMTensor) (hsupp : A.IsMajorizationSupported) :
    ∃ B : Hypermatrix (k + 1) V ℝ, B.IsNonneg ∧ IsLeftInverse B A := by
  have hPM :=
    (isNonsingularMTensor_iff_isNonsingularMMatrix_majorizationMatrix (by omega) hsupp).mp hA
  have hPinv_nn := hPM.isEntrywiseNonneg_inv
  have hPinvP : (majorizationMatrix A)⁻¹ * majorizationMatrix A = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hPM.isUnit)
  have hA_eq : A = castOrder (by omega : 1 * m + 1 = m + 1)
      (generalMulTensor (ofMatrix (majorizationMatrix A)) (unitTensor (m + 1) V)) := by
    rw [← ofMajorizationMatrix_eq_generalMulTensor hm]
    exact eq_ofMajorizationMatrix_of_isMajorizationSupported (by omega) hsupp
  let B : Hypermatrix (k + 1) V ℝ := castOrder (by omega : k * 1 + 1 = k + 1)
    (generalMulTensor (unitTensor (k + 1) V) (ofMatrix (majorizationMatrix A)⁻¹))
  refine ⟨B, fun idx ↦ ?_, ?_⟩
  · cases idx using Fin.consCases with | cons i t =>
    dsimp only [B]; rw [generalMulTensor_unitTensor_ofMatrix_apply]
    exact Finset.prod_nonneg fun s _ ↦ hPinv_nn.apply i (t s)
  · rw [hA_eq]; exact isLeftInverse_of_mul_eq_one hm hPinvP
/-- Variant of `exists_isLeftInverse_nonneg_of_isNonsingularMTensor` for arbitrary order `2 ≤ m`. -/
theorem exists_isLeftInverse_nonneg_of_isNonsingularMTensor_of_le [Fintype V] [DecidableEq V]
    {k m : ℕ} (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    (hA : A.IsNonsingularMTensor) (hsupp : A.IsMajorizationSupported) :
    ∃ B : Hypermatrix (k + 1) V ℝ, B.IsNonneg ∧
      IsLeftInverse B (castOrder (by omega : m = (m - 1) + 1) A) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
  simpa [castOrder_rfl] using
    exists_isLeftInverse_nonneg_of_isNonsingularMTensor (by omega) hA hsupp
/-- **Strict positivity of the left `(k + 1)`-inverse of a weakly irreducible nonsingular
`M`-tensor** (`k ≥ 1`, `m ≥ 1`, `[Nonempty V]`): every entry of `B` is strictly positive. -/
theorem pos_of_isLeftInverse_of_isWeaklyIrreducibleZero_of_isNonsingularMTensor [Fintype V]
    [DecidableEq V] [Nonempty V] {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    {B : Hypermatrix (k + 1) V ℝ} {A : Hypermatrix (m + 1) V ℝ}
    (hIrr : A.IsWeaklyIrreducibleZero) (hM : A.IsNonsingularMTensor) (hInv : IsLeftInverse B A)
    (idx : Fin (k + 1) → V) : 0 < B idx := by
  obtain ⟨P, _, hA_eq, hB_eq⟩ := (isLeftInverse_iff hk hm B A).mp hInv
  have hAf : A = ofMajorizationMatrix (m + 1) P := by
    rw [hA_eq, ← ofMajorizationMatrix_eq_generalMulTensor hm P]
  have hP_irr : P.IsBlockIrreducible :=
    (isWeaklyIrreducibleZero_ofMajorizationMatrix_iff (by omega) P).mp (hAf ▸ hIrr)
  have hP_ns : P.IsNonsingularMMatrix :=
    (isNonsingularMTensor_ofMajorizationMatrix_iff (by omega) P).mp (hAf ▸ hM)
  cases idx using Fin.consCases with | cons i t =>
  rw [hB_eq, generalMulTensor_unitTensor_ofMatrix_apply]
  exact Finset.prod_pos fun s _ ↦ hP_ns.inv_apply_pos_of_isBlockIrreducible hP_irr i (t s)
/-- For any odd `k`, a majorization-supported `Z`-tensor `A` (`m + 1 ≥ 2`) is a nonsingular
`M`-tensor iff it admits a nonnegative left `(k + 1)`-inverse. -/
theorem isNonsingularMTensor_iff_exists_isLeftInverse_nonneg_of_odd [Fintype V] [DecidableEq V]
    {k m : ℕ} (hk : Odd k) (hm : 1 ≤ m) {A : Hypermatrix (m + 1) V ℝ}
    (hZ : A.IsZTensor) (hsupp : A.IsMajorizationSupported) :
    A.IsNonsingularMTensor ↔ ∃ B : Hypermatrix (k + 1) V ℝ, B.IsNonneg ∧ IsLeftInverse B A := by
  have hk1 : 1 ≤ k := Nat.succ_le_of_lt hk.pos
  refine ⟨fun hA ↦ exists_isLeftInverse_nonneg_of_isNonsingularMTensor hm hA hsupp, ?_⟩
  rintro ⟨B, hB, hinv⟩; obtain ⟨P, hP, hA_eq, hB_eq⟩ := (isLeftInverse_iff hk1 hm B A).mp hinv
  have hPmaj : majorizationMatrix A = P := by
    rw [hA_eq]; exact majorizationMatrix_castOrder_generalMulTensor_ofMatrix_unitTensor hm P
  have hPinv_nn : (P⁻¹).IsEntrywiseNonneg := fun i j ↦ by
    have h0 : 0 ≤ B (Fin.cons i (fun _ : Fin k ↦ j)) := hB _
    rw [hB_eq, generalMulTensor_unitTensor_ofMatrix_apply, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at h0
    exact hk.pow_nonneg_iff.mp h0
  rw [isNonsingularMTensor_iff_isUnit_and_inv_nonneg (by omega) hZ hsupp, hPmaj]
  exact ⟨hP, hPinv_nn⟩
/-- A majorization-supported `Z`-tensor `A` (`m + 1 ≥ 2`) is a nonsingular `M`-tensor iff it admits
an entrywise nonnegative order-`2` left inverse. -/
theorem isNonsingularMTensor_iff_exists_isLeftInverse_nonneg_two [Fintype V] [DecidableEq V]
    {m : ℕ} (hm : 1 ≤ m) {A : Hypermatrix (m + 1) V ℝ} (hZ : A.IsZTensor)
    (hsupp : A.IsMajorizationSupported) :
    A.IsNonsingularMTensor ↔ ∃ B : Hypermatrix 2 V ℝ, B.IsNonneg ∧ IsLeftInverse B A :=
  isNonsingularMTensor_iff_exists_isLeftInverse_nonneg_of_odd odd_one hm hZ hsupp
end ZAndMTensors

/-! ### Section 6: Concrete non-vacuity and separation witnesses (`Fin 2` / `Fin 3`) -/

section Witnesses
/-- Non-vacuity witness: `ofMajorizationMatrix 3 (Matrix.diagonal ![4, 1])` is a nonsingular
`M`-tensor admitting both a nonnegative left `3`-inverse and a nonnegative right `3`-inverse. -/
theorem exists_isLeftInverse_and_isRightInverse_fin_two :
    ∃ (A B C : Hypermatrix 3 (Fin 2) ℝ),
      A.IsMajorizationSupported ∧ A.IsNonsingularMTensor ∧
        B.IsNonneg ∧ C.IsNonneg ∧ IsLeftInverse B A ∧ IsLeftInverse A C := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4⁻¹, 1]
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2⁻¹, 1]
  let A : Hypermatrix 3 (Fin 2) ℝ := ofMajorizationMatrix 3 P
  let B : Hypermatrix 3 (Fin 2) ℝ :=
    castOrder (by omega : 2 * 1 + 1 = 3) (generalMulTensor (unitTensor 3 (Fin 2)) (ofMatrix Q))
  let C : Hypermatrix 3 (Fin 2) ℝ :=
    castOrder (by omega : 1 * 2 + 1 = 3) (generalMulTensor (ofMatrix S) (unitTensor 3 (Fin 2)))
  have hQP : Q * P = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two]
  have hRS : R * S = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [R, S, Matrix.mul_apply, Fin.sum_univ_two]
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
  have hAR : A = castOrder (by omega : 2 * 1 + 1 = 3)
      (generalMulTensor (unitTensor 3 (Fin 2)) (ofMatrix R)) := by
    ext idx; cases idx using Fin.consCases with | cons i t =>
    rw [generalMulTensor_unitTensor_ofMatrix_apply, Fin.prod_univ_two]
    change ofMajorizationMatrix 3 P (Fin.cons i t) = R i (t 0) * R i (t 1)
    rcases eq_or_ne (t 0) (t 1) with h01 | h01
    · have htail : ∀ j k : Fin 3, (j : ℕ) ≠ 0 → (k : ℕ) ≠ 0 →
          (Fin.cons i t : Fin 3 → Fin 2) j = (Fin.cons i t : Fin 3 → Fin 2) k := by
        intro j k hj hk; fin_cases j <;> fin_cases k <;>
          first | exact absurd rfl hj | exact absurd rfl hk | rfl | exact h01 | exact h01.symm
      rw [ofMajorizationMatrix_apply_of_tail_eq (by decide) P _ htail]
      change P i (t 0) = R i (t 0) * R i (t 1); rw [← h01]
      rcases hfin2 (t 0) with ht0 | ht0 <;> fin_cases i <;> simp [P, R, ht0]; norm_num
    · have hne : ¬ (∀ j k : Fin 3, (j : ℕ) ≠ 0 → (k : ℕ) ≠ 0 →
          (Fin.cons i t : Fin 3 → Fin 2) j = (Fin.cons i t : Fin 3 → Fin 2) k) := fun hall ↦
        h01 (hall (Fin.succ 0) (Fin.succ 1) (by decide) (by decide))
      rw [ofMajorizationMatrix_apply_of_tail_ne P (Fin.cons i t) hne]
      rcases hfin2 i with rfl | rfl <;> rcases hfin2 (t 0) with ht0 | ht0 <;>
        rcases hfin2 (t 1) with ht1 | ht1 <;> simp_all [R]
  have hPM : P.IsNonsingularMMatrix := Matrix.isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
    ⟨Matrix.isZMatrix_diagonal _, Matrix.isPMatrix_diagonal_iff.mpr fun i ↦ by
      fin_cases i <;> norm_num [P]⟩
  refine ⟨A, B, C, isMajorizationSupported_ofMajorizationMatrix _ _,
    (isNonsingularMTensor_ofMajorizationMatrix_iff (by decide) P).mpr hPM, fun idx ↦ ?_,
    fun idx ↦ ?_, ?_, ?_⟩
  · cases idx using Fin.consCases with | cons i t =>
    dsimp only [B]; rw [generalMulTensor_unitTensor_ofMatrix_apply, Fin.prod_univ_two]
    exact mul_nonneg (by rcases hfin2 (t 0) with h | h <;> fin_cases i <;> norm_num [Q, h])
      (by rcases hfin2 (t 1) with h | h <;> fin_cases i <;> norm_num [Q, h])
  · dsimp only [C]; rw [← ofMajorizationMatrix_eq_generalMulTensor (by decide : 1 ≤ 2) S]
    by_cases htail : ∀ j k : Fin 3, (j : ℕ) ≠ 0 → (k : ℕ) ≠ 0 → idx j = idx k
    · rw [ofMajorizationMatrix_apply_of_tail_eq (by decide) _ _ htail]
      rcases hfin2 (idx 0) with h0 | h0 <;> rcases hfin2 (idx 1) with h1 | h1 <;> simp [S, h0, h1]
    · rw [ofMajorizationMatrix_apply_of_tail_ne _ _ htail]
  · rw [show A = castOrder (by omega : 1 * 2 + 1 = 3)
        (generalMulTensor (ofMatrix P) (unitTensor 3 (Fin 2))) from
      ofMajorizationMatrix_eq_generalMulTensor (by decide) P]
    exact isLeftInverse_of_mul_eq_one (k := 2) (m := 2) (by decide) hQP
  · rw [hAR]; exact isLeftInverse_of_mul_eq_one (k := 2) (m := 2) (by decide) hRS
/-- Non-invertibility witness: `allOnesTensor 3 (Fin 2)` fails `IsMajorizationSupported` and has
no left `3`-inverse. -/
theorem not_exists_isLeftInverse_allOnesTensor_fin_two :
    ¬ (allOnesTensor 3 (Fin 2) : Hypermatrix 3 (Fin 2) ℝ).IsMajorizationSupported ∧
      ¬ ∃ B : Hypermatrix 3 (Fin 2) ℝ, IsLeftInverse B (allOnesTensor 3 (Fin 2)) := by
  have hns : ¬ (allOnesTensor 3 (Fin 2) : Hypermatrix 3 (Fin 2) ℝ).IsMajorizationSupported := by
    intro h; have h0 := h ![0, 0, 1] ⟨1, 2, by decide, by decide, by decide⟩; simp at h0
  exact ⟨hns, fun ⟨_, hB⟩ ↦
    hns (isMajorizationSupported_of_isLeftInverse (by decide) (by decide) hB)⟩
/-- Singular `M`-tensor witness: `ofMajorizationMatrix 3 !![1, -1; -1, 1]` is an `M`-tensor that
fails `IsNonsingularMTensor` and admits no left `3`-inverse. -/
theorem exists_isMTensor_not_isNonsingularMTensor_fin_two :
    ∃ A : Hypermatrix 3 (Fin 2) ℝ, A.IsZTensor ∧ A.IsMTensor ∧ ¬ A.IsNonsingularMTensor ∧
      ¬ ∃ B : Hypermatrix 3 (Fin 2) ℝ, IsLeftInverse B A := by
  obtain ⟨P, _, hP_sing, _, hP_not_ns⟩ :=
    Matrix.exists_isAlmostNonsingularMMatrix_isSingularMMatrix_twoByTwo
  refine ⟨ofMajorizationMatrix 3 P,
    (isZTensor_ofMajorizationMatrix_iff (by decide) P).mpr hP_sing.isZMatrix,
    (isMTensor_ofMajorizationMatrix_iff (by decide) P).mpr hP_sing.isMMatrix,
    fun hns ↦ hP_not_ns ((isNonsingularMTensor_ofMajorizationMatrix_iff (by decide) P).mp hns),
    fun ⟨_, hB⟩ ↦ ?_⟩
  have hunit := isUnit_majorizationMatrix_of_isLeftInverse (by decide) (by decide) hB
  rw [majorizationMatrix_ofMajorizationMatrix (by decide) P] at hunit
  exact ((Matrix.isUnit_iff_isUnit_det P).mp hunit).ne_zero hP_sing.det_eq_zero
/-- Nonsingular `M`-tensor witness: `ofMajorizationMatrix 3 !![2, -1; -1, 2]` admits an explicit
entrywise nonnegative left `3`-inverse. -/
theorem exists_isNonsingularMTensor_with_nonneg_leftInverse_fin_two :
    ∃ (A B : Hypermatrix 3 (Fin 2) ℝ),
      A.IsMajorizationSupported ∧ A.IsNonsingularMTensor ∧ B.IsNonneg ∧ IsLeftInverse B A := by
  obtain ⟨P, hP_ns, _, _, _, _, _⟩ := Matrix.exists_isNonsingularMMatrix_twoByTwo
  obtain ⟨B, hBnn, hBinv⟩ := exists_isLeftInverse_nonneg_of_isNonsingularMTensor (k := 2) (m := 2)
    (by decide) ((isNonsingularMTensor_ofMajorizationMatrix_iff (by decide) P).mpr hP_ns)
    (isMajorizationSupported_ofMajorizationMatrix 3 P)
  exact ⟨ofMajorizationMatrix 3 P, B, isMajorizationSupported_ofMajorizationMatrix 3 P,
    (isNonsingularMTensor_ofMajorizationMatrix_iff (by decide) P).mpr hP_ns, hBnn, hBinv⟩
/-- Sharpness witness: `ofMajorizationMatrix 3 !![1, -2; -2, 1]` is a `Z`-tensor that is not an
`M`-tensor, has no nonnegative order-`2` left inverse, yet has a nonnegative order-`3` inverse. -/
theorem exists_isZTensor_not_isMTensor_fin_two :
    ∃ A : Hypermatrix 3 (Fin 2) ℝ,
      A.IsMajorizationSupported ∧ A.IsZTensor ∧ ¬ A.IsMTensor ∧
        ¬ (∃ B : Hypermatrix 2 (Fin 2) ℝ, B.IsNonneg ∧ IsLeftInverse B A) ∧
        (∃ B : Hypermatrix 3 (Fin 2) ℝ, B.IsNonneg ∧ IsLeftInverse B A) := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -2], ![-2, 1]]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := (-1 / 3 : ℝ) • Matrix.of ![![1, 2], ![2, 1]]
  let A : Hypermatrix 3 (Fin 2) ℝ := ofMajorizationMatrix 3 P
  have hZ : P.IsZMatrix := by
    rw [Matrix.isZMatrix_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [P]
  have hnotM : ¬ P.IsMMatrix := fun hM ↦ by
    have hdet : P.det = -3 := by rw [Matrix.det_fin_two]; norm_num [P]
    linarith [hM.det_nonneg]
  have hQP : Q * P = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hAZ : A.IsZTensor := (isZTensor_ofMajorizationMatrix_iff (by decide) P).mpr hZ
  have hAnotM : ¬ A.IsMTensor := fun hM ↦
    hnotM ((isMTensor_ofMajorizationMatrix_iff (by decide) P).mp hM)
  have hno2 : ¬ ∃ B : Hypermatrix 2 (Fin 2) ℝ, B.IsNonneg ∧ IsLeftInverse B A := fun h ↦
    hAnotM (((isNonsingularMTensor_iff_exists_isLeftInverse_nonneg_two (by decide) hAZ
      (isMajorizationSupported_ofMajorizationMatrix 3 P)).mpr h).isMTensor)
  let B₃ : Hypermatrix 3 (Fin 2) ℝ :=
    castOrder (by omega : 2 * 1 + 1 = 3) (generalMulTensor (unitTensor 3 (Fin 2)) (ofMatrix Q))
  have hB3nn : B₃.IsNonneg := fun idx ↦ by
    cases idx using Fin.consCases with | cons i t =>
    dsimp only [B₃]; rw [generalMulTensor_unitTensor_ofMatrix_apply, Fin.prod_univ_two]
    have hneg : ∀ a b : Fin 2, Q a b ≤ 0 := fun a b ↦ by
      fin_cases a <;> fin_cases b <;> norm_num [Q]
    exact mul_nonneg_of_nonpos_of_nonpos (hneg i (t 0)) (hneg i (t 1))
  have hB3inv : IsLeftInverse B₃ A := by
    rw [show A = castOrder (by omega : 1 * 2 + 1 = 3)
        (generalMulTensor (ofMatrix P) (unitTensor 3 (Fin 2))) from
      ofMajorizationMatrix_eq_generalMulTensor (by decide) P]
    exact isLeftInverse_of_mul_eq_one (k := 2) (m := 2) (by decide) hQP
  exact ⟨A, isMajorizationSupported_ofMajorizationMatrix 3 P,
    hAZ, hAnotM, hno2, ⟨B₃, hB3nn, hB3inv⟩⟩
/-- Reducibility and weak irreducibility separation witnesses on `Fin 2` and `Fin 3`. -/
theorem exists_reducibility_separations :
    ((unitTensor 3 (Fin 2) : Hypermatrix 3 (Fin 2) ℝ).IsReducible ∧
      (unitTensor 3 (Fin 2) : Hypermatrix 3 (Fin 2) ℝ).IsWeaklyReducible ∧
      ¬ (unitTensor 3 (Fin 2) : Hypermatrix 3 (Fin 2) ℝ).IsWeaklyIrreducibleZero) ∧
    (weaklyIrredNotIrredWitness.IsReducible ∧ weaklyIrredNotIrredWitness.IsWeaklyIrreducibleZero ∧
      ¬ weaklyIrredNotIrredWitness.IsWeaklyReducible) ∧
    ((allOnesTensor 3 (Fin 2) : Hypermatrix 3 (Fin 2) ℝ).IsIrreducible ∧
      (allOnesTensor 3 (Fin 2) : Hypermatrix 3 (Fin 2) ℝ).IsWeaklyIrreducibleZero) := by
  have hu_wr : (unitTensor 3 (Fin 2) : Hypermatrix 3 (Fin 2) ℝ).IsWeaklyReducible := by
    refine ⟨{0}, by decide, ⟨0, rfl⟩, fun hu ↦ ?_, fun idx h0 ⟨k, hk, hnk⟩ ↦ ?_⟩
    · exact absurd (hu ▸ Set.mem_univ (1 : Fin 2) : (1 : Fin 2) ∈ ({0} : Set (Fin 2))) (by decide)
    · rw [unitTensor_def]; exact diagonalTensor_apply_of_ne _ (j := 0) (k := k) fun h ↦
        hnk (by simpa [h.symm] using h0)
  have hw_r : weaklyIrredNotIrredWitness.IsReducible := by
    have h := not_isIrreducible_weaklyIrredNotIrredWitness; rwa [isIrreducible_iff, not_not] at h
  have hw_wi : weaklyIrredNotIrredWitness.IsWeaklyIrreducibleZero :=
    (isWeaklyIrreducibleZero_iff_isWeaklyIrreducible (by decide)
      isNonneg_weaklyIrredNotIrredWitness).mpr isWeaklyIrreducible_weaklyIrredNotIrredWitness
  have ha_irr : (allOnesTensor 3 (Fin 2) : Hypermatrix 3 (Fin 2) ℝ).IsIrreducible :=
    isIrreducible_allOnesTensor (by decide)
  exact ⟨⟨hu_wr.isReducible (by decide), hu_wr, fun h ↦ h hu_wr⟩,
    ⟨hw_r, hw_wi, fun h ↦ hw_wi h⟩, ⟨ha_irr, ha_irr.isWeaklyIrreducibleZero (by decide)⟩⟩
end Witnesses
end Hypermatrix
