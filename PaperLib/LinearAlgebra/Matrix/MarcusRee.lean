/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CalculusOfVariations.RankOneConvex
public import PaperLib.LinearAlgebra.Matrix.DoublyStochasticArray
public import PaperLib.LinearAlgebra.Matrix.Substochastic

import Mathlib.Analysis.Convex.Birkhoff
import TauCeti.LinearAlgebra.Matrix.Permutation

/-!
# The Marcus–Ree Inequality, Erdős Matrices, and the Ottolini–Tripathi Bound

Marcus–Ree theory on the Birkhoff polytope `Matrix.doublyStochastic ℝ ι` of square real doubly
stochastic matrices over arbitrary finite index types `ι`, proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Frobenius pairing & squared norm (`Matrix.frobInner`, `PaperLib.Matrix.frobNormSq`)**:
   finite-sum linearity, reindexing invariance, permutation pairing
   `A.frobInner (σ.permMatrix ℝ)`, and `frobNormSq A = ∑ i, ∑ j, (A i j) ^ 2` with `PermEquiv`,
   block-diagonal, and continuity APIs.
2. **Maximal trace & Marcus–Ree functional (`PaperLib.Matrix.maxtrace`,
   `PaperLib.Matrix.marcusReeDelta`)**: `maxtrace A = sup'_σ ∑ i, A i (σ i)` and
   `marcusReeDelta A = maxtrace A - frobNormSq A`, with transpose/`PermEquiv` invariance,
   sublinearity, nonnegative block additivity, and continuity.
3. **Marcus–Ree (1959) inequalities**: `A.frobInner B ≤ maxtrace A` for
   `B ∈ doublyStochastic ℝ ι`, `frobNormSq A ≤ maxtrace A`, and `0 ≤ marcusReeDelta A`.
4. **Erdős matrices (`PaperLib.Matrix.IsErdosMatrix`)**: invariance, canonical examples (`1`,
   `σ.permMatrix ℝ`, `completeConsensus ι`, direct sums), convex-combination defect formula with
   `completeConsensus ι`, the Marcus–Ree zero-entry theorem, positive-diagonal trace maximization,
   and uniqueness of Erdős matrices with a prescribed `entrySupport`.
5. **Ottolini–Tripathi sharp upper bound (`PaperLib.Matrix.ottoliniTripathiMatrix`)**: for nonempty
   `ι` and `A ∈ doublyStochastic ℝ ι`, `marcusReeDelta A ≤ (Fintype.card ι - 1 : ℝ) / 4`, with
   equality iff `A.PermEquiv (ottoliniTripathiMatrix ι)`.
6. **Substochastic `2n × 2n` block dilation & `Fin 2` witnesses**: embedding doubly substochastic
   matrices into `doublyStochastic ℝ (ι ⊕ ι)`, plus `Fin 2` separation and sharpness witnesses.

## Main declarations

- `PaperLib.Matrix.frobInner_submatrix_equiv`, `PaperLib.Matrix.frobInner_permMatrix_right`,
  `PaperLib.Matrix.frobNormSq`, `PaperLib.Matrix.frobNormSq_eq_frobInner_self`,
  `PaperLib.Matrix.frobNormSq_eq_zero_iff`, `PaperLib.Matrix.PermEquiv.frobNormSq_eq`,
  `PaperLib.Matrix.frobNormSq_fromBlocks_zero`, `PaperLib.Matrix.continuous_frobNormSq`
- `PaperLib.Matrix.maxtrace`, `PaperLib.Matrix.maxtrace_le_iff`, `PaperLib.Matrix.maxtrace_eq_iff`,
  `PaperLib.Matrix.PermEquiv.maxtrace_eq`, `PaperLib.Matrix.maxtrace_fromBlocks_zero`,
  `PaperLib.Matrix.continuous_maxtrace`, `PaperLib.Matrix.marcusReeDelta`,
  `PaperLib.Matrix.PermEquiv.marcusReeDelta_eq`, `PaperLib.Matrix.marcusReeDelta_fromBlocks_zero`,
  `PaperLib.Matrix.continuous_marcusReeDelta`
- `PaperLib.Matrix.frobInner_le_maxtrace_of_mem_doublyStochastic`,
  `PaperLib.Matrix.frobNormSq_le_maxtrace_of_mem_doublyStochastic`,
  `PaperLib.Matrix.marcusReeDelta_nonneg`
- `PaperLib.Matrix.IsErdosMatrix`, `PaperLib.Matrix.marcusReeDelta_convex_completeConsensus`,
  `PaperLib.Matrix.IsErdosMatrix.exists_apply_eq_zero_of_ne_completeConsensus`,
  `PaperLib.Matrix.IsErdosMatrix.sum_perm_eq_maxtrace_of_forall_pos`,
  `PaperLib.Matrix.IsErdosMatrix.eq_of_entrySupport_eq`
- `PaperLib.Matrix.ottoliniTripathiMatrix`,
  `PaperLib.Matrix.marcusReeDelta_ottoliniTripathiMatrix`,
  `PaperLib.Matrix.marcusReeDelta_le_card_sub_one_div_four`,
  `PaperLib.Matrix.marcusReeDelta_eq_card_sub_one_div_four_iff`,
  `PaperLib.Matrix.exists_doublyStochastic_sum_extension`

## References

* M. Marcus and R. Ree, *Diagonals of doubly stochastic matrices*, Quart. J. Math. Oxford Ser. (2)
  **10** (1959), 296–302, `doi:10.1093/qmath/10.1.296`.
* L. Bouthat, J. Mashreghi, and F. Morneau-Guérin, *On a question of Erdős on doubly stochastic
  matrices*, Linear and Multilinear Algebra **72** (2024), `doi:10.1080/03081087.2023.2300674`.
* R. Tripathi, *Some observations on Erdős matrices*, Linear Algebra Appl. **708** (2025),
  `doi:10.1016/j.laa.2024.12.002`.
* A. Kushwaha and R. Tripathi, *A note on Erdős matrices and Marcus–Ree inequality*,
  Linear Algebra Appl. **723** (2025), `doi:10.1016/j.laa.2025.07.012`.
* Aman Kushwaha, Raghavendra Tripathi, *A note on Erdős matrices and Marcus\unicode{x2013}Ree
  inequality*, arXiv:2503.09542 (2025) (source licensed under CC BY 4.0).
-/

public section

open _root_.Matrix
open scoped Matrix

namespace PaperLib.Matrix

private lemma continuous_sum_aux {X α : Type*} [TopologicalSpace X] (s : Finset α)
    {f : α → X → ℝ} (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous fun x ↦ ∑ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma sum_sub_const_sq {α : Type*} (s : Finset α) (f : α → ℝ) (c : ℝ) :
    ∑ x ∈ s, (f x - c) ^ 2 =
      (∑ x ∈ s, (f x) ^ 2) - 2 * c * (∑ x ∈ s, f x) + (s.card : ℝ) * c ^ 2 := by
  have hsq : ∀ x : α, (f x - c) ^ 2 = (f x) ^ 2 - 2 * c * f x + c ^ 2 := fun _ ↦ by ring
  simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul]

/-! ### 1. Frobenius inner product extensions and squared Frobenius norm -/

section FrobeniusInner
/-- Finite-sum linearity of `Matrix.frobInner` in its first argument. -/
theorem frobInner_sum_left {α m n : Type*} [Fintype m] [Fintype n] (s : Finset α)
    (f : α → Matrix m n ℝ) (B : Matrix m n ℝ) :
    (∑ a ∈ s, f a).frobInner B = ∑ a ∈ s, (f a).frobInner B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => simp [Finset.sum_insert ha, ih]

/-- Finite-sum linearity of `Matrix.frobInner` in its second argument. -/
theorem frobInner_sum_right {α m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (s : Finset α) (g : α → Matrix m n ℝ) :
    A.frobInner (∑ a ∈ s, g a) = ∑ a ∈ s, A.frobInner (g a) := by
  rw [frobInner_comm, frobInner_sum_left]
  exact Finset.sum_congr rfl fun a _ ↦ frobInner_comm (g a) A

/-- Simultaneous row and column reindexing by equivalences preserves `Matrix.frobInner`. -/
theorem frobInner_submatrix_equiv {m n m' n' : Type*} [Fintype m] [Fintype n]
    [Fintype m'] [Fintype n'] (A B : Matrix m n ℝ) (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    (A.submatrix e₁ e₂).frobInner (B.submatrix e₁ e₂) = A.frobInner B := by
  rw [frobInner_eq_sum, frobInner_eq_sum]
  exact (Equiv.sum_comp e₁ fun i ↦ ∑ j', A i (e₂ j') * B i (e₂ j')).trans
    (Finset.sum_congr rfl fun i _ ↦ Equiv.sum_comp e₂ fun j ↦ A i j * B i j)

/-- Pairing a square real matrix against `σ.permMatrix ℝ` extracts `∑ i, A i (σ i)`. -/
theorem frobInner_permMatrix_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (σ : Equiv.Perm ι) :
    A.frobInner (σ.permMatrix ℝ) = ∑ i, A i (σ i) := by
  rw [frobInner_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
end FrobeniusInner

section FrobeniusNormSq

variable {ι : Type*} [Fintype ι]

/-- The squared Frobenius norm `∑ i, ∑ j, (A i j) ^ 2` of a square real matrix `A`. -/
@[expose]
def frobNormSq (A : Matrix ι ι ℝ) : ℝ := ∑ i, ∑ j, (A i j) ^ 2

theorem frobNormSq_def (A : Matrix ι ι ℝ) : frobNormSq A = ∑ i, ∑ j, (A i j) ^ 2 := rfl

/-- `PaperLib.Matrix.frobNormSq` coincides with the self Frobenius inner product `A.frobInner A`. -/
theorem frobNormSq_eq_frobInner_self (A : Matrix ι ι ℝ) : frobNormSq A = A.frobInner A := by
  rw [frobNormSq_def, frobInner_eq_sum]; simp_rw [sq]

/-- The squared Frobenius norm of any square real matrix is nonnegative. -/
theorem frobNormSq_nonneg (A : Matrix ι ι ℝ) : 0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (A i j)

@[simp, grind =]
theorem frobNormSq_zero : frobNormSq (0 : Matrix ι ι ℝ) = 0 := by simp [frobNormSq_def]

/-- `frobNormSq A = 0` if and only if `A = 0`. -/
@[simp, grind =]
theorem frobNormSq_eq_zero_iff {A : Matrix ι ι ℝ} : frobNormSq A = 0 ↔ A = 0 := by
  rw [frobNormSq_eq_frobInner_self, frobInner_self_eq_zero_iff]

/-- Scalar homogeneity `frobNormSq (c • A) = c ^ 2 * frobNormSq A`. -/
theorem frobNormSq_smul (c : ℝ) (A : Matrix ι ι ℝ) :
    frobNormSq (c • A) = c ^ 2 * frobNormSq A := by
  rw [frobNormSq_eq_frobInner_self, frobInner_smul_left, frobInner_smul_right,
    ← frobNormSq_eq_frobInner_self]; ring

/-- Quadratic expansion of `frobNormSq (A + B)`. -/
theorem frobNormSq_add (A B : Matrix ι ι ℝ) :
    frobNormSq (A + B) = frobNormSq A + 2 * A.frobInner B + frobNormSq B := by
  simp only [frobNormSq_eq_frobInner_self, frobInner_add_self]

/-- Quadratic expansion of `frobNormSq (A - B)`. -/
theorem frobNormSq_sub (A B : Matrix ι ι ℝ) :
    frobNormSq (A - B) = frobNormSq A - 2 * A.frobInner B + frobNormSq B := by
  rw [frobNormSq_eq_frobInner_self, frobInner_sub_left, frobInner_sub_right, frobInner_sub_right,
    frobInner_comm B A, ← frobNormSq_eq_frobInner_self, ← frobNormSq_eq_frobInner_self]; ring

/-- Transposition preserves `PaperLib.Matrix.frobNormSq`. -/
@[simp, grind =]
theorem frobNormSq_transpose (A : Matrix ι ι ℝ) : frobNormSq Aᵀ = frobNormSq A := by
  rw [frobNormSq_eq_frobInner_self, frobInner_transpose, ← frobNormSq_eq_frobInner_self]

/-- Simultaneous row and column reindexing by equivalences preserves
`PaperLib.Matrix.frobNormSq`. -/
theorem frobNormSq_submatrix_equiv {κ : Type*} [Fintype κ] (A : Matrix ι ι ℝ) (e₁ e₂ : κ ≃ ι) :
    frobNormSq (A.submatrix e₁ e₂) = frobNormSq A := by
  rw [frobNormSq_eq_frobInner_self, frobInner_submatrix_equiv, ← frobNormSq_eq_frobInner_self]

/-- Permutation-equivalent square real matrices have equal squared Frobenius norms. -/
theorem PermEquiv.frobNormSq_eq {A B : Matrix ι ι ℝ} (h : A.PermEquiv B) :
    frobNormSq A = frobNormSq B := by
  rw [permEquiv_iff] at h; rcases h with ⟨σ, τ, rfl⟩; exact (frobNormSq_submatrix_equiv A σ τ).symm

/-- Block-diagonal additivity of `PaperLib.Matrix.frobNormSq`. -/
theorem frobNormSq_fromBlocks_zero {κ : Type*} [Fintype κ] (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) :
    frobNormSq (fromBlocks A 0 0 B) = frobNormSq A + frobNormSq B := by
  simp [frobNormSq_def, Fintype.sum_sum_type]

/-- Every permutation matrix on `ι` has squared Frobenius norm `Fintype.card ι`. -/
theorem frobNormSq_permMatrix [DecidableEq ι] (σ : Equiv.Perm ι) :
    frobNormSq (σ.permMatrix ℝ) = Fintype.card ι := by
  rw [frobNormSq_eq_frobInner_self, frobInner_permMatrix_right]
  simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

/-- The identity matrix on `ι` has squared Frobenius norm `Fintype.card ι`. -/
theorem frobNormSq_one [DecidableEq ι] : frobNormSq (1 : Matrix ι ι ℝ) = Fintype.card ι := by
  simpa only [permMatrix_one] using frobNormSq_permMatrix (1 : Equiv.Perm ι)

/-- Continuity of `PaperLib.Matrix.frobNormSq` on `Matrix ι ι ℝ`. -/
theorem continuous_frobNormSq : Continuous (frobNormSq (ι := ι)) :=
  continuous_sum_aux Finset.univ fun i _ ↦
    continuous_sum_aux Finset.univ fun j _ ↦ ((continuous_apply j).comp (continuous_apply i)).pow 2

end FrobeniusNormSq

/-! ### 2. Maximal trace and the Marcus–Ree functional -/

section MaxtraceAndDelta

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Maximal permutation diagonal sum `sup'_σ ∑ i, A i (σ i)` of a square real matrix `A`. -/
@[expose]
noncomputable def maxtrace (A : Matrix ι ι ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun σ : Equiv.Perm ι ↦ ∑ i, A i (σ i)

theorem maxtrace_def (A : Matrix ι ι ℝ) :
    maxtrace A = Finset.univ.sup' Finset.univ_nonempty fun σ : Equiv.Perm ι ↦ ∑ i, A i (σ i) :=
  rfl

/-- Every permutation diagonal sum of `A` is bounded above by `maxtrace A`. -/
theorem sum_perm_le_maxtrace (A : Matrix ι ι ℝ) (σ : Equiv.Perm ι) :
    ∑ i, A i (σ i) ≤ maxtrace A :=
  Finset.le_sup' (fun τ : Equiv.Perm ι ↦ ∑ i, A i (τ i)) (Finset.mem_univ σ)

/-- Pairing `A` with any permutation matrix is bounded above by `maxtrace A`. -/
theorem frobInner_permMatrix_le_maxtrace (A : Matrix ι ι ℝ) (σ : Equiv.Perm ι) :
    A.frobInner (σ.permMatrix ℝ) ≤ maxtrace A := by
  rw [frobInner_permMatrix_right]; exact sum_perm_le_maxtrace A σ

/-- Attainment of `maxtrace A` at a maximizing permutation `σ : Equiv.Perm ι`. -/
theorem exists_perm_sum_eq_maxtrace (A : Matrix ι ι ℝ) :
    ∃ σ : Equiv.Perm ι, ∑ i, A i (σ i) = maxtrace A := by
  obtain ⟨σ, _, hσ⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun τ : Equiv.Perm ι ↦ ∑ i, A i (τ i))
  exact ⟨σ, hσ.symm⟩

/-- Upper-bound characterization of `PaperLib.Matrix.maxtrace`. -/
theorem maxtrace_le_iff {A : Matrix ι ι ℝ} {c : ℝ} :
    maxtrace A ≤ c ↔ ∀ σ : Equiv.Perm ι, ∑ i, A i (σ i) ≤ c := by
  simpa only [maxtrace_def, Finset.mem_univ, forall_true_left] using
    (Finset.sup'_le_iff Finset.univ_nonempty (fun σ : Equiv.Perm ι ↦ ∑ i, A i (σ i)))

/-- Equality characterization of `PaperLib.Matrix.maxtrace`. -/
theorem maxtrace_eq_iff {A : Matrix ι ι ℝ} {c : ℝ} :
    maxtrace A = c ↔
      (∀ σ : Equiv.Perm ι, ∑ i, A i (σ i) ≤ c) ∧ ∃ σ : Equiv.Perm ι, ∑ i, A i (σ i) = c := by
  refine ⟨?_, fun ⟨hle, σ, hσ⟩ ↦ le_antisymm (maxtrace_le_iff.mpr hle)
    (hσ ▸ sum_perm_le_maxtrace A σ)⟩
  rintro rfl; exact ⟨sum_perm_le_maxtrace A, exists_perm_sum_eq_maxtrace A⟩

/-- Transposition preserves `PaperLib.Matrix.maxtrace`. -/
@[simp, grind =]
theorem maxtrace_transpose (A : Matrix ι ι ℝ) : maxtrace Aᵀ = maxtrace A := by
  have hle : ∀ M : Matrix ι ι ℝ, maxtrace Mᵀ ≤ maxtrace M := fun M ↦
    maxtrace_le_iff.mpr fun σ ↦ by
      have hsum : ∑ i, M (σ i) i = ∑ j, M j (σ⁻¹ j) := by
        simpa using Equiv.sum_comp σ (fun j ↦ M j (σ⁻¹ j))
      simpa only [transpose_apply, hsum] using sum_perm_le_maxtrace M σ⁻¹
  exact le_antisymm (hle A) (by simpa using hle Aᵀ)

private lemma maxtrace_submatrix_equiv_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix ι ι ℝ) (f₁ f₂ : κ ≃ ι) : maxtrace (M.submatrix f₁ f₂) ≤ maxtrace M :=
  maxtrace_le_iff.mpr fun σ ↦ by
    let τ : Equiv.Perm ι := f₁.symm.trans (σ.trans f₂)
    have hsum : ∑ k : κ, M (f₁ k) (f₂ (σ k)) = ∑ i : ι, M i (τ i) := by
      simpa [τ] using Equiv.sum_comp f₁ (fun i ↦ M i (τ i))
    simpa only [submatrix_apply, hsum] using sum_perm_le_maxtrace M τ

/-- Simultaneous row and column reindexing by equivalences preserves
`PaperLib.Matrix.maxtrace`. -/
theorem maxtrace_submatrix_equiv {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (e₁ e₂ : κ ≃ ι) : maxtrace (A.submatrix e₁ e₂) = maxtrace A := by
  refine le_antisymm (maxtrace_submatrix_equiv_le A e₁ e₂) ?_
  have hback := maxtrace_submatrix_equiv_le (A.submatrix e₁ e₂) e₁.symm e₂.symm
  have hsub : (A.submatrix e₁ e₂).submatrix e₁.symm e₂.symm = A := by ext i j; simp
  rwa [hsub] at hback

/-- Permutation-equivalent square real matrices have equal maximal traces. -/
theorem PermEquiv.maxtrace_eq {A B : Matrix ι ι ℝ} (h : A.PermEquiv B) :
    maxtrace A = maxtrace B := by
  rw [permEquiv_iff] at h; rcases h with ⟨σ, τ, rfl⟩; exact (maxtrace_submatrix_equiv A σ τ).symm

/-- Subadditivity of `PaperLib.Matrix.maxtrace`. -/
theorem maxtrace_add_le (A B : Matrix ι ι ℝ) : maxtrace (A + B) ≤ maxtrace A + maxtrace B :=
  maxtrace_le_iff.mpr fun σ ↦ by
    change ∑ i, (A i (σ i) + B i (σ i)) ≤ maxtrace A + maxtrace B
    rw [Finset.sum_add_distrib]
    exact add_le_add (sum_perm_le_maxtrace A σ) (sum_perm_le_maxtrace B σ)

/-- Positive-homogeneous scaling of `PaperLib.Matrix.maxtrace` for nonnegative real scalars. -/
theorem maxtrace_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (A : Matrix ι ι ℝ) :
    maxtrace (c • A) = c * maxtrace A := by
  rw [maxtrace_eq_iff]; refine ⟨fun σ ↦ ?_, ?_⟩
  · change ∑ i, c * A i (σ i) ≤ c * maxtrace A
    rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (sum_perm_le_maxtrace A σ) hc
  · obtain ⟨σ, hσ⟩ := exists_perm_sum_eq_maxtrace A
    refine ⟨σ, ?_⟩; change ∑ i, c * A i (σ i) = c * maxtrace A; rw [← Finset.mul_sum, hσ]

private lemma sum_inl_le_maxtrace {α β : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : ∀ i j, 0 ≤ M i j) (f : α → α ⊕ β) (hf : Function.Injective f) :
    (∑ i : α, match f i with | .inl j => M i j | .inr _ => 0) ≤ maxtrace M := by
  classical
  let g : {i : α // (f i).isLeft = true} → α := fun x ↦ (f x.val).getLeft x.property
  have hg : Function.Injective g := by
    rintro ⟨i₁, h₁⟩ ⟨i₂, h₂⟩ heq; dsimp only [g] at heq
    apply Subtype.ext; apply hf; rw [← Sum.inl_getLeft (f i₁) h₁, ← Sum.inl_getLeft (f i₂) h₂, heq]
  let τ : Equiv.Perm α := (Equiv.ofInjective g hg).extendSubtype
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans (sum_perm_le_maxtrace M τ)
  cases hfi : f i with
  | inl j =>
    have hi : (f i).isLeft = true := by simp [hfi]
    have hτ : τ i = j := by
      simpa [τ, g, hfi] using (Equiv.ofInjective g hg).extendSubtype_apply_of_mem i hi
    rw [hτ]
  | inr _ => exact hM i (τ i)

/-- Block-diagonal additivity of `PaperLib.Matrix.maxtrace` for entrywise nonnegative matrices. -/
theorem maxtrace_fromBlocks_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ} (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) :
    maxtrace (fromBlocks A 0 0 B) = maxtrace A + maxtrace B := by
  refine le_antisymm (maxtrace_le_iff.mpr fun σ ↦ ?_) ?_
  · rw [Fintype.sum_sum_type]
    have h₁ : ∑ i : ι, fromBlocks A 0 0 B (.inl i) (σ (.inl i)) ≤ maxtrace A :=
      (le_of_eq (Finset.sum_congr rfl fun i _ ↦ by cases σ (.inl i) <;> rfl)).trans
        (sum_inl_le_maxtrace hA (fun i ↦ σ (.inl i)) (σ.injective.comp Sum.inl_injective))
    have h₂ : ∑ k : κ, fromBlocks A 0 0 B (.inr k) (σ (.inr k)) ≤ maxtrace B :=
      (le_of_eq (Finset.sum_congr rfl fun k _ ↦ by cases σ (.inr k) <;> rfl)).trans
        (sum_inl_le_maxtrace hB (fun k ↦ Equiv.sumComm ι κ (σ (.inr k)))
          ((Equiv.sumComm ι κ).injective.comp (σ.injective.comp Sum.inr_injective)))
    exact add_le_add h₁ h₂
  · obtain ⟨σ₁, hσ₁⟩ := exists_perm_sum_eq_maxtrace A
    obtain ⟨σ₂, hσ₂⟩ := exists_perm_sum_eq_maxtrace B
    let σ : Equiv.Perm (ι ⊕ κ) := Equiv.sumCongr σ₁ σ₂
    have hsum : ∑ x : ι ⊕ κ, fromBlocks A 0 0 B x (σ x) = maxtrace A + maxtrace B := by
      simp [Fintype.sum_sum_type, σ, hσ₁, hσ₂]
    exact hsum ▸ sum_perm_le_maxtrace (fromBlocks A 0 0 B) σ

/-- Every permutation matrix on `ι` has maximal trace `Fintype.card ι`. -/
theorem maxtrace_permMatrix (σ : Equiv.Perm ι) : maxtrace (σ.permMatrix ℝ) = Fintype.card ι := by
  rw [maxtrace_eq_iff]
  refine ⟨fun τ ↦ ?_, σ, by simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]⟩
  calc ∑ i : ι, σ.permMatrix ℝ i (τ i)
      ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦
        le_one_of_mem_doublyStochastic permMatrix_mem_doublyStochastic
    _ = Fintype.card ι := by simp

/-- The identity matrix on `ι` has maximal trace `Fintype.card ι`. -/
theorem maxtrace_one : maxtrace (1 : Matrix ι ι ℝ) = Fintype.card ι := by
  simpa only [permMatrix_one] using maxtrace_permMatrix (1 : Equiv.Perm ι)

/-- Continuity of `PaperLib.Matrix.maxtrace` on `Matrix ι ι ℝ`. -/
theorem continuous_maxtrace : Continuous (maxtrace (ι := ι)) :=
  Continuous.finset_sup'_apply Finset.univ_nonempty fun σ _ ↦
    continuous_sum_aux Finset.univ fun i _ ↦ (continuous_apply (σ i)).comp (continuous_apply i)

/-- The Marcus–Ree defect functional `maxtrace A - frobNormSq A`. -/
@[expose]
noncomputable def marcusReeDelta (A : Matrix ι ι ℝ) : ℝ := maxtrace A - frobNormSq A

theorem marcusReeDelta_def (A : Matrix ι ι ℝ) : marcusReeDelta A = maxtrace A - frobNormSq A := rfl

/-- Transposition preserves `PaperLib.Matrix.marcusReeDelta`. -/
@[simp, grind =]
theorem marcusReeDelta_transpose (A : Matrix ι ι ℝ) : marcusReeDelta Aᵀ = marcusReeDelta A := by
  rw [marcusReeDelta_def, marcusReeDelta_def, maxtrace_transpose, frobNormSq_transpose]

/-- Simultaneous row and column reindexing by equivalences preserves
`PaperLib.Matrix.marcusReeDelta`. -/
theorem marcusReeDelta_submatrix_equiv {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (e₁ e₂ : κ ≃ ι) :
    marcusReeDelta (A.submatrix e₁ e₂) = marcusReeDelta A := by
  rw [marcusReeDelta_def, marcusReeDelta_def, maxtrace_submatrix_equiv, frobNormSq_submatrix_equiv]

/-- Permutation-equivalent square real matrices have equal Marcus–Ree functionals. -/
theorem PermEquiv.marcusReeDelta_eq {A B : Matrix ι ι ℝ} (h : A.PermEquiv B) :
    marcusReeDelta A = marcusReeDelta B := by
  rw [marcusReeDelta_def, marcusReeDelta_def, PermEquiv.maxtrace_eq h, PermEquiv.frobNormSq_eq h]

/-- Block-diagonal additivity of `PaperLib.Matrix.marcusReeDelta` for entrywise nonnegative
matrices. -/
theorem marcusReeDelta_fromBlocks_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ} (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) :
    marcusReeDelta (fromBlocks A 0 0 B) = marcusReeDelta A + marcusReeDelta B := by
  rw [marcusReeDelta_def, maxtrace_fromBlocks_zero hA hB, frobNormSq_fromBlocks_zero,
    marcusReeDelta_def, marcusReeDelta_def]; ring

/-- Continuity of `PaperLib.Matrix.marcusReeDelta` on `Matrix ι ι ℝ`. -/
theorem continuous_marcusReeDelta : Continuous (marcusReeDelta (ι := ι)) :=
  continuous_maxtrace.sub continuous_frobNormSq

end MaxtraceAndDelta

/-! ### 3. Marcus–Ree (1959) inequalities -/

section MarcusReeInequalities

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Permutation equivalence preserves membership in `Matrix.doublyStochastic`. -/
theorem PermEquiv.mem_doublyStochastic_iff {A B : Matrix ι ι ℝ} (h : A.PermEquiv B) :
    A ∈ doublyStochastic ℝ ι ↔ B ∈ doublyStochastic ℝ ι := by
  rw [permEquiv_iff] at h; rcases h with ⟨σ, τ, rfl⟩
  simpa [reindex_apply] using
    (reindex_mem_doublyStochastic_iff (M := A) (e₁ := σ.symm) (e₂ := τ.symm)).symm

/-- `Matrix.completeConsensus ι` is doubly stochastic. -/
theorem completeConsensus_mem_doublyStochastic : completeConsensus ι ∈ doublyStochastic ℝ ι :=
  mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mpr
    ⟨completeConsensus_mem_rowStochastic, completeConsensus_mem_colStochastic⟩

/-- Block-diagonal direct sums of doubly stochastic matrices are doubly stochastic. -/
theorem fromBlocks_zero_mem_doublyStochastic {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ}
    (hA : A ∈ doublyStochastic ℝ ι) (hB : B ∈ doublyStochastic ℝ κ) :
    fromBlocks A 0 0 B ∈ doublyStochastic ℝ (ι ⊕ κ) := by
  rw [mem_doublyStochastic_iff_sum]; refine ⟨?_, ?_, ?_⟩
  · rintro (i | k) (j | l)
    · exact nonneg_of_mem_doublyStochastic hA
    · exact le_rfl
    · exact le_rfl
    · exact nonneg_of_mem_doublyStochastic hB
  · rintro (i | k) <;> simp [Fintype.sum_sum_type, sum_row_of_mem_doublyStochastic hA,
      sum_row_of_mem_doublyStochastic hB]
  · rintro (j | l) <;> simp [Fintype.sum_sum_type, sum_col_of_mem_doublyStochastic hA,
      sum_col_of_mem_doublyStochastic hB]

/-- **Linear Marcus–Ree inequality**: pairing any square real matrix `A` against a doubly
stochastic matrix `B` is at most `maxtrace A`. -/
theorem frobInner_le_maxtrace_of_mem_doublyStochastic (A : Matrix ι ι ℝ)
    {B : Matrix ι ι ℝ} (hB : B ∈ doublyStochastic ℝ ι) : A.frobInner B ≤ maxtrace A := by
  obtain ⟨w, hw_nn, hw_sum, rfl⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hB
  calc A.frobInner (∑ σ : Equiv.Perm ι, w σ • σ.permMatrix ℝ)
      = ∑ σ : Equiv.Perm ι, w σ * A.frobInner (σ.permMatrix ℝ) := by
          rw [frobInner_sum_right]
          exact Finset.sum_congr rfl fun σ _ ↦ frobInner_smul_right (w σ) A (σ.permMatrix ℝ)
    _ ≤ ∑ σ : Equiv.Perm ι, w σ * maxtrace A := Finset.sum_le_sum fun σ _ ↦
          mul_le_mul_of_nonneg_left (frobInner_permMatrix_le_maxtrace A σ) (hw_nn σ)
    _ = (∑ σ : Equiv.Perm ι, w σ) * maxtrace A := (Finset.sum_mul _ _ _).symm
    _ = maxtrace A := by rw [hw_sum, one_mul]

/-- **Marcus–Ree (1959) inequality**: every doubly stochastic real matrix `A` satisfies
`frobNormSq A ≤ maxtrace A`. -/
theorem frobNormSq_le_maxtrace_of_mem_doublyStochastic {A : Matrix ι ι ℝ}
    (hA : A ∈ doublyStochastic ℝ ι) : frobNormSq A ≤ maxtrace A := by
  rw [frobNormSq_eq_frobInner_self]; exact frobInner_le_maxtrace_of_mem_doublyStochastic A hA

/-- Nonnegativity of the Marcus–Ree defect on `Matrix.doublyStochastic ℝ ι`. -/
theorem marcusReeDelta_nonneg {A : Matrix ι ι ℝ} (hA : A ∈ doublyStochastic ℝ ι) :
    0 ≤ marcusReeDelta A := by
  rw [marcusReeDelta_def, sub_nonneg]; exact frobNormSq_le_maxtrace_of_mem_doublyStochastic hA

end MarcusReeInequalities

/-! ### 4. Erdős matrices and structural rigidity theorems -/

section CompleteConsensusHelpers
variable {ι : Type*} [Fintype ι] [Nonempty ι]
private lemma sum_perm_completeConsensus (σ : Equiv.Perm ι) :
    ∑ i : ι, completeConsensus ι i (σ i) = 1 := by
  have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [completeConsensus_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ hne

private lemma frobNormSq_completeConsensus : frobNormSq (completeConsensus ι) = 1 := by
  have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [frobNormSq_def, completeConsensus_apply, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]; field_simp [hne]
end CompleteConsensusHelpers

section ErdosMatrices
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private lemma maxtrace_completeConsensus [Nonempty ι] : maxtrace (completeConsensus ι) = 1 := by
  rw [maxtrace_eq_iff]
  exact ⟨fun σ ↦ (sum_perm_completeConsensus σ).le, 1, sum_perm_completeConsensus 1⟩

private lemma frobInner_completeConsensus_left [Nonempty ι] {B : Matrix ι ι ℝ}
    (hB : B ∈ doublyStochastic ℝ ι) : (completeConsensus ι).frobInner B = 1 := by
  have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hrow : ∀ i : ι, ∑ j : ι, completeConsensus ι i j * B i j = (Fintype.card ι : ℝ)⁻¹ :=
    fun i ↦ by
      simp_rw [completeConsensus_apply, ← Finset.mul_sum, sum_row_of_mem_doublyStochastic hB i,
        mul_one]
  rw [frobInner_eq_sum]; simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ hne

private lemma affine_sub_mem_doublyStochastic {A P : Matrix ι ι ℝ}
    (hA : A ∈ doublyStochastic ℝ ι) (hP : P ∈ doublyStochastic ℝ ι) {c : ℝ}
    (hc : c < 1) (hnn : ∀ i j, c * P i j ≤ A i j) :
    (1 - c)⁻¹ • (A - c • P) ∈ doublyStochastic ℝ ι := by
  have h1c : 0 < 1 - c := sub_pos.mpr hc
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j ↦ mul_nonneg (inv_nonneg.mpr h1c.le) (sub_nonneg.mpr (hnn i j)),
    fun i ↦ ?_, fun j ↦ ?_⟩
  · change ∑ k, (1 - c)⁻¹ * (A i k - c * P i k) = 1
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_row_of_mem_doublyStochastic hA i, sum_row_of_mem_doublyStochastic hP i, mul_one]
    exact inv_mul_cancel₀ h1c.ne'
  · change ∑ k, (1 - c)⁻¹ * (A k j - c * P k j) = 1
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_col_of_mem_doublyStochastic hA j, sum_col_of_mem_doublyStochastic hP j, mul_one]
    exact inv_mul_cancel₀ h1c.ne'

/-- An *Erdős matrix* is a doubly stochastic real matrix at which `marcusReeDelta A = 0`. -/
@[expose]
def IsErdosMatrix (A : Matrix ι ι ℝ) : Prop :=
  A ∈ doublyStochastic ℝ ι ∧ marcusReeDelta A = 0

theorem isErdosMatrix_def (A : Matrix ι ι ℝ) :
    IsErdosMatrix A = (A ∈ doublyStochastic ℝ ι ∧ marcusReeDelta A = 0) := rfl

@[simp, grind =]
theorem isErdosMatrix_iff {A : Matrix ι ι ℝ} :
    IsErdosMatrix A ↔ A ∈ doublyStochastic ℝ ι ∧ marcusReeDelta A = 0 := Iff.rfl

/-- Every Erdős matrix is doubly stochastic. -/
theorem IsErdosMatrix.mem_doublyStochastic {A : Matrix ι ι ℝ} (hA : IsErdosMatrix A) :
    A ∈ doublyStochastic ℝ ι := hA.1

/-- Every Erdős matrix has vanishing Marcus–Ree defect. -/
theorem IsErdosMatrix.marcusReeDelta_eq_zero {A : Matrix ι ι ℝ} (hA : IsErdosMatrix A) :
    marcusReeDelta A = 0 := hA.2

/-- For an Erdős matrix `A`, `frobNormSq A = maxtrace A`. -/
theorem IsErdosMatrix.frobNormSq_eq_maxtrace {A : Matrix ι ι ℝ} (hA : IsErdosMatrix A) :
    frobNormSq A = maxtrace A := by linarith [hA.marcusReeDelta_eq_zero, marcusReeDelta_def A]

/-- The transpose of an Erdős matrix is an Erdős matrix. -/
theorem IsErdosMatrix.transpose {A : Matrix ι ι ℝ} (hA : IsErdosMatrix A) : IsErdosMatrix Aᵀ :=
  ⟨transpose_mem_doublyStochastic_iff.mpr hA.1, by rw [marcusReeDelta_transpose, hA.2]⟩

/-- Transposition invariance of `PaperLib.Matrix.IsErdosMatrix`. -/
theorem isErdosMatrix_transpose_iff {A : Matrix ι ι ℝ} : IsErdosMatrix Aᵀ ↔ IsErdosMatrix A :=
  ⟨fun h ↦ h.transpose, IsErdosMatrix.transpose⟩

/-- Permutation equivalence preserves `PaperLib.Matrix.IsErdosMatrix`. -/
theorem PermEquiv.isErdosMatrix_iff {A B : Matrix ι ι ℝ} (h : A.PermEquiv B) :
    IsErdosMatrix A ↔ IsErdosMatrix B := by
  rw [PaperLib.Matrix.isErdosMatrix_iff, PaperLib.Matrix.isErdosMatrix_iff,
    PermEquiv.mem_doublyStochastic_iff h, PermEquiv.marcusReeDelta_eq h]

/-- Every permutation matrix is an Erdős matrix. -/
theorem isErdosMatrix_permMatrix (σ : Equiv.Perm ι) : IsErdosMatrix (σ.permMatrix ℝ) :=
  ⟨permMatrix_mem_doublyStochastic, by
    rw [marcusReeDelta_def, maxtrace_permMatrix, frobNormSq_permMatrix, sub_self]⟩

/-- The identity matrix is an Erdős matrix. -/
theorem isErdosMatrix_one : IsErdosMatrix (1 : Matrix ι ι ℝ) := by
  simpa only [permMatrix_one] using isErdosMatrix_permMatrix (1 : Equiv.Perm ι)

/-- The uniform averaging matrix `Matrix.completeConsensus ι` is an Erdős matrix. -/
theorem isErdosMatrix_completeConsensus : IsErdosMatrix (completeConsensus ι) := by
  refine ⟨completeConsensus_mem_doublyStochastic, ?_⟩
  cases isEmpty_or_nonempty ι with
  | inl _ => simp [marcusReeDelta_def, maxtrace_def, frobNormSq_def]
  | inr _ =>
    rw [marcusReeDelta_def, maxtrace_completeConsensus, frobNormSq_completeConsensus, sub_self]

/-- Block-diagonal direct sums of Erdős matrices are Erdős matrices. -/
theorem IsErdosMatrix.fromBlocks_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ} (hA : IsErdosMatrix A) (hB : IsErdosMatrix B) :
    IsErdosMatrix (fromBlocks A 0 0 B) := by
  refine ⟨fromBlocks_zero_mem_doublyStochastic hA.1 hB.1, ?_⟩
  rw [marcusReeDelta_fromBlocks_zero (fun _ _ ↦ nonneg_of_mem_doublyStochastic hA.1)
    (fun _ _ ↦ nonneg_of_mem_doublyStochastic hB.1), hA.2, hB.2, add_zero]

/-- Exact Marcus–Ree defect formula for convex combinations of `completeConsensus ι` and any doubly
stochastic matrix `B`. -/
theorem marcusReeDelta_convex_completeConsensus
    {B : Matrix ι ι ℝ} (hB : B ∈ doublyStochastic ℝ ι) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    marcusReeDelta (t • completeConsensus ι + (1 - t) • B) =
      (1 - t) * marcusReeDelta B + t * (1 - t) * frobNormSq (B - completeConsensus ι) := by
  cases isEmpty_or_nonempty ι with
  | inl _ => simp [marcusReeDelta_def, maxtrace_def, frobNormSq_def]
  | inr _ =>
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht₁
    have hmax :
        maxtrace (t • completeConsensus ι + (1 - t) • B) = t + (1 - t) * maxtrace B := by
      refine le_antisymm ?_ ?_
      · calc maxtrace (t • completeConsensus ι + (1 - t) • B)
            ≤ maxtrace (t • completeConsensus ι) + maxtrace ((1 - t) • B) := maxtrace_add_le _ _
          _ = t * maxtrace (completeConsensus ι) + (1 - t) * maxtrace B := by
              rw [maxtrace_smul_of_nonneg ht₀, maxtrace_smul_of_nonneg h1t]
          _ = t + (1 - t) * maxtrace B := by rw [maxtrace_completeConsensus, mul_one]
      · obtain ⟨σ, hσ⟩ := exists_perm_sum_eq_maxtrace B
        have hlin : ∑ i, (t • completeConsensus ι + (1 - t) • B) i (σ i) =
            t * (∑ i, completeConsensus ι i (σ i)) + (1 - t) * (∑ i, B i (σ i)) := by
          change ∑ i, (t * completeConsensus ι i (σ i) + (1 - t) * B i (σ i)) = _
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        calc t + (1 - t) * maxtrace B
            = t * (∑ i, completeConsensus ι i (σ i)) + (1 - t) * (∑ i, B i (σ i)) := by
              rw [sum_perm_completeConsensus σ, mul_one, hσ]
          _ = ∑ i, (t • completeConsensus ι + (1 - t) • B) i (σ i) := hlin.symm
          _ ≤ maxtrace (t • completeConsensus ι + (1 - t) • B) := sum_perm_le_maxtrace _ σ
    have hJB : (completeConsensus ι).frobInner B = 1 := frobInner_completeConsensus_left hB
    have hsub : frobNormSq (B - completeConsensus ι) = frobNormSq B - 1 := by
      rw [frobNormSq_sub, frobInner_comm B (completeConsensus ι), hJB,
        frobNormSq_completeConsensus]; ring
    have hfrob : frobNormSq (t • completeConsensus ι + (1 - t) • B) =
        t ^ 2 + 2 * t * (1 - t) + (1 - t) ^ 2 * frobNormSq B := by
      rw [frobNormSq_add, frobNormSq_smul, frobNormSq_smul, frobInner_smul_left,
        frobInner_smul_right, frobNormSq_completeConsensus, hJB]; ring
    rw [marcusReeDelta_def, hmax, hfrob, marcusReeDelta_def, hsub]; ring

/-- **Marcus–Ree zero-entry theorem**: every Erdős matrix distinct from `completeConsensus ι` has
at least one entry equal to zero. -/
theorem IsErdosMatrix.exists_apply_eq_zero_of_ne_completeConsensus
    {A : Matrix ι ι ℝ} (hA : IsErdosMatrix A) (hne : A ≠ completeConsensus ι) :
    ∃ i j : ι, A i j = 0 := by
  by_contra hno; push Not at hno
  cases isEmpty_or_nonempty ι with
  | inl _ => exact hne (_root_.Matrix.ext fun i ↦ isEmptyElim i)
  | inr _ =>
    have hpos : ∀ i j : ι, 0 < A i j := fun i j ↦
      lt_of_le_of_ne (nonneg_of_mem_doublyStochastic hA.1) (hno i j).symm
    let ε : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun p : ι × ι ↦ A p.1 p.2)
    have hε_pos : 0 < ε := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ ↦ hpos p.1 p.2
    have hε_le : ∀ i j : ι, ε ≤ A i j := fun i j ↦
      Finset.inf'_le (fun p : ι × ι ↦ A p.1 p.2) (Finset.mem_univ (i, j))
    let n : ℝ := Fintype.card ι
    have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
    let t : ℝ := n * ε
    have ht_pos : 0 < t := mul_pos hn_pos hε_pos
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have ht_le : t ≤ 1 := by
      calc t = ∑ _j : ι, ε := by simp [t, n]
        _ ≤ ∑ j : ι, A i₀ j := Finset.sum_le_sum fun j _ ↦ hε_le i₀ j
        _ = 1 := sum_row_of_mem_doublyStochastic hA.1 i₀
    have ht_ne : t ≠ 1 := by
      intro ht1; apply hne; ext i j
      have hε_eq : ε = n⁻¹ := eq_inv_of_mul_eq_one_right ht1
      have hsum0 : ∑ k : ι, (A i k - ε) = 0 := by
        rw [Finset.sum_sub_distrib, sum_row_of_mem_doublyStochastic hA.1 i]
        simp [hε_eq, n, hn_pos.ne']
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sub_nonneg.mpr (hε_le i k)).mp hsum0
      linarith [hzero j (Finset.mem_univ j), hε_eq, completeConsensus_apply (ι := ι) i j]
    have ht_lt : t < 1 := lt_of_le_of_ne ht_le ht_ne
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt
    let B : Matrix ι ι ℝ := (1 - t)⁻¹ • (A - t • completeConsensus ι)
    have hB : B ∈ doublyStochastic ℝ ι :=
      affine_sub_mem_doublyStochastic hA.1 completeConsensus_mem_doublyStochastic ht_lt fun i j ↦ by
        have htJ : t * completeConsensus ι i j = ε := by
          rw [completeConsensus_apply]; have hn_ne : n ≠ 0 := hn_pos.ne'
          dsimp [t, n] at hn_ne ⊢; field_simp [hn_ne]
        exact htJ.symm ▸ hε_le i j
    have hdecomp : t • completeConsensus ι + (1 - t) • B = A := by
      ext i j
      change t * completeConsensus ι i j +
        (1 - t) * ((1 - t)⁻¹ * (A i j - t * completeConsensus ι i j)) = A i j
      rw [← mul_assoc, mul_inv_cancel₀ h1t_pos.ne', one_mul]; ring
    have hB_ne : B ≠ completeConsensus ι := fun hBeq ↦
      hne (by rw [← hdecomp, hBeq, ← add_smul]; simp)
    have hfrob_pos : 0 < frobNormSq (B - completeConsensus ι) :=
      lt_of_le_of_ne (frobNormSq_nonneg _) fun h0 ↦
        hB_ne (sub_eq_zero.mp (frobNormSq_eq_zero_iff.mp h0.symm))
    have hconv := marcusReeDelta_convex_completeConsensus hB ht_pos.le ht_lt.le
    rw [hdecomp, hA.marcusReeDelta_eq_zero] at hconv
    linarith [mul_nonneg h1t_pos.le (marcusReeDelta_nonneg hB),
      mul_pos (mul_pos ht_pos h1t_pos) hfrob_pos]

/-- **Positive-diagonal maximizing-permutation theorem**: for any Erdős matrix `A`, every
permutation `τ` with strictly positive entries along `i ↦ A i (τ i)` attains `maxtrace A`. -/
theorem IsErdosMatrix.sum_perm_eq_maxtrace_of_forall_pos
    {A : Matrix ι ι ℝ} (hA : IsErdosMatrix A) {τ : Equiv.Perm ι} (hτ : ∀ i, 0 < A i (τ i)) :
    ∑ i, A i (τ i) = maxtrace A := by
  cases isEmpty_or_nonempty ι with
  | inl _ => simp [maxtrace_def]
  | inr _ =>
    let m : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i : ι ↦ A i (τ i)
    have hm_pos : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hτ i
    have hm_le : ∀ i : ι, m ≤ A i (τ i) := fun i ↦
      Finset.inf'_le (fun k : ι ↦ A k (τ k)) (Finset.mem_univ i)
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hm_le_one : m ≤ 1 := (hm_le i₀).trans (le_one_of_mem_doublyStochastic hA.1)
    let δ : ℝ := m / 2
    have hδ_pos : 0 < δ := half_pos hm_pos
    have hδ_lt : δ < 1 := by dsimp [δ]; linarith
    have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ_lt
    let C : Matrix ι ι ℝ := (1 - δ)⁻¹ • (A - δ • τ.permMatrix ℝ)
    have hC : C ∈ doublyStochastic ℝ ι :=
      affine_sub_mem_doublyStochastic hA.1 permMatrix_mem_doublyStochastic hδ_lt fun i j ↦ by
        by_cases hij : τ i = j
        · subst hij
          have hp : τ.permMatrix ℝ i (τ i) = 1 := by
            simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
          rw [hp, mul_one]; dsimp [δ]; linarith [hm_le i]
        · have hp : τ.permMatrix ℝ i j = 0 := by
            simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hij]
          rw [hp, mul_zero]; exact nonneg_of_mem_doublyStochastic hA.1
    have hbound := frobInner_le_maxtrace_of_mem_doublyStochastic A hC
    rw [frobInner_smul_right, frobInner_sub_right, frobInner_smul_right,
      ← frobNormSq_eq_frobInner_self, hA.frobNormSq_eq_maxtrace,
      frobInner_permMatrix_right] at hbound
    have hmul : maxtrace A - δ * ∑ i, A i (τ i) ≤ (1 - δ) * maxtrace A := by
      have h := mul_le_mul_of_nonneg_left hbound h1δ_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ h1δ_pos.ne', one_mul] at h
    exact le_antisymm (sum_perm_le_maxtrace A τ) (le_of_mul_le_mul_left (by linarith) hδ_pos)

private lemma frobInner_eq_frobNormSq_of_entrySupport_subset
    {M₁ M₂ : Matrix ι ι ℝ} (h₁ : M₁ ∈ doublyStochastic ℝ ι) (h₂ : IsErdosMatrix M₂)
    (hsupp : M₁.entrySupport ⊆ M₂.entrySupport) : M₂.frobInner M₁ = frobNormSq M₂ := by
  obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := exists_eq_sum_perm_of_mem_doublyStochastic h₁
  rw [← hw_eq, frobInner_sum_right]
  have hterm : ∀ σ : Equiv.Perm ι,
      M₂.frobInner (w σ • σ.permMatrix ℝ) = w σ * maxtrace M₂ := fun σ ↦ by
    rw [frobInner_smul_right, frobInner_permMatrix_right]
    rcases eq_or_lt_of_le (hw_nn σ) with hw0 | hw_pos
    · simp [← hw0]
    · have hpos : ∀ i : ι, 0 < M₂ i (σ i) := fun i ↦ by
        have hle := weight_le_sum_permMatrix Finset.univ w (fun τ _ ↦ hw_nn τ)
          (Finset.mem_univ σ) i
        rw [hw_eq] at hle
        have hmem₂ := hsupp ((M₁.mem_entrySupport (i, σ i)).mpr (hw_pos.trans_le hle).ne')
        exact lt_of_le_of_ne (nonneg_of_mem_doublyStochastic h₂.1)
          ((M₂.mem_entrySupport (i, σ i)).mp hmem₂).symm
      rw [h₂.sum_perm_eq_maxtrace_of_forall_pos hpos]
  simp_rw [hterm, ← Finset.sum_mul, hw_sum, one_mul, h₂.frobNormSq_eq_maxtrace]

/-- **Support uniqueness of Erdős matrices**: two Erdős matrices with the same `entrySupport` are
equal. -/
theorem IsErdosMatrix.eq_of_entrySupport_eq
    {A₁ A₂ : Matrix ι ι ℝ} (h₁ : IsErdosMatrix A₁) (h₂ : IsErdosMatrix A₂)
    (hsupp : A₁.entrySupport = A₂.entrySupport) : A₁ = A₂ := by
  have h₂₁ := frobInner_eq_frobNormSq_of_entrySupport_subset h₁.1 h₂ hsupp.le
  have h₁₂ := frobInner_eq_frobNormSq_of_entrySupport_subset h₂.1 h₁ hsupp.symm.le
  have hnorm : frobNormSq (A₁ - A₂) = 0 := by
    rw [frobNormSq_sub, ← h₁₂, ← h₂₁, frobInner_comm A₂ A₁]; ring
  exact sub_eq_zero.mp (frobNormSq_eq_zero_iff.mp hnorm)

end ErdosMatrices

/-! ### 5. Ottolini–Tripathi sharp upper bound and extremizers -/

section OttoliniTripathi

/-- The Ottolini–Tripathi matrix `(1 / 2) • 1 + (1 / 2) • completeConsensus ι`. -/
@[expose]
noncomputable def ottoliniTripathiMatrix (ι : Type*) [Fintype ι] [DecidableEq ι] : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • 1 + (1 / 2 : ℝ) • completeConsensus ι

theorem ottoliniTripathiMatrix_def (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ottoliniTripathiMatrix ι = (1 / 2 : ℝ) • 1 + (1 / 2 : ℝ) • completeConsensus ι := rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[simp, grind =]
theorem ottoliniTripathiMatrix_apply (i j : ι) :
    ottoliniTripathiMatrix ι i j =
      (1 / 2 : ℝ) * (if i = j then 1 else 0) + (1 / 2 : ℝ) * (Fintype.card ι : ℝ)⁻¹ := by
  simp [ottoliniTripathiMatrix_def, _root_.Matrix.one_apply]

/-- `PaperLib.Matrix.ottoliniTripathiMatrix ι` is symmetric. -/
theorem isSymm_ottoliniTripathiMatrix : (ottoliniTripathiMatrix ι).IsSymm := by
  ext i j; simp [ottoliniTripathiMatrix_apply, eq_comm]

/-- On a nonempty finite index type, `PaperLib.Matrix.ottoliniTripathiMatrix ι` is doubly
stochastic. -/
theorem ottoliniTripathiMatrix_mem_doublyStochastic [Nonempty ι] :
    ottoliniTripathiMatrix ι ∈ doublyStochastic ℝ ι := by
  have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j ↦ by simp only [ottoliniTripathiMatrix_apply]; positivity, fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [ottoliniTripathiMatrix_apply, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]; field_simp [hne]; norm_num
  · simp only [ottoliniTripathiMatrix_apply, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]; field_simp [hne]; norm_num

/-- On a nonempty finite index type, `marcusReeDelta (ottoliniTripathiMatrix ι)` equals
`(Fintype.card ι - 1 : ℝ) / 4`. -/
theorem marcusReeDelta_ottoliniTripathiMatrix [Nonempty ι] :
    marcusReeDelta (ottoliniTripathiMatrix ι) = (Fintype.card ι - 1 : ℝ) / 4 := by
  have hconv := marcusReeDelta_convex_completeConsensus (doublyStochastic ℝ ι).one_mem
    (t := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have heq : (1 / 2 : ℝ) • completeConsensus ι + (1 - 1 / 2 : ℝ) • (1 : Matrix ι ι ℝ) =
      ottoliniTripathiMatrix ι := by rw [ottoliniTripathiMatrix_def, add_comm]; norm_num
  rw [heq, isErdosMatrix_one.marcusReeDelta_eq_zero, frobNormSq_sub, frobNormSq_one,
    frobNormSq_completeConsensus, frobInner_comm,
    frobInner_completeConsensus_left (doublyStochastic ℝ ι).one_mem] at hconv
  linarith

private lemma marcusReeDelta_diag_rigidity {B : Matrix ι ι ℝ}
    (hB : B ∈ doublyStochastic ℝ ι) (htr : ∑ i, B i i = maxtrace B) (hN2 : 2 ≤ Fintype.card ι) :
    marcusReeDelta B ≤ (Fintype.card ι - 1 : ℝ) / 4 ∧
      (marcusReeDelta B = (Fintype.card ι - 1 : ℝ) / 4 → B = ottoliniTripathiMatrix ι) := by
  let N : ℝ := Fintype.card ι
  let d : ℝ := (∑ i, B i i) / N
  have hN_pos : 0 < N := by dsimp [N]; exact_mod_cast (by omega : 0 < Fintype.card ι)
  have hN1_pos : 0 < N - 1 := by have h2 : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN2; linarith
  have hN_ne : N ≠ 0 := hN_pos.ne'
  have hN1_ne : N - 1 ≠ 0 := hN1_pos.ne'
  have hd_sum : ∑ i : ι, B i i = N * d := by dsimp [d]; exact (mul_div_cancel₀ _ hN_ne).symm
  have hcard_erase : ∀ i : ι, ((Finset.univ.erase i).card : ℝ) = N - 1 := fun i ↦ by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Nat.cast_sub (by omega : 1 ≤ Fintype.card ι), Nat.cast_one]
  have hoff : ∀ i : ι, (B i i) ^ 2 + ∑ j ∈ Finset.univ.erase i, (B i j) ^ 2 =
      (N * (B i i) ^ 2 - 2 * B i i + 1) / (N - 1) +
        ∑ j ∈ Finset.univ.erase i, (B i j - (1 - B i i) / (N - 1)) ^ 2 := fun i ↦ by
    have hrow_erase : ∑ j ∈ Finset.univ.erase i, B i j = 1 - B i i := by
      have hr := sum_row_of_mem_doublyStochastic hB i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hr; linarith
    rw [sum_sub_const_sq (Finset.univ.erase i) (fun j ↦ B i j) ((1 - B i i) / (N - 1)),
      hrow_erase, hcard_erase i]; field_simp [hN1_ne]; ring
  have hfrob : frobNormSq B = (N * (∑ i : ι, (B i i) ^ 2) - 2 * (N * d) + N) / (N - 1) +
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i, (B i j - (1 - B i i) / (N - 1)) ^ 2 := by
    rw [frobNormSq_def]
    have hsplit : ∀ i : ι, ∑ j : ι, (B i j) ^ 2 =
        (B i i) ^ 2 + ∑ j ∈ Finset.univ.erase i, (B i j) ^ 2 := fun i ↦
      (Finset.add_sum_erase _ (fun j ↦ (B i j) ^ 2) (Finset.mem_univ i)).symm
    simp_rw [hsplit, hoff, Finset.sum_add_distrib]
    congr 1; rw [← Finset.sum_div]; congr 1
    simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
      hd_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp [N]; ring
  have hdiag_var : ∑ i : ι, (B i i - d) ^ 2 = (∑ i : ι, (B i i) ^ 2) - N * d ^ 2 := by
    rw [sum_sub_const_sq Finset.univ (fun i ↦ B i i) d, hd_sum, Finset.card_univ]; dsimp [N]; ring
  have hid : (N - 1) / 4 - marcusReeDelta B =
      N ^ 2 / (N - 1) * (d - (N + 1) / (2 * N)) ^ 2 + N / (N - 1) * (∑ i : ι, (B i i - d) ^ 2) +
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i, (B i j - (1 - B i i) / (N - 1)) ^ 2 := by
    rw [marcusReeDelta_def, ← htr, hd_sum, hfrob, hdiag_var]; field_simp [hN_ne, hN1_ne]; ring
  have hnn1 : 0 ≤ N ^ 2 / (N - 1) * (d - (N + 1) / (2 * N)) ^ 2 := by positivity
  have hnn2 : 0 ≤ N / (N - 1) * ∑ i : ι, (B i i - d) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hnn3 : 0 ≤ ∑ i : ι, ∑ j ∈ Finset.univ.erase i, (B i j - (1 - B i i) / (N - 1)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨by change marcusReeDelta B ≤ (N - 1) / 4; linarith, fun heq ↦ ?_⟩
  change marcusReeDelta B = (N - 1) / 4 at heq
  have ht1 : N ^ 2 / (N - 1) * (d - (N + 1) / (2 * N)) ^ 2 = 0 := by linarith
  have ht2 : N / (N - 1) * ∑ i : ι, (B i i - d) ^ 2 = 0 := by linarith
  have ht3 : ∑ i : ι, ∑ j ∈ Finset.univ.erase i, (B i j - (1 - B i i) / (N - 1)) ^ 2 = 0 := by
    linarith
  have hc1_pos : 0 < N ^ 2 / (N - 1) := by positivity
  have hd_eq : d = (N + 1) / (2 * N) :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp ht1).resolve_left hc1_pos.ne'))
  have hc2_pos : 0 < N / (N - 1) := by positivity
  have hsum2 : ∑ i : ι, (B i i - d) ^ 2 = 0 := (mul_eq_zero.mp ht2).resolve_left hc2_pos.ne'
  have hBii : ∀ i : ι, B i i = (N + 1) / (2 * N) := fun i ↦ by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (B k k - d)).mp hsum2
      i (Finset.mem_univ i)
    rw [← hd_eq]; exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)
  have hBij : ∀ i j : ι, j ≠ i → B i j = 1 / (2 * N) := fun i j hij ↦ by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp ht3 i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ sq_nonneg _).mp hi j
      (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩)
    rw [sub_eq_zero.mp (sq_eq_zero_iff.mp hj), hBii i]; field_simp [hN_ne, hN1_ne]; ring
  ext i j; by_cases hij : i = j
  · subst hij; rw [hBii i, ottoliniTripathiMatrix_apply]; simp only [↓reduceIte]
    change (N + 1) / (2 * N) = 1 / 2 * 1 + 1 / 2 * N⁻¹; field_simp [hN_ne]
  · rw [hBij i j (Ne.symm hij), ottoliniTripathiMatrix_apply]; simp only [hij, ↓reduceIte]
    change 1 / (2 * N) = 1 / 2 * 0 + 1 / 2 * N⁻¹; field_simp [hN_ne]; ring

private lemma subsingleton_eq_ottoliniTripathiMatrix [Nonempty ι] [Subsingleton ι]
    {B : Matrix ι ι ℝ} (hB : B ∈ doublyStochastic ℝ ι) : B = ottoliniTripathiMatrix ι := by
  have hcard : Fintype.card ι = 1 := Fintype.card_eq_one_iff.mpr
    ⟨Classical.arbitrary ι, fun y ↦ Subsingleton.elim y _⟩
  ext i j; rw [Subsingleton.elim j i]
  have hrow := sum_row_of_mem_doublyStochastic hB i
  have huniv : (Finset.univ : Finset ι) = {i} := by ext k; simp [Subsingleton.elim k i]
  rw [huniv, Finset.sum_singleton] at hrow
  simp only [ottoliniTripathiMatrix_apply, hcard, hrow, ↓reduceIte, Nat.cast_one, inv_one]; norm_num

/-- **Ottolini–Tripathi sharp upper bound**: on any nonempty finite index type `ι`, every doubly
stochastic matrix `A` satisfies `marcusReeDelta A ≤ (Fintype.card ι - 1 : ℝ) / 4`. -/
theorem marcusReeDelta_le_card_sub_one_div_four [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A ∈ doublyStochastic ℝ ι) :
    marcusReeDelta A ≤ (Fintype.card ι - 1 : ℝ) / 4 := by
  by_cases hcard : 2 ≤ Fintype.card ι
  · obtain ⟨σ, hσ⟩ := exists_perm_sum_eq_maxtrace A
    have hpe : A.PermEquiv (A.submatrix (Equiv.refl ι) σ) := ⟨Equiv.refl ι, σ, rfl⟩
    rw [PermEquiv.marcusReeDelta_eq hpe]
    exact (marcusReeDelta_diag_rigidity ((PermEquiv.mem_doublyStochastic_iff hpe).mp hA)
      (by rw [← PermEquiv.maxtrace_eq hpe, ← hσ]; rfl) hcard).1
  · have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    rw [subsingleton_eq_ottoliniTripathiMatrix hA, marcusReeDelta_ottoliniTripathiMatrix]

/-- **Ottolini–Tripathi equality characterization**: for `A ∈ doublyStochastic ℝ ι` on a nonempty
finite index type `ι`, `marcusReeDelta A = (Fintype.card ι - 1 : ℝ) / 4` if and only if `A` is
permutation equivalent to `ottoliniTripathiMatrix ι`. -/
theorem marcusReeDelta_eq_card_sub_one_div_four_iff [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A ∈ doublyStochastic ℝ ι) :
    marcusReeDelta A = (Fintype.card ι - 1 : ℝ) / 4 ↔
      A.PermEquiv (ottoliniTripathiMatrix ι) := by
  refine ⟨fun heq ↦ ?_, fun hpe ↦ by
    rw [PermEquiv.marcusReeDelta_eq hpe, marcusReeDelta_ottoliniTripathiMatrix]⟩
  by_cases hcard : 2 ≤ Fintype.card ι
  · obtain ⟨σ, hσ⟩ := exists_perm_sum_eq_maxtrace A
    have hpe : A.PermEquiv (A.submatrix (Equiv.refl ι) σ) := ⟨Equiv.refl ι, σ, rfl⟩
    have hBeq := (marcusReeDelta_diag_rigidity ((PermEquiv.mem_doublyStochastic_iff hpe).mp hA)
      (by rw [← PermEquiv.maxtrace_eq hpe, ← hσ]; rfl) hcard).2
      ((PermEquiv.marcusReeDelta_eq hpe).symm.trans heq)
    exact ⟨Equiv.refl ι, σ, hBeq.symm⟩
  · have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    rw [subsingleton_eq_ottoliniTripathiMatrix hA]; exact PermEquiv.refl _

end OttoliniTripathi

/-! ### 6. Doubly substochastic `2n × 2n` block dilation -/

section SubstochasticDilation

/-- Every entrywise nonnegative `ι × ι` real matrix `B` with row and column sums at most `1`
dilates to a doubly stochastic `(ι ⊕ ι) × (ι ⊕ ι)` matrix whose upper-left `ι × ι` block is `B`. -/
theorem exists_doublyStochastic_sum_extension {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hnn : ∀ i j, 0 ≤ B i j)
    (hrow : ∀ i, ∑ j, B i j ≤ 1) (hcol : ∀ j, ∑ i, B i j ≤ 1) :
    ∃ D ∈ doublyStochastic ℝ (ι ⊕ ι), ∀ i j : ι, D (.inl i) (.inl j) = B i j := by
  let R : Matrix ι ι ℝ := diagonal fun i ↦ 1 - ∑ j, B i j
  let C : Matrix ι ι ℝ := diagonal fun j ↦ 1 - ∑ i, B i j
  refine ⟨fromBlocks B R C Bᵀ, ?_, fun _ _ ↦ rfl⟩
  rw [mem_doublyStochastic_iff_sum]; refine ⟨?_, ?_, ?_⟩
  · rintro (i | i) (j | j)
    · exact hnn i j
    · by_cases hij : i = j <;> simp [R, hij, sub_nonneg, hrow]
    · by_cases hij : i = j <;> simp [C, hij, sub_nonneg, hcol]
    · exact hnn j i
  · rintro (i | i)
    · simp only [Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂, R, diagonal_apply,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
    · simp only [Fintype.sum_sum_type, fromBlocks_apply₂₁, fromBlocks_apply₂₂, transpose_apply, C,
        diagonal_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
  · rintro (j | j)
    · simp only [Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₂₁, C, diagonal_apply,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    · simp only [Fintype.sum_sum_type, fromBlocks_apply₁₂, fromBlocks_apply₂₂, transpose_apply, R,
        diagonal_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring

end SubstochasticDilation

/-! ### 7. Concrete `Fin 2` witnesses -/

section FinTwoWitnesses
/-- `completeConsensus (Fin 2)` is a strictly positive Erdős matrix on `Fin 2`. -/
theorem completeConsensus_fin_two_isErdosMatrix :
    IsErdosMatrix (completeConsensus (Fin 2)) ∧
      ∀ i j : Fin 2, 0 < completeConsensus (Fin 2) i j :=
  ⟨isErdosMatrix_completeConsensus, fun _ _ ↦ by norm_num [completeConsensus_apply]⟩

/-- Explicit invariants of `ottoliniTripathiMatrix (Fin 2)`: doubly stochastic, `maxtrace = 3 / 2`,
`frobNormSq = 5 / 4`, and `marcusReeDelta = 1 / 4`. -/
theorem ottoliniTripathiMatrix_fin_two_properties :
    ottoliniTripathiMatrix (Fin 2) ∈ doublyStochastic ℝ (Fin 2) ∧
      maxtrace (ottoliniTripathiMatrix (Fin 2)) = 3 / 2 ∧
      frobNormSq (ottoliniTripathiMatrix (Fin 2)) = 5 / 4 ∧
      marcusReeDelta (ottoliniTripathiMatrix (Fin 2)) = 1 / 4 := by
  have hmem := ottoliniTripathiMatrix_mem_doublyStochastic (ι := Fin 2)
  have hdelta := marcusReeDelta_ottoliniTripathiMatrix (ι := Fin 2)
  norm_num [Fintype.card_fin] at hdelta
  have hfrob : frobNormSq (ottoliniTripathiMatrix (Fin 2)) = 5 / 4 := by
    simp only [frobNormSq_def, Fin.sum_univ_two, ottoliniTripathiMatrix_apply, Fintype.card_fin]
    norm_num
  have hmax : maxtrace (ottoliniTripathiMatrix (Fin 2)) = 3 / 2 := by
    linarith [marcusReeDelta_def (ottoliniTripathiMatrix (Fin 2)), hdelta, hfrob]
  exact ⟨hmem, hmax, hfrob, hdelta⟩

/-- `ottoliniTripathiMatrix (Fin 2)` is doubly stochastic yet not an Erdős matrix. -/
theorem not_isErdosMatrix_ottoliniTripathiMatrix_fin_two :
    ¬ IsErdosMatrix (ottoliniTripathiMatrix (Fin 2)) := by
  rw [isErdosMatrix_iff]; rintro ⟨_, h0⟩
  linarith [ottoliniTripathiMatrix_fin_two_properties.2.2.2]

/-- `completeConsensus (Fin 2)` and `ottoliniTripathiMatrix (Fin 2)` share the same full entry
support `Set.univ` while being distinct matrices, demonstrating sharpness of the Erdős hypothesis
in `IsErdosMatrix.eq_of_entrySupport_eq`. -/
theorem entrySupport_completeConsensus_eq_ottoliniTripathiMatrix_fin_two :
    (completeConsensus (Fin 2)).entrySupport = (ottoliniTripathiMatrix (Fin 2)).entrySupport ∧
      completeConsensus (Fin 2) ≠ ottoliniTripathiMatrix (Fin 2) := by
  refine ⟨?_, fun h ↦ not_isErdosMatrix_ottoliniTripathiMatrix_fin_two
    (h ▸ isErdosMatrix_completeConsensus)⟩
  ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;>
    simp only [mem_entrySupport, completeConsensus_apply, ottoliniTripathiMatrix_apply,
      Fintype.card_fin] <;> norm_num
end FinTwoWitnesses

end PaperLib.Matrix
