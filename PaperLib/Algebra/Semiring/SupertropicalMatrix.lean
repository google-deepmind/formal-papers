module

public import PaperLib.Algebra.Semiring.Supertropical
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Matrix.Permanent

import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.Perm.List

/-!
# Supertropical Matrix Algebra, Permanent Adjoint, and Cayley–Hamilton Theorem

This module develops supertropical matrix theory over `Supertropical G`, reusing `Matrix.permanent`
as the supertropical determinant and defining the permanent adjoint, tropical nonsingularity and
singularity, entrywise ghost surpassing on matrices, the supertropical characteristic polynomial,
the Izhakian–Rowen supertropical adjoint and pseudo-inverse theorem, and the supertropical
Cayley–Hamilton theorem via Straubing's cycle-insertion and loop-excision involution.

## Main declarations

* `Matrix.permAdj`, `Matrix.mul_permAdj_diag`, `Matrix.permAdj_mul_diag`: the permanent adjoint of
  a square matrix over a commutative semiring and its diagonal permanent identities.
* `Matrix.IsTropicallyNonsingular`, `Matrix.IsTropicallySingular`: `Prop`-valued mixin classes for
  square supertropical matrices with tangible or ghost permanent.
* `Matrix.GhostSurpasses`: entrywise ghost surpassing partial order on supertropical matrices.
* `Matrix.supertropCharCoeff`, `Matrix.supertropCharPoly`: principal-permanent coefficients and
  supertropical characteristic polynomial over a commutative semiring.
* `Matrix.mul_permAdj_offDiag_mem_ghostIdeal`, `Matrix.permAdj_mul_offDiag_mem_ghostIdeal`,
  `Matrix.mul_permAdj_ghostSurpasses`, `Matrix.permAdj_mul_ghostSurpasses`: off-diagonal ghost
  identities and ghost-surpassing adjoint inequalities.
* `Matrix.supertropPseudoInv`, `Matrix.mul_supertropPseudoInv_eq_one_add`,
  `Matrix.supertropPseudoInv_mul_eq_one_add`, `Matrix.mul_smul_permAdj_eq_one_add`,
  `Matrix.smul_permAdj_mul_eq_one_add`: supertropical pseudo-inverse identities over a totally
  ordered commutative group `G`.
* `Matrix.aeval_supertropCharPoly_mem_ghostIdeal`,
  `Matrix.aeval_supertropCharPoly_ghostSurpasses_zero`: the supertropical Cayley–Hamilton theorem.
-/

@[expose] public section

namespace Matrix

section CommSemiring

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommSemiring R]

private lemma permanent_eq_sum_row (M : Matrix n n R) :
    M.permanent = ∑ σ : Equiv.Perm n, ∏ r : n, M r (σ r) := by
  rw [Matrix.permanent]
  exact Finset.sum_bijective (fun σ : Equiv.Perm n ↦ σ⁻¹) inv_involutive.bijective (by simp)
    fun σ _ ↦ Fintype.prod_equiv σ _ _ (by simp)

/-- Permanent adjoint of `A`, with `(i, j)`-entry `(A.updateRow j (Pi.single i 1)).permanent`. -/
def permAdj (A : Matrix n n R) : Matrix n n R :=
  Matrix.of fun i j ↦ (A.updateRow j (Pi.single i 1)).permanent

/-- Definitional unfolding of `Matrix.permAdj`. -/
theorem permAdj_def (A : Matrix n n R) :
    A.permAdj = Matrix.of fun i j ↦ (A.updateRow j (Pi.single i 1)).permanent := rfl

/-- Entrywise evaluation of `Matrix.permAdj` at `(i, j)`. -/
@[simp, grind =]
theorem permAdj_apply (A : Matrix n n R) (i j : n) :
    A.permAdj i j = (A.updateRow j (Pi.single i 1)).permanent := rfl

/-- Permutation-sum expansion of the `(i, j)`-entry of `A.permAdj`. -/
theorem permAdj_apply_eq_sum_filter (A : Matrix n n R) (i j : n) :
    A.permAdj i j = ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm n ↦ σ j = i),
      ∏ r ∈ Finset.univ.erase j, A r (σ r) := by
  rw [permAdj_apply, permanent_eq_sum_row, ← Finset.sum_filter_add_sum_filter_not
    Finset.univ (fun σ : Equiv.Perm n ↦ σ j = i)]
  have hzero : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm n ↦ ¬ σ j = i),
      ∏ r : n, A.updateRow j (Pi.single i 1) r (σ r) = 0 :=
    Finset.sum_eq_zero fun σ hσ ↦ Finset.prod_eq_zero (Finset.mem_univ j) <| by
      rw [updateRow_self, Pi.single_eq_of_ne (Finset.mem_filter.mp hσ).2]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), updateRow_self,
    (Finset.mem_filter.mp hσ).2, Pi.single_eq_same, one_mul]
  exact Finset.prod_congr rfl fun r hr ↦ by rw [updateRow_ne (Finset.ne_of_mem_erase hr)]

/-- The permanent adjoint commutes with matrix transposition. -/
@[simp]
theorem permAdj_transpose (A : Matrix n n R) : Aᵀ.permAdj = (A.permAdj)ᵀ := by
  ext i j
  rw [transpose_apply, permAdj_apply_eq_sum_filter, permAdj_apply_eq_sum_filter]
  refine Finset.sum_bijective (fun σ : Equiv.Perm n ↦ σ⁻¹) inv_involutive.bijective (fun σ ↦ ?_)
    fun σ hσ ↦ Finset.prod_bijective (fun r ↦ σ r) σ.bijective (fun r ↦ ?_) (by simp)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.inv_def]
    exact ⟨fun h ↦ by rw [← h, Equiv.symm_apply_apply],
      fun h ↦ by rw [← h, Equiv.apply_symm_apply]⟩
  · have hEq : σ j = i := (Finset.mem_filter.mp hσ).2
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun hr hEq' ↦ hr (σ.injective (hEq'.trans hEq.symm)), fun hr hEq' ↦ hr (hEq' ▸ hEq)⟩

private lemma mul_permAdj_apply_eq_sum (A : Matrix n n R) (i k : n) :
    (A * A.permAdj) i k =
      ∑ σ : Equiv.Perm n, A i (σ k) * ∏ r ∈ Finset.univ.erase k, A r (σ r) := by
  rw [Matrix.mul_apply]
  simp_rw [permAdj_apply_eq_sum_filter, Finset.mul_sum]
  have hrew : (∑ j : n, ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm n ↦ σ k = j),
      A i j * ∏ r ∈ Finset.univ.erase k, A r (σ r)) =
      ∑ j : n, ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm n ↦ σ k = j),
        (A i (σ k) * ∏ r ∈ Finset.univ.erase k, A r (σ r)) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ hσ ↦ by
      rw [(Finset.mem_filter.mp hσ).2]
  rw [hrew, ← Finset.sum_biUnion]
  · congr 1; ext; simp
  · exact fun _ _ _ _ hne _ hs₁ hs₂ _ hσ ↦ False.elim <| hne <|
      ((Finset.mem_filter.mp (hs₁ hσ)).2).symm.trans (Finset.mem_filter.mp (hs₂ hσ)).2

/-- Every diagonal entry of `A * A.permAdj` equals `A.permanent`. -/
theorem mul_permAdj_diag (A : Matrix n n R) (i : n) : (A * A.permAdj) i i = A.permanent := by
  rw [mul_permAdj_apply_eq_sum, permanent_eq_sum_row]
  exact Finset.sum_congr rfl fun σ _ ↦
    Finset.mul_prod_erase Finset.univ (fun r ↦ A r (σ r)) (Finset.mem_univ i)

/-- Every diagonal entry of `A.permAdj * A` equals `A.permanent`. -/
theorem permAdj_mul_diag (A : Matrix n n R) (i : n) : (A.permAdj * A) i i = A.permanent := by
  calc (A.permAdj * A) i i = (Aᵀ * (Aᵀ).permAdj)ᵀ i i := by
        rw [permAdj_transpose, transpose_mul, transpose_transpose, transpose_transpose]
    _ = A.permanent := (mul_permAdj_diag Aᵀ i).trans (permanent_transpose A)

/-- The `k`-th supertropical characteristic coefficient: sum of `k × k` principal permanents. -/
def supertropCharCoeff (A : Matrix n n R) (k : ℕ) : R :=
  ∑ S ∈ (Finset.univ : Finset n).powersetCard k,
    (A.submatrix (Subtype.val : S → n) (Subtype.val : S → n)).permanent

/-- Definitional unfolding of `Matrix.supertropCharCoeff`. -/
theorem supertropCharCoeff_def (A : Matrix n n R) (k : ℕ) :
    A.supertropCharCoeff k = ∑ S ∈ (Finset.univ : Finset n).powersetCard k,
      (A.submatrix (Subtype.val : S → n) (Subtype.val : S → n)).permanent := rfl

/-- The `0`-th supertropical characteristic coefficient of any square matrix is `1`. -/
@[simp]
theorem supertropCharCoeff_zero (A : Matrix n n R) : A.supertropCharCoeff 0 = 1 := by
  simp [supertropCharCoeff, Finset.powersetCard_zero, Matrix.permanent_isEmpty]

/-- The top supertropical characteristic coefficient of `A` equals `A.permanent`. -/
@[simp]
theorem supertropCharCoeff_card (A : Matrix n n R) :
    A.supertropCharCoeff (Fintype.card n) = A.permanent := by
  have hpow : (Finset.univ : Finset n).powersetCard (Fintype.card n) = {Finset.univ} := by
    ext S; simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
    exact ⟨Finset.eq_of_subset_of_card_le (Finset.subset_univ S) ∘ ge_of_eq, fun h ↦ by simp [h]⟩
  rw [supertropCharCoeff, hpow, Finset.sum_singleton, permanent_eq_sum_row, permanent_eq_sum_row]
  let e : (Finset.univ : Finset n) ≃ n :=
    ⟨Subtype.val, fun x ↦ ⟨x, Finset.mem_univ x⟩, fun s ↦ by ext; rfl, fun _ ↦ rfl⟩
  exact Finset.sum_bij' (fun τ _ ↦ e.symm.trans (τ.trans e)) (fun σ _ ↦ e.trans (σ.trans e.symm))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ by ext; simp [e])
    (fun _ _ ↦ by ext; simp [e]) fun _ _ ↦ Fintype.prod_equiv e _ _ fun _ ↦ by simp [e]

/-- The supertropical characteristic polynomial `∑_{k=0}^N c_k(A) X^{N - k}` of a square matrix `A`,
where `N = Fintype.card n` and `c_k(A)` is the sum of `k × k` principal permanents. -/
noncomputable def supertropCharPoly (A : Matrix n n R) : Polynomial R :=
  ∑ k ∈ Finset.range (Fintype.card n + 1),
    Polynomial.C (A.supertropCharCoeff k) * Polynomial.X ^ (Fintype.card n - k)

/-- Definitional unfolding of `Matrix.supertropCharPoly`. -/
theorem supertropCharPoly_def (A : Matrix n n R) :
    A.supertropCharPoly = ∑ k ∈ Finset.range (Fintype.card n + 1),
      Polynomial.C (A.supertropCharCoeff k) * Polynomial.X ^ (Fintype.card n - k) := rfl

/-- Evaluating `A.supertropCharPoly` at `A` yields `∑_{k=0}^N c_k(A) • A ^ (N - k)`. -/
theorem aeval_supertropCharPoly (A : Matrix n n R) :
    Polynomial.aeval A A.supertropCharPoly = ∑ k ∈ Finset.range (Fintype.card n + 1),
      A.supertropCharCoeff k • A ^ (Fintype.card n - k) := by
  rw [supertropCharPoly, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul]

end CommSemiring

section FinSucc

variable {R : Type*} [CommSemiring R]

/-- On `Fin (m + 1)`, `A.permAdj i j` is the permanent deleting row `j` and column `i`. -/
theorem permAdj_fin_succ_apply {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (i j : Fin (m + 1)) :
    A.permAdj i j = (A.submatrix j.succAbove i.succAbove).permanent := by
  rw [permAdj_apply_eq_sum_filter, permanent_eq_sum_row]
  let fwd : Equiv.Perm (Fin m) → Equiv.Perm (Fin (m + 1)) := fun τ ↦
    (finSuccEquiv' j).trans (τ.optionCongr.trans (finSuccEquiv' i).symm)
  let bwd : Equiv.Perm (Fin (m + 1)) → Equiv.Perm (Fin m) := fun σ ↦
    Equiv.removeNone ((finSuccEquiv' j).symm.trans (σ.trans (finSuccEquiv' i)))
  symm
  refine Finset.sum_bij' (fun τ _ ↦ fwd τ) (fun σ _ ↦ bwd σ) (fun τ _ ↦ by simp [fwd])
    (fun _ _ ↦ Finset.mem_univ _) (fun τ _ ↦ ?_) (fun σ hσ ↦ ?_) (fun τ _ ↦ ?_)
  · ext r
    have hsome : ((finSuccEquiv' j).symm.trans ((fwd τ).trans (finSuccEquiv' i))) (some r) =
        some (τ r) := by simp [fwd]
    exact congr_arg Fin.val (Option.some_injective (Fin m)
      ((Equiv.removeNone_some _ ⟨τ r, hsome⟩).trans hsome))
  · have hEq : σ j = i := (Finset.mem_filter.mp hσ).2
    ext x
    rcases h : finSuccEquiv' j x with _ | r
    · have hx : x = j := (finSuccEquiv'_eq_none.mp h).symm
      subst hx; simp [fwd, hEq]
    · have hx : x = j.succAbove r := finSuccEquiv'_eq_some.mp h
      have hne : σ x ≠ i := fun hEq' ↦
        j.succAbove_ne r (hx.symm.trans (σ.injective (hEq'.trans hEq.symm)))
      obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq hne
      have hsome : ((finSuccEquiv' j).symm.trans (σ.trans (finSuccEquiv' i))) (some r) =
          some s := by simp [← hx, ← hs]
      have hrem : bwd σ r = s :=
        Option.some_injective _ ((Equiv.removeNone_some _ ⟨s, hsome⟩).trans hsome)
      simp [fwd, hx, hrem, hs]
  · exact Finset.prod_bij' (fun r _ ↦ j.succAbove r)
      (fun x hx ↦ Option.get (finSuccEquiv' j x) (Option.ne_none_iff_isSome.mp fun hnone ↦
        (Finset.mem_erase.mp hx).1 (finSuccEquiv'_eq_none.mp hnone).symm))
      (fun r _ ↦ Finset.mem_erase.mpr ⟨j.succAbove_ne r, Finset.mem_univ _⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ by simp)
      (fun _ _ ↦ (finSuccEquiv' j).injective (by simp)) (fun _ _ ↦ by simp [fwd])

end FinSucc

section MatrixGhostSurpasses

variable {m n G : Type*} [LinearOrder G]

/-- Entrywise ghost surpassing on matrices over `Supertropical G`. -/
def GhostSurpasses (A B : Matrix m n (Supertropical G)) : Prop :=
  ∀ i j, (A i j).GhostSurpasses (B i j)

/-- Definitional unfolding of `Matrix.GhostSurpasses`. -/
theorem ghostSurpasses_def (A B : Matrix m n (Supertropical G)) :
    A.GhostSurpasses B ↔ ∀ i j, (A i j).GhostSurpasses (B i j) := Iff.rfl

/-- Entrywise characterization of matrix ghost surpassing via equality or ghost dominance. -/
@[grind =]
theorem ghostSurpasses_iff {A B : Matrix m n (Supertropical G)} :
    A.GhostSurpasses B ↔
      ∀ i j, A i j = B i j ∨ ((A i j).IsGhost ∧ (B i j).valWithBot ≤ (A i j).valWithBot) := by
  simp_rw [ghostSurpasses_def, Supertropical.ghostSurpasses_iff]

/-- Entrywise ghost surpassing on matrices is reflexive. -/
@[simp]
theorem ghostSurpasses_refl (A : Matrix m n (Supertropical G)) : A.GhostSurpasses A :=
  fun i j ↦ Supertropical.ghostSurpasses_refl (A i j)

/-- Entrywise ghost surpassing on matrices is transitive. -/
theorem ghostSurpasses_trans {A B C : Matrix m n (Supertropical G)}
    (hAB : A.GhostSurpasses B) (hBC : B.GhostSurpasses C) : A.GhostSurpasses C :=
  fun i j ↦ (hAB i j).trans (hBC i j)

/-- Entrywise ghost surpassing on matrices is antisymmetric. -/
theorem ghostSurpasses_antisymm {A B : Matrix m n (Supertropical G)}
    (hAB : A.GhostSurpasses B) (hBA : B.GhostSurpasses A) : A = B :=
  Matrix.ext fun i j ↦ Supertropical.ghostSurpasses_antisymm (hAB i j) (hBA i j)

/-- `Matrix.GhostSurpasses` defines a partial order on `Matrix m n (Supertropical G)`. -/
instance instIsPartialOrderGhostSurpasses :
    IsPartialOrder (Matrix m n (Supertropical G)) Matrix.GhostSurpasses where
  refl := ghostSurpasses_refl
  trans _ _ _ := ghostSurpasses_trans
  antisymm _ _ := ghostSurpasses_antisymm

end MatrixGhostSurpasses

section SupertropicalPredicates

variable {m n : Type*} {G : Type*} [CommMonoid G] [LinearOrder G] [IsOrderedCancelMonoid G]

/-- A supertropical matrix ghost-surpasses `0` iff all its entries belong to `ghostIdeal G`. -/
@[simp]
theorem ghostSurpasses_zero_iff {A : Matrix m n (Supertropical G)} :
    A.GhostSurpasses 0 ↔ ∀ i j, A i j ∈ Supertropical.ghostIdeal G := by simp [ghostSurpasses_def]

section Square

variable [Fintype n] [DecidableEq n]

/-- A square supertropical matrix is tropically nonsingular when its permanent is tangible. -/
class IsTropicallyNonsingular (A : Matrix n n (Supertropical G)) : Prop where
  /-- The permanent of `A` lies in the tangible locus. -/
  isTangible_permanent : A.permanent.IsTangible

/-- Characterization of tropical nonsingularity by tangibility of the permanent. -/
@[simp, grind =]
theorem isTropicallyNonsingular_iff {A : Matrix n n (Supertropical G)} :
    A.IsTropicallyNonsingular ↔ A.permanent.IsTangible :=
  ⟨fun h ↦ h.isTangible_permanent, fun h ↦ ⟨h⟩⟩

/-- A square matrix over `Supertropical G` is tropically singular if its permanent is a ghost. -/
class IsTropicallySingular (A : Matrix n n (Supertropical G)) : Prop where
  /-- The permanent of `A` lies in the ghost locus. -/
  isGhost_permanent : A.permanent.IsGhost

/-- Characterization of tropical singularity by ghost membership of the permanent. -/
@[simp, grind =]
theorem isTropicallySingular_iff {A : Matrix n n (Supertropical G)} :
    A.IsTropicallySingular ↔ A.permanent.IsGhost :=
  ⟨fun h ↦ h.isGhost_permanent, fun h ↦ ⟨h⟩⟩

/-- Every square supertropical matrix is either tropically nonsingular or tropically singular. -/
theorem isTropicallyNonsingular_or_isTropicallySingular (A : Matrix n n (Supertropical G)) :
    A.IsTropicallyNonsingular ∨ A.IsTropicallySingular := by
  simpa using Supertropical.isTangible_or_isGhost A.permanent

/-- A square supertropical matrix is not tropically nonsingular iff it is tropically singular. -/
theorem not_isTropicallyNonsingular_iff {A : Matrix n n (Supertropical G)} :
    ¬ A.IsTropicallyNonsingular ↔ A.IsTropicallySingular := by
  simp [Supertropical.not_isTangible_iff_isGhost]

/-- Off-diagonal entries of `A * A.permAdj` belong to `Supertropical.ghostIdeal G`. -/
theorem mul_permAdj_offDiag_mem_ghostIdeal (A : Matrix n n (Supertropical G))
    {i k : n} (hik : i ≠ k) :
    (A * A.permAdj) i k ∈ Supertropical.ghostIdeal G := by
  rw [Supertropical.mem_ghostIdeal_iff, mul_permAdj_apply_eq_sum]
  refine Supertropical.isGhost_sum_of_involution Finset.univ
    (fun σ : Equiv.Perm n ↦ A i (σ k) * ∏ r ∈ Finset.univ.erase k, A r (σ r))
    (fun σ : Equiv.Perm n ↦ σ * Equiv.swap i k) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ ↦ by simp [mul_assoc]) (fun σ _ hEq ↦ ?_) (fun σ _ ↦ ?_)
  · have happly := congr_arg (fun τ : Equiv.Perm n ↦ τ i) hEq
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left] at happly
    exact hik (σ.injective happly.symm)
  · have hi_mem : i ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase k) _ hi_mem,
      ← Finset.mul_prod_erase (Finset.univ.erase k) (fun r ↦ A r (σ r)) hi_mem]
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    have hprod : ∏ r ∈ (Finset.univ.erase k).erase i, A r (σ (Equiv.swap i k r)) =
        ∏ r ∈ (Finset.univ.erase k).erase i, A r (σ r) :=
      Finset.prod_congr rfl fun r hr ↦ by
        rw [Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp hr).1
          (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1]
    rw [hprod, ← mul_assoc, ← mul_assoc, mul_comm (A i (σ i)) (A i (σ k))]

/-- Off-diagonal entries of `A.permAdj * A` belong to `Supertropical.ghostIdeal G`. -/
theorem permAdj_mul_offDiag_mem_ghostIdeal (A : Matrix n n (Supertropical G))
    {i k : n} (hik : i ≠ k) :
    (A.permAdj * A) i k ∈ Supertropical.ghostIdeal G := by
  have hEq : (A.permAdj * A) i k = (Aᵀ * (Aᵀ).permAdj) k i := by
    change ((A.permAdj * A)ᵀ) k i = _
    rw [transpose_mul, ← permAdj_transpose]
  exact hEq ▸ mul_permAdj_offDiag_mem_ghostIdeal Aᵀ hik.symm

/-- Right supertropical adjoint inequality: `A * A.permAdj` ghost-surpasses `A.permanent • 1`. -/
theorem mul_permAdj_ghostSurpasses (A : Matrix n n (Supertropical G)) :
    (A * A.permAdj).GhostSurpasses (A.permanent • 1) := fun i k ↦ by
  by_cases hik : i = k
  · subst hik; rw [mul_permAdj_diag, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    exact Supertropical.ghostSurpasses_refl _
  · rw [Matrix.smul_apply, Matrix.one_apply_ne hik, smul_zero,
      Supertropical.ghostSurpasses_zero_iff, ← Supertropical.mem_ghostIdeal_iff]
    exact mul_permAdj_offDiag_mem_ghostIdeal A hik

/-- Left supertropical adjoint inequality: `A.permAdj * A` ghost-surpasses `A.permanent • 1`. -/
theorem permAdj_mul_ghostSurpasses (A : Matrix n n (Supertropical G)) :
    (A.permAdj * A).GhostSurpasses (A.permanent • 1) := fun i k ↦ by
  by_cases hik : i = k
  · subst hik; rw [permAdj_mul_diag, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    exact Supertropical.ghostSurpasses_refl _
  · rw [Matrix.smul_apply, Matrix.one_apply_ne hik, smul_zero,
      Supertropical.ghostSurpasses_zero_iff, ← Supertropical.mem_ghostIdeal_iff]
    exact permAdj_mul_offDiag_mem_ghostIdeal A hik

end Square

end SupertropicalPredicates

section PseudoInverse

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {G : Type*} [CommGroup G] [LinearOrder G] [IsOrderedMonoid G]

/-- Scaling `A.permAdj` by `Supertropical.tangible d⁻¹` when `A.permanent = tangible d` yields a
right pseudo-inverse `1 + E` with zero diagonal and ghost entries. -/
theorem mul_smul_permAdj_eq_one_add {A : Matrix n n (Supertropical G)} {d : G}
    (hd : A.permanent = Supertropical.tangible d) :
    ∃ E : Matrix n n (Supertropical G),
      A * (Supertropical.tangible d⁻¹ • A.permAdj) = 1 + E ∧
        (∀ i, E i i = 0) ∧ ∀ i k, E i k ∈ Supertropical.ghostIdeal G := by
  refine ⟨Matrix.of fun i k ↦
      if i = k then 0 else (A * (Supertropical.tangible d⁻¹ • A.permAdj)) i k,
    Matrix.ext fun i k ↦ ?_, fun i ↦ by simp, fun i k ↦ ?_⟩
  · by_cases hik : i = k
    · subst hik
      simp only [Matrix.add_apply, Matrix.one_apply_eq, of_apply, ↓reduceIte, add_zero,
        mul_smul_comm, Matrix.smul_apply, mul_permAdj_diag, hd, smul_eq_mul,
        Supertropical.tangible_mul_tangible, inv_mul_cancel, Supertropical.tangible_one]
    · simp [hik]
  · simp only [of_apply]; split_ifs with hik
    · simp
    · rw [mul_smul_comm, Matrix.smul_apply]
      exact (Supertropical.ghostIdeal G).smul_mem _ (mul_permAdj_offDiag_mem_ghostIdeal A hik)

/-- Scaling `A.permAdj` by `Supertropical.tangible d⁻¹` when `A.permanent = tangible d` yields a
left pseudo-inverse `1 + E'` with zero diagonal and ghost entries. -/
theorem smul_permAdj_mul_eq_one_add {A : Matrix n n (Supertropical G)} {d : G}
    (hd : A.permanent = Supertropical.tangible d) :
    ∃ E' : Matrix n n (Supertropical G),
      (Supertropical.tangible d⁻¹ • A.permAdj) * A = 1 + E' ∧
        (∀ i, E' i i = 0) ∧ ∀ i k, E' i k ∈ Supertropical.ghostIdeal G := by
  obtain ⟨E, hE, hdiag, hghost⟩ :=
    mul_smul_permAdj_eq_one_add ((permanent_transpose A).trans hd)
  refine ⟨Eᵀ, ?_, fun i ↦ hdiag i, fun i k ↦ hghost k i⟩
  have htr := congr_arg Matrix.transpose hE
  rwa [transpose_mul, transpose_smul, permAdj_transpose, transpose_transpose,
    transpose_transpose, transpose_add, transpose_one] at htr

/-- The supertropical pseudo-inverse `A^∇ = (d⁻¹, false) • A.permAdj` of a tropically nonsingular
square matrix `A` over `Supertropical G`, where `A.permanent = Supertropical.tangible d`. -/
noncomputable def supertropPseudoInv (A : Matrix n n (Supertropical G))
    [hA : A.IsTropicallyNonsingular] : Matrix n n (Supertropical G) :=
  Supertropical.tangible
    (Classical.choose (Supertropical.isTangible_iff.mp hA.isTangible_permanent))⁻¹ • A.permAdj

/-- Definitional unfolding of `Matrix.supertropPseudoInv`. -/
theorem supertropPseudoInv_def (A : Matrix n n (Supertropical G)) [hA : A.IsTropicallyNonsingular] :
    A.supertropPseudoInv = Supertropical.tangible
      (Classical.choose (Supertropical.isTangible_iff.mp hA.isTangible_permanent))⁻¹ •
      A.permAdj := rfl

/-- When `A.permanent = Supertropical.tangible d`, `A.supertropPseudoInv` equals
`Supertropical.tangible d⁻¹ • A.permAdj`. -/
theorem supertropPseudoInv_eq_of_permanent_eq {A : Matrix n n (Supertropical G)}
    [hA : A.IsTropicallyNonsingular] {d : G} (hd : A.permanent = Supertropical.tangible d) :
    A.supertropPseudoInv = Supertropical.tangible d⁻¹ • A.permAdj := by
  have hchoose := Classical.choose_spec (Supertropical.isTangible_iff.mp hA.isTangible_permanent)
  rw [supertropPseudoInv_def, Supertropical.tangible_injective (hchoose.symm.trans hd)]

/-- Right pseudo-inverse identity `A * A.supertropPseudoInv = 1 + E` with ghost error `E`. -/
theorem mul_supertropPseudoInv_eq_one_add (A : Matrix n n (Supertropical G))
    [hA : A.IsTropicallyNonsingular] :
    ∃ E, A * A.supertropPseudoInv = 1 + E ∧
      (∀ i, E i i = 0) ∧ ∀ i k, E i k ∈ Supertropical.ghostIdeal G :=
  mul_smul_permAdj_eq_one_add
    (Classical.choose_spec (Supertropical.isTangible_iff.mp hA.isTangible_permanent))

/-- Left pseudo-inverse identity `A.supertropPseudoInv * A = 1 + E'` with ghost error `E'`. -/
theorem supertropPseudoInv_mul_eq_one_add (A : Matrix n n (Supertropical G))
    [hA : A.IsTropicallyNonsingular] :
    ∃ E', A.supertropPseudoInv * A = 1 + E' ∧
      (∀ i, E' i i = 0) ∧ ∀ i k, E' i k ∈ Supertropical.ghostIdeal G :=
  smul_permAdj_mul_eq_one_add
    (Classical.choose_spec (Supertropical.isTangible_iff.mp hA.isTangible_permanent))

end PseudoInverse

section CayleyHamilton

variable {n R : Type*}

section Pure
variable [CommSemiring R]

private def walkProd (A : Matrix n n R) : List n → R
  | [] | [_] => 1
  | a :: b :: rest => A a b * walkProd A (b :: rest)

private lemma walkProd_append_cons (A : Matrix n n R) :
    ∀ (l₁ : List n) (b : n) (l₂ : List n),
      walkProd A (l₁ ++ b :: l₂) = walkProd A (l₁ ++ [b]) * walkProd A (b :: l₂)
  | [], _, _ | [_], _, _ => by simp [walkProd]
  | _ :: c :: rest, b, l₂ => by
    have ih := walkProd_append_cons A (c :: rest) b l₂
    simp only [List.cons_append] at ih ⊢; rw [walkProd, walkProd, ih, mul_assoc]

private lemma walkProd_map_range (A : Matrix n n R) (g : ℕ → n) :
    ∀ d : ℕ, walkProd A ((List.range (d + 1)).map g) =
      ((List.range d).map fun j ↦ A (g j) (g (j + 1))).prod
  | 0 => by simp [walkProd]
  | d + 1 => by
    rw [show (List.range (d + 2)).map g = (List.range d).map g ++ g d :: [g (d + 1)] by
        simp [List.range_succ],
      walkProd_append_cons,
      show (List.range d).map g ++ [g d] = (List.range (d + 1)).map g by simp [List.range_succ],
      walkProd_map_range A g d]
    simp [walkProd, List.range_succ]

private def chFlatWeight (A : Matrix n n R) (x : Finset n × Equiv.Perm n × List n) : R :=
  (∏ s ∈ x.1, A s (x.2.1 s)) * walkProd A x.2.2

end Pure

private noncomputable def cycleList (σ : Equiv.Perm n) (u : n) : List n :=
  (List.range (Function.minimalPeriod σ u)).map fun j ↦ (σ^[j]) u

private noncomputable def cycleTail (σ : Equiv.Perm n) (u : n) : List n :=
  (List.range (Function.minimalPeriod σ u - 1)).map fun j ↦ (σ^[j + 1]) u

private lemma nodup_cycleList (σ : Equiv.Perm n) (u : n) : (cycleList σ u).Nodup := by
  rw [cycleList, List.nodup_map_iff_inj_on List.nodup_range]
  exact fun _ hi _ hj hij ↦ Function.iterate_injOn_Iio_minimalPeriod
    (Set.mem_Iio.mpr (List.mem_range.mp hi)) (Set.mem_Iio.mpr (List.mem_range.mp hj)) hij

section DecEqOnly
variable [DecidableEq n]

private lemma cycleList_subset_of_fix {S : Finset n} {σ : Equiv.Perm n}
    (hfix : ∀ a, a ∉ S → σ a = a) {u : n} (hu : u ∈ S) :
    (cycleList σ u).toFinset ⊆ S := by
  have hmem_iter : ∀ j, (σ^[j]) u ∈ S := fun j ↦ Nat.rec hu
    (fun k ih ↦ Function.iterate_succ_apply' σ k u ▸
      by_contra fun hnot ↦ hnot ((σ.injective (hfix _ hnot)).symm ▸ ih)) j
  intro a ha
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  exact hmem_iter j

private lemma cycleList_formPerm_mul {S : Finset n} {σ : Equiv.Perm n}
    (hfix : ∀ a, a ∉ S → σ a = a) (v : n) (loopMid : List n) (hnodup : (v :: loopMid).Nodup)
    (hdisj : ∀ a ∈ v :: loopMid, a ∉ S) :
    cycleList ((v :: loopMid).formPerm * σ) v = v :: loopMid := by
  set L := v :: loopMid; set σ'' := L.formPerm * σ
  have hiter : ∀ (k : ℕ) (hk : k < L.length), (σ''^[k]) v = L[k] := fun k ↦
    Nat.rec (fun _ ↦ rfl) (fun k ih hk ↦ by
      rw [Function.iterate_succ_apply', ih (Nat.lt_of_succ_lt hk)]
      simpa [σ'', hfix _ (hdisj _ (List.getElem_mem _))] using
        List.formPerm_apply_lt_getElem L hnodup k hk) k
  have hper : Function.IsPeriodicPt σ'' L.length v := by
    change (σ''^[loopMid.length + 1]) v = v
    rw [Function.iterate_succ_apply', hiter loopMid.length (Nat.lt_succ_self _)]
    simp [σ'', hfix _ (hdisj _ (List.getElem_mem _)), L, List.formPerm_apply_getElem_length]
  have hmin : Function.minimalPeriod σ'' v = L.length := by
    refine le_antisymm (hper.minimalPeriod_le (Nat.succ_pos _)) (not_lt.mp fun hlt ↦ ?_)
    have hd_pos : 0 < Function.minimalPeriod σ'' v := hper.minimalPeriod_pos (Nat.succ_pos _)
    have heq : (σ''^[Function.minimalPeriod σ'' v]) v = L[0]'(Nat.succ_pos _) :=
      Function.iterate_minimalPeriod
    rw [hiter _ hlt, List.Nodup.getElem_inj_iff hnodup] at heq; omega
  rw [cycleList, hmin]; exact List.ext_getElem (by simp) fun k _ hk2 ↦ by simp [hiter k hk2]

private def splitAtElem (v : n) : List n → List n × List n
  | [] => ([], [])
  | a :: rest =>
    if a = v then ([], rest) else (a :: (splitAtElem v rest).1, (splitAtElem v rest).2)

private lemma splitAtElem_spec {v : n} :
    ∀ {seen : List n}, v ∈ seen → seen.Nodup →
      seen = (splitAtElem v seen).1 ++ v :: (splitAtElem v seen).2 ∧ v ∉ (splitAtElem v seen).1
  | [], hmem, _ => by simp at hmem
  | a :: rest, hmem, hnodup => by
    by_cases hav : a = v
    · subst hav; simp [splitAtElem]
    · obtain ⟨heq, hnot⟩ := splitAtElem_spec
        ((List.mem_cons.mp hmem).resolve_left (Ne.symm hav)) (List.nodup_cons.mp hnodup).2
      simp only [splitAtElem, hav, ↓reduceIte, List.cons_append]
      exact ⟨congr_arg (a :: ·) heq, fun hm ↦ (List.mem_cons.mp hm).elim (hav ∘ Eq.symm) hnot⟩

private lemma splitAtElem_append (v : n) :
    ∀ (pref suff : List n), v ∉ pref → splitAtElem v (pref ++ v :: suff) = (pref, suff)
  | [], suff, _ => by simp [splitAtElem]
  | a :: pref, suff, hnot => by
    simp [splitAtElem, show a ≠ v from fun h ↦ hnot (h ▸ List.mem_cons_self),
      splitAtElem_append v pref suff fun h ↦ hnot (List.mem_cons_of_mem a h)]

private noncomputable def chStepAux (seen : List n) (S : Finset n) (σ : Equiv.Perm n) :
    List n → Finset n × Equiv.Perm n × List n
  | [] => (S, σ, seen)
  | v :: rest =>
    if v ∈ S then
      (S \ (cycleList σ v).toFinset, (cycleList σ v).formPerm⁻¹ * σ,
        seen ++ v :: (cycleTail σ v ++ v :: rest))
    else if v ∈ seen then
      let sp := splitAtElem v seen
      (S ∪ (v :: sp.2).toFinset, (v :: sp.2).formPerm * σ, sp.1 ++ v :: rest)
    else chStepAux (seen ++ [v]) S σ rest

private lemma chStepAux_shift (S : Finset n) (σ : Equiv.Perm n) :
    ∀ (mid seen verts : List n), (seen ++ mid).Nodup → (∀ a ∈ mid, a ∉ S) →
      chStepAux seen S σ (mid ++ verts) = chStepAux (seen ++ mid) S σ verts
  | [], _, _, _, _ => by simp
  | a :: mid, seen, verts, hnodup, hdisj => by
    have ha_notSeen : a ∉ seen := fun ha_seen ↦
      (List.nodup_append.mp hnodup).2.2 a ha_seen a List.mem_cons_self rfl
    simp only [List.cons_append, chStepAux, hdisj a List.mem_cons_self, ha_notSeen, ↓reduceIte]
    rw [show seen ++ a :: mid = (seen ++ [a]) ++ mid by simp]
    exact chStepAux_shift S σ mid (seen ++ [a]) verts (by simpa using hnodup)
      fun b hb ↦ hdisj b (List.mem_cons_of_mem a hb)

end DecEqOnly

section FiniteOnly
variable [Finite n]

private lemma minimalPeriod_perm_pos (σ : Equiv.Perm n) (u : n) :
    0 < Function.minimalPeriod σ u :=
  Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts u)

private lemma cycleList_eq_cons (σ : Equiv.Perm n) (u : n) :
    cycleList σ u = u :: cycleTail σ u := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (minimalPeriod_perm_pos σ u))
  simp [cycleList, cycleTail, hm, List.range_succ_eq_map]

private lemma mem_cycleList_self (σ : Equiv.Perm n) (u : n) : u ∈ cycleList σ u :=
  cycleList_eq_cons σ u ▸ List.mem_cons_self

private lemma notMem_cycleList_of_apply (σ : Equiv.Perm n) (v s : n)
    (hs : s ∉ cycleList σ v) : σ s ∉ cycleList σ v := by
  have hl_pos := minimalPeriod_perm_pos σ v
  intro hm
  obtain ⟨j, hj_r, hEq⟩ := List.mem_map.mp hm
  have hj_lt : j < Function.minimalPeriod σ v := List.mem_range.mp hj_r
  rcases eq_or_ne j 0 with rfl | hj0
  · simp only [Function.iterate_zero_apply] at hEq
    have hlast : (σ^[Function.minimalPeriod σ v - 1]) v ∈ cycleList σ v :=
      List.mem_map.mpr ⟨_, List.mem_range.mpr (Nat.sub_lt hl_pos Nat.one_pos), rfl⟩
    have hstep := Function.iterate_succ_apply' σ (Function.minimalPeriod σ v - 1) v
    rw [show (Function.minimalPeriod σ v - 1).succ = Function.minimalPeriod σ v by omega,
      Function.iterate_minimalPeriod] at hstep
    exact hs ((σ.injective (hEq.symm.trans hstep)) ▸ hlast)
  · have hprev : (σ^[j - 1]) v ∈ cycleList σ v :=
      List.mem_map.mpr ⟨j - 1, List.mem_range.mpr (by omega), rfl⟩
    have hstep := Function.iterate_succ_apply' σ (j - 1) v
    rw [show (j - 1).succ = j by omega] at hstep
    exact hs ((σ.injective (hEq.symm.trans hstep)) ▸ hprev)

end FiniteOnly

section FiniteSemiring
variable [Fintype n] [DecidableEq n] [CommSemiring R]

private def walksFromTo : ℕ → n → n → Finset (List n)
  | 0, p, q => if p = q then {[p]} else ∅
  | m + 1, p, q =>
    Finset.univ.biUnion fun r ↦
      (walksFromTo m r q).map ⟨fun w ↦ p :: w, fun _ _ h ↦ (List.cons.inj h).2⟩

private lemma mem_walksFromTo : ∀ {m : ℕ} {p q : n} {w : List n},
    w ∈ walksFromTo m p q ↔ w.length = m + 1 ∧ w.head? = some p ∧ w.getLast? = some q
  | 0, _, _, [] | 0, _, _, _ :: _ :: _ => by simp [walksFromTo]; split_ifs <;> simp
  | 0, p, q, [a] => by
    simp only [walksFromTo, List.length_singleton, true_and, List.head?_cons,
      List.getLast?_singleton, Option.some.injEq]
    split_ifs with h
    · subst h; simp [eq_comm]
    · simp only [Finset.notMem_empty, false_iff]; rintro ⟨rfl, rfl⟩; exact h rfl
  | _ + 1, _, _, [] => by simp [walksFromTo]
  | m + 1, p, q, a :: rest => by
    rw [walksFromTo, Finset.mem_biUnion]
    refine ⟨fun ⟨r, _, hm⟩ ↦ ?_, fun ⟨hlen, hhead, hlast⟩ ↦ ?_⟩
    · obtain ⟨w', hw', hEq⟩ := Finset.mem_map.mp hm
      obtain ⟨rfl, rfl⟩ := List.cons.inj hEq
      obtain ⟨hlen, _, hlast⟩ := mem_walksFromTo.mp hw'
      exact ⟨by simp [hlen], rfl,
        (List.getLast?_cons_of_ne_nil fun h ↦ by simp [h] at hlen).trans hlast⟩
    · cases Option.some.inj hhead
      rcases rest with _ | ⟨r, rest'⟩
      · simp at hlen
      · exact ⟨r, Finset.mem_univ r, Finset.mem_map.mpr ⟨r :: rest',
          mem_walksFromTo.mpr ⟨by simpa using hlen, rfl, by simpa using hlast⟩, rfl⟩⟩

private lemma pow_apply_eq_sum_walksFromTo (A : Matrix n n R) : ∀ (m : ℕ) (p q : n),
    (A ^ m) p q = ∑ w ∈ walksFromTo m p q, walkProd A w
  | 0, p, q => by rw [pow_zero, Matrix.one_apply, walksFromTo]; split_ifs <;> simp [walkProd]
  | m + 1, p, q => by
    rw [pow_succ', Matrix.mul_apply, walksFromTo, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [pow_apply_eq_sum_walksFromTo A m r q, Finset.mul_sum, Finset.sum_map]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      obtain ⟨_, hhead, _⟩ := mem_walksFromTo.mp hw
      rcases w with _ | ⟨a, _⟩
      · simp at hhead
      · cases Option.some.inj hhead; rfl
    · intro r₁ _ r₂ _ hne _ hs₁ hs₂ w hw
      obtain ⟨w₁, hw₁_mem, hw₁⟩ := Finset.mem_map.mp (hs₁ hw)
      obtain ⟨w₂, hw₂_mem, hw₂⟩ := Finset.mem_map.mp (hs₂ hw)
      cases (List.cons.inj (hw₁.trans hw₂.symm)).2
      exact False.elim (hne (Option.some.inj
        ((mem_walksFromTo.mp hw₁_mem).2.1.symm.trans (mem_walksFromTo.mp hw₂_mem).2.1)))

private lemma permanent_submatrix_eq_sum_filter (A : Matrix n n R) (S : Finset n) :
    (A.submatrix (Subtype.val : S → n) (Subtype.val : S → n)).permanent =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm n ↦ ∀ a, a ∉ S → σ a = a),
        ∏ s ∈ S, A s (σ s) := by
  rw [permanent_eq_sum_row]
  let e := Equiv.Perm.subtypeEquivSubtypePerm (· ∈ S)
  refine Finset.sum_bij' (fun τ _ ↦ (e τ).val) (fun σ hσ ↦ e.symm ⟨σ, (Finset.mem_filter.mp hσ).2⟩)
    (fun τ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (e τ).property⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun τ _ ↦ by simp [e])
    (fun σ hσ ↦ Subtype.ext_iff.mp (e.right_inv ⟨σ, (Finset.mem_filter.mp hσ).2⟩)) fun τ _ ↦ ?_
  rw [← Finset.prod_attach S]
  exact Finset.prod_congr rfl fun s _ ↦ by
    rw [Equiv.Perm.subtypeEquivSubtypePerm_apply_of_mem τ s.property]; rfl

private def chConfigs (p q : n) : Finset (Finset n × Equiv.Perm n × List n) :=
  Finset.univ.biUnion fun S ↦ {S} ×ˢ
    ((Finset.univ.filter fun σ : Equiv.Perm n ↦ ∀ a, a ∉ S → σ a = a) ×ˢ
      walksFromTo (Fintype.card n - S.card) p q)

private lemma mem_chConfigs_iff {p q : n} {x : Finset n × Equiv.Perm n × List n} :
    x ∈ chConfigs p q ↔ (∀ a, a ∉ x.1 → x.2.1 a = a) ∧
      x.2.2.length = Fintype.card n - x.1.card + 1 ∧
      x.2.2.head? = some p ∧ x.2.2.getLast? = some q := by
  rcases x with ⟨S, σ, w⟩; simp [chConfigs, mem_walksFromTo, and_assoc]

private lemma aeval_supertropCharPoly_apply_eq_sum (A : Matrix n n R) (p q : n) :
    (Polynomial.aeval A A.supertropCharPoly) p q =
      ∑ x ∈ chConfigs p q, chFlatWeight A x := by
  rw [aeval_supertropCharPoly, Matrix.sum_apply]
  have hpow : (∑ k ∈ Finset.range (Fintype.card n + 1),
      (A.supertropCharCoeff k • A ^ (Fintype.card n - k)) p q) =
      ∑ k ∈ Finset.range (Fintype.card n + 1),
        ∑ S ∈ (Finset.univ : Finset n).powersetCard k,
          (A.submatrix (Subtype.val : S → n) (Subtype.val : S → n)).permanent *
            (A ^ (Fintype.card n - S.card)) p q :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [Matrix.smul_apply, smul_eq_mul, supertropCharCoeff, Finset.sum_mul]
      exact Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]
  rw [hpow, ← Finset.sum_biUnion]
  · rw [show (Finset.range (Fintype.card n + 1)).biUnion
        (fun k ↦ (Finset.univ : Finset n).powersetCard k) = Finset.univ by
      ext S; simp [Finset.card_le_univ S], chConfigs, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [permanent_submatrix_eq_sum_filter, pow_apply_eq_sum_walksFromTo,
        Finset.sum_mul_sum, ← Finset.sum_product', Finset.singleton_product, Finset.sum_map]; rfl
    · exact fun _ _ _ _ hne _ hs₁ hs₂ _ hx ↦ False.elim <| hne <|
        (Finset.mem_singleton.mp (Finset.mem_product.mp (hs₁ hx)).1).symm.trans
          (Finset.mem_singleton.mp (Finset.mem_product.mp (hs₂ hx)).1)
  · exact fun _ _ _ _ hne _ hs₁ hs₂ _ hS ↦ False.elim <| hne <|
      ((Finset.mem_powersetCard.mp (hs₁ hS)).2).symm.trans (Finset.mem_powersetCard.mp (hs₂ hS)).2

end FiniteSemiring

section FiniteOnlySemiring
variable [Finite n] [DecidableEq n] [CommSemiring R]

private lemma formPerm_cycleList_apply_mem (σ : Equiv.Perm n) (u : n) {a : n}
    (ha : a ∈ cycleList σ u) :
    (cycleList σ u).formPerm a = σ a := by
  obtain ⟨j, hj_range, rfl⟩ := List.mem_map.mp ha
  have hj : j < Function.minimalPeriod σ u := List.mem_range.mp hj_range
  have hlen : (cycleList σ u).length = Function.minimalPeriod σ u := by simp [cycleList]
  have hget : (cycleList σ u)[j]'(hlen ▸ hj) = (σ^[j]) u := by simp [cycleList]
  by_cases hlast : j + 1 < Function.minimalPeriod σ u
  · have hlt := List.formPerm_apply_lt_getElem (cycleList σ u) (nodup_cycleList σ u) j
      (hlen ▸ hlast)
    rw [hget] at hlt; rw [hlt]; simp [cycleList, Function.iterate_succ_apply']
  · have hj_eq : j.succ = Function.minimalPeriod σ u := by omega
    rw [cycleList_eq_cons]
    have hlen_tail : (cycleTail σ u).length = j := by simp [cycleTail]; omega
    have hget_last : (u :: cycleTail σ u)[(cycleTail σ u).length] = (σ^[j]) u := by
      simpa only [cycleList_eq_cons, hlen_tail] using hget
    rw [← hget_last, List.formPerm_apply_getElem_length, hget_last]
    have hstep := Function.iterate_succ_apply' σ j u
    rwa [hj_eq, Function.iterate_minimalPeriod] at hstep

private lemma walkProd_cycleTail_eq_prod (A : Matrix n n R) (σ : Equiv.Perm n) (u : n) :
    walkProd A (u :: cycleTail σ u ++ [u]) = ∏ s ∈ (cycleList σ u).toFinset, A s (σ s) := by
  rw [List.prod_toFinset _ (nodup_cycleList σ u), show u :: cycleTail σ u ++ [u] =
      (List.range (Function.minimalPeriod σ u + 1)).map (fun j ↦ (σ^[j]) u) by
    rw [List.range_succ, List.map_append, List.map_singleton, Function.iterate_minimalPeriod,
      ← cycleList, cycleList_eq_cons],
    walkProd_map_range, cycleList, List.map_map]
  exact congr_arg List.prod (List.map_congr_left fun j _ ↦ by
    dsimp only [Function.comp_apply]; rw [Function.iterate_succ_apply'])

private lemma chInsert_weight_eq (A : Matrix n n R) {S : Finset n} {σ : Equiv.Perm n}
    (hfix : ∀ a, a ∉ S → σ a = a) {v : n} (hvS : v ∈ S) (seen rest : List n) :
    chFlatWeight A (S \ (cycleList σ v).toFinset, (cycleList σ v).formPerm⁻¹ * σ,
      seen ++ v :: (cycleTail σ v ++ v :: rest)) =
      chFlatWeight A (S, σ, seen ++ v :: rest) := by
  dsimp only [chFlatWeight]
  have hC_sub := cycleList_subset_of_fix hfix hvS
  have hperm_eq : ∏ s ∈ S \ (cycleList σ v).toFinset,
      A s (((cycleList σ v).formPerm⁻¹ * σ) s) =
      ∏ s ∈ S \ (cycleList σ v).toFinset, A s (σ s) :=
    Finset.prod_congr rfl fun s hs ↦ by
      have hs_notC : s ∉ cycleList σ v := fun hm ↦
        (Finset.mem_sdiff.mp hs).2 (List.mem_toFinset.mpr hm)
      rw [show ((cycleList σ v).formPerm⁻¹ * σ) s = σ s from
        Equiv.symm_apply_eq _ |>.mpr
          (List.formPerm_apply_of_notMem (notMem_cycleList_of_apply σ v s hs_notC)).symm]
  have hwalk_eq : walkProd A (seen ++ v :: (cycleTail σ v ++ v :: rest)) =
      walkProd A (seen ++ [v]) * walkProd A (v :: cycleTail σ v ++ [v]) *
        walkProd A (v :: rest) := by
    rw [walkProd_append_cons A seen v (cycleTail σ v ++ v :: rest),
      show v :: (cycleTail σ v ++ v :: rest) = (v :: cycleTail σ v) ++ v :: rest by simp,
      walkProd_append_cons A (v :: cycleTail σ v) v rest, mul_assoc]
  rw [hperm_eq, hwalk_eq, walkProd_cycleTail_eq_prod A σ v,
    walkProd_append_cons A seen v rest, ← Finset.prod_sdiff hC_sub]; ring

end FiniteOnlySemiring

section FiniteSemiring
variable [Fintype n] [DecidableEq n] [CommSemiring R]

private def chStepGood (A : Matrix n n R) (S : Finset n) (σ : Equiv.Perm n) (w : List n)
    (y : Finset n × Equiv.Perm n × List n) : Prop :=
  (∀ a, a ∉ y.1 → y.2.1 a = a) ∧ y.2.2.length = Fintype.card n - y.1.card + 1 ∧
    y.2.2.head? = w.head? ∧ y.2.2.getLast? = w.getLast? ∧
    chStepAux [] y.1 y.2.1 y.2.2 = (S, σ, w) ∧ y.1 ≠ S ∧ chFlatWeight A y = chFlatWeight A (S, σ, w)

private lemma chStepAux_insert_case (A : Matrix n n R) {S : Finset n} {σ : Equiv.Perm n}
    (hfix : ∀ a, a ∉ S → σ a = a) {v : n} (hvS : v ∈ S)
    {seen rest : List n} (hnodup : seen.Nodup) (hdisj : ∀ a ∈ seen, a ∉ S)
    (hlen : (seen ++ v :: rest).length = Fintype.card n - S.card + 1) :
    chStepGood A S σ (seen ++ v :: rest) (chStepAux seen S σ (v :: rest)) := by
  simp only [chStepAux, hvS, ↓reduceIte, chStepGood]
  set C := (cycleList σ v).toFinset
  have hC_sub : C ⊆ S := cycleList_subset_of_fix hfix hvS
  have hC_card : C.card = Function.minimalPeriod σ v := by
    dsimp only [C]; rw [List.card_toFinset, (nodup_cycleList σ v).dedup]; simp [cycleList]
  have hl_pos := minimalPeriod_perm_pos σ v
  have hS'_card : (S \ C).card = S.card - Function.minimalPeriod σ v := by
    rw [Finset.card_sdiff_of_subset hC_sub, hC_card]
  have hle_S : Function.minimalPeriod σ v ≤ S.card := hC_card ▸ Finset.card_le_card hC_sub
  have hS_univ : S.card ≤ Fintype.card n := Finset.card_le_univ S
  refine ⟨?_, ?_, by cases seen <;> rfl, ?_, ?_,
    fun hEq ↦ by have := congr_arg Finset.card hEq; omega,
    chInsert_weight_eq A hfix hvS seen rest⟩
  · intro a ha
    by_cases haS : a ∈ S
    · have haC : a ∈ cycleList σ v := by_contra fun hnotC ↦
        ha (Finset.mem_sdiff.mpr ⟨haS, fun hm ↦ hnotC (List.mem_toFinset.mp hm)⟩)
      simp [Equiv.Perm.inv_def, ← formPerm_cycleList_apply_mem σ v haC]
    · have ha_notC : a ∉ cycleList σ v := fun hm ↦ haS (hC_sub (List.mem_toFinset.mpr hm))
      simp only [Equiv.Perm.mul_apply, hfix a haS, Equiv.Perm.inv_def]
      exact Equiv.symm_apply_eq _ |>.mpr (List.formPerm_apply_of_notMem ha_notC).symm
  · simp only [List.length_append, List.length_cons, cycleTail, List.length_map,
      List.length_range] at hlen ⊢; omega
  · rw [show seen ++ v :: (cycleTail σ v ++ v :: rest) =
        (seen ++ v :: cycleTail σ v) ++ (v :: rest) by simp,
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil v rest),
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil v rest)]
  · have hnodup' : (seen ++ cycleList σ v).Nodup :=
      List.nodup_append.mpr ⟨hnodup, nodup_cycleList σ v, fun a ha _ hb hab ↦
        hdisj a ha (hab ▸ hC_sub (List.mem_toFinset.mpr hb))⟩
    have hdisj' : ∀ a ∈ seen ++ cycleList σ v, a ∉ S \ C := fun a ha hm ↦
      (List.mem_append.mp ha).elim (fun hs ↦ hdisj a hs (Finset.mem_sdiff.mp hm).1)
        fun hc ↦ (Finset.mem_sdiff.mp hm).2 (List.mem_toFinset.mpr hc)
    rw [show seen ++ v :: (cycleTail σ v ++ v :: rest) =
        (seen ++ cycleList σ v) ++ (v :: rest) by simp [cycleList_eq_cons]]
    have hshift := chStepAux_shift (S \ C) ((cycleList σ v).formPerm⁻¹ * σ)
      (seen ++ cycleList σ v) [] (v :: rest) (by simpa using hnodup') hdisj'
    simp only [List.nil_append] at hshift; rw [hshift]
    have hv_notS' : v ∉ S \ C := fun hm ↦
      (Finset.mem_sdiff.mp hm).2 (List.mem_toFinset.mpr (mem_cycleList_self σ v))
    have hv_mem : v ∈ seen ++ cycleList σ v := List.mem_append_right _ (mem_cycleList_self σ v)
    simp only [chStepAux, hv_notS', hv_mem, ↓reduceIte]
    rw [show splitAtElem v (seen ++ cycleList σ v) = (seen, cycleTail σ v) by
      rw [cycleList_eq_cons]
      exact splitAtElem_append v seen (cycleTail σ v) fun hm ↦ hdisj v hm hvS,
      ← cycleList_eq_cons]
    exact Prod.ext (Finset.sdiff_union_of_subset hC_sub) (Prod.ext (mul_inv_cancel_left _ σ) rfl)

private lemma chStepAux_excise_case (A : Matrix n n R) {S : Finset n} {σ : Equiv.Perm n}
    (hfix : ∀ a, a ∉ S → σ a = a) {v : n} (hvS : v ∉ S)
    {seen rest : List n} (hvSeen : v ∈ seen) (hnodup : seen.Nodup) (hdisj : ∀ a ∈ seen, a ∉ S)
    (hlen : (seen ++ v :: rest).length = Fintype.card n - S.card + 1) :
    chStepGood A S σ (seen ++ v :: rest) (chStepAux seen S σ (v :: rest)) := by
  simp only [chStepAux, hvS, hvSeen, ↓reduceIte, chStepGood]
  obtain ⟨hseen_eq, _⟩ := splitAtElem_spec hvSeen hnodup
  set sp := splitAtElem v seen; set L := v :: sp.2
  change seen = sp.1 ++ L at hseen_eq
  set S'' := S ∪ L.toFinset; set σ'' := L.formPerm * σ
  have hnodup_sp : (sp.1 ++ L).Nodup := hseen_eq ▸ hnodup
  have hL_nodup : L.Nodup := (List.nodup_append.mp hnodup_sp).2.1
  have hL_disj_S : ∀ a ∈ L, a ∉ S := fun a ha ↦ hdisj a (hseen_eq ▸ List.mem_append_right _ ha)
  have hdisj_fin : Disjoint S L.toFinset := Finset.disjoint_right.mpr fun a ha ↦
    hL_disj_S a (List.mem_toFinset.mp ha)
  have hS''_card : S''.card = S.card + L.length := by
    rw [Finset.card_union_of_disjoint hdisj_fin, List.card_toFinset, hL_nodup.dedup]
  have hcyc : cycleList σ'' v = L := cycleList_formPerm_mul hfix v sp.2 hL_nodup hL_disj_S
  have htail : cycleTail σ'' v = sp.2 :=
    (List.cons.inj ((cycleList_eq_cons σ'' v).symm.trans hcyc)).2
  have hback : (S'' \ (cycleList σ'' v).toFinset, (cycleList σ'' v).formPerm⁻¹ * σ'',
      sp.1 ++ v :: (cycleTail σ'' v ++ v :: rest)) = (S, σ, seen ++ v :: rest) := by
    rw [hcyc, htail]
    refine Prod.ext (Finset.union_sdiff_cancel_right hdisj_fin)
      (Prod.ext (inv_mul_cancel_left L.formPerm σ) ?_)
    conv_rhs => rw [hseen_eq]
    simp [L]
  have hfix'' : ∀ a, a ∉ S'' → σ'' a = a := fun a ha ↦ by
    simp only [σ'', Equiv.Perm.mul_apply, hfix a fun hm ↦ ha (Finset.mem_union_left _ hm),
      List.formPerm_apply_of_notMem fun hm ↦
        ha (Finset.mem_union_right _ (List.mem_toFinset.mpr hm))]
  have hv_memS'' : v ∈ S'' :=
    Finset.mem_union_right _ (List.mem_toFinset.mpr List.mem_cons_self)
  refine ⟨hfix'', ?_, by rw [hseen_eq]; cases sp.1 <;> rfl,
    by rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil v rest),
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil v rest)],
    ?_, fun hEq ↦ by have hc := congr_arg Finset.card hEq; simp [hS''_card, L] at hc,
    by have hw := chInsert_weight_eq A hfix'' hv_memS'' sp.1 rest; rwa [hback, eq_comm] at hw⟩
  · have hlen_seen : seen.length = sp.1.length + L.length := by rw [hseen_eq]; simp [L]
    have hS''_le : S''.card ≤ Fintype.card n := Finset.card_le_univ S''
    simp only [List.length_append, List.length_cons] at hlen ⊢; omega
  · have hsp1_disj : ∀ a ∈ sp.1, a ∉ S'' := fun a ha hm ↦
      (Finset.mem_union.mp hm).elim (hdisj a (hseen_eq ▸ List.mem_append_left _ ha))
        fun haL ↦ (List.nodup_append.mp hnodup_sp).2.2 a ha a (List.mem_toFinset.mp haL) rfl
    have hshift := chStepAux_shift S'' σ'' sp.1 [] (v :: rest)
      (by simpa using (List.nodup_append.mp hnodup_sp).1) hsp1_disj
    simp only [List.nil_append] at hshift
    rw [hshift]; simp only [chStepAux, hv_memS'', ↓reduceIte]; exact hback

private lemma chStepAux_props (A : Matrix n n R) {S : Finset n} {σ : Equiv.Perm n}
    (hfix : ∀ a, a ∉ S → σ a = a) :
    ∀ (rest seen : List n), seen.Nodup → (∀ a ∈ seen, a ∉ S) →
      (seen ++ rest).length = Fintype.card n - S.card + 1 →
      chStepGood A S σ (seen ++ rest) (chStepAux seen S σ rest)
  | [], seen, hnodup, hdisj, hlen => by
    simp only [List.append_nil] at hlen
    have hle := Finset.card_le_card (show seen.toFinset ⊆ Sᶜ from fun a ha ↦
      Finset.mem_compl.mpr (hdisj a (List.mem_toFinset.mp ha)))
    rw [List.card_toFinset, hnodup.dedup, Finset.card_compl, hlen] at hle
    have hS : S.card ≤ Fintype.card n := Finset.card_le_univ S; omega
  | v :: rest, seen, hnodup, hdisj, hlen => by
    by_cases hvS : v ∈ S
    · exact chStepAux_insert_case A hfix hvS hnodup hdisj hlen
    · by_cases hvSeen : v ∈ seen
      · exact chStepAux_excise_case A hfix hvS hvSeen hnodup hdisj hlen
      · have hrec : chStepAux seen S σ (v :: rest) = chStepAux (seen ++ [v]) S σ rest := by
          simp [chStepAux, hvS, hvSeen]
        have hnodup' : (seen ++ [v]).Nodup := List.nodup_append.mpr
          ⟨hnodup, List.nodup_singleton v, fun a ha _ hb hab ↦ by
            cases List.mem_singleton.mp hb; exact hvSeen (hab ▸ ha)⟩
        have hdisj' : ∀ a ∈ seen ++ [v], a ∉ S := fun a ha ↦
          (List.mem_append.mp ha).elim (hdisj a) fun hv ↦ List.mem_singleton.mp hv ▸ hvS
        have heq_list : (seen ++ [v]) ++ rest = seen ++ v :: rest := by simp
        simpa only [heq_list, ← hrec] using
          chStepAux_props A hfix rest (seen ++ [v]) hnodup' hdisj' (heq_list.symm ▸ hlen)

end FiniteSemiring

section Theorem
variable [Fintype n] [DecidableEq n]
variable {G : Type*} [CommMonoid G] [LinearOrder G] [IsOrderedCancelMonoid G]

/-- **Supertropical Cayley–Hamilton Theorem** (entrywise ghost-ideal form): every entry of
`Polynomial.aeval A A.supertropCharPoly` belongs to `Supertropical.ghostIdeal G`. -/
theorem aeval_supertropCharPoly_mem_ghostIdeal (A : Matrix n n (Supertropical G)) (p q : n) :
    (Polynomial.aeval A A.supertropCharPoly) p q ∈ Supertropical.ghostIdeal G := by
  rw [Supertropical.mem_ghostIdeal_iff, aeval_supertropCharPoly_apply_eq_sum]
  have hgood : ∀ x ∈ chConfigs p q, chStepGood A x.1 x.2.1 x.2.2 (chStepAux [] x.1 x.2.1 x.2.2) :=
    fun x hx ↦ chStepAux_props A (mem_chConfigs_iff.mp hx).1 x.2.2 [] List.nodup_nil (by simp)
      (by simpa using (mem_chConfigs_iff.mp hx).2.1)
  refine Supertropical.isGhost_sum_of_involution (chConfigs p q) (chFlatWeight A)
    (fun x ↦ chStepAux [] x.1 x.2.1 x.2.2) (fun x hx ↦ ?_)
    (fun x hx ↦ (hgood x hx).2.2.2.2.1)
    (fun x hx hEq ↦ (hgood x hx).2.2.2.2.2.1 (congr_arg Prod.fst hEq))
    (fun x hx ↦ (hgood x hx).2.2.2.2.2.2)
  obtain ⟨_, _, hhead, hlast⟩ := mem_chConfigs_iff.mp hx
  obtain ⟨hf', hl', hh', hg', _, _, _⟩ := hgood x hx
  exact mem_chConfigs_iff.mpr ⟨hf', hl', hh'.trans hhead, hg'.trans hlast⟩

/-- **Supertropical Cayley–Hamilton Theorem** (matrix ghost-surpassing form):
`Polynomial.aeval A A.supertropCharPoly` ghost-surpasses the zero matrix `0`. -/
theorem aeval_supertropCharPoly_ghostSurpasses_zero (A : Matrix n n (Supertropical G)) :
    (Polynomial.aeval A A.supertropCharPoly).GhostSurpasses 0 :=
  ghostSurpasses_zero_iff.mpr (aeval_supertropCharPoly_mem_ghostIdeal A)

end Theorem

end CayleyHamilton

section Witnesses

/-- The `2 × 2` identity matrix over `Supertropical (Multiplicative ℕ)` is nonsingular. -/
instance instIsTropicallyNonsingularOneFinTwoMultiplicativeNat :
    IsTropicallyNonsingular (1 : Matrix (Fin 2) (Fin 2) (Supertropical (Multiplicative ℕ))) where
  isTangible_permanent := by rw [Matrix.permanent_one]; exact Supertropical.isTangible_one

/-- Nontrivial positive witness for `Matrix.IsTropicallyNonsingular` on `2 × 2` matrices over
`Supertropical (Multiplicative ℕ)`. -/
theorem exists_isTropicallyNonsingular_finTwo_multiplicativeNat :
    ∃ A : Matrix (Fin 2) (Fin 2) (Supertropical (Multiplicative ℕ)), A.IsTropicallyNonsingular :=
  ⟨1, inferInstance⟩

/-- Nontrivial negative witness for `Matrix.IsTropicallyNonsingular` (and positive witness for
`Matrix.IsTropicallySingular`) on `2 × 2` matrices over `Supertropical (Multiplicative ℕ)`: the
all-ones matrix has ghost permanent. -/
theorem exists_not_isTropicallyNonsingular_finTwo_multiplicativeNat :
    ∃ A : Matrix (Fin 2) (Fin 2) (Supertropical (Multiplicative ℕ)),
      A.IsTropicallySingular ∧ ¬ A.IsTropicallyNonsingular := by
  let A : Matrix (Fin 2) (Fin 2) (Supertropical (Multiplicative ℕ)) := Matrix.of fun _ _ ↦ 1
  have hghost : A.permanent.IsGhost := by
    rw [Matrix.permanent]
    refine Supertropical.isGhost_sum_of_involution Finset.univ
      (fun σ : Equiv.Perm (Fin 2) ↦ ∏ i : Fin 2, A (σ i) i) (fun σ ↦ σ * Equiv.swap 0 1)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ by simp [mul_assoc]) (fun σ _ hEq ↦ ?_)
      (fun _ _ ↦ by simp [A])
    have happly := congr_arg (fun τ : Equiv.Perm (Fin 2) ↦ τ 0) hEq
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left] at happly
    exact Fin.zero_ne_one (σ.injective happly).symm
  exact ⟨A, ⟨hghost⟩, not_isTropicallyNonsingular_iff.mpr ⟨hghost⟩⟩

end Witnesses

end Matrix

end
