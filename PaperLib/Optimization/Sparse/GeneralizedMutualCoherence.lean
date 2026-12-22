/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.Spark
public import PaperLib.Optimization.Sparse.TikhonovLasso

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Generalized Mutual Coherence and Optimal Quasi-Inverse Dictionaries

This module develops the off-diagonal coherence functional, unit-diagonal left quasi-inverses,
generalized mutual coherence $\tilde{\mu}(A)$, and optimal quasi-inverse weight set
$\mathcal{W}(A)$ of Chen–Liu–Wang–Yin (2018) and Liu–Chen–Wang–Yin (2019) for real dictionary
matrices $A \in \mathbb{R}^{m \times n}$.

## Main declarations

* `Matrix.offDiagMax`, `Matrix.offDiagMax_def`, `Matrix.offDiagMax_nonneg`,
  `Matrix.offDiagMax_le_iff`, `Matrix.abs_apply_le_offDiagMax`,
  `Matrix.offDiagMax_transpose_mul_self_le_mutualCoherence`:
  maximum off-diagonal entry magnitude of a square matrix and its upper bound by
  `Matrix.mutualCoherence` for dictionaries with column norms at most $1$.
* `Matrix.IsUnitDiagQuasiInverse`, `Matrix.isUnitDiagQuasiInverse_def`,
  `Matrix.isUnitDiagQuasiInverse_iff`, `Matrix.isUnitDiagQuasiInverse_transpose`:
  predicate $(W A)_{i, i} = 1$ for all $i \in n$, satisfied by $W = A^\top$ when every column of
  $A$ has unit Euclidean norm.
* `Matrix.generalizedMutualCoherence`, `Matrix.generalizedMutualCoherence_def`,
  `Matrix.generalizedMutualCoherence_nonneg`, `Matrix.generalizedMutualCoherence_le_offDiagMax`,
  `Matrix.generalizedMutualCoherence_le_mutualCoherence`:
  the infimum $\tilde{\mu}(A) = \inf \{ \max_{i \ne j} |(W A)_{i, j}| \mid (W A)_{i, i} = 1 \}$
  and the bound $\tilde{\mu}(A) \le \mu(A)$ for unit-column-norm dictionaries.
* `Matrix.optimalCoherenceWeights`, `Matrix.mem_optimalCoherenceWeights_iff`,
  `Matrix.offDiagMax_le_mutualCoherence_of_mem_optimalCoherenceWeights`,
  `Matrix.nonempty_optimalCoherenceWeights`:
  the set $\mathcal{W}(A)$ of unit-diagonal quasi-inverses attaining $\tilde{\mu}(A)$, and proof
  that $\mathcal{W}(A) \ne \varnothing$ for every matrix $A$ with unit-norm columns via orthogonal
  projection onto $\mathrm{range}(A)$ and finite-dimensional compactness.
* `Matrix.abs_sub_smul_mulVec_apply_le`, `Matrix.sum_abs_sub_smul_mulVec_le`:
  coordinatewise and subset $\ell_1$ contraction estimates for $(I - \alpha W A) z$ in terms of
  $|1 - \alpha|$ and the off-diagonal coherence bound $\mu$.

## References

* Lin Kong, Wei Sun, Fanhua Shang, Yuanyuan Liu, Hongying Liu, *Learned Interpretable Residual
  Extragradient ISTA for Sparse Coding*, arXiv:2106.11970 (2021) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open Matrix Set Submodule Topology

namespace Matrix

/-! ### 1. Off-diagonal maximum magnitude of square real matrices -/

section OffDiagMax

variable {n : Type*}

/-- The maximum off-diagonal entry magnitude of a square matrix `M : Matrix n n ℝ`, defined as
`sSup (insert 0 {c | ∃ i j, i ≠ j ∧ c = |M i j|})`. -/
def offDiagMax (M : Matrix n n ℝ) : ℝ :=
  sSup (insert (0 : ℝ) {c : ℝ | ∃ i j : n, i ≠ j ∧ c = |M i j|})

/-- Definitional unfolding of `Matrix.offDiagMax`. -/
lemma offDiagMax_def (M : Matrix n n ℝ) :
    M.offDiagMax = sSup (insert (0 : ℝ) {c : ℝ | ∃ i j : n, i ≠ j ∧ c = |M i j|}) := rfl

private lemma bddAbove_offDiagSet [Finite n] (M : Matrix n n ℝ) :
    BddAbove (insert (0 : ℝ) {c : ℝ | ∃ i j : n, i ≠ j ∧ c = |M i j|}) := by
  classical
  let _ := Fintype.ofFinite n
  refine ⟨∑ i : n, ∑ j : n, |M i j|, ?_⟩
  rintro c (rfl | ⟨i, j, -, rfl⟩)
  · exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  · have h1 : |M i j| ≤ ∑ k : n, |M i k| :=
      Finset.single_le_sum (f := fun k ↦ |M i k|) (fun k _ ↦ abs_nonneg _) (Finset.mem_univ j)
    have h2 : ∑ k : n, |M i k| ≤ ∑ r : n, ∑ k : n, |M r k| :=
      Finset.single_le_sum (f := fun r ↦ ∑ k : n, |M r k|)
        (fun r _ ↦ Finset.sum_nonneg fun k _ ↦ abs_nonneg _) (Finset.mem_univ i)
    exact h1.trans h2

/-- The off-diagonal maximum entry magnitude is always nonnegative. -/
lemma offDiagMax_nonneg [Finite n] (M : Matrix n n ℝ) : 0 ≤ M.offDiagMax :=
  le_csSup (bddAbove_offDiagSet M) (Set.mem_insert 0 _)

/-- Characterization of `M.offDiagMax ≤ C` for `0 ≤ C`. -/
lemma offDiagMax_le_iff [Finite n] (M : Matrix n n ℝ) {C : ℝ} (hC : 0 ≤ C) :
    M.offDiagMax ≤ C ↔ ∀ i j : n, i ≠ j → |M i j| ≤ C :=
  ⟨fun h i j hij ↦ (le_csSup (bddAbove_offDiagSet M)
      (Set.mem_insert_of_mem 0 ⟨i, j, hij, rfl⟩)).trans h,
   fun h ↦ csSup_le (Set.insert_nonempty 0 _) <| by
     rintro c (rfl | ⟨i, j, hij, rfl⟩); exacts [hC, h i j hij]⟩

/-- Every off-diagonal entry is bounded in magnitude by `M.offDiagMax`. -/
lemma abs_apply_le_offDiagMax [Finite n] (M : Matrix n n ℝ) {i j : n} (hij : i ≠ j) :
    |M i j| ≤ M.offDiagMax :=
  le_csSup (bddAbove_offDiagSet M) (Set.mem_insert_of_mem 0 ⟨i, j, hij, rfl⟩)

/-- If every column of `A : Matrix m n ℝ` has Euclidean norm at most `1`, then the off-diagonal
maximum magnitude of `Aᵀ * A` is bounded by `A.mutualCoherence`. -/
theorem offDiagMax_transpose_mul_self_le_mutualCoherence {m : Type*} [Fintype m] [Finite n]
    {A : Matrix m n ℝ} (hcol : ∀ j : n, ‖A.colEuclidean j‖ ≤ 1) :
    (Aᵀ * A).offDiagMax ≤ A.mutualCoherence := by
  rw [offDiagMax_le_iff _ (mutualCoherence_nonneg A)]
  intro i j hij
  have hinner : (Aᵀ * A) i j = inner ℝ (A.colEuclidean i) (A.colEuclidean j) := by
    rw [Matrix.mul_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [Matrix.transpose_apply, mul_comm]
  rw [hinner]
  calc
    |inner ℝ (A.colEuclidean i) (A.colEuclidean j)|
      ≤ A.mutualCoherence * ‖A.colEuclidean i‖ * ‖A.colEuclidean j‖ :=
        abs_inner_colEuclidean_le_mutualCoherence A hij
    _ ≤ A.mutualCoherence * 1 * 1 := by
        have h1 : A.mutualCoherence * ‖A.colEuclidean i‖ ≤ A.mutualCoherence * 1 :=
          mul_le_mul_of_nonneg_left (hcol i) (mutualCoherence_nonneg A)
        have h2 : 0 ≤ A.mutualCoherence * ‖A.colEuclidean i‖ :=
          mul_nonneg (mutualCoherence_nonneg A) (norm_nonneg _)
        nlinarith [hcol j]
    _ = A.mutualCoherence := by ring

end OffDiagMax

/-! ### 2. Unit-diagonal quasi-inverses and generalized mutual coherence -/

section GeneralizedCoherence

variable {m n : Type*}

/-- A matrix `W : Matrix n m ℝ` is a unit-diagonal left quasi-inverse of `A : Matrix m n ℝ` if
`(W * A) i i = 1` for every `i : n`. -/
def IsUnitDiagQuasiInverse [Fintype m] (A : Matrix m n ℝ) (W : Matrix n m ℝ) : Prop :=
  ∀ i : n, (W * A) i i = 1

/-- Definitional unfolding of `Matrix.IsUnitDiagQuasiInverse`. -/
lemma isUnitDiagQuasiInverse_def [Fintype m] (A : Matrix m n ℝ) (W : Matrix n m ℝ) :
    A.IsUnitDiagQuasiInverse W = ∀ i : n, (W * A) i i = 1 := rfl

/-- Characterization of `Matrix.IsUnitDiagQuasiInverse`. -/
@[simp, grind =]
lemma isUnitDiagQuasiInverse_iff [Fintype m] (A : Matrix m n ℝ) (W : Matrix n m ℝ) :
    A.IsUnitDiagQuasiInverse W ↔ ∀ i : n, (W * A) i i = 1 := Iff.rfl

/-- If every column of `A : Matrix m n ℝ` has unit Euclidean norm, then `Aᵀ` is a unit-diagonal
left quasi-inverse of `A`. -/
lemma isUnitDiagQuasiInverse_transpose [Fintype m] {A : Matrix m n ℝ}
    (hcol : ∀ j : n, ‖A.colEuclidean j‖ = 1) :
    A.IsUnitDiagQuasiInverse Aᵀ := by
  intro i
  have hsq : ‖A.colEuclidean i‖ ^ 2 = 1 := by rw [hcol i]; norm_num
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply] at hsq
  rw [Matrix.mul_apply]
  simp only [RCLike.inner_apply, conj_trivial] at hsq
  simpa [sq] using hsq

/-- The generalized mutual coherence $\tilde{\mu}(A)$ of Chen–Liu–Wang–Yin (2018) and
Liu–Chen–Wang–Yin (2019): the infimum of `(W * A).offDiagMax` over all unit-diagonal left
quasi-inverses `W` of `A`. -/
def generalizedMutualCoherence [Fintype m] (A : Matrix m n ℝ) : ℝ :=
  sInf {c : ℝ | ∃ W : Matrix n m ℝ, A.IsUnitDiagQuasiInverse W ∧ c = (W * A).offDiagMax}

/-- Definitional unfolding of `Matrix.generalizedMutualCoherence`. -/
lemma generalizedMutualCoherence_def [Fintype m] (A : Matrix m n ℝ) :
    A.generalizedMutualCoherence =
      sInf {c : ℝ | ∃ W : Matrix n m ℝ, A.IsUnitDiagQuasiInverse W ∧ c = (W * A).offDiagMax} := rfl

/-- Generalized mutual coherence is nonnegative. -/
lemma generalizedMutualCoherence_nonneg [Fintype m] [Finite n] (A : Matrix m n ℝ) :
    0 ≤ A.generalizedMutualCoherence := by
  by_cases hne : {c : ℝ | ∃ W : Matrix n m ℝ,
      A.IsUnitDiagQuasiInverse W ∧ c = (W * A).offDiagMax}.Nonempty
  · exact le_csInf hne <| by rintro c ⟨W, -, rfl⟩; exact offDiagMax_nonneg (W * A)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [generalizedMutualCoherence_def, hne, Real.sInf_empty]

/-- Upper bound `A.generalizedMutualCoherence ≤ (W * A).offDiagMax` for any unit-diagonal left
quasi-inverse `W`. -/
lemma generalizedMutualCoherence_le_offDiagMax [Fintype m] [Finite n] {A : Matrix m n ℝ}
    {W : Matrix n m ℝ} (hW : A.IsUnitDiagQuasiInverse W) :
    A.generalizedMutualCoherence ≤ (W * A).offDiagMax :=
  csInf_le ⟨0, by rintro c ⟨W', -, rfl⟩; exact offDiagMax_nonneg _⟩ ⟨W, hW, rfl⟩

/-- For any dictionary `A` with unit Euclidean norm columns, `A.generalizedMutualCoherence ≤
A.mutualCoherence` (witnessed by `W = Aᵀ`). -/
theorem generalizedMutualCoherence_le_mutualCoherence [Fintype m] [Finite n] {A : Matrix m n ℝ}
    (hcol : ∀ j : n, ‖A.colEuclidean j‖ = 1) :
    A.generalizedMutualCoherence ≤ A.mutualCoherence :=
  (generalizedMutualCoherence_le_offDiagMax (isUnitDiagQuasiInverse_transpose hcol)).trans
    (offDiagMax_transpose_mul_self_le_mutualCoherence fun j ↦ (hcol j).le)

/-- The set $\mathcal{W}(A)$ of optimal unit-diagonal left quasi-inverses attaining the generalized
mutual coherence $\tilde{\mu}(A)$. -/
def optimalCoherenceWeights [Fintype m] (A : Matrix m n ℝ) : Set (Matrix n m ℝ) :=
  {W : Matrix n m ℝ |
    A.IsUnitDiagQuasiInverse W ∧ (W * A).offDiagMax = A.generalizedMutualCoherence}

/-- Membership characterization for `Matrix.optimalCoherenceWeights`. -/
@[simp, grind =]
lemma mem_optimalCoherenceWeights_iff [Fintype m] (A : Matrix m n ℝ) (W : Matrix n m ℝ) :
    W ∈ A.optimalCoherenceWeights ↔
      A.IsUnitDiagQuasiInverse W ∧ (W * A).offDiagMax = A.generalizedMutualCoherence :=
  Iff.rfl

/-- Every `W ∈ A.optimalCoherenceWeights` has off-diagonal coherence bounded by `A.mutualCoherence`
when `A` has unit-norm columns. -/
theorem offDiagMax_le_mutualCoherence_of_mem_optimalCoherenceWeights [Fintype m] [Finite n]
    {A : Matrix m n ℝ} (hcol : ∀ j : n, ‖A.colEuclidean j‖ = 1)
    {W : Matrix n m ℝ} (hW : W ∈ A.optimalCoherenceWeights) :
    (W * A).offDiagMax ≤ A.mutualCoherence := by
  rw [hW.2]
  exact generalizedMutualCoherence_le_mutualCoherence hcol

end GeneralizedCoherence

/-! ### 3. Nonemptiness of the optimal quasi-inverse set $\mathcal{W}(A)$ -/

section NonemptyOptimalWeights

variable {m n : Type*} [Fintype m]

private def colSpanSubmodule (A : Matrix m n ℝ) : Submodule ℝ (EuclideanSpace ℝ m) :=
  Submodule.span ℝ (Set.range A.colEuclidean)

omit [Fintype m] in
private lemma colEuclidean_mem_colSpanSubmodule (A : Matrix m n ℝ) (j : n) :
    A.colEuclidean j ∈ colSpanSubmodule A :=
  Submodule.subset_span ⟨j, rfl⟩

private def projectRowsToColSpan (A : Matrix m n ℝ) (W : Matrix n m ℝ) : Matrix n m ℝ :=
  Matrix.of fun i r ↦ (colSpanSubmodule A).starProjection (WithLp.toLp 2 (W i)) r

private lemma projectRowsToColSpan_row_mem (A : Matrix m n ℝ) (W : Matrix n m ℝ) (i : n) :
    WithLp.toLp 2 ((projectRowsToColSpan A W) i) ∈ colSpanSubmodule A := by
  have h : WithLp.toLp 2 ((projectRowsToColSpan A W) i) =
      (colSpanSubmodule A).starProjection (WithLp.toLp 2 (W i)) := by ext r; rfl
  rw [h]
  exact Submodule.starProjection_apply_mem _ _

private lemma projectRowsToColSpan_mul (A : Matrix m n ℝ) (W : Matrix n m ℝ) :
    projectRowsToColSpan A W * A = W * A := by
  ext i j
  have hrow : WithLp.toLp 2 ((projectRowsToColSpan A W) i) =
      (colSpanSubmodule A).starProjection (WithLp.toLp 2 (W i)) := by ext r; rfl
  have hinner := Submodule.inner_starProjection_left_eq_right
    (colSpanSubmodule A) (WithLp.toLp 2 (W i)) (A.colEuclidean j)
  rw [← hrow, Submodule.starProjection_eq_self_iff.mpr (colEuclidean_mem_colSpanSubmodule A j)]
    at hinner
  simpa [Matrix.mul_apply, PiLp.inner_apply, colEuclidean_apply, mul_comm] using hinner

private def rowSubspace (A : Matrix m n ℝ) : Submodule ℝ (Matrix n m ℝ) where
  carrier := {W : Matrix n m ℝ | ∀ i : n, WithLp.toLp 2 (W i) ∈ colSpanSubmodule A}
  zero_mem' i := by
    have h0 : WithLp.toLp 2 ((0 : Matrix n m ℝ) i) = 0 := by ext r; rfl
    rw [h0]
    exact (colSpanSubmodule A).zero_mem
  add_mem' {W₁ W₂} h₁ h₂ i := by
    have hadd : WithLp.toLp 2 ((W₁ + W₂) i) =
        WithLp.toLp 2 (W₁ i) + WithLp.toLp 2 (W₂ i) := by ext r; rfl
    rw [hadd]
    exact (colSpanSubmodule A).add_mem (h₁ i) (h₂ i)
  smul_mem' c {W} hW i := by
    have hsmul : WithLp.toLp 2 ((c • W) i) = c • WithLp.toLp 2 (W i) := by ext r; rfl
    rw [hsmul]
    exact (colSpanSubmodule A).smul_mem c (hW i)

private def rightMulByLinear (A : Matrix m n ℝ) : rowSubspace A →ₗ[ℝ] Matrix n n ℝ where
  toFun W := W.val * A
  map_add' W₁ W₂ := Matrix.add_mul W₁.val W₂.val A
  map_smul' c W := Matrix.smul_mul c W.val A

private lemma continuous_offDiagMax [Finite n] : Continuous (offDiagMax : Matrix n n ℝ → ℝ) := by
  classical
  let _ := Fintype.ofFinite n
  let s : Finset (n × n) := Finset.univ.filter fun p : n × n ↦ p.1 ≠ p.2
  let f : Matrix n n ℝ → ℝ := fun M ↦ (insert (0 : ℝ) (s.image fun p : n × n ↦ |M p.1 p.2|)).sup'
    (Finset.insert_nonempty 0 _) id
  have heq : (offDiagMax : Matrix n n ℝ → ℝ) = f := by
    ext M
    have hset : insert (0 : ℝ) {c : ℝ | ∃ i j : n, i ≠ j ∧ c = |M i j|} =
        ((insert (0 : ℝ) (s.image fun p : n × n ↦ |M p.1 p.2|) : Finset ℝ) : Set ℝ) := by
      ext c
      simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_image,
        Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, s]
      constructor
      · rintro (rfl | ⟨i, j, hij, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨(i, j), hij, rfl⟩
      · rintro (rfl | ⟨⟨i, j⟩, hij, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨i, j, hij, rfl⟩
    rw [offDiagMax_def, hset]
    simpa [f] using (Finset.sup'_eq_csSup_image
      (insert (0 : ℝ) (s.image fun p : n × n ↦ |M p.1 p.2|))
      (Finset.insert_nonempty 0 _) id).symm
  rw [heq]
  have hcont_sup : ∀ t : Finset (n × n),
      Continuous fun M : Matrix n n ℝ ↦
        (insert (0 : ℝ) (t.image fun p : n × n ↦ |M p.1 p.2|)).sup'
          (Finset.insert_nonempty 0 _) id := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      simpa using (continuous_const : Continuous fun _ : Matrix n n ℝ ↦ (0 : ℝ))
    | @insert a t' ha ih =>
      have hstep : (fun M : Matrix n n ℝ ↦
          (insert (0 : ℝ) ((insert a t').image fun p : n × n ↦ |M p.1 p.2|)).sup'
            (Finset.insert_nonempty 0 _) id) =
          fun M : Matrix n n ℝ ↦
            max |M a.1 a.2| ((insert (0 : ℝ) (t'.image fun p : n × n ↦ |M p.1 p.2|)).sup'
              (Finset.insert_nonempty 0 _) id) := by
        ext M
        simp only [Finset.image_insert, Finset.insert_comm, id_eq]
        rw [Finset.sup'_insert]
      rw [hstep]
      exact (((continuous_apply a.2).comp (continuous_apply a.1)).abs).max ih
  exact hcont_sup s

/-- Existence of optimal quasi-inverse weights (`Lemma 1` of Chen–Liu–Wang–Yin 2018): if every
column of `A : Matrix m n ℝ` has unit Euclidean norm, then `A.optimalCoherenceWeights` is
nonempty. -/
theorem nonempty_optimalCoherenceWeights [Finite n] {A : Matrix m n ℝ}
    (hcol : ∀ j : n, ‖A.colEuclidean j‖ = 1) :
    A.optimalCoherenceWeights.Nonempty := by
  classical
  let _ := Fintype.ofFinite n
  let Φ : rowSubspace A →ₗ[ℝ] Matrix n n ℝ := rightMulByLinear A
  let C : ℝ := max 1 A.mutualCoherence
  let box : Set (n → n → ℝ) := Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (-C) C
  let K : Set (n → n → ℝ) :=
    Set.range Φ ∩ {M : n → n → ℝ | (∀ i : n, M i i = 1) ∧
      ∀ i j : n, i ≠ j → |M i j| ≤ A.mutualCoherence}
  have hclosed_range : IsClosed (Set.range Φ) := (LinearMap.range Φ).isClosed_of_finiteDimensional
  have hclosed_cond : IsClosed {M : n → n → ℝ | (∀ i : n, M i i = 1) ∧
      ∀ i j : n, i ≠ j → |M i j| ≤ A.mutualCoherence} := by
    have hdiag : IsClosed (⋂ i : n, {M : n → n → ℝ | M i i = 1}) :=
      isClosed_iInter fun i ↦
        isClosed_eq ((continuous_apply i).comp (continuous_apply i)) continuous_const
    have hoff : IsClosed (⋂ (i : n) (j : n) (_ : i ≠ j),
        {M : n → n → ℝ | |M i j| ≤ A.mutualCoherence}) :=
      isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
        isClosed_le ((continuous_apply j).comp (continuous_apply i)).abs continuous_const
    convert hdiag.inter hoff using 1
    ext M
    simp
  have hclosed : IsClosed K := hclosed_range.inter hclosed_cond
  have hsub_box : K ⊆ box := by
    intro M hM i _ j _
    rw [Set.mem_Icc, ← abs_le]
    by_cases hij : i = j
    · subst hij
      rw [hM.2.1 i, abs_one]
      exact le_max_left 1 _
    · exact (hM.2.2 i j hij).trans (le_max_right 1 _)
  have hcompact_box : IsCompact box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcompact : IsCompact K := hcompact_box.of_isClosed_subset hclosed hsub_box
  let W₀ : rowSubspace A := ⟨projectRowsToColSpan A Aᵀ, projectRowsToColSpan_row_mem A Aᵀ⟩
  have hM₀ : Φ W₀ ∈ K := by
    have hmul : Φ W₀ = Aᵀ * A := projectRowsToColSpan_mul A Aᵀ
    refine ⟨⟨W₀, rfl⟩, ?_, ?_⟩
    · intro i
      rw [hmul]
      exact isUnitDiagQuasiInverse_transpose hcol i
    · intro i j hij
      rw [hmul]
      exact (abs_apply_le_offDiagMax (Aᵀ * A) hij).trans
        (offDiagMax_transpose_mul_self_le_mutualCoherence fun k ↦ (hcol k).le)
  obtain ⟨Mstar, hMstarK, hMstar_min⟩ :=
    hcompact.exists_isMinOn ⟨Φ W₀, hM₀⟩ continuous_offDiagMax.continuousOn
  rcases hMstarK with ⟨⟨Wstar, rfl⟩, hdiag_star, hoff_star⟩
  refine ⟨Wstar.val, hdiag_star, le_antisymm ?_
      (generalizedMutualCoherence_le_offDiagMax hdiag_star)⟩
  refine le_csInf ⟨(Aᵀ * A).offDiagMax, ⟨Aᵀ, isUnitDiagQuasiInverse_transpose hcol, rfl⟩⟩ ?_
  rintro c ⟨W, hW, rfl⟩
  by_cases hle : (W * A).offDiagMax ≤ A.mutualCoherence
  · let W' : rowSubspace A := ⟨projectRowsToColSpan A W, projectRowsToColSpan_row_mem A W⟩
    have hmul' : Φ W' = W * A := projectRowsToColSpan_mul A W
    have hW'K : Φ W' ∈ K := by
      refine ⟨⟨W', rfl⟩, ?_, ?_⟩
      · intro i; rw [hmul']; exact hW i
      · intro i j hij; rw [hmul']; exact (abs_apply_le_offDiagMax (W * A) hij).trans hle
    have hmin := hMstar_min hW'K
    dsimp [Φ] at hmin ⊢
    rw [hmul'] at hmin
    exact hmin
  · push Not at hle
    have hstar_le : (Wstar.val * A).offDiagMax ≤ A.mutualCoherence :=
      (offDiagMax_le_iff _ (mutualCoherence_nonneg A)).mpr hoff_star
    exact hstar_le.trans hle.le

end NonemptyOptimalWeights

/-! ### 4. $\ell_1$ contraction bounds for unit-diagonal quasi-inverses -/

section L1CoherenceBounds

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Coordinatewise bound on `|(I - α W A) z i|` when `(W * A) i i = 1` and off-diagonal entries of
`W * A` are bounded in magnitude by `μ`. -/
theorem abs_sub_smul_mulVec_apply_le [DecidableEq n] {A : Matrix m n ℝ} {W : Matrix n m ℝ}
    (hdiag : A.IsUnitDiagQuasiInverse W) {μ : ℝ} (hoff : (W * A).offDiagMax ≤ μ)
    (α : ℝ) (z : n → ℝ) (i : n) :
    |z i - α * ((W * A).mulVec z i)| ≤
      |1 - α| * |z i| + |α| * μ * ∑ j ∈ Finset.univ.erase i, |z j| := by
  have hmul : (W * A).mulVec z i = z i + ∑ j ∈ Finset.univ.erase i, (W * A) i j * z j := by
    rw [mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      hdiag i, one_mul]
  have hsplit : z i - α * ((W * A).mulVec z i) =
      (1 - α) * z i - α * ∑ j ∈ Finset.univ.erase i, (W * A) i j * z j := by
    rw [hmul]; ring
  calc
    |z i - α * ((W * A).mulVec z i)|
      = |(1 - α) * z i - α * ∑ j ∈ Finset.univ.erase i, (W * A) i j * z j| := by rw [hsplit]
    _ ≤ |(1 - α) * z i| + |α * ∑ j ∈ Finset.univ.erase i, (W * A) i j * z j| := abs_sub _ _
    _ = |1 - α| * |z i| + |α| * |∑ j ∈ Finset.univ.erase i, (W * A) i j * z j| := by
        rw [abs_mul, abs_mul]
    _ ≤ |1 - α| * |z i| + |α| * ∑ j ∈ Finset.univ.erase i, |(W * A) i j * z j| := by
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ |1 - α| * |z i| + |α| * ∑ j ∈ Finset.univ.erase i, μ * |z j| := by
        gcongr with j hj
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right
          ((abs_apply_le_offDiagMax (W * A) (Finset.ne_of_mem_erase hj).symm).trans hoff)
          (abs_nonneg _)
    _ = |1 - α| * |z i| + |α| * μ * ∑ j ∈ Finset.univ.erase i, |z j| := by
        rw [← Finset.mul_sum, mul_assoc]

/-- Subset $\ell_1$ contraction bound: for any `S : Finset n`, if `0 ≤ μ`, `(W * A) i i = 1`, and
`(W * A).offDiagMax ≤ μ`, then
`∑ i ∈ S, |z i - α * ((W * A).mulVec z i)| ≤ (|1 - α| + |α| * μ * S.card) * ∑ j, |z j|`. -/
theorem sum_abs_sub_smul_mulVec_le {A : Matrix m n ℝ} {W : Matrix n m ℝ}
    (hdiag : A.IsUnitDiagQuasiInverse W) {μ : ℝ} (hμ : 0 ≤ μ) (hoff : (W * A).offDiagMax ≤ μ)
    (α : ℝ) (z : n → ℝ) (S : Finset n) :
    ∑ i ∈ S, |z i - α * ((W * A).mulVec z i)| ≤
      (|1 - α| + |α| * μ * (S.card : ℝ)) * ∑ j : n, |z j| := by
  classical
  have h1 : ∑ i ∈ S, |z i - α * ((W * A).mulVec z i)| ≤
      ∑ i ∈ S, (|1 - α| * |z i| + |α| * μ * ∑ j ∈ Finset.univ.erase i, |z j|) :=
    Finset.sum_le_sum fun i _ ↦ abs_sub_smul_mulVec_apply_le hdiag hoff α z i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
  have hdiag_sum : ∑ i ∈ S, |z i| ≤ ∑ j : n, |z j| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ abs_nonneg _
  have hoff_sum : ∑ i ∈ S, ∑ j ∈ Finset.univ.erase i, |z j| ≤ (S.card : ℝ) * ∑ j : n, |z j| := by
    calc
      ∑ i ∈ S, ∑ j ∈ Finset.univ.erase i, |z j|
        ≤ ∑ _i ∈ S, ∑ j : n, |z j| :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.erase_subset i Finset.univ) fun _ _ _ ↦ abs_nonneg _
      _ = (S.card : ℝ) * ∑ j : n, |z j| := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcoeff1 : 0 ≤ |1 - α| := abs_nonneg _
  have hcoeff2 : 0 ≤ |α| * μ := mul_nonneg (abs_nonneg _) hμ
  calc
    ∑ i ∈ S, |z i - α * ((W * A).mulVec z i)|
      ≤ |1 - α| * ∑ i ∈ S, |z i| + |α| * μ * ∑ i ∈ S, ∑ j ∈ Finset.univ.erase i, |z j| := h1
    _ ≤ |1 - α| * ∑ j : n, |z j| + |α| * μ * ((S.card : ℝ) * ∑ j : n, |z j|) :=
        add_le_add (mul_le_mul_of_nonneg_left hdiag_sum hcoeff1)
          (mul_le_mul_of_nonneg_left hoff_sum hcoeff2)
    _ = (|1 - α| + |α| * μ * (S.card : ℝ)) * ∑ j : n, |z j| := by ring

end L1CoherenceBounds

end Matrix
