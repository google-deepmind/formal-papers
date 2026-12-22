/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.InformationTheory.KullbackLeibler.ExtendedDiscrete
public import TauCeti.Data.Matrix.Scaling.Basic

import PaperLib.Combinatorics.Network.BipartiteCoupling
import TauCeti.Data.Matrix.Scaling.Support

/-!
# Nonnegative Matrix Relative Entropy and Rothblum–Schneider Scalability

This module develops extended matrix relative entropy in `WithTop ℝ`, support cones, compact convex
row and column marginal slices, support-generalized Pythagorean identities, uniqueness of exact
scalings and entropic `I`-projections, and the Rothblum–Schneider characterizations of approximate
and exact positive diagonal scalability for nonnegative matrices with arbitrary zero patterns under
standard Lean axioms.

## Main declarations

* `Matrix.extRelEntropy`, `Matrix.supportCone`, `Matrix.rowMarginSlice`, `Matrix.colMarginSlice`,
  `Matrix.exists_extRelEntropy_minOn_prod`: extended matrix relative entropy, support cones,
  compact convex marginal slices, and joint KL minimizer existence.
* `Matrix.IsDiagonalScaling.relEntropy_sub_relEntropy_eq_sum_log`,
  `Matrix.IsDiagonalScaling.relEntropy_sub_relEntropy_of_hasMarginals`,
  `Matrix.IsDiagonalScaling.relEntropy_eq_relEntropy_add_of_support`,
  `Matrix.IsDiagonalScaling.eq_of_hasMarginals_of_nonneg`,
  `Matrix.exists_unique_relEntropy_minOn_inter`: support-generalized Pythagorean identity,
  uniqueness of nonnegative diagonal scalings, and uniqueness of the entropic projection.
* `Matrix.ApproxScalable`, `Matrix.approxScalable_iff_nonempty_inter`,
  `Matrix.approxScalable_iff_exists_hasMarginals`,
  `Matrix.approxScalable_iff_rothblumSchneider`,
  `Matrix.exists_sinkhorn_scaling_iff_exists_mem_inter_support_eq`,
  `Matrix.exists_sinkhorn_scaling_iff_rothblumSchneider`,
  `Matrix.exists_sinkhorn_scaling_iff_approxScalable_and_forall_eq`,
  `Matrix.exists_nontrivial_approxScalable_not_exact_and_not_approxScalable`:
  Rothblum–Schneider criteria for approximate and exact positive diagonal scaling of nonnegative
  kernels, together with nontrivial `Fin 2` separation witnesses.

## References

* Koyo Hayashi, Hiroshi Hirai, Keiya Sakabe, *Finding Hall Blockers by Matrix Scaling*,
  arXiv:2204.07425 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Topology

namespace Matrix

/-! ### Extended matrix relative entropy -/

section ExtRelEntropy

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Extended relative entropy `D(P ‖ Q)` of matrices in `WithTop ℝ`, defined as
`InformationTheory.klDivWithTop` on the product index `ι × κ`. -/
noncomputable def extRelEntropy (P Q : Matrix ι κ ℝ) : WithTop ℝ :=
  InformationTheory.klDivWithTop (fun ij : ι × κ ↦ P ij.1 ij.2) (fun ij : ι × κ ↦ Q ij.1 ij.2)

/-- Definitional unfolding of `Matrix.extRelEntropy`. -/
theorem extRelEntropy_def (P Q : Matrix ι κ ℝ) :
    extRelEntropy P Q =
      InformationTheory.klDivWithTop (fun ij : ι × κ ↦ P ij.1 ij.2)
        (fun ij : ι × κ ↦ Q ij.1 ij.2) := rfl

@[simp, grind =] theorem extRelEntropy_eq_top_iff (P Q : Matrix ι κ ℝ) :
    extRelEntropy P Q = ⊤ ↔ ∃ i j, P i j ≠ 0 ∧ Q i j = 0 := by
  rw [extRelEntropy_def, InformationTheory.klDivWithTop_eq_top_iff, Prod.exists]

/-- `extRelEntropy P Q` is finite (`≠ ⊤`) if and only if `P` vanishes wherever `Q` vanishes. -/
theorem extRelEntropy_ne_top_iff (P Q : Matrix ι κ ℝ) :
    extRelEntropy P Q ≠ ⊤ ↔ ∀ i j, Q i j = 0 → P i j = 0 := by
  rw [extRelEntropy_def, InformationTheory.klDivWithTop_ne_top_iff, Prod.forall]

/-- When `P` vanishes wherever `Q` does, `extRelEntropy P Q` equals `↑(relEntropy P Q)`. -/
theorem extRelEntropy_eq_relEntropy {P Q : Matrix ι κ ℝ}
    (h : ∀ i j, Q i j = 0 → P i j = 0) :
    extRelEntropy P Q = ↑(relEntropy P Q) := by
  rw [extRelEntropy_def, InformationTheory.klDivWithTop_eq_coe_sum_sub
    (p := fun ij : ι × κ ↦ P ij.1 ij.2) (q := fun ij : ι × κ ↦ Q ij.1 ij.2)
    (fun ij ↦ h ij.1 ij.2), Fintype.sum_prod_type, relEntropy_def]

@[simp] theorem extRelEntropy_self (P : Matrix ι κ ℝ) : extRelEntropy P P = 0 := by
  rw [extRelEntropy_def, InformationTheory.klDivWithTop_self]

@[simp] theorem extRelEntropy_zero_left (Q : Matrix ι κ ℝ) : extRelEntropy 0 Q = 0 := by
  rw [extRelEntropy_def]; exact InformationTheory.klDivWithTop_zero_left _

/-- Extended Gibbs' inequality for nonnegative matrices of equal total mass. -/
theorem extRelEntropy_nonneg_of_sum_eq {P Q : Matrix ι κ ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (hQ : ∀ i j, 0 ≤ Q i j)
    (hsum : ∑ i, ∑ j, P i j = ∑ i, ∑ j, Q i j) :
    0 ≤ extRelEntropy P Q := by
  rw [extRelEntropy_def]
  refine InformationTheory.klDivWithTop_nonneg_of_sum_le
    (fun ij ↦ hP ij.1 ij.2) (fun ij ↦ hQ ij.1 ij.2) ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, hsum]

/-- Zero characterization of `extRelEntropy` for nonnegative matrices of equal total mass. -/
theorem extRelEntropy_eq_zero_iff {P Q : Matrix ι κ ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (hQ : ∀ i j, 0 ≤ Q i j)
    (hsum : ∑ i, ∑ j, P i j = ∑ i, ∑ j, Q i j) :
    extRelEntropy P Q = 0 ↔ P = Q := by
  rw [extRelEntropy_def, InformationTheory.klDivWithTop_eq_zero_iff
    (p := fun ij : ι × κ ↦ P ij.1 ij.2) (q := fun ij : ι × κ ↦ Q ij.1 ij.2)
    (fun ij ↦ hP ij.1 ij.2) (fun ij ↦ hQ ij.1 ij.2)
    (by rw [Fintype.sum_prod_type, Fintype.sum_prod_type, hsum])]
  exact ⟨fun h ↦ ext fun i j ↦ congrFun h (i, j), fun h ↦ h ▸ rfl⟩

/-- Row-sum contraction: `klDivWithTop` between row sums is bounded by `extRelEntropy` for
nonnegative matrices. -/
theorem klDivWithTop_rowSum_le_extRelEntropy {P Q : Matrix ι κ ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (hQ : ∀ i j, 0 ≤ Q i j) :
    InformationTheory.klDivWithTop (fun i ↦ ∑ j, P i j) (fun i ↦ ∑ j, Q i j) ≤
      extRelEntropy P Q := by
  classical
  have hrow : ∀ M : Matrix ι κ ℝ,
      (fun i ↦ ∑ j, M i j) = fun i ↦ ∑ ij : ι × κ with ij.1 = i, M ij.1 ij.2 := fun M ↦
    funext fun i ↦ (Finset.sum_nbij (fun ij ↦ ij.2) (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb h ↦ Prod.ext ((Finset.mem_filter.1 ha).2.trans
        (Finset.mem_filter.1 hb).2.symm) h)
      (fun j _ ↦ ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      fun a ha ↦ by rw [(Finset.mem_filter.1 ha).2]).symm
  rw [hrow P, hrow Q, extRelEntropy_def]
  exact InformationTheory.klDivWithTop_fiberSum_le Prod.fst
    (fun ij ↦ hP ij.1 ij.2) (fun ij ↦ hQ ij.1 ij.2)

/-- Column-sum contraction: `klDivWithTop` between column sums is bounded by `extRelEntropy` for
nonnegative matrices. -/
theorem klDivWithTop_colSum_le_extRelEntropy {P Q : Matrix ι κ ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (hQ : ∀ i j, 0 ≤ Q i j) :
    InformationTheory.klDivWithTop (fun j ↦ ∑ i, P i j) (fun j ↦ ∑ i, Q i j) ≤
      extRelEntropy P Q := by
  classical
  have hcol : ∀ M : Matrix ι κ ℝ,
      (fun j ↦ ∑ i, M i j) = fun j ↦ ∑ ij : ι × κ with ij.2 = j, M ij.1 ij.2 := fun M ↦
    funext fun j ↦ (Finset.sum_nbij (fun ij ↦ ij.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb h ↦ Prod.ext h ((Finset.mem_filter.1 ha).2.trans
        (Finset.mem_filter.1 hb).2.symm))
      (fun i _ ↦ ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      fun a ha ↦ by rw [(Finset.mem_filter.1 ha).2]).symm
  rw [hcol P, hcol Q, extRelEntropy_def]
  exact InformationTheory.klDivWithTop_fiberSum_le Prod.snd
    (fun ij ↦ hP ij.1 ij.2) (fun ij ↦ hQ ij.1 ij.2)

/-- Joint lower semicontinuity of `extRelEntropy` on pairs of nonnegative matrices. -/
theorem lowerSemicontinuousOn_extRelEntropy :
    LowerSemicontinuousOn (fun PQ : Matrix ι κ ℝ × Matrix ι κ ℝ ↦ extRelEntropy PQ.1 PQ.2)
      {PQ | (∀ i j, 0 ≤ PQ.1 i j) ∧ ∀ i j, 0 ≤ PQ.2 i j} :=
  InformationTheory.lowerSemicontinuousOn_klDivWithTop.comp
    (by fun_prop : Continuous fun PQ : Matrix ι κ ℝ × Matrix ι κ ℝ ↦
      (fun ij : ι × κ ↦ PQ.1 ij.1 ij.2, fun ij : ι × κ ↦ PQ.2 ij.1 ij.2)).continuousOn
    fun _ hPQ ↦ ⟨fun ij ↦ hPQ.1 ij.1 ij.2, fun ij ↦ hPQ.2 ij.1 ij.2⟩
end ExtRelEntropy

/-! ### Support cone and row/column marginal slices -/

section SupportCone

variable {ι κ : Type*}

/-- Nonnegative matrices whose support is contained in that of `K` (`K i j = 0 → M i j = 0`). -/
def supportCone (K : Matrix ι κ ℝ) : Set (Matrix ι κ ℝ) :=
  {M | (∀ i j, 0 ≤ M i j) ∧ ∀ i j, K i j = 0 → M i j = 0}

/-- Definitional unfolding of `Matrix.supportCone`. -/
theorem supportCone_def (K : Matrix ι κ ℝ) :
    supportCone K = {M | (∀ i j, 0 ≤ M i j) ∧ ∀ i j, K i j = 0 → M i j = 0} := rfl

@[simp, grind =] theorem mem_supportCone_iff {K M : Matrix ι κ ℝ} :
    M ∈ supportCone K ↔ (∀ i j, 0 ≤ M i j) ∧ ∀ i j, K i j = 0 → M i j = 0 := Iff.rfl

/-- `supportCone K` is a convex cone in `Matrix ι κ ℝ`. -/
theorem convex_supportCone (K : Matrix ι κ ℝ) : Convex ℝ (supportCone K) := by
  rintro M ⟨hM0, hMK⟩ N ⟨hN0, hNK⟩ s t hs ht _
  exact ⟨fun i j ↦ add_nonneg (mul_nonneg hs (hM0 i j)) (mul_nonneg ht (hN0 i j)),
    fun i j hK ↦ by simp [hMK i j hK, hNK i j hK]⟩

/-- `supportCone K` is closed in `Matrix ι κ ℝ`. -/
theorem isClosed_supportCone (K : Matrix ι κ ℝ) : IsClosed (supportCone K) := by
  have h1 : IsClosed {M : Matrix ι κ ℝ | ∀ i j, 0 ≤ M i j} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_le continuous_const (by fun_prop)
  have h2 : IsClosed {M : Matrix ι κ ℝ | ∀ i j, K i j = 0 → M i j = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_eq (by fun_prop) continuous_const
  exact h1.inter h2
end SupportCone

section RowMarginSlice

variable {ι κ : Type*} [Fintype κ]

/-- Slice of `supportCone K` with prescribed row sums `a`. -/
def rowMarginSlice (K : Matrix ι κ ℝ) (a : ι → ℝ) : Set (Matrix ι κ ℝ) :=
  {M ∈ supportCone K | ∀ i, ∑ j, M i j = a i}

/-- Definitional unfolding of `Matrix.rowMarginSlice`. -/
theorem rowMarginSlice_def (K : Matrix ι κ ℝ) (a : ι → ℝ) :
    rowMarginSlice K a = {M ∈ supportCone K | ∀ i, ∑ j, M i j = a i} := rfl

@[simp, grind =] theorem mem_rowMarginSlice_iff {K M : Matrix ι κ ℝ} {a : ι → ℝ} :
    M ∈ rowMarginSlice K a ↔ M ∈ supportCone K ∧ ∀ i, ∑ j, M i j = a i := Iff.rfl

/-- `rowMarginSlice K a` is convex. -/
theorem convex_rowMarginSlice (K : Matrix ι κ ℝ) (a : ι → ℝ) : Convex ℝ (rowMarginSlice K a) := by
  rintro M ⟨hM, hMa⟩ N ⟨hN, hNa⟩ s t hs ht hst
  refine ⟨convex_supportCone K hM hN hs ht hst, fun i ↦ ?_⟩
  simp_rw [show ∀ j, (s • M + t • N) i j = s * M i j + t * N i j from fun j ↦ by simp [smul_eq_mul],
    Finset.sum_add_distrib, ← Finset.mul_sum, hMa i, hNa i]
  linear_combination (a i) * hst

/-- `rowMarginSlice K a` is compact. -/
theorem isCompact_rowMarginSlice (K : Matrix ι κ ℝ) (a : ι → ℝ) :
    IsCompact (rowMarginSlice K a) := by
  have hrow : IsClosed {M : Matrix ι κ ℝ | ∀ i, ∑ j, M i j = a i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_eq (by fun_prop) continuous_const
  have hbox : IsCompact {M : Matrix ι κ ℝ | ∀ i j, M i j ∈ Set.Icc 0 (a i)} :=
    isCompact_pi_infinite (X := fun _ : ι ↦ κ → ℝ) fun _ ↦
      isCompact_pi_infinite fun _ ↦ isCompact_Icc
  refine IsCompact.of_isClosed_subset hbox ((isClosed_supportCone K).inter hrow)
    fun M ⟨⟨hM0, _⟩, hMa⟩ i j ↦ ⟨hM0 i j, ?_⟩
  rw [← hMa i]; exact Finset.single_le_sum (fun j' _ ↦ hM0 i j') (Finset.mem_univ j)
end RowMarginSlice

section ColMarginSlice

variable {ι κ : Type*} [Fintype ι]

/-- Slice of `supportCone K` with prescribed column sums `b`. -/
def colMarginSlice (K : Matrix ι κ ℝ) (b : κ → ℝ) : Set (Matrix ι κ ℝ) :=
  {N ∈ supportCone K | ∀ j, ∑ i, N i j = b j}

/-- Definitional unfolding of `Matrix.colMarginSlice`. -/
theorem colMarginSlice_def (K : Matrix ι κ ℝ) (b : κ → ℝ) :
    colMarginSlice K b = {N ∈ supportCone K | ∀ j, ∑ i, N i j = b j} := rfl

@[simp, grind =] theorem mem_colMarginSlice_iff {K N : Matrix ι κ ℝ} {b : κ → ℝ} :
    N ∈ colMarginSlice K b ↔ N ∈ supportCone K ∧ ∀ j, ∑ i, N i j = b j := Iff.rfl

/-- `colMarginSlice K b` is convex. -/
theorem convex_colMarginSlice (K : Matrix ι κ ℝ) (b : κ → ℝ) : Convex ℝ (colMarginSlice K b) := by
  rintro M ⟨hM, hMb⟩ N ⟨hN, hNb⟩ s t hs ht hst
  refine ⟨convex_supportCone K hM hN hs ht hst, fun j ↦ ?_⟩
  simp_rw [show ∀ i, (s • M + t • N) i j = s * M i j + t * N i j from fun i ↦ by simp [smul_eq_mul],
    Finset.sum_add_distrib, ← Finset.mul_sum, hMb j, hNb j]
  linear_combination (b j) * hst

/-- `colMarginSlice K b` is compact. -/
theorem isCompact_colMarginSlice (K : Matrix ι κ ℝ) (b : κ → ℝ) :
    IsCompact (colMarginSlice K b) := by
  have hcol : IsClosed {N : Matrix ι κ ℝ | ∀ j, ∑ i, N i j = b j} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j ↦ isClosed_eq (by fun_prop) continuous_const
  have hbox : IsCompact {N : Matrix ι κ ℝ | ∀ i j, N i j ∈ Set.Icc 0 (b j)} :=
    isCompact_pi_infinite (X := fun _ : ι ↦ κ → ℝ) fun _ ↦
      isCompact_pi_infinite fun _ ↦ isCompact_Icc
  refine IsCompact.of_isClosed_subset hbox ((isClosed_supportCone K).inter hcol)
    fun N ⟨⟨hN0, _⟩, hNb⟩ i j ↦ ⟨hN0 i j, ?_⟩
  rw [← hNb j]; exact Finset.single_le_sum (fun i' _ ↦ hN0 i' j) (Finset.mem_univ i)
end ColMarginSlice

section JointSlicesAndPythagorean

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A matrix lies in `rowMarginSlice K a ∩ colMarginSlice K b` if and only if it belongs to
`supportCone K` and has marginals `a` and `b`. -/
theorem mem_rowMarginSlice_inter_colMarginSlice_iff {K M : Matrix ι κ ℝ}
    {a : ι → ℝ} {b : κ → ℝ} :
    M ∈ rowMarginSlice K a ∩ colMarginSlice K b ↔ M ∈ supportCone K ∧ HasMarginals M a b := by
  rw [Set.mem_inter_iff, mem_rowMarginSlice_iff, mem_colMarginSlice_iff, hasMarginals_def]; tauto

/-- Strict convexity of `P ↦ relEntropy P K` on `supportCone K`. -/
theorem strictConvexOn_relEntropy_left (K : Matrix ι κ ℝ) :
    StrictConvexOn ℝ (supportCone K) (fun P ↦ relEntropy P K) := by
  have hsc := InformationTheory.strictConvexOn_discreteKLDiv_left (fun ij : ι × κ ↦ K ij.1 ij.2)
  refine ⟨convex_supportCone K, fun P₁ hP₁ P₂ hP₂ hne a b ha hb hab ↦ ?_⟩
  have hne' : (fun ij : ι × κ ↦ P₁ ij.1 ij.2) ≠ (fun ij : ι × κ ↦ P₂ ij.1 ij.2) := fun heq ↦
    hne (ext fun i j ↦ congrFun heq (i, j))
  have hlt := hsc.2 ⟨fun ij ↦ hP₁.1 ij.1 ij.2, fun ij ↦ hP₁.2 ij.1 ij.2⟩
    ⟨fun ij ↦ hP₂.1 ij.1 ij.2, fun ij ↦ hP₂.2 ij.1 ij.2⟩ hne' ha hb hab
  have hrel : ∀ M : Matrix ι κ ℝ, (∀ i j, K i j = 0 → M i j = 0) →
      InformationTheory.discreteKLDiv (fun ij : ι × κ ↦ M ij.1 ij.2)
        (fun ij : ι × κ ↦ K ij.1 ij.2) = relEntropy M K := fun M hM ↦ by
    rw [InformationTheory.discreteKLDiv_eq_sum_sub
      (p := fun ij : ι × κ ↦ M ij.1 ij.2) (q := fun ij : ι × κ ↦ K ij.1 ij.2)
      (fun ij ↦ hM ij.1 ij.2), Fintype.sum_prod_type, relEntropy_def]
  have hcomb := (convex_supportCone K hP₁ hP₂ ha.le hb.le hab).2
  have heq_comb : (a • (fun ij : ι × κ ↦ P₁ ij.1 ij.2) + b • fun ij : ι × κ ↦ P₂ ij.1 ij.2) =
      fun ij : ι × κ ↦ (a • P₁ + b • P₂) ij.1 ij.2 := rfl
  dsimp only at hlt ⊢; rw [heq_comb, hrel _ hcomb, hrel _ hP₁.2, hrel _ hP₂.2] at hlt; exact hlt

/-- Whenever `rowMarginSlice K a` and `colMarginSlice K b` are nonempty, `extRelEntropy` attains
its minimum on `rowMarginSlice K a ×ˢ colMarginSlice K b`. -/
theorem exists_extRelEntropy_minOn_prod {K : Matrix ι κ ℝ} {a : ι → ℝ} {b : κ → ℝ}
    (ha : (rowMarginSlice K a).Nonempty) (hb : (colMarginSlice K b).Nonempty) :
    ∃ MN ∈ rowMarginSlice K a ×ˢ colMarginSlice K b,
      IsMinOn (fun PQ : Matrix ι κ ℝ × Matrix ι κ ℝ ↦ extRelEntropy PQ.1 PQ.2)
        (rowMarginSlice K a ×ˢ colMarginSlice K b) MN :=
  LowerSemicontinuousOn.exists_isMinOn (ha.prod hb)
    ((isCompact_rowMarginSlice K a).prod (isCompact_colMarginSlice K b))
    (lowerSemicontinuousOn_extRelEntropy.mono fun _ hPQ ↦ ⟨hPQ.1.1.1, hPQ.2.1.1⟩)

private lemma IsDiagonalScaling.relEntropy_eq_relEntropy_add_sum_of_support
    {R K Q : Matrix ι κ ℝ} {u : ι → ℝ} {v : κ → ℝ}
    (hR : IsDiagonalScaling R K u v) (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    (hQK : ∀ i j, K i j = 0 → Q i j = 0) :
    relEntropy Q K =
      relEntropy Q R + ∑ i, ∑ j, Q i j * (Real.log (u i) + Real.log (v j)) := by
  rw [isDiagonalScaling_def] at hR
  simp only [relEntropy_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hK : K i j = 0
  · simp [hQK i j hK, hK]
  · rw [hR i j, Real.log_mul (mul_ne_zero (hu i).ne' hK) (hv j).ne', Real.log_mul (hu i).ne' hK]
    ring

/-- Exact log-scaling difference formula: if `R = diag(u) K diag(v)` is a positive diagonal
scaling of `K` with `P ∈ supportCone K` and `HasMarginals P a b`, then
`relEntropy P K - relEntropy P R = ∑ i, a i * Real.log (u i) + ∑ j, b j * Real.log (v j)`. -/
theorem IsDiagonalScaling.relEntropy_sub_relEntropy_eq_sum_log
    {R K P : Matrix ι κ ℝ} {u : ι → ℝ} {v : κ → ℝ} {a : ι → ℝ} {b : κ → ℝ}
    (hR : IsDiagonalScaling R K u v) (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    (hP : P ∈ supportCone K) (hPm : HasMarginals P a b) :
    relEntropy P K - relEntropy P R =
      ∑ i, a i * Real.log (u i) + ∑ j, b j * Real.log (v j) := by
  have e := hR.relEntropy_eq_relEntropy_add_sum_of_support hu hv hP.2
  rw [hPm.sum_sum_mul_add] at e; linarith

/-- Support-generalized relative-entropy difference identity: against any positive diagonal
scaling `R` of `K`, two matrices in `supportCone K` with identical marginals have the same
relative-entropy difference against `R` as against `K`. -/
theorem IsDiagonalScaling.relEntropy_sub_relEntropy_of_hasMarginals
    {R K P P' : Matrix ι κ ℝ} {u : ι → ℝ} {v : κ → ℝ} {a : ι → ℝ} {b : κ → ℝ}
    (hR : IsDiagonalScaling R K u v) (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    (hP : P ∈ supportCone K) (hP' : P' ∈ supportCone K)
    (hPm : HasMarginals P a b) (hP'm : HasMarginals P' a b) :
    relEntropy P R - relEntropy P' R = relEntropy P K - relEntropy P' K := by
  have e1 := hR.relEntropy_eq_relEntropy_add_sum_of_support hu hv hP.2
  have e2 := hR.relEntropy_eq_relEntropy_add_sum_of_support hu hv hP'.2
  rw [hPm.sum_sum_mul_add] at e1; rw [hP'm.sum_sum_mul_add] at e2; linarith

/-- Support-generalized Pythagorean identity: if `P` is a positive diagonal scaling of `K` with
marginals `a` and `b`, then `relEntropy Q K = relEntropy Q P + relEntropy P K` for every
`Q ∈ rowMarginSlice K a ∩ colMarginSlice K b`. -/
theorem IsDiagonalScaling.relEntropy_eq_relEntropy_add_of_support
    {P K Q : Matrix ι κ ℝ} {u : ι → ℝ} {v : κ → ℝ} {a : ι → ℝ} {b : κ → ℝ}
    (hP : IsDiagonalScaling P K u v) (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    (hPm : HasMarginals P a b) (hQ : Q ∈ rowMarginSlice K a ∩ colMarginSlice K b) :
    relEntropy Q K = relEntropy Q P + relEntropy P K := by
  obtain ⟨hQcone, hQm⟩ := mem_rowMarginSlice_inter_colMarginSlice_iff.1 hQ
  have hPK : ∀ i j, K i j = 0 → P i j = 0 := fun i j hK ↦ by
    rw [(isDiagonalScaling_def _ _ _ _).1 hP i j, hK, mul_zero, zero_mul]
  have eQ := hP.relEntropy_eq_relEntropy_add_sum_of_support hu hv hQcone.2
  have eP := hP.relEntropy_eq_relEntropy_add_sum_of_support hu hv hPK
  rw [relEntropy_self, zero_add, hPm.sum_sum_mul_add] at eP
  rw [hQm.sum_sum_mul_add, ← eP] at eQ; exact eQ

/-- **Uniqueness of nonnegative positive-factor diagonal scalings.** Two positive-factor diagonal
scalings of a nonnegative matrix `K` having the same row and column sums are equal. -/
theorem IsDiagonalScaling.eq_of_hasMarginals_of_nonneg
    {P P' K : Matrix ι κ ℝ} {u u' : ι → ℝ} {v v' : κ → ℝ} {a : ι → ℝ} {b : κ → ℝ}
    (h : IsDiagonalScaling P K u v) (h' : IsDiagonalScaling P' K u' v')
    (hK : ∀ i j, 0 ≤ K i j) (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    (hu' : ∀ i, 0 < u' i) (hv' : ∀ j, 0 < v' j)
    (hP : HasMarginals P a b) (hP' : HasMarginals P' a b) : P = P' := by
  have hP0 : ∀ i j, 0 ≤ P i j := fun i j ↦ by
    rw [(isDiagonalScaling_def _ _ _ _).1 h i j]
    exact mul_nonneg (mul_nonneg (hu i).le (hK i j)) (hv j).le
  have hP'0 : ∀ i j, 0 ≤ P' i j := fun i j ↦ by
    rw [(isDiagonalScaling_def _ _ _ _).1 h' i j]
    exact mul_nonneg (mul_nonneg (hu' i).le (hK i j)) (hv' j).le
  have hPK : ∀ i j, P i j = 0 ↔ K i j = 0 := fun i j ↦ by
    rw [(isDiagonalScaling_def _ _ _ _).1 h i j]; simp [(hu i).ne', (hv j).ne']
  have hP'K : ∀ i j, P' i j = 0 ↔ K i j = 0 := fun i j ↦ by
    rw [(isDiagonalScaling_def _ _ _ _).1 h' i j]; simp [(hu' i).ne', (hv' j).ne']
  have e1 := h.relEntropy_eq_relEntropy_add_of_support hu hv hP
    (mem_rowMarginSlice_inter_colMarginSlice_iff.2 ⟨⟨hP'0, fun i j hk ↦ (hP'K i j).2 hk⟩, hP'⟩)
  have e2 := h'.relEntropy_eq_relEntropy_add_of_support hu' hv' hP'
    (mem_rowMarginSlice_inter_colMarginSlice_iff.2 ⟨⟨hP0, fun i j hk ↦ (hPK i j).2 hk⟩, hP⟩)
  have hmass : ∑ i, ∑ j, P' i j = ∑ i, ∑ j, P i j := by rw [hP'.sum_sum_eq, hP.sum_sum_eq]
  have n1 := relEntropy_nonneg_of_nonneg hP'0 hP0 (fun i j hp ↦ (hP'K i j).2 ((hPK i j).1 hp)) hmass
  have n2 := relEntropy_nonneg_of_nonneg hP0 hP'0
    (fun i j hp' ↦ (hPK i j).2 ((hP'K i j).1 hp')) hmass.symm
  have hext0 : extRelEntropy P' P = 0 := by
    rw [extRelEntropy_eq_relEntropy (fun i j hp ↦ (hP'K i j).2 ((hPK i j).1 hp)),
      show relEntropy P' P = 0 by linarith, WithTop.coe_zero]
  exact ((extRelEntropy_eq_zero_iff hP'0 hP0 hmass).1 hext0).symm

/-- Whenever `rowMarginSlice K a ∩ colMarginSlice K b` is nonempty, there is a unique matrix in
`rowMarginSlice K a ∩ colMarginSlice K b` minimizing `relEntropy · K`. -/
theorem exists_unique_relEntropy_minOn_inter {K : Matrix ι κ ℝ} {a : ι → ℝ} {b : κ → ℝ}
    (hne : (rowMarginSlice K a ∩ colMarginSlice K b).Nonempty) :
    ∃! P : Matrix ι κ ℝ, P ∈ rowMarginSlice K a ∩ colMarginSlice K b ∧
      ∀ Q ∈ rowMarginSlice K a ∩ colMarginSlice K b, relEntropy P K ≤ relEntropy Q K := by
  obtain ⟨Q₀, ⟨hQ₀0, hQ₀K⟩, hQ₀m⟩ :=
    (exists_congr fun _ ↦ mem_rowMarginSlice_inter_colMarginSlice_iff).1 hne
  obtain ⟨P, hP0, hPm, hPK, hmin⟩ :=
    exists_relEntropy_minOn_support K a b ⟨Q₀, hQ₀0, hQ₀m, hQ₀K⟩
  have hP_mem := mem_rowMarginSlice_inter_colMarginSlice_iff.2 ⟨⟨hP0, hPK⟩, hPm⟩
  refine ⟨P, ⟨hP_mem, fun Q hQ ↦ ?_⟩, fun P' ⟨hP'_mem, hP'_min⟩ ↦ by_contra fun hne' ↦ ?_⟩
  · obtain ⟨⟨hQ0, hQK⟩, hQm⟩ := mem_rowMarginSlice_inter_colMarginSlice_iff.1 hQ
    exact hmin Q hQ0 hQm hQK
  · have hmid_mem := ((convex_rowMarginSlice K a).inter (convex_colMarginSlice K b))
      hP'_mem hP_mem (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hstrict := (strictConvexOn_relEntropy_left K).2 hP'_mem.1.1 hP_mem.1.1 hne'
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    dsimp only [smul_eq_mul] at hstrict
    obtain ⟨⟨hP'0, hP'K⟩, hP'm⟩ := mem_rowMarginSlice_inter_colMarginSlice_iff.1 hP'_mem
    linarith [hP'_min _ hmid_mem, hP'_min P hP_mem, hmin P' hP'0 hP'm hP'K]
end JointSlicesAndPythagorean

/-! ### Approximate and exact scalability (Rothblum–Schneider) -/

section RothblumSchneider

private lemma hall_closed_iff_zero_block {ι κ : Type*} [Fintype κ]
    (K : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    (∀ (A : Finset ι) (B : Finset κ), (∀ i ∈ A, ∀ j, K i j ≠ 0 → j ∈ B) →
      ∑ i ∈ A, a i ≤ ∑ j ∈ B, b j) ↔
      ∀ (X : Finset ι) (Y : Finset κ), (∀ i ∈ X, ∀ j ∈ Y, K i j = 0) →
        ∑ i ∈ X, a i + ∑ j ∈ Y, b j ≤ ∑ j, b j := by
  classical
  refine ⟨fun hhall X Y hXY ↦ ?_, fun hzero A B hAB ↦ ?_⟩
  · have hle := hhall X Yᶜ fun i hi j hK ↦ Finset.mem_compl.2 fun hj ↦ hK (hXY i hi j hj)
    have hcompl := Finset.sum_compl_add_sum Y b; linarith
  · have hle := hzero A Bᶜ fun i hi j hj ↦
      by_contra fun hK ↦ (Finset.mem_compl.1 hj) (hAB i hi j hK)
    have hcompl := Finset.sum_compl_add_sum B b; linarith

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A matrix `K` is *approximately `(a, b)`-scalable* if for every `ε > 0` there exist strictly
positive row and column factors `u > 0` and `v > 0` whose scaled row and column sums lie within
`ε` of `a` and `b` in each coordinate. -/
def ApproxScalable (K : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) : Prop :=
  ∀ ε > 0, ∃ (u : ι → ℝ) (v : κ → ℝ), (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧
    (∀ i, |(∑ j, u i * K i j * v j) - a i| < ε) ∧
    ∀ j, |(∑ i, u i * K i j * v j) - b j| < ε

/-- Definitional unfolding of `Matrix.ApproxScalable`. -/
theorem approxScalable_def (K : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    ApproxScalable K a b =
      (∀ ε > 0, ∃ (u : ι → ℝ) (v : κ → ℝ), (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧
        (∀ i, |(∑ j, u i * K i j * v j) - a i| < ε) ∧
        ∀ j, |(∑ i, u i * K i j * v j) - b j| < ε) := rfl

@[simp, grind =] theorem approxScalable_iff (K : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ) :
    ApproxScalable K a b ↔
      ∀ ε > 0, ∃ (u : ι → ℝ) (v : κ → ℝ), (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧
        (∀ i, |(∑ j, u i * K i j * v j) - a i| < ε) ∧
        ∀ j, |(∑ i, u i * K i j * v j) - b j| < ε := Iff.rfl

/-- Approximate scalability of a nonnegative matrix forces nonnegative target row sums. -/
theorem ApproxScalable.nonneg_left {K : Matrix ι κ ℝ} {a : ι → ℝ} {b : κ → ℝ}
    (h : ApproxScalable K a b) (hK : ∀ i j, 0 ≤ K i j) (i : ι) : 0 ≤ a i := by
  by_contra! hai
  obtain ⟨u, v, hu, hv, hrow, _⟩ := h (-a i) (neg_pos.2 hai)
  have hsum0 : 0 ≤ ∑ j, u i * K i j * v j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (hu i).le (hK i j)) (hv j).le
  linarith [(abs_lt.1 (hrow i)).2]

/-- Approximate scalability of a nonnegative matrix forces nonnegative target column sums. -/
theorem ApproxScalable.nonneg_right {K : Matrix ι κ ℝ} {a : ι → ℝ} {b : κ → ℝ}
    (h : ApproxScalable K a b) (hK : ∀ i j, 0 ≤ K i j) (j : κ) : 0 ≤ b j := by
  by_contra! hbj
  obtain ⟨u, v, hu, hv, _, hcol⟩ := h (-b j) (neg_pos.2 hbj)
  have hsum0 : 0 ≤ ∑ i, u i * K i j * v j :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (hu i).le (hK i j)) (hv j).le
  linarith [(abs_lt.1 (hcol j)).2]

/-- Approximate scalability forces equal total row and column target mass `∑ i, a i = ∑ j, b j`. -/
theorem ApproxScalable.sum_eq {K : Matrix ι κ ℝ} {a : ι → ℝ} {b : κ → ℝ}
    (h : ApproxScalable K a b) : ∑ i, a i = ∑ j, b j := by
  by_contra hne
  have hdiff : 0 < |∑ i, a i - ∑ j, b j| := abs_pos.2 (sub_ne_zero.2 hne)
  set N : ℝ := Fintype.card ι + Fintype.card κ + 1
  have hN : 0 < N := by positivity
  set ε : ℝ := |∑ i, a i - ∑ j, b j| / N
  obtain ⟨u, v, _, _, hrow, hcol⟩ := h ε (div_pos hdiff hN)
  have hr : |(∑ i, ∑ j, u i * K i j * v j) - ∑ i, a i| ≤ Fintype.card ι * ε := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ (hrow i).le).trans_eq
      (by simp))
  have hc : |(∑ i, ∑ j, u i * K i j * v j) - ∑ j, b j| ≤ Fintype.card κ * ε := by
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ (hcol j).le).trans_eq
      (by simp))
  have hsub := abs_sub_le (∑ i, a i) (∑ i, ∑ j, u i * K i j * v j) (∑ j, b j)
  rw [abs_sub_comm] at hr
  have hmul : N * ε = |∑ i, a i - ∑ j, b j| := mul_div_cancel₀ _ hN.ne'
  dsimp [N] at hmul; linarith [div_pos hdiff hN]

private lemma mem_inter_iff_isEdgeSupportedCoupling {K M : Matrix ι κ ℝ}
    {a : ι → ℝ} {b : κ → ℝ} :
    M ∈ rowMarginSlice K a ∩ colMarginSlice K b ↔
      TauCeti.IsEdgeSupportedCoupling (fun i j ↦ K i j ≠ 0) a b (fun i j ↦ M i j) := by
  rw [mem_rowMarginSlice_inter_colMarginSlice_iff, mem_supportCone_iff, hasMarginals_def,
    TauCeti.isEdgeSupportedCoupling_iff (R := fun i j ↦ K i j ≠ 0) (w₁ := a) (w₂ := b)
      (f := fun i j ↦ M i j)]
  simp only [ne_eq, Classical.not_not]; tauto

/-- **Approximate scalability via marginal intersection.** A nonnegative matrix `K` is
approximately `(a, b)`-scalable if and only if `rowMarginSlice K a ∩ colMarginSlice K b` is
nonempty. -/
theorem approxScalable_iff_nonempty_inter {K : Matrix ι κ ℝ} (hK : ∀ i j, 0 ≤ K i j)
    {a : ι → ℝ} {b : κ → ℝ} :
    ApproxScalable K a b ↔ (rowMarginSlice K a ∩ colMarginSlice K b).Nonempty := by
  refine ⟨fun h ↦ ?_, fun ⟨Q, hQ⟩ ε hε ↦ ?_⟩
  · have ha : ∀ i, 0 ≤ a i := h.nonneg_left hK
    have hb : ∀ j, 0 ≤ b j := h.nonneg_right hK
    have hhall : ∀ (A : Finset ι) (B : Finset κ),
        (∀ i ∈ A, ∀ j, K i j ≠ 0 → j ∈ B) → ∑ i ∈ A, a i ≤ ∑ j ∈ B, b j := by
      intro A B hAB
      by_contra! hlt
      set δ : ℝ := (∑ i ∈ A, a i) - ∑ j ∈ B, b j
      have hδ : 0 < δ := sub_pos.2 hlt
      set N : ℝ := A.card + B.card + 1
      have hN : 0 < N := by positivity
      set ε : ℝ := δ / N
      obtain ⟨u, v, hu, hv, hrow, hcol⟩ := h ε (div_pos hδ hN)
      let f : ι → κ → ℝ := fun i j ↦ u i * K i j * v j
      have hf : TauCeti.IsEdgeSupportedCoupling (fun i j ↦ K i j ≠ 0)
          (fun i ↦ ∑ j, f i j) (fun j ↦ ∑ i, f i j) f := by
        refine ⟨fun i j ↦ mul_nonneg (mul_nonneg (hu i).le (hK i j)) (hv j).le,
          fun i j h0 ↦ ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩
        push Not at h0; simp [f, h0]
      have hclosed_le := hf.sum_le_of_closed hAB
      have hA_le : ∑ i ∈ A, a i ≤ (∑ i ∈ A, ∑ j, f i j) + A.card * ε := by
        have hstep : ∑ i ∈ A, a i ≤ ∑ i ∈ A, ((∑ j, f i j) + ε) :=
          Finset.sum_le_sum fun i _ ↦ by linarith [(abs_lt.1 (hrow i)).1]
        simpa [Finset.sum_add_distrib] using hstep
      have hB_le : ∑ j ∈ B, ∑ i, f i j ≤ (∑ j ∈ B, b j) + B.card * ε := by
        have hstep : ∑ j ∈ B, ∑ i, f i j ≤ ∑ j ∈ B, (b j + ε) :=
          Finset.sum_le_sum fun j _ ↦ by linarith [(abs_lt.1 (hcol j)).2]
        simpa [Finset.sum_add_distrib] using hstep
      have hNε : N * ε = δ := mul_div_cancel₀ _ hN.ne'
      dsimp [N, δ] at hNε
      have hle_sum : ∑ i ∈ A, a i ≤ ∑ j ∈ B, b j + (A.card + B.card) * ε := by linarith
      have hε_pos : 0 < ε := div_pos hδ hN
      linarith
    obtain ⟨f, hf⟩ := (TauCeti.exists_isEdgeSupportedCoupling_iff ha hb).2 ⟨h.sum_eq, hhall⟩
    exact ⟨f, mem_inter_iff_isEdgeSupportedCoupling.2 hf⟩
  · obtain ⟨⟨hQ0, hQK⟩, hQm⟩ := mem_rowMarginSlice_inter_colMarginSlice_iff.1 hQ
    set S : ℝ := ∑ i, ∑ j, K i j
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hK i j
    have hS1 : 0 < S + 1 := by linarith
    set δ : ℝ := ε / (S + 1)
    have hδ : 0 < δ := div_pos hε hS1
    let Qδ : Matrix ι κ ℝ := of fun i j ↦ Q i j + δ * K i j
    let aδ : ι → ℝ := fun i ↦ a i + δ * ∑ j, K i j
    let bδ : κ → ℝ := fun j ↦ b j + δ * ∑ i, K i j
    have hQδ0 : ∀ i j, 0 ≤ Qδ i j := fun i j ↦ add_nonneg (hQ0 i j) (mul_nonneg hδ.le (hK i j))
    have hQδK : ∀ i j, Qδ i j = 0 ↔ K i j = 0 := fun i j ↦
      ⟨fun hz ↦ (mul_eq_zero.1 (by
          dsimp [Qδ] at hz; linarith [hQ0 i j, mul_nonneg hδ.le (hK i j)])).resolve_left hδ.ne',
       fun hk ↦ by simp [Qδ, hQK i j hk, hk]⟩
    have hQδm : HasMarginals Qδ aδ bδ := by
      rw [hasMarginals_def] at hQm ⊢
      exact ⟨fun i ↦ by simp [Qδ, aδ, Finset.sum_add_distrib, ← Finset.mul_sum, hQm.1 i],
        fun j ↦ by simp [Qδ, bδ, Finset.sum_add_distrib, ← Finset.mul_sum, hQm.2 j]⟩
    obtain ⟨u, v, hu, hv, hrow, hcol⟩ := (exists_sinkhorn_scaling_iff hK).2 ⟨Qδ, hQδ0, hQδK, hQδm⟩
    have hδS : δ * (S + 1) = ε := div_mul_cancel₀ _ hS1.ne'
    refine ⟨u, v, hu, hv, fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [hrow i, show aδ i - a i = δ * ∑ j, K i j by dsimp [aδ]; ring,
        abs_of_nonneg (mul_nonneg hδ.le (Finset.sum_nonneg fun j _ ↦ hK i j))]
      have hrowK : ∑ j, K i j ≤ S :=
        Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j _ ↦ hK i' j) (Finset.mem_univ i)
      nlinarith
    · rw [hcol j, show bδ j - b j = δ * ∑ i, K i j by dsimp [bδ]; ring,
        abs_of_nonneg (mul_nonneg hδ.le (Finset.sum_nonneg fun i _ ↦ hK i j))]
      have hcolK : ∑ i, K i j ≤ S := by
        simpa [S, Finset.sum_comm (f := K)] using
          Finset.single_le_sum (fun j' _ ↦ Finset.sum_nonneg fun i _ ↦ hK i j') (Finset.mem_univ j)
      nlinarith

/-- **Approximate scalability via support-compatible couplings.** A nonnegative matrix `K` is
approximately `(a, b)`-scalable if and only if some `Q ∈ supportCone K` satisfies
`HasMarginals Q a b`. -/
theorem approxScalable_iff_exists_hasMarginals {K : Matrix ι κ ℝ} (hK : ∀ i j, 0 ≤ K i j)
    {a : ι → ℝ} {b : κ → ℝ} :
    ApproxScalable K a b ↔ ∃ Q : Matrix ι κ ℝ, Q ∈ supportCone K ∧ HasMarginals Q a b := by
  rw [approxScalable_iff_nonempty_inter hK]
  exact exists_congr fun Q ↦ mem_rowMarginSlice_inter_colMarginSlice_iff

/-- **Rothblum–Schneider characterization of approximate scalability.** For a nonnegative matrix
`K` and nonnegative vectors `a` and `b`, `K` is approximately `(a, b)`-scalable if and only if
`∑ i, a i = ∑ j, b j` and `∑ i ∈ X, a i + ∑ j ∈ Y, b j ≤ ∑ j, b j` holds for every zero block
`X × Y` of `K`. -/
theorem approxScalable_iff_rothblumSchneider {K : Matrix ι κ ℝ} (hK : ∀ i j, 0 ≤ K i j)
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) :
    ApproxScalable K a b ↔
      (∑ i, a i = ∑ j, b j) ∧
        ∀ (X : Finset ι) (Y : Finset κ), (∀ i ∈ X, ∀ j ∈ Y, K i j = 0) →
          ∑ i ∈ X, a i + ∑ j ∈ Y, b j ≤ ∑ j, b j := by
  rw [approxScalable_iff_nonempty_inter hK]
  have hequiv : (rowMarginSlice K a ∩ colMarginSlice K b).Nonempty ↔
      ∃ f : ι → κ → ℝ, TauCeti.IsEdgeSupportedCoupling (fun i j ↦ K i j ≠ 0) a b f :=
    exists_congr fun _ ↦ mem_inter_iff_isEdgeSupportedCoupling
  rw [hequiv, TauCeti.exists_isEdgeSupportedCoupling_iff (R := fun i j ↦ K i j ≠ 0) ha hb,
    hall_closed_iff_zero_block]

private lemma zero_block_compl_sum_eq {Q : Matrix ι κ ℝ} {a : ι → ℝ} {b : κ → ℝ}
    (hQm : HasMarginals Q a b) {X : Finset ι} {Y : Finset κ}
    (hXY : ∀ i ∈ X, ∀ j ∈ Y, Q i j = 0) :
    ∑ j, b j = (∑ i ∈ X, a i) + (∑ j ∈ Y, b j) +
      ∑ i ∈ (by classical exact Xᶜ), ∑ j ∈ (by classical exact Yᶜ), Q i j := by
  classical
  rw [hasMarginals_def] at hQm
  have hXY0 : ∑ i ∈ X, ∑ j ∈ Y, Q i j = 0 :=
    Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ hXY i hi j hj
  have haX : ∑ i ∈ X, a i = ∑ i ∈ X, ∑ j ∈ Yᶜ, Q i j := by
    calc ∑ i ∈ X, a i = ∑ i ∈ X, ((∑ j ∈ Yᶜ, Q i j) + ∑ j ∈ Y, Q i j) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [← hQm.1 i, Finset.sum_compl_add_sum]
      _ = ∑ i ∈ X, ∑ j ∈ Yᶜ, Q i j := by rw [Finset.sum_add_distrib, hXY0, add_zero]
  have hbY : ∑ j ∈ Y, b j = ∑ i ∈ Xᶜ, ∑ j ∈ Y, Q i j := by
    calc ∑ j ∈ Y, b j = ∑ j ∈ Y, ((∑ i ∈ Xᶜ, Q i j) + ∑ i ∈ X, Q i j) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [← hQm.2 j, Finset.sum_compl_add_sum]
      _ = (∑ i ∈ Xᶜ, ∑ j ∈ Y, Q i j) + ∑ i ∈ X, ∑ j ∈ Y, Q i j := by
          rw [Finset.sum_add_distrib, Finset.sum_comm (s := Y), Finset.sum_comm (s := Y)]
      _ = ∑ i ∈ Xᶜ, ∑ j ∈ Y, Q i j := by rw [hXY0, add_zero]
  have hbYc : ∑ j ∈ Yᶜ, b j = (∑ i ∈ Xᶜ, ∑ j ∈ Yᶜ, Q i j) + ∑ i ∈ X, ∑ j ∈ Yᶜ, Q i j := by
    calc ∑ j ∈ Yᶜ, b j = ∑ j ∈ Yᶜ, ((∑ i ∈ Xᶜ, Q i j) + ∑ i ∈ X, Q i j) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [← hQm.2 j, Finset.sum_compl_add_sum]
      _ = (∑ i ∈ Xᶜ, ∑ j ∈ Yᶜ, Q i j) + ∑ i ∈ X, ∑ j ∈ Yᶜ, Q i j := by
          rw [Finset.sum_add_distrib, Finset.sum_comm (s := Yᶜ), Finset.sum_comm (s := Yᶜ)]
  rw [← Finset.sum_compl_add_sum Y b, hbYc, haX, hbY]; ring

private lemma exists_pos_entry_of_rothblumSchneider {K : Matrix ι κ ℝ}
    (hK : ∀ i j, 0 ≤ K i j) {a : ι → ℝ} {b : κ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (hmass : ∑ i, a i = ∑ j, b j)
    (hhall : ∀ (X : Finset ι) (Y : Finset κ), (∀ i ∈ X, ∀ j ∈ Y, K i j = 0) →
      ∑ i ∈ X, a i + ∑ j ∈ Y, b j ≤ ∑ j, b j)
    (htight : ∀ (X : Finset ι) (Y : Finset κ), (∀ i ∈ X, ∀ j ∈ Y, K i j = 0) →
      ∑ i ∈ X, a i + ∑ j ∈ Y, b j = ∑ j, b j → ∀ i ∉ X, ∀ j ∉ Y, K i j = 0)
    {i₀ : ι} {j₀ : κ} (hK₀ : K i₀ j₀ ≠ 0) :
    ∃ Q : Matrix ι κ ℝ, Q ∈ rowMarginSlice K a ∩ colMarginSlice K b ∧ 0 < Q i₀ j₀ := by
  classical
  let Sbad : Finset (Finset ι × Finset κ) :=
    Finset.univ.filter fun XY ↦ i₀ ∉ XY.1 ∧ j₀ ∉ XY.2 ∧ ∀ i ∈ XY.1, ∀ j ∈ XY.2, K i j = 0
  have hmem_row : (({i₀} : Finset ι)ᶜ, (∅ : Finset κ)) ∈ Sbad := by simp [Sbad]
  have hmem_col : ((∅ : Finset ι), ({j₀} : Finset κ)ᶜ) ∈ Sbad := by simp [Sbad]
  let gap : Finset ι × Finset κ → ℝ := fun XY ↦ (∑ j, b j) - (∑ i ∈ XY.1, a i + ∑ j ∈ XY.2, b j)
  have hgap_pos : ∀ XY ∈ Sbad, 0 < gap XY := fun XY hXY ↦ by
    obtain ⟨_, ⟨hi₀, hj₀, hzero⟩⟩ := Finset.mem_filter.1 hXY
    exact (sub_nonneg.2 (hhall XY.1 XY.2 hzero)).lt_of_ne' fun heq ↦
      hK₀ (htight XY.1 XY.2 hzero (sub_eq_zero.1 heq).symm i₀ hi₀ j₀ hj₀)
  let ε : ℝ := Sbad.inf' ⟨_, hmem_row⟩ gap
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff _).2 hgap_pos
  have hε_le_ai₀ : ε ≤ a i₀ := by
    have hcompl := Finset.sum_compl_add_sum ({i₀} : Finset ι) a
    simp only [Finset.sum_singleton] at hcompl
    have hgap_eq : gap (({i₀} : Finset ι)ᶜ, (∅ : Finset κ)) = a i₀ := by
      dsimp [gap]; simp only [add_zero]; linarith [hmass]
    exact hgap_eq ▸ Finset.inf'_le gap hmem_row
  have hε_le_bj₀ : ε ≤ b j₀ := by
    have hcompl := Finset.sum_compl_add_sum ({j₀} : Finset κ) b
    simp only [Finset.sum_singleton] at hcompl
    have hgap_eq : gap ((∅ : Finset ι), ({j₀} : Finset κ)ᶜ) = b j₀ := by
      dsimp [gap]; simp only [zero_add]; linarith
    exact hgap_eq ▸ Finset.inf'_le gap hmem_col
  let a' : ι → ℝ := fun i ↦ if i = i₀ then a i - ε else a i
  let b' : κ → ℝ := fun j ↦ if j = j₀ then b j - ε else b j
  have ha' : ∀ i, 0 ≤ a' i := fun i ↦ by
    dsimp [a']; split_ifs with h <;> [subst h; exact ha i]; linarith
  have hb' : ∀ j, 0 ≤ b' j := fun j ↦ by
    dsimp [b']; split_ifs with h <;> [subst h; exact hb j]; linarith
  have hsum_a' : ∀ X : Finset ι, ∑ i ∈ X, a' i = (∑ i ∈ X, a i) - if i₀ ∈ X then ε else 0 := by
    intro X
    rw [Finset.sum_congr rfl (fun i _ ↦ show a' i = a i - if i = i₀ then ε else 0 by
      dsimp [a']; split_ifs <;> ring), Finset.sum_sub_distrib]; simp [Finset.sum_ite_eq']
  have hsum_b' : ∀ Y : Finset κ, ∑ j ∈ Y, b' j = (∑ j ∈ Y, b j) - if j₀ ∈ Y then ε else 0 := by
    intro Y
    rw [Finset.sum_congr rfl (fun j _ ↦ show b' j = b j - if j = j₀ then ε else 0 by
      dsimp [b']; split_ifs <;> ring), Finset.sum_sub_distrib]; simp [Finset.sum_ite_eq']
  have hmass' : ∑ i, a' i = ∑ j, b' j := by
    have h1 := hsum_a' Finset.univ; have h2 := hsum_b' Finset.univ
    simp only [Finset.mem_univ, ↓reduceIte] at h1 h2; linarith
  have hhall' : ∀ (X : Finset ι) (Y : Finset κ), (∀ i ∈ X, ∀ j ∈ Y, K i j = 0) →
      ∑ i ∈ X, a' i + ∑ j ∈ Y, b' j ≤ ∑ j, b' j := fun X Y hXY ↦ by
    have hb_univ := hsum_b' Finset.univ; simp only [Finset.mem_univ, ↓reduceIte] at hb_univ
    rw [hsum_a' X, hsum_b' Y, hb_univ]
    by_cases hiX : i₀ ∈ X
    · have hjY : j₀ ∉ Y := fun hjY ↦ hK₀ (hXY i₀ hiX j₀ hjY)
      simp only [hiX, hjY, ↓reduceIte]; linarith [hhall X Y hXY]
    · by_cases hjY : j₀ ∈ Y
      · simp only [hiX, hjY, ↓reduceIte]; linarith [hhall X Y hXY]
      · simp only [hiX, hjY, ↓reduceIte]
        have hmem : (X, Y) ∈ Sbad := Finset.mem_filter.2 ⟨Finset.mem_univ _, hiX, hjY, hXY⟩
        have hle := Finset.inf'_le gap hmem; dsimp [ε, gap] at hle ⊢; linarith
  obtain ⟨Q₀, hQ₀⟩ := (approxScalable_iff_nonempty_inter hK).1
    ((approxScalable_iff_rothblumSchneider hK ha' hb').2 ⟨hmass', hhall'⟩)
  obtain ⟨⟨hQ₀0, hQ₀K⟩, hQ₀m⟩ := mem_rowMarginSlice_inter_colMarginSlice_iff.1 hQ₀
  rw [hasMarginals_def] at hQ₀m
  let Q : Matrix ι κ ℝ := of fun i j ↦ if i = i₀ ∧ j = j₀ then Q₀ i j + ε else Q₀ i j
  refine ⟨Q, mem_rowMarginSlice_inter_colMarginSlice_iff.2 ⟨⟨fun i j ↦ by
    dsimp [Q]; split_ifs <;> [linarith [hQ₀0 i j]; exact hQ₀0 i j], fun i j hk ↦ by
    have hne : ¬ (i = i₀ ∧ j = j₀) := by rintro ⟨rfl, rfl⟩; exact hK₀ hk
    simp [Q, hne, hQ₀K i j hk]⟩, (hasMarginals_def _ _ _).2 ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩, ?_⟩
  · simp_rw [show ∀ j, Q i j = Q₀ i j + if i = i₀ ∧ j = j₀ then ε else 0 from
      fun j ↦ by dsimp [Q]; split_ifs <;> ring, Finset.sum_add_distrib, hQ₀m.1 i]
    by_cases hi : i = i₀ <;> simp [a', hi]
  · simp_rw [show ∀ i, Q i j = Q₀ i j + if i = i₀ ∧ j = j₀ then ε else 0 from
      fun i ↦ by dsimp [Q]; split_ifs <;> ring, Finset.sum_add_distrib, hQ₀m.2 j]
    by_cases hj : j = j₀ <;> simp [b', hj]
  · dsimp [Q]; rw [ite_eq_left_iff.2 fun h ↦ absurd ⟨rfl, rfl⟩ h]; linarith [hQ₀0 i₀ j₀]

/-- **Full-support coupling characterization of exact positive diagonal scalability.** A
nonnegative matrix `K` is exactly `(a, b)`-scalable iff `rowMarginSlice K a ∩ colMarginSlice K b`
contains a matrix with the exact same support as `K`. -/
theorem exists_sinkhorn_scaling_iff_exists_mem_inter_support_eq {K : Matrix ι κ ℝ}
    (hK : ∀ i j, 0 ≤ K i j) {a : ι → ℝ} {b : κ → ℝ} :
    (∃ (u : ι → ℝ) (v : κ → ℝ), (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧
      (∀ i, ∑ j, u i * K i j * v j = a i) ∧ ∀ j, ∑ i, u i * K i j * v j = b j) ↔
      ∃ P ∈ rowMarginSlice K a ∩ colMarginSlice K b, ∀ i j, P i j = 0 ↔ K i j = 0 := by
  rw [exists_sinkhorn_scaling_iff hK]
  constructor
  · rintro ⟨P, hP0, hPK, hPm⟩
    exact ⟨P, mem_rowMarginSlice_inter_colMarginSlice_iff.2
      ⟨⟨hP0, fun i j hk ↦ (hPK i j).2 hk⟩, hPm⟩, hPK⟩
  · rintro ⟨P, hP, hPK⟩
    obtain ⟨⟨hP0, _⟩, hPm⟩ := mem_rowMarginSlice_inter_colMarginSlice_iff.1 hP
    exact ⟨P, hP0, hPK, hPm⟩

/-- **Rothblum–Schneider characterization of exact positive diagonal scalability.** A nonnegative
matrix `K` and nonnegative vectors `a` and `b` admit strictly positive scaling factors `u > 0` and
`v > 0` with row sums `a` and column sums `b` if and only if `∑ i, a i = ∑ j, b j`, every zero
block `X × Y` satisfies `∑ i ∈ X, a i + ∑ j ∈ Y, b j ≤ ∑ j, b j`, and equality in that zero-block
bound forces the complementary block `Xᶜ × Yᶜ` of `K` to vanish as well. -/
theorem exists_sinkhorn_scaling_iff_rothblumSchneider {K : Matrix ι κ ℝ}
    (hK : ∀ i j, 0 ≤ K i j) {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) :
    (∃ (u : ι → ℝ) (v : κ → ℝ), (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧
      (∀ i, ∑ j, u i * K i j * v j = a i) ∧ ∀ j, ∑ i, u i * K i j * v j = b j) ↔
      (∑ i, a i = ∑ j, b j) ∧
        (∀ (X : Finset ι) (Y : Finset κ), (∀ i ∈ X, ∀ j ∈ Y, K i j = 0) →
          ∑ i ∈ X, a i + ∑ j ∈ Y, b j ≤ ∑ j, b j) ∧
        ∀ (X : Finset ι) (Y : Finset κ), (∀ i ∈ X, ∀ j ∈ Y, K i j = 0) →
          ∑ i ∈ X, a i + ∑ j ∈ Y, b j = ∑ j, b j → ∀ i ∉ X, ∀ j ∉ Y, K i j = 0 := by
  classical
  rw [exists_sinkhorn_scaling_iff hK]
  refine ⟨?_, ?_⟩
  · rintro ⟨Q, hQ0, hQK, hQm⟩
    refine ⟨hQm.sum_eq, fun X Y hXY ↦ ?_, fun X Y hXY heq i hiX j hjY ↦ ?_⟩
    · have hdecomp := zero_block_compl_sum_eq hQm fun i hi j hj ↦ (hQK i j).2 (hXY i hi j hj)
      have hrem0 : 0 ≤ ∑ i ∈ Xᶜ, ∑ j ∈ Yᶜ, Q i j :=
        Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hQ0 i j
      linarith
    · have hdecomp := zero_block_compl_sum_eq hQm
        fun i' hi' j' hj' ↦ (hQK i' j').2 (hXY i' hi' j' hj')
      have hrem_eq : ∑ i' ∈ Xᶜ, ∑ j' ∈ Yᶜ, Q i' j' = 0 := by linarith
      have hrow_eq := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
        Finset.sum_nonneg fun j' _ ↦ hQ0 i' j').1 hrem_eq i (Finset.mem_compl.2 hiX)
      exact (hQK i j).1 ((Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hQ0 i j').1
        hrow_eq j (Finset.mem_compl.2 hjY))
  · rintro ⟨hmass, hhall, htight⟩
    let E : Finset (ι × κ) := Finset.univ.filter fun ij ↦ K ij.1 ij.2 ≠ 0
    rcases E.eq_empty_or_nonempty with hE_empty | hE_ne
    · have hK_zero : ∀ i j, K i j = 0 := fun i j ↦ by_contra fun hne ↦ by
        have hmem : (i, j) ∈ E := Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩
        rw [hE_empty] at hmem; exact Finset.notMem_empty _ hmem
      have ha_sum0 : ∑ i, a i = 0 := le_antisymm
        (by linarith [hhall Finset.univ Finset.univ (fun i _ j _ ↦ hK_zero i j)])
        (Finset.sum_nonneg fun i _ ↦ ha i)
      have ha0 : ∀ i, a i = 0 := fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ ha i').1 ha_sum0 i (Finset.mem_univ i)
      have hb0 : ∀ j, b j = 0 := fun j ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hb j').1 (hmass.symm.trans ha_sum0) j
          (Finset.mem_univ j)
      refine ⟨0, fun _ _ ↦ le_rfl, fun i j ↦ by simp [hK_zero i j],
        (hasMarginals_def _ _ _).2 ⟨fun i ↦ by simp [ha0 i], fun j ↦ by simp [hb0 j]⟩⟩
    · choose Q_fam hQ_fam using fun e : E ↦
        exists_pos_entry_of_rothblumSchneider hK ha hb hmass hhall htight
          (Finset.mem_filter.1 e.property).2
      have hcard_pos : (0 : ℝ) < E.card := Nat.cast_pos.2 hE_ne.card_pos
      let Q : Matrix ι κ ℝ := of fun i j ↦ (E.card : ℝ)⁻¹ * ∑ e : E, Q_fam e i j
      refine ⟨Q, fun i j ↦ mul_nonneg (inv_nonneg.2 hcard_pos.le)
          (Finset.sum_nonneg fun e _ ↦ (hQ_fam e).1.1.1.1 i j),
        fun i j ↦ ⟨fun hQij ↦ by_contra fun hKij ↦ ?_, fun hKij ↦ ?_⟩,
        (hasMarginals_def _ _ _).2 ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
      · let e₀ : E := ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, hKij⟩⟩
        have hpos_sum : 0 < ∑ e : E, Q_fam e i j := lt_of_lt_of_le (hQ_fam e₀).2
          (Finset.single_le_sum (fun e _ ↦ (hQ_fam e).1.1.1.1 i j) (Finset.mem_univ e₀))
        exact (mul_pos (inv_pos.2 hcard_pos) hpos_sum).ne' hQij
      · dsimp [Q]; rw [Finset.sum_eq_zero fun e _ ↦ (hQ_fam e).1.1.1.2 i j hKij, mul_zero]
      · have hsum_e : ∑ e ∈ E.attach, ∑ j, Q_fam e i j = E.card * a i := by
          simp [fun e : E ↦ (hQ_fam e).1.1.2 i, Finset.card_attach]
        dsimp [Q]; rw [← Finset.mul_sum, Finset.sum_comm, hsum_e, ← mul_assoc,
          inv_mul_cancel₀ hcard_pos.ne', one_mul]
      · have hsum_e : ∑ e ∈ E.attach, ∑ i, Q_fam e i j = E.card * b j := by
          simp [fun e : E ↦ (hQ_fam e).1.2.2 j, Finset.card_attach]
        dsimp [Q]; rw [← Finset.mul_sum, Finset.sum_comm, hsum_e, ← mul_assoc,
          inv_mul_cancel₀ hcard_pos.ne', one_mul]

/-- Exact positive diagonal scalability is equivalent to approximate scalability together with
complementary-block vanishing at every tight zero block. -/
theorem exists_sinkhorn_scaling_iff_approxScalable_and_forall_eq {K : Matrix ι κ ℝ}
    (hK : ∀ i j, 0 ≤ K i j) {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) :
    (∃ (u : ι → ℝ) (v : κ → ℝ), (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧
      (∀ i, ∑ j, u i * K i j * v j = a i) ∧ ∀ j, ∑ i, u i * K i j * v j = b j) ↔
      ApproxScalable K a b ∧
        ∀ (X : Finset ι) (Y : Finset κ), (∀ i ∈ X, ∀ j ∈ Y, K i j = 0) →
          ∑ i ∈ X, a i + ∑ j ∈ Y, b j = ∑ j, b j → ∀ i ∉ X, ∀ j ∉ Y, K i j = 0 := by
  rw [exists_sinkhorn_scaling_iff_rothblumSchneider hK ha hb,
    approxScalable_iff_rothblumSchneider hK ha hb, and_assoc]
end RothblumSchneider

/-! ### Nontrivial `Fin 2` witnesses -/

section Witnesses

/-- The upper-triangular `2 × 2` matrix `[[1, 1], [0, 1]]` is approximately `(1, 1)`-scalable. -/
theorem approxScalable_upperTri_fin_two :
    ApproxScalable (of fun i j : Fin 2 ↦ if i ≤ j then (1 : ℝ) else 0)
      (fun _ ↦ 1) (fun _ ↦ 1) := by
  have hK : ∀ i j : Fin 2, 0 ≤ (of fun i j : Fin 2 ↦ if i ≤ j then (1 : ℝ) else 0) i j :=
    fun i j ↦ by simp only [of_apply]; split_ifs <;> norm_num
  rw [approxScalable_iff_exists_hasMarginals hK]
  refine ⟨of fun i j : Fin 2 ↦ if i = j then 1 else 0, ⟨fun i j ↦ by
    simp only [of_apply]; split_ifs <;> norm_num, fun i j hz ↦ by
    simp only [of_apply] at hz ⊢; split_ifs with heq <;> [subst heq; rfl]; simp at hz⟩,
    (hasMarginals_def _ _ _).2 ⟨fun i ↦ by fin_cases i <;> simp, fun j ↦ by fin_cases j <;> simp⟩⟩

/-- The upper-triangular `2 × 2` matrix `[[1, 1], [0, 1]]` admits no exact positive diagonal
scaling with unit row and column sums. -/
theorem not_exists_sinkhorn_scaling_upperTri_fin_two :
    ¬ ∃ (u v : Fin 2 → ℝ), (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧
      (∀ i, ∑ j, u i * (of fun i j : Fin 2 ↦ if i ≤ j then (1 : ℝ) else 0) i j * v j = 1) ∧
      ∀ j, ∑ i, u i * (of fun i j : Fin 2 ↦ if i ≤ j then (1 : ℝ) else 0) i j * v j = 1 := by
  rintro ⟨u, v, hu, hv, hrow, hcol⟩
  have hr0 := hrow 0; have hc0 := hcol 0
  simp only [Fin.sum_univ_two, of_apply, le_rfl, ↓reduceIte, mul_one,
    show ((0 : Fin 2) ≤ 1) from by decide, show ¬ ((1 : Fin 2) ≤ 0) from by decide,
    mul_zero] at hr0 hc0
  linarith [mul_pos (hu 0) (hv 1)]

/-- The `2 × 2` matrix `[[1, 0], [1, 0]]` with a zero column is not approximately
`(1, 1)`-scalable. -/
theorem not_approxScalable_firstCol_fin_two :
    ¬ ApproxScalable (of fun _ j : Fin 2 ↦ if j = 0 then (1 : ℝ) else 0)
      (fun _ ↦ 1) (fun _ ↦ 1) := by
  have hK : ∀ i j : Fin 2, 0 ≤ (of fun _ j : Fin 2 ↦ if j = 0 then (1 : ℝ) else 0) i j :=
    fun i j ↦ by simp only [of_apply]; split_ifs <;> norm_num
  rw [approxScalable_iff_exists_hasMarginals hK]
  rintro ⟨Q, ⟨_, hQK⟩, hQm⟩
  have hcol1 := (hasMarginals_def _ _ _).1 hQm |>.2 1
  rw [Fin.sum_univ_two, hQK 0 1 (by simp), hQK 1 1 (by simp)] at hcol1; norm_num at hcol1

/-- Combined `[Nontrivial]` separation witness on `Fin 2`: there exist nonnegative kernels with
strictly positive equal-mass target marginals such that one is `ApproxScalable` without admitting
an exact positive diagonal scaling, while the other is not `ApproxScalable`. -/
theorem exists_nontrivial_approxScalable_not_exact_and_not_approxScalable :
    ∃ (α : Type) (_ : Fintype α) (_ : Nontrivial α) (K₁ K₂ : Matrix α α ℝ) (a b : α → ℝ),
      (∀ i j, 0 ≤ K₁ i j) ∧ (∀ i j, 0 ≤ K₂ i j) ∧
      (∀ i, 0 < a i) ∧ (∀ j, 0 < b j) ∧ (∑ i, a i = ∑ j, b j) ∧
      ApproxScalable K₁ a b ∧
      (¬ ∃ (u v : α → ℝ), (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧
        (∀ i, ∑ j, u i * K₁ i j * v j = a i) ∧ ∀ j, ∑ i, u i * K₁ i j * v j = b j) ∧
      ¬ ApproxScalable K₂ a b :=
  ⟨Fin 2, inferInstance, inferInstance,
    of fun i j : Fin 2 ↦ if i ≤ j then 1 else 0,
    of fun _ j : Fin 2 ↦ if j = 0 then 1 else 0,
    fun _ ↦ 1, fun _ ↦ 1,
    fun i j ↦ by simp only [of_apply]; split_ifs <;> norm_num,
    fun i j ↦ by simp only [of_apply]; split_ifs <;> norm_num,
    fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, rfl,
    approxScalable_upperTri_fin_two, not_exists_sinkhorn_scaling_upperTri_fin_two,
    not_approxScalable_firstCol_fin_two⟩
end Witnesses
end Matrix





