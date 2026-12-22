/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.SchurBootstrap

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Normed.Ring.ProdSubProd
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic

/-!
# Determinant Double-Telescoping, Cofactor Operator, and Monge–Ampère Openness

This module establishes the exact algebraic perturbation infrastructure and Banach-contraction
openness theorem for the classical `C^{4,α}` Monge–Ampère Dirichlet problem on a bounded uniformly
convex `C⁵` domain `Ω ⊆ ℝ^{m+1}` (`0 < α < 1`):

1. **Exact algebraic determinant and adjugate identities**:
   - `prod_sub_prod_finset`: single telescoping formula for finite products.
   - `det_abs_le_of_entry_bound`, `det_sub_det_abs_le`, `adjugate_entry_abs_le`,
     `adjugate_sub_adjugate_abs_le`: explicit polynomial bounds for determinants and adjugates.
   - `det_linear_term_eq_trace_adjugate` / `det_linear_term_eq_symm`: linear variation of `det`
     equals `∑ i, ∑ j, A.adjugate i j * X i j` (no calculus or Fréchet derivative required).
   - `det_add_sub_add_sub_linear`: exact double-telescoping formula for the quadratic remainder
     `(A + C).det - (A + B).det - tr(A.adjugate * (C - B))`, valid in ALL dimensions `n : ℕ`.
2. **Cofactor elliptic coefficient package (`cofactorCoeffs`)**:
   - `cofactorCoeffs`: constructs `EllipticCoeffs m α Ω` with principal matrix
     `(hessianExtMatrix u x).adjugate` (matching `mongeAmpereCofactor u.toAmbientFun` on `Ω`),
     zero lower-order terms `b = 0, c = 0`, and explicit polynomial `C^{0,α}` bound
     `cofactorCoeffM m ‖u‖₊`. Reused by both `DirichletExistence` and `SbvpContinuation`.
   - `localCkHolder_mongeAmpereHessian_entry`, `localCkHolder_mongeAmpereCofactor_entry`:
     higher-order `LocalCkHolder` bounds for Hessian and cofactor entries.
   - `cofactor_entry_diff_le`: uniform entrywise Lipschitz estimate for `adjugate` of
     `hessianExtMatrix` in the `DomainCkHolderSpace 2 α` norm.
3. **Openness of the `C^{4,α}` Monge–Ampère Dirichlet map (`exists_mongeAmpere_perturb_c4alpha`)**:
   - Inverts `L = principalNonDivZeroCLM4` via `bijective_principalNonDivZeroCLM4` and the open
     mapping theorem (`ContinuousLinearEquiv.ofBijective`).
   - Uses `det_add_sub_add_sub_linear` together with scale-normalized `LocalCkHolder.mul` (without
     ever unfolding `bilinBound`) to prove `‖rem w - rem v‖ ≤ C_R * r * ‖w - v‖` on
     `closedBall (0 : Z₀) r` (`r ≤ 1`).
   - Applies `ContractingWith.exists_fixedPoint'` to `T v := Linv (rem v - (g - g₀))` to produce a
     convex `C^{4,α}` solution matching `u₀` on `frontier Ω` and solving `mongeAmpereDet u = g`
     for all `g` within `δ` of `g₀` in `DomainCkHolderSpace 2 α`.
-/

public section

noncomputable section

open PaperLib.PDE (DomainCkHolderSpace IsUniformlyConvexDomainOfClass dense_open_in_closure
  det_mongeAmpereHessian dotProduct_mongeAmpereHessian_mulVec mongeAmpereCofactor
  mongeAmpereCofactor_def mongeAmpereDet mongeAmpereHessian mongeAmpereHessian_apply
  mongeAmpereHessian_isSymm)
open Metric Set Topology
open scoped ContDiff Matrix NNReal

namespace TauCeti.PDE

private abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))

/-! ## Section 1: Algebraic Determinant and Adjugate Telescoping -/

section Algebra

/-- Exact single telescoping identity for the difference of two finite products over
`s : Finset (Fin n)`. -/
theorem prod_sub_prod_finset {n : ℕ} (s : Finset (Fin n)) (x y : Fin n → ℝ) :
    (∏ i ∈ s, y i) - (∏ i ∈ s, x i) =
      ∑ k ∈ s, (y k - x k) * ∏ i ∈ s.erase k, (if i < k then y i else x i) := by
  classical
  let Q : ℕ → ℝ := fun j ↦ ∏ i ∈ s, if i.val < j then y i else x i
  have hQn : Q n = ∏ i ∈ s, y i :=
    Finset.prod_congr rfl fun i _ ↦ by simp [i.isLt]
  have hQ0 : Q 0 = ∏ i ∈ s, x i :=
    Finset.prod_congr rfl fun i _ ↦ by simp
  rw [← hQn, ← hQ0, ← Finset.sum_range_sub Q n, ← Fin.sum_univ_eq_sum_range]
  have hterm : ∀ k : Fin n,
      Q (k.val + 1) - Q k.val =
        if k ∈ s then (y k - x k) * ∏ i ∈ s.erase k, (if i < k then y i else x i) else 0 := by
    intro k
    by_cases hk : k ∈ s
    · simp only [hk, ↓reduceIte]
      have h1 : Q (k.val + 1) =
          y k * ∏ i ∈ s.erase k, (if i < k then y i else x i) := by
        dsimp only [Q]
        rw [← Finset.mul_prod_erase s _ hk]
        have hkk : k.val < k.val + 1 := Nat.lt_succ_self k.val
        simp only [hkk, ↓reduceIte]
        congr 1
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hne : i ≠ k := Finset.ne_of_mem_erase hi
        have hiff : i.val < k.val + 1 ↔ i < k := by
          constructor
          · intro hlt
            exact Fin.lt_def.2 (lt_of_le_of_ne (Nat.lt_succ_iff.1 hlt)
              fun heq ↦ hne (Fin.ext heq))
          · intro hlt
            exact (Fin.lt_def.1 hlt).trans (Nat.lt_succ_self k.val)
        by_cases h : i < k
        · simp only [h, hiff.2 h, ↓reduceIte]
        · simp only [h, mt hiff.1 h, ↓reduceIte]
      have h2 : Q k.val =
          x k * ∏ i ∈ s.erase k, (if i < k then y i else x i) := by
        dsimp only [Q]
        rw [← Finset.mul_prod_erase s _ hk]
        simp only [Nat.lt_irrefl k.val, ↓reduceIte]
        rfl
      rw [h1, h2, ← sub_mul]
    · simp only [hk, ↓reduceIte]
      have heq : Q (k.val + 1) = Q k.val := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hne : i.val ≠ k.val := fun h ↦ hk (Fin.ext h ▸ hi)
        by_cases hlt : i.val < k.val
        · simp only [hlt, hlt.trans (Nat.lt_succ_self k.val), ↓reduceIte]
        · have hnot : ¬ i.val < k.val + 1 := fun h ↦
            hne (le_antisymm (Nat.lt_succ_iff.1 h) (le_of_not_gt hlt))
          simp only [hnot, hlt, ↓reduceIte]
      rw [heq, sub_self]
  calc ∑ k : Fin n, (Q (k.val + 1) - Q k.val)
      = ∑ k : Fin n, if k ∈ s then
          (y k - x k) * ∏ i ∈ s.erase k, (if i < k then y i else x i) else 0 :=
        Finset.sum_congr rfl fun k _ ↦ hterm k
    _ = ∑ k ∈ s, (y k - x k) * ∏ i ∈ s.erase k, (if i < k then y i else x i) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Explicit determinant magnitude bound in terms of entrywise `L∞` bound `M`. -/
theorem det_abs_le_of_entry_bound {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hA : ∀ i j, |A i j| ≤ M) :
    |A.det| ≤ (Nat.factorial n : ℝ) * M ^ n := by
  have _ := hM
  rw [← Real.norm_eq_abs, Matrix.det_apply]
  have hterm (σ : Equiv.Perm (Fin n)) :
      ‖Equiv.Perm.sign σ • ∏ i : Fin n, A (σ i) i‖ ≤ M ^ n := by
    rw [norm_units_zsmul, Real.norm_eq_abs, Finset.abs_prod]
    calc ∏ i : Fin n, |A (σ i) i|
        ≤ ∏ _i : Fin n, M :=
          Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hA (σ i) i
      _ = M ^ n := by simp
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun σ _ ↦ hterm σ).trans_eq ?_)
  simp [Finset.sum_const, Fintype.card_perm, Fintype.card_fin]

/-- Entrywise Lipschitz bound for `Matrix.det`: if `|A i j|, |B i j| ≤ M` and `|A i j - B i j| ≤ δ`,
then `|A.det - B.det| ≤ n! * n * M ^ (n - 1) * δ`. -/
theorem det_sub_det_abs_le {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} {M δ : ℝ}
    (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hA : ∀ i j, |A i j| ≤ M) (hB : ∀ i j, |B i j| ≤ M)
    (hdiff : ∀ i j, |A i j - B i j| ≤ δ) :
    |A.det - B.det| ≤ (Nat.factorial n : ℝ) * (n : ℝ) * M ^ (n - 1) * δ := by
  have _ := hδ
  have hterm (σ : Equiv.Perm (Fin n)) :
      ‖Equiv.Perm.sign σ • ∏ i, A (σ i) i - Equiv.Perm.sign σ • ∏ i, B (σ i) i‖ ≤
        M ^ (n - 1) * (n * δ) := by
    rw [← smul_sub, norm_units_zsmul]
    refine (TauCeti.norm_prod_sub_prod_le_pow_mul_sum_norm_sub Finset.univ
      (fun i _ ↦ by simpa [Real.norm_eq_abs] using hA (σ i) i)
      (fun i _ ↦ by simpa [Real.norm_eq_abs] using hB (σ i) i)).trans ?_
    simp only [Finset.card_univ, Fintype.card_fin]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hM _)
    simpa [Real.norm_eq_abs, Finset.sum_const, nsmul_eq_mul] using
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hdiff (σ j) j
  rw [← Real.norm_eq_abs, Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun σ _ ↦ hterm σ).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma abs_updateRow_single_le {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} {M : ℝ}
    (hC : ∀ r c, |C r c| ≤ M) (i j r c : Fin n) :
    |(C.updateRow j (Pi.single i (1 : ℝ))) r c| ≤ max M 1 := by
  by_cases hr : r = j
  · subst hr; simp only [Matrix.updateRow_self]
    by_cases hc : c = i
    · subst hc; simp
    · simp [Pi.single_eq_of_ne hc, le_trans zero_le_one (le_max_right M 1)]
  · rw [Matrix.updateRow_ne hr]; exact (hC r c).trans (le_max_left M 1)

/-- Entrywise bound for `Matrix.adjugate`: `|A.adjugate i j| ≤ n! * (max M 1) ^ n`. -/
theorem adjugate_entry_abs_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {M : ℝ}
    (hA : ∀ r c, |A r c| ≤ M) (i j : Fin n) :
    |A.adjugate i j| ≤ (Nat.factorial n : ℝ) * (max M 1) ^ n := by
  classical
  rw [Matrix.adjugate_apply]
  exact det_abs_le_of_entry_bound (le_trans zero_le_one (le_max_right M 1))
    (abs_updateRow_single_le hA i j)

/-- Entrywise Lipschitz bound for `Matrix.adjugate`:
`|A.adjugate i j - B.adjugate i j| ≤ n! * n * (max M 1) ^ (n - 1) * δ`. -/
theorem adjugate_sub_adjugate_abs_le {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} {M δ : ℝ}
    (hδ : 0 ≤ δ) (hA : ∀ r c, |A r c| ≤ M) (hB : ∀ r c, |B r c| ≤ M)
    (hdiff : ∀ r c, |A r c - B r c| ≤ δ) (i j : Fin n) :
    |A.adjugate i j - B.adjugate i j| ≤
      (Nat.factorial n : ℝ) * (n : ℝ) * (max M 1) ^ (n - 1) * δ := by
  classical
  rw [Matrix.adjugate_apply, Matrix.adjugate_apply]
  refine det_sub_det_abs_le (le_trans zero_le_one (le_max_right M 1)) hδ
    (abs_updateRow_single_le hA i j) (abs_updateRow_single_le hB i j) fun r c ↦ ?_
  by_cases hr : r = j
  · subst hr; simp [hδ]
  · rw [Matrix.updateRow_ne hr, Matrix.updateRow_ne hr]; exact hdiff r c

/-- First-order determinant variation identity: the linear term in the permutation expansion of
`det(A + X)` equals `∑ k, ∑ r, A.adjugate k r * X r k`. -/
theorem det_linear_term_eq_trace_adjugate {n : ℕ} (A X : Matrix (Fin n) (Fin n) ℝ) :
    ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      (∑ k : Fin n, X (σ k) k * ∏ i ∈ Finset.univ.erase k, A (σ i) i) =
    ∑ k : Fin n, ∑ r : Fin n, A.adjugate k r * X r k := by
  classical
  calc ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (∑ k : Fin n, X (σ k) k * ∏ i ∈ Finset.univ.erase k, A (σ i) i)
      = ∑ σ : Equiv.Perm (Fin n), ∑ k : Fin n,
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            (X (σ k) k * ∏ i ∈ Finset.univ.erase k, A (σ i) i) :=
        Finset.sum_congr rfl fun σ _ ↦ Finset.mul_sum _ _ _
    _ = ∑ k : Fin n, ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            (X (σ k) k * ∏ i ∈ Finset.univ.erase k, A (σ i) i) := Finset.sum_comm
    _ = ∑ k : Fin n, (A.updateCol k (fun r ↦ X r k)).det := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        have hsm : Equiv.Perm.sign σ • ∏ i : Fin n, (A.updateCol k (fun r ↦ X r k)) (σ i) i =
            ((Equiv.Perm.sign σ : ℤ) : ℝ) *
              ∏ i : Fin n, (A.updateCol k (fun r ↦ X r k)) (σ i) i := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsm]
        congr 1
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
          Matrix.updateCol_self]
        congr 1
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hi)]
    _ = ∑ k : Fin n, ∑ r : Fin n, A.adjugate k r * X r k := by
        rw [Matrix.sum_det_updateCol_eq_trace_adjugate_mul]
        simp [Matrix.trace, Matrix.mul_apply]

/-- Symmetric form of `det_linear_term_eq_trace_adjugate`. -/
theorem det_linear_term_eq_symm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      (∑ k : Fin n, X (σ k) k * ∏ i ∈ Finset.univ.erase k, A (σ i) i) =
    ∑ i : Fin n, ∑ j : Fin n, A.adjugate i j * X i j := by
  rw [det_linear_term_eq_trace_adjugate, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hs : A.adjugate.IsSymm := by
    change A.adjugateᵀ = A.adjugate
    rw [Matrix.adjugate_transpose, hA.eq]
  have hij : A.adjugate j i = A.adjugate i j := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hs.eq i) j
  rw [hij]

/-- **Exact algebraic double-telescoping formula** for the nonlinear Monge–Ampère remainder:
for any symmetric `A` and arbitrary `B, C : Matrix (Fin n) (Fin n) ℝ`, the second-order difference
`(A + C).det - (A + B).det - ∑ i, ∑ j, A.adjugate i j * (C i j - B i j)` is an exact bilinear
expression in `C - B` and `(B, C)` valid uniformly in ALL dimensions `n : ℕ` (including `n = 1`). -/
theorem det_add_sub_add_sub_linear {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (B C : Matrix (Fin n) (Fin n) ℝ) :
    (A + C).det - (A + B).det -
      ∑ i : Fin n, ∑ j : Fin n, A.adjugate i j * (C i j - B i j) =
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∑ k : Fin n, ∑ j ∈ Finset.univ.erase k,
          (C (σ k) k - B (σ k) k) * (if j < k then C (σ j) j else B (σ j) j) *
            ∏ i ∈ (Finset.univ.erase k).erase j,
              (if i < j then
                (if i < k then A (σ i) i + C (σ i) i else A (σ i) i + B (σ i) i)
               else A (σ i) i) := by
  classical
  have hdet_eq : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      M.det = ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, M (σ i) i := fun M ↦ by
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hlin : ∑ i : Fin n, ∑ j : Fin n, A.adjugate i j * (C i j - B i j) =
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (∑ k : Fin n, (C (σ k) k - B (σ k) k) * ∏ i ∈ Finset.univ.erase k, A (σ i) i) :=
    (det_linear_term_eq_symm hA (C - B)).symm
  rw [hdet_eq (A + C), hdet_eq (A + B), hlin, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hfac :
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, (A + C) (σ i) i -
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, (A + B) (σ i) i -
      ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (∑ k : Fin n, (C (σ k) k - B (σ k) k) * ∏ i ∈ Finset.univ.erase k, A (σ i) i) =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ((∏ i : Fin n, (A (σ i) i + C (σ i) i)) - (∏ i : Fin n, (A (σ i) i + B (σ i) i)) -
          ∑ k : Fin n, (C (σ k) k - B (σ k) k) * ∏ i ∈ Finset.univ.erase k, A (σ i) i) := by
    simp only [Matrix.add_apply]; ring
  rw [hfac]
  congr 1
  rw [prod_sub_prod_finset Finset.univ
    (fun i ↦ A (σ i) i + B (σ i) i) (fun i ↦ A (σ i) i + C (σ i) i),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hdiff : (A (σ k) k + C (σ k) k) - (A (σ k) k + B (σ k) k) = C (σ k) k - B (σ k) k := by ring
  rw [hdiff, ← mul_sub]
  let z : Fin n → ℝ := fun i ↦ if i < k then A (σ i) i + C (σ i) i else A (σ i) i + B (σ i) i
  have htel := prod_sub_prod_finset (Finset.univ.erase k) (fun i ↦ A (σ i) i) z
  change (C (σ k) k - B (σ k) k) *
      ((∏ i ∈ Finset.univ.erase k, z i) - ∏ i ∈ Finset.univ.erase k, A (σ i) i) = _
  rw [htel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hz_sub : z j - A (σ j) j = if j < k then C (σ j) j else B (σ j) j := by
    dsimp only [z]
    split_ifs <;> ring
  rw [hz_sub, mul_assoc]

end Algebra

/-! ## Section 2: Cofactor Elliptic Coefficients and `LocalCkHolder` Estimates -/

section CofactorPackage

/-- Explicit `C^{0,α}` coefficient bound constant for `cofactorCoeffs`. -/
@[expose] def cofactorCoeffM (m : ℕ) (nu : ℝ≥0) : ℝ≥0 :=
  let M1 : ℝ≥0 := max nu 1
  max ((Nat.factorial (m + 1) : ℝ≥0) * M1 ^ (m + 1))
    ((Nat.factorial (m + 1) : ℝ≥0) * ((m + 1 : ℕ) : ℝ≥0) * M1 ^ m * nu)

@[simp]
theorem cofactorCoeffM_ge_entry (m : ℕ) (nu : ℝ≥0) :
    (Nat.factorial (m + 1) : ℝ≥0) * (max nu 1) ^ (m + 1) ≤ cofactorCoeffM m nu :=
  le_max_left _ _

theorem cofactorCoeffM_ge_holder (m : ℕ) (nu : ℝ≥0) :
    (Nat.factorial (m + 1) : ℝ≥0) * ((m + 1 : ℕ) : ℝ≥0) * (max nu 1) ^ m * nu ≤
      cofactorCoeffM m nu :=
  le_max_right _ _

/-- Monotonicity of `cofactorCoeffM m`. -/
theorem cofactorCoeffM_mono (m : ℕ) {nu₁ nu₂ : ℝ≥0} (h : nu₁ ≤ nu₂) :
    cofactorCoeffM m nu₁ ≤ cofactorCoeffM m nu₂ := by
  dsimp only [cofactorCoeffM]
  have hmax : max nu₁ 1 ≤ max nu₂ 1 := max_le_max_right 1 h
  refine max_le_max ?_ ?_ <;> gcongr

/-- Uniform `L∞` bound on entries of `hessianExtMatrix u x` for `x ∈ closure Ω`. -/
theorem hessianExtMatrix_entry_abs_le {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) {α : ℝ≥0}
    (u : DomainCkHolderSpace 2 α ⟨Ω, hΩ_open⟩ ℝ)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ closure Ω) (r s : Fin (m + 1)) :
    |hessianExtMatrix u x r s| ≤ ‖u‖ := by
  rw [hessianExtMatrix_apply_mem u hx r s]
  have hr : ‖EuclideanSpace.single r (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
  have hs : ‖EuclideanSpace.single s (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
  have h1 : |u.iteratedFDeriv (Fin.last 2) ⟨x, hx⟩
      ![EuclideanSpace.single r 1, EuclideanSpace.single s 1]| ≤
      ‖u.iteratedFDeriv (Fin.last 2) ⟨x, hx⟩‖ := by
    have hnorm := (u.iteratedFDeriv (Fin.last 2) ⟨x, hx⟩).le_opNorm
      ![EuclideanSpace.single r 1, EuclideanSpace.single s 1]
    simpa [Fin.prod_univ_two, hr, hs, Real.norm_eq_abs] using hnorm
  have h2 : ‖u.iteratedFDeriv (Fin.last 2) ⟨x, hx⟩‖ ≤ ‖u.iteratedFDeriv (Fin.last 2)‖ :=
    BoundedContinuousFunction.norm_coe_le_norm _ _
  exact h1.trans (h2.trans (u.norm_iteratedFDeriv_le (Fin.last 2)))

/-- `α`-Hölder bound on entries of `hessianExtMatrix u` over `closure Ω`. -/
theorem hessianExtMatrix_entry_holder_le {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) {α : ℝ≥0}
    (u : DomainCkHolderSpace 2 α ⟨Ω, hΩ_open⟩ ℝ)
    (r s : Fin (m + 1)) {x y : EuclideanSpace ℝ (Fin (m + 1))}
    (hx : x ∈ closure Ω) (hy : y ∈ closure Ω) :
    |hessianExtMatrix u x r s - hessianExtMatrix u y r s| ≤ ‖u‖ * dist x y ^ (α : ℝ) := by
  have hlast : ∀ z : closure Ω, u.iteratedFDeriv (Fin.last 2) z = u.iteratedFDerivHolder z :=
    fun z ↦ by
      rw [← u.toBoundedContinuousFunction_iteratedFDerivHolder,
        HolderSpace.toBoundedContinuousFunction_apply]
  rw [hessianExtMatrix_apply_mem u hx r s, hessianExtMatrix_apply_mem u hy r s,
    hlast ⟨x, hx⟩, hlast ⟨y, hy⟩]
  have hhr : ‖EuclideanSpace.single r (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
  have hhs : ‖EuclideanSpace.single s (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
  have hsub :
      u.iteratedFDerivHolder ⟨x, hx⟩ ![EuclideanSpace.single r 1, EuclideanSpace.single s 1] -
        u.iteratedFDerivHolder ⟨y, hy⟩ ![EuclideanSpace.single r 1, EuclideanSpace.single s 1] =
      (u.iteratedFDerivHolder ⟨x, hx⟩ - u.iteratedFDerivHolder ⟨y, hy⟩)
        ![EuclideanSpace.single r 1, EuclideanSpace.single s 1] := rfl
  rw [hsub]
  have h1 : ‖(u.iteratedFDerivHolder ⟨x, hx⟩ - u.iteratedFDerivHolder ⟨y, hy⟩)
      ![EuclideanSpace.single r 1, EuclideanSpace.single s 1]‖ ≤
      ‖u.iteratedFDerivHolder ⟨x, hx⟩ - u.iteratedFDerivHolder ⟨y, hy⟩‖ := by
    have h := (u.iteratedFDerivHolder ⟨x, hx⟩ - u.iteratedFDerivHolder ⟨y, hy⟩).le_opNorm
      ![EuclideanSpace.single r 1, EuclideanSpace.single s 1]
    have hprod : ∏ i : Fin 2,
        ‖(![EuclideanSpace.single r (1 : ℝ), EuclideanSpace.single s (1 : ℝ)]) i‖ = 1 := by
      simp [Fin.prod_univ_two, hhr, hhs]
    rwa [hprod, mul_one] at h
  rw [← Real.norm_eq_abs]
  have h2 := u.iteratedFDerivHolder.holderWith.dist_le ⟨x, hx⟩ ⟨y, hy⟩
  rw [dist_eq_norm] at h2
  have h3 : (nnHolderNorm α (u.iteratedFDerivHolder : _) : ℝ) ≤ ‖u‖ :=
    u.nnHolderNorm_iteratedFDerivHolder_le
  have hdist : dist (⟨x, hx⟩ : closure Ω) ⟨y, hy⟩ = dist x y := rfl
  rw [hdist] at h2
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg dist_nonneg _)))

/-- Uniform entrywise difference bound for `hessianExtMatrix` in `DomainCkHolderSpace 2 α`. -/
theorem hessianExtMatrix_entry_sub_le {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) {α : ℝ≥0}
    (u v : DomainCkHolderSpace 2 α ⟨Ω, hΩ_open⟩ ℝ)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ closure Ω) (r s : Fin (m + 1)) :
    |hessianExtMatrix u x r s - hessianExtMatrix v x r s| ≤ ‖u - v‖ := by
  have heq : hessianExtMatrix u x r s - hessianExtMatrix v x r s =
      hessianExtMatrix (u - v) x r s := by
    rw [hessianExtMatrix_apply_mem u hx r s, hessianExtMatrix_apply_mem v hx r s,
      hessianExtMatrix_apply_mem (u - v) hx r s]
    have hsub : (u - v).iteratedFDeriv (Fin.last 2) =
        u.iteratedFDeriv (Fin.last 2) - v.iteratedFDeriv (Fin.last 2) := by
      rw [sub_eq_add_neg, ← neg_one_smul ℝ v, DomainCkHolderSpace.iteratedFDeriv_add,
        DomainCkHolderSpace.iteratedFDeriv_smul, neg_one_smul, sub_eq_add_neg]
    rw [hsub]
    rfl
  rw [heq]
  exact hessianExtMatrix_entry_abs_le hΩ_open (u - v) hx r s

/-- Uniform entrywise Lipschitz bound for `adjugate (hessianExtMatrix)` on `closure Ω`. -/
theorem cofactor_entry_diff_le {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) {α : ℝ≥0}
    (u v : DomainCkHolderSpace 2 α ⟨Ω, hΩ_open⟩ ℝ)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ closure Ω) (i j : Fin (m + 1)) :
    |(hessianExtMatrix u x).adjugate i j - (hessianExtMatrix v x).adjugate i j| ≤
      (Nat.factorial (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) *
        (max (max ‖u‖ ‖v‖) 1) ^ m * ‖u - v‖ := by
  have h := adjugate_sub_adjugate_abs_le (M := max ‖u‖ ‖v‖) (δ := ‖u - v‖)
    (norm_nonneg _)
    (fun r c ↦ (hessianExtMatrix_entry_abs_le hΩ_open u hx r c).trans (le_max_left _ _))
    (fun r c ↦ (hessianExtMatrix_entry_abs_le hΩ_open v hx r c).trans (le_max_right _ _))
    (fun r c ↦ hessianExtMatrix_entry_sub_le hΩ_open u v hx r c) i j
  simpa only [Nat.add_sub_cancel] using h

private lemma continuous_hessianExtMatrix_entry {m : ℕ}
    {Ω : Set (Euc m)} (hΩ_open : IsOpen Ω) {α : ℝ≥0}
    (u : DomainCkHolderSpace 2 α ⟨Ω, hΩ_open⟩ ℝ) (r c : Fin (m + 1)) :
    Continuous (fun z : closure Ω ↦ hessianExtMatrix u z.val r c) := by
  have hev : Continuous (fun z : closure Ω ↦
      u.iteratedFDerivHolder z
        ![EuclideanSpace.single r 1, EuclideanSpace.single c 1]) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Euc m) ℝ
      ![EuclideanSpace.single r 1, EuclideanSpace.single c 1]).continuous.comp
      u.iteratedFDerivHolder.continuous
  refine hev.congr fun z ↦ ?_
  rw [hessianExtMatrix_apply_mem u z.property r c, ←
      u.toBoundedContinuousFunction_iteratedFDerivHolder,
    HolderSpace.toBoundedContinuousFunction_apply]
  cases z; rfl

private lemma continuous_cofactor_entry {m : ℕ}
    {Ω : Set (Euc m)} (hΩ_open : IsOpen Ω) {α : ℝ≥0}
    (u : DomainCkHolderSpace 2 α ⟨Ω, hΩ_open⟩ ℝ) (i j : Fin (m + 1)) :
    Continuous (fun z : closure Ω ↦ (hessianExtMatrix u z.val).adjugate i j) := by
  have hfun : (fun z : closure Ω ↦ (hessianExtMatrix u z.val).adjugate i j) =
      fun z ↦ ∑ σ : Equiv.Perm (Fin (m + 1)),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ c : Fin (m + 1),
            if σ c = j then (Pi.single i (1 : ℝ) : Fin (m + 1) → ℝ) c
            else hessianExtMatrix u z.val (σ c) c := by
    ext z
    rw [Matrix.adjugate_apply, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hsm : Equiv.Perm.sign σ • ∏ c : Fin (m + 1),
          ((hessianExtMatrix u z.val).updateRow j (Pi.single i 1)) (σ c) c =
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ c : Fin (m + 1),
          ((hessianExtMatrix u z.val).updateRow j (Pi.single i 1)) (σ c) c := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsm]
    congr 1
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    by_cases h : σ c = j <;> simp [h]
  rw [hfun]
  refine continuous_finsetSum Finset.univ fun σ _ ↦
    continuous_const.mul (continuous_finsetProd Finset.univ fun c _ ↦ ?_)
  by_cases h : σ c = j
  · simp only [h, ↓reduceIte]; exact continuous_const
  · simp only [h, ↓reduceIte]; exact continuous_hessianExtMatrix_entry hΩ_open u (σ c) c

private lemma continuous_cofactor_quad {m : ℕ}
    {Ω : Set (Euc m)} (hΩ_open : IsOpen Ω) {α : ℝ≥0}
    (u : DomainCkHolderSpace 2 α ⟨Ω, hΩ_open⟩ ℝ) (ξ : Euc m) :
    Continuous (fun z : closure Ω ↦ (hessianExtMatrix u z.val).adjugate.toQuadraticForm' ξ) := by
  have heq : (fun z : closure Ω ↦ (hessianExtMatrix u z.val).adjugate.toQuadraticForm' ξ) =
      fun z : closure Ω ↦ ∑ i ∈ (Finset.univ : Finset (Fin (m + 1))), WithLp.ofLp ξ i *
        ∑ j ∈ (Finset.univ : Finset (Fin (m + 1))),
          (hessianExtMatrix u z.val).adjugate i j * WithLp.ofLp ξ j := by
    ext z; simp [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec]
  rw [heq]
  exact continuous_finsetSum Finset.univ fun i _ ↦
    continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦
      (continuous_cofactor_entry hΩ_open u i j).mul continuous_const)

private lemma cofactorCoeffs_props {m : ℕ}
    {Ω : Set (Euc m)} (hΩ_open : IsOpen Ω) {α : ℝ≥0}
    (u : DomainCkHolderSpace 2 α ⟨Ω, hΩ_open⟩ ℝ)
    {lam_U Lam_U : ℝ}
    (hell : UniformlyEllipticOn Ω (mongeAmpereCofactor u.toAmbientFun) lam_U Lam_U) :
    (∀ x ∈ closure Ω, ∀ ξ : Euc m,
      lam_U * ‖ξ‖ ^ 2 ≤ (hessianExtMatrix u x).adjugate.toQuadraticForm' ξ) ∧
    (∀ x ∈ closure Ω, ∀ ξ : Euc m,
      (hessianExtMatrix u x).adjugate.toQuadraticForm' ξ ≤ Lam_U * ‖ξ‖ ^ 2) ∧
    (∀ x ∈ closure Ω, ∀ i j : Fin (m + 1),
      |(hessianExtMatrix u x).adjugate i j| ≤ (cofactorCoeffM m ‖u‖₊ : ℝ)) ∧
    (∀ i j : Fin (m + 1),
      HolderOnWith (cofactorCoeffM m ‖u‖₊) α
        (fun x ↦ (hessianExtMatrix u x).adjugate i j) (closure Ω)) := by
  have hdense : Dense {z : closure Ω | z.val ∈ Ω} := dense_open_in_closure Ω
  refine ⟨fun x hx ξ ↦ ?_, fun x hx ξ ↦ ?_, fun x hx i j ↦ ?_, fun i j ↦ ?_⟩
  · let q : closure Ω → ℝ := fun z ↦ (hessianExtMatrix u z.val).adjugate.toQuadraticForm' ξ
    have hcl : IsClosed {z : closure Ω | lam_U * ‖ξ‖ ^ 2 ≤ q z} :=
      isClosed_le continuous_const (continuous_cofactor_quad hΩ_open u ξ)
    have hsub : {z : closure Ω | z.val ∈ Ω} ⊆ {z : closure Ω | lam_U * ‖ξ‖ ^ 2 ≤ q z} :=
      fun z hz ↦ by
        change lam_U * ‖ξ‖ ^ 2 ≤ (hessianExtMatrix u z.val).adjugate.toQuadraticForm' ξ
        rw [hessianExtMatrix_eq_mongeAmpereHessian u hz, ← mongeAmpereCofactor_def]
        exact ((uniformlyEllipticOn_iff.1 hell).2.2 hz).1 ξ
    have hmem : (⟨x, hx⟩ : closure Ω) ∈ closure {z : closure Ω | z.val ∈ Ω} := by
      rw [hdense.closure_eq]; exact mem_univ _
    exact (closure_minimal hsub hcl hmem : lam_U * ‖ξ‖ ^ 2 ≤ q ⟨x, hx⟩)
  · let q : closure Ω → ℝ := fun z ↦ (hessianExtMatrix u z.val).adjugate.toQuadraticForm' ξ
    have hcl : IsClosed {z : closure Ω | q z ≤ Lam_U * ‖ξ‖ ^ 2} :=
      isClosed_le (continuous_cofactor_quad hΩ_open u ξ) continuous_const
    have hsub : {z : closure Ω | z.val ∈ Ω} ⊆ {z : closure Ω | q z ≤ Lam_U * ‖ξ‖ ^ 2} :=
      fun z hz ↦ by
        change (hessianExtMatrix u z.val).adjugate.toQuadraticForm' ξ ≤ Lam_U * ‖ξ‖ ^ 2
        rw [hessianExtMatrix_eq_mongeAmpereHessian u hz, ← mongeAmpereCofactor_def,
          Matrix.toQuadraticForm'_apply]
        have h1 := ((uniformlyEllipticOn_iff.1 hell).2.2 hz).2 ξ ξ
        calc WithLp.ofLp ξ ⬝ᵥ (mongeAmpereCofactor u.toAmbientFun z.val *ᵥ WithLp.ofLp ξ)
            ≤ |WithLp.ofLp ξ ⬝ᵥ (mongeAmpereCofactor u.toAmbientFun z.val *ᵥ WithLp.ofLp ξ)| :=
              le_abs_self _
          _ ≤ Lam_U * ‖ξ‖ * ‖ξ‖ := h1
          _ = Lam_U * ‖ξ‖ ^ 2 := by ring
    have hmem : (⟨x, hx⟩ : closure Ω) ∈ closure {z : closure Ω | z.val ∈ Ω} := by
      rw [hdense.closure_eq]; exact mem_univ _
    exact (closure_minimal hsub hcl hmem : q ⟨x, hx⟩ ≤ Lam_U * ‖ξ‖ ^ 2)
  · have h1 := adjugate_entry_abs_le (M := ‖u‖)
      (fun r c ↦ hessianExtMatrix_entry_abs_le hΩ_open u hx r c) i j
    refine h1.trans ?_
    have hcoe : ((Nat.factorial (m + 1) : ℝ≥0) * (max ‖u‖₊ 1) ^ (m + 1) : ℝ≥0) ≤
        cofactorCoeffM m ‖u‖₊ := cofactorCoeffM_ge_entry m ‖u‖₊
    have heq : ((((Nat.factorial (m + 1) : ℝ≥0) * (max ‖u‖₊ 1) ^ (m + 1) : ℝ≥0) : ℝ)) =
        (Nat.factorial (m + 1) : ℝ) * (max ‖u‖ 1) ^ (m + 1) := by
      push_cast; rfl
    exact heq ▸ NNReal.coe_le_coe.2 hcoe
  · refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    rw [Real.dist_eq]
    have h1 := adjugate_sub_adjugate_abs_le (M := ‖u‖) (δ := ‖u‖ * dist x y ^ (α : ℝ))
      (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg dist_nonneg _))
      (fun r c ↦ hessianExtMatrix_entry_abs_le hΩ_open u hx r c)
      (fun r c ↦ hessianExtMatrix_entry_abs_le hΩ_open u hy r c)
      (fun r c ↦ hessianExtMatrix_entry_holder_le hΩ_open u r c hx hy) i j
    simp only [Nat.add_sub_cancel] at h1
    refine h1.trans ?_
    have hle : ((Nat.factorial (m + 1) : ℝ≥0) * ((m + 1 : ℕ) : ℝ≥0) *
        (max ‖u‖₊ 1) ^ m * ‖u‖₊ : ℝ≥0) ≤ cofactorCoeffM m ‖u‖₊ :=
      cofactorCoeffM_ge_holder m ‖u‖₊
    have hcoe : ((((Nat.factorial (m + 1) : ℝ≥0) * ((m + 1 : ℕ) : ℝ≥0) *
        (max ‖u‖₊ 1) ^ m * ‖u‖₊ : ℝ≥0) : ℝ)) =
        (Nat.factorial (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) * (max ‖u‖ 1) ^ m * ‖u‖ := by
      push_cast; rfl
    have hmul : (Nat.factorial (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) * (max ‖u‖ 1) ^ m *
        (‖u‖ * dist x y ^ (α : ℝ)) =
        ((Nat.factorial (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) * (max ‖u‖ 1) ^ m * ‖u‖) *
          dist x y ^ (α : ℝ) := by ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_right (hcoe ▸ NNReal.coe_le_coe.2 hle)
      (Real.rpow_nonneg dist_nonneg _)

/-- Construct an `EllipticCoeffs m α Ω` package whose principal matrix is the continuous extension
`(hessianExtMatrix u x).adjugate` of `mongeAmpereCofactor u.toAmbientFun` to `closure Ω`, with
`b = 0`, `c = 0`, `lam = lam_U`, `Lam = Lam_U`, and `M = cofactorCoeffM m ‖u‖₊`. -/
def cofactorCoeffs {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) {α : ℝ≥0}
    (u : DomainCkHolderSpace 2 α ⟨Ω, hΩ_open⟩ ℝ)
    {lam_U Lam_U : ℝ} (hlam_U : 0 < lam_U)
    (hell : UniformlyEllipticOn Ω (mongeAmpereCofactor u.toAmbientFun) lam_U Lam_U) :
    EllipticCoeffs m α Ω where
  a := fun x ↦ (hessianExtMatrix u x).adjugate
  b := fun _ ↦ 0
  c := fun _ ↦ 0
  lam := lam_U
  Lam := Lam_U
  M := cofactorCoeffM m ‖u‖₊
  lam_pos := hlam_U
  elliptic_lower := (cofactorCoeffs_props hΩ_open u hell).1
  elliptic_upper := (cofactorCoeffs_props hΩ_open u hell).2.1
  a_bound := (cofactorCoeffs_props hΩ_open u hell).2.2.1
  a_holder := (cofactorCoeffs_props hΩ_open u hell).2.2.2
  b_bound := fun _ _ ↦ by simp
  b_holder := HolderOnWith.of_dist_le fun _ _ _ _ ↦ by
    rw [dist_self]
    exact mul_nonneg (NNReal.coe_nonneg _) (Real.rpow_nonneg dist_nonneg _)
  c_nonneg := fun _ _ ↦ le_rfl
  c_bound := fun _ _ ↦ by simp
  c_holder := HolderOnWith.of_dist_le fun _ _ _ _ ↦ by
    rw [dist_self]
    exact mul_nonneg (NNReal.coe_nonneg _) (Real.rpow_nonneg dist_nonneg _)

@[simp]
theorem cofactorCoeffs_a_eq_adjugate {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) {α : ℝ≥0}
    (u : DomainCkHolderSpace 2 α ⟨Ω, hΩ_open⟩ ℝ)
    {lam_U Lam_U : ℝ} (hlam_U : 0 < lam_U)
    (hell : UniformlyEllipticOn Ω (mongeAmpereCofactor u.toAmbientFun) lam_U Lam_U)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (cofactorCoeffs hΩ_open u hlam_U hell).a x = (hessianExtMatrix u x).adjugate := by
  rw [cofactorCoeffs]

theorem cofactorCoeffs_a_eq_cofactor {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) {α : ℝ≥0}
    (u : DomainCkHolderSpace 2 α ⟨Ω, hΩ_open⟩ ℝ)
    {lam_U Lam_U : ℝ} (hlam_U : 0 < lam_U)
    (hell : UniformlyEllipticOn Ω (mongeAmpereCofactor u.toAmbientFun) lam_U Lam_U)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ Ω) :
    (cofactorCoeffs hΩ_open u hlam_U hell).a x = mongeAmpereCofactor u.toAmbientFun x := by
  rw [cofactorCoeffs_a_eq_adjugate, hessianExtMatrix_eq_mongeAmpereHessian u hx,
    ← mongeAmpereCofactor_def]

@[simp]
theorem cofactorCoeffs_b {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) {α : ℝ≥0}
    (u : DomainCkHolderSpace 2 α ⟨Ω, hΩ_open⟩ ℝ)
    {lam_U Lam_U : ℝ} (hlam_U : 0 < lam_U)
    (hell : UniformlyEllipticOn Ω (mongeAmpereCofactor u.toAmbientFun) lam_U Lam_U)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (cofactorCoeffs hΩ_open u hlam_U hell).b x = 0 := by
  rw [cofactorCoeffs]

@[simp]
theorem cofactorCoeffs_c {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) {α : ℝ≥0}
    (u : DomainCkHolderSpace 2 α ⟨Ω, hΩ_open⟩ ℝ)
    {lam_U Lam_U : ℝ} (hlam_U : 0 < lam_U)
    (hell : UniformlyEllipticOn Ω (mongeAmpereCofactor u.toAmbientFun) lam_U Lam_U)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (cofactorCoeffs hΩ_open u hlam_U hell).c x = 0 := by
  rw [cofactorCoeffs]

@[simp]
theorem cofactorCoeffs_lam {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) {α : ℝ≥0}
    (u : DomainCkHolderSpace 2 α ⟨Ω, hΩ_open⟩ ℝ)
    {lam_U Lam_U : ℝ} (hlam_U : 0 < lam_U)
    (hell : UniformlyEllipticOn Ω (mongeAmpereCofactor u.toAmbientFun) lam_U Lam_U) :
    (cofactorCoeffs hΩ_open u hlam_U hell).lam = lam_U := by
  rw [cofactorCoeffs]

@[simp]
theorem cofactorCoeffs_Lam {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) {α : ℝ≥0}
    (u : DomainCkHolderSpace 2 α ⟨Ω, hΩ_open⟩ ℝ)
    {lam_U Lam_U : ℝ} (hlam_U : 0 < lam_U)
    (hell : UniformlyEllipticOn Ω (mongeAmpereCofactor u.toAmbientFun) lam_U Lam_U) :
    (cofactorCoeffs hΩ_open u hlam_U hell).Lam = Lam_U := by
  rw [cofactorCoeffs]

@[simp]
theorem cofactorCoeffs_M {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) {α : ℝ≥0}
    (u : DomainCkHolderSpace 2 α ⟨Ω, hΩ_open⟩ ℝ)
    {lam_U Lam_U : ℝ} (hlam_U : 0 < lam_U)
    (hell : UniformlyEllipticOn Ω (mongeAmpereCofactor u.toAmbientFun) lam_U Lam_U) :
    (cofactorCoeffs hΩ_open u hlam_U hell).M = cofactorCoeffM m ‖u‖₊ := by
  rw [cofactorCoeffs]

/-- Every entry `mongeAmpereHessian u.toAmbientFun x i j` of a `C^{k+2,α}` function lies in
`LocalCkHolder k α ‖u‖₊ ‖u‖₊` on `Ω`. -/
theorem localCkHolder_mongeAmpereHessian_entry {m k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) {α : ℝ≥0}
    (u : DomainCkHolderSpace (k + 2) α ⟨Ω, hΩ_open⟩ ℝ) (i j : Fin (m + 1)) :
    LocalCkHolder k α ‖u‖₊ ‖u‖₊ (fun x ↦ mongeAmpereHessian u.toAmbientFun x i j) Ω := by
  have hu : LocalCkHolder (k + 2) α ‖u‖₊ ‖u‖₊ u.toAmbientFun Ω :=
    LocalCkHolder.of_domainCkHolder u
  have h2 : LocalCkHolder k α ‖u‖₊ ‖u‖₊ (fderiv ℝ (fderiv ℝ u.toAmbientFun)) Ω :=
    (hu.toFDeriv hΩ_open).toFDeriv hΩ_open
  let ev : (Euc m →L[ℝ] Euc m →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).comp
      (ContinuousLinearMap.apply ℝ (Euc m →L[ℝ] ℝ) (EuclideanSpace.single i (1 : ℝ)))
  have hev : ‖ev‖₊ ≤ 1 := by
    have hi : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
    have hj : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun B ↦ ?_
    rw [one_mul]
    calc ‖ev B‖ = ‖B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ := rfl
      _ ≤ ‖B (EuclideanSpace.single i 1)‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ := (B _).le_opNorm _
      _ = ‖B (EuclideanSpace.single i 1)‖ := by rw [hj, mul_one]
      _ ≤ ‖B‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ := B.le_opNorm _
      _ = ‖B‖ := by rw [hi, mul_one]
  have hcomp := (h2.comp_clm hΩ_open ev).mono Subset.rfl
    ((mul_le_mul_of_nonneg_right hev (zero_le (a := ‖u‖₊))).trans (by rw [one_mul]))
    ((mul_le_mul_of_nonneg_right hev (zero_le (a := ‖u‖₊))).trans (by rw [one_mul]))
  refine hcomp.congr hΩ_open fun x _ ↦ ?_
  exact mongeAmpereHessian_apply u.toAmbientFun x i j

/-- Uniform `LocalCkHolder k α` bound for cofactor entries
`mongeAmpereCofactor u.toAmbientFun x i j` of `u : DomainCkHolderSpace (k + 2) α`. -/
theorem localCkHolder_mongeAmpereCofactor_entry {m k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {α : ℝ≥0} (hα1 : α ≤ 1)
    (u : DomainCkHolderSpace (k + 2) α ⟨Ω, hΩ_open⟩ ℝ) (i j : Fin (m + 1)) :
    let D : ℝ≥0 := (Metric.diam Ω).toNNReal ^ ((1 : ℝ) - α)
    let p := detBound D k (m + 1) (max ‖u‖₊ 1) ‖u‖₊
    LocalCkHolder k α p.1 p.2 (fun x ↦ mongeAmpereCofactor u.toAmbientFun x i j) Ω := by
  have hH : ∀ r c : Fin (m + 1),
      LocalCkHolder k α ‖u‖₊ ‖u‖₊ (fun x ↦ mongeAmpereHessian u.toAmbientFun x r c) Ω :=
    fun r c ↦ localCkHolder_mongeAmpereHessian_entry hΩ_open u r c
  have had := LocalCkHolder.matrixAdjugate hΩ_open hΩ_conv hΩ_bdd hα1 hH i j
  refine had.congr hΩ_open fun x _ ↦ ?_
  rw [mongeAmpereCofactor_def]

end CofactorPackage

/-! ## Section 3: Openness of the `C^{4,α}` Monge–Ampère Dirichlet Map -/

section Openness

private lemma eq_of_toAmbientFun_add {m k : ℕ} {α : ℝ≥0}
    {Ω : Set (Euc m)} (hΩ_open : IsOpen Ω)
    (u v : DomainCkHolderSpace k α ⟨Ω, hΩ_open⟩ ℝ) {x : Euc m} (hx : x ∈ Ω) :
    (u + v).toAmbientFun =ᶠ[𝓝 x] fun y ↦ u.toAmbientFun y + v.toAmbientFun y :=
  Filter.eventually_of_mem (hΩ_open.mem_nhds hx) fun y hy ↦ by
    have hcl : y ∈ closure Ω := subset_closure hy
    change (u + v).toAmbientFun y = u.toAmbientFun y + v.toAmbientFun y
    rw [(u + v).toAmbientFun_of_mem hcl, u.toAmbientFun_of_mem hcl, v.toAmbientFun_of_mem hcl,
      DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe,
      DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.coe_add, Pi.add_apply]

private lemma mongeAmpereHessian_add_domainCk {m k : ℕ} (hk : 2 ≤ k) {α : ℝ≥0}
    {Ω : Set (Euc m)} (hΩ_open : IsOpen Ω)
    (u v : DomainCkHolderSpace k α ⟨Ω, hΩ_open⟩ ℝ) {x : Euc m} (hx : x ∈ Ω) :
    mongeAmpereHessian (u + v).toAmbientFun x =
      mongeAmpereHessian u.toAmbientFun x + mongeAmpereHessian v.toAmbientFun x := by
  have hev := eq_of_toAmbientFun_add hΩ_open u v hx
  have hu2 : ContDiffAt ℝ 2 u.toAmbientFun x :=
    (u.contDiffOn.of_le (by exact_mod_cast hk)).contDiffAt (hΩ_open.mem_nhds hx)
  have hv2 : ContDiffAt ℝ 2 v.toAmbientFun x :=
    (v.contDiffOn.of_le (by exact_mod_cast hk)).contDiffAt (hΩ_open.mem_nhds hx)
  have hfd_add : fderiv ℝ (fun y ↦ u.toAmbientFun y + v.toAmbientFun y) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ u.toAmbientFun y + fderiv ℝ v.toAmbientFun y := by
    filter_upwards [hu2.eventually (by norm_num) |>.mono fun y hy ↦
      hy.differentiableAt (by norm_num),
      hv2.eventually (by norm_num) |>.mono fun y hy ↦
        hy.differentiableAt (by norm_num)] with y huy hvy
    exact fderiv_add huy hvy
  have hd_u : DifferentiableAt ℝ (fderiv ℝ u.toAmbientFun) x :=
    (hu2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd_v : DifferentiableAt ℝ (fderiv ℝ v.toAmbientFun) x :=
    (hv2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  ext i j
  simp only [Matrix.add_apply, mongeAmpereHessian_apply]
  rw [hev.fderiv.fderiv_eq, hfd_add.fderiv_eq]
  change (fderiv ℝ (fderiv ℝ u.toAmbientFun + fderiv ℝ v.toAmbientFun) x)
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = _
  rw [fderiv_add hd_u hd_v]
  simp

private lemma mongeAmpereHessian_sub_domainCk {m k : ℕ} (hk : 2 ≤ k) {α : ℝ≥0}
    {Ω : Set (Euc m)} (hΩ_open : IsOpen Ω)
    (u v : DomainCkHolderSpace k α ⟨Ω, hΩ_open⟩ ℝ) {x : Euc m} (hx : x ∈ Ω) :
    mongeAmpereHessian (u - v).toAmbientFun x =
      mongeAmpereHessian u.toAmbientFun x - mongeAmpereHessian v.toAmbientFun x := by
  have h := mongeAmpereHessian_add_domainCk hk hΩ_open (u - v) v hx
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-- Scale-normalized triple product bound in `LocalCkHolder k α` avoiding unfolding `bilinBound`:
if `f` has `LocalCkHolder k α s s`, `g` has `LocalCkHolder k α t t`, and `h` has
`LocalCkHolder k α P₁ P₂`, then `f * g * h` has `LocalCkHolder k α ((s * t) * Q₁) ((s * t) * Q₂)`
with `(Q₁, Q₂)` depending ONLY on `(W, k, α, P₁, P₂)`. -/
private lemma localCkHolder_mul3_homog {m k : ℕ} {α s t P₁ P₂ : ℝ≥0} {W : Set (Euc m)}
    (hW_open : IsOpen W) (hW_conv : Convex ℝ W) (hW_bdd : Bornology.IsBounded W) (hα1 : α ≤ 1)
    {f g h : Euc m → ℝ}
    (hf : LocalCkHolder k α s s f W) (hg : LocalCkHolder k α t t g W)
    (hh : LocalCkHolder k α P₁ P₂ h W) :
    let D : ℝ≥0 := (Metric.diam W).toNNReal ^ ((1 : ℝ) - α)
    let p12 := bilinBound D 1 k 1 1 1 1
    let q := bilinBound D 1 k p12.1 p12.2 P₁ P₂
    LocalCkHolder k α ((s * t) * q.1) ((s * t) * q.2) (fun x ↦ f x * g x * h x) W := by
  dsimp only
  let D : ℝ≥0 := (Metric.diam W).toNNReal ^ ((1 : ℝ) - α)
  let p12 := bilinBound D 1 k 1 1 1 1
  let q := bilinBound D 1 k p12.1 p12.2 P₁ P₂
  by_cases hs : s = 0
  · subst hs
    have hf0 : ∀ x ∈ W, f x = 0 := fun x hx ↦ by
      have h0 := hf.norm_le 0 (Nat.zero_le _) x hx
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, NNReal.coe_zero] at h0
      exact abs_eq_zero.1 (le_antisymm h0 (abs_nonneg _))
    simpa only [zero_mul, nnNorm_zero] using
      (LocalCkHolder.const k α (0 : ℝ) W).congr hW_open fun x hx ↦ by
        simp [hf0 x hx]
  · by_cases ht : t = 0
    · subst ht
      have hg0 : ∀ x ∈ W, g x = 0 := fun x hx ↦ by
        have h0 := hg.norm_le 0 (Nat.zero_le _) x hx
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, NNReal.coe_zero] at h0
        exact abs_eq_zero.1 (le_antisymm h0 (abs_nonneg _))
      simpa only [mul_zero, zero_mul, nnNorm_zero] using
        (LocalCkHolder.const k α (0 : ℝ) W).congr hW_open fun x hx ↦ by
          simp [hg0 x hx]
    · have hs_pos : (0 : ℝ) < (s : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs)
      have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
      have hsf : LocalCkHolder k α 1 1 (fun x ↦ (s : ℝ)⁻¹ * f x) W := by
        have h1 := hf.const_smul hW_open (s : ℝ)⁻¹
        have hnn : ‖(s : ℝ)⁻¹‖₊ * s = 1 := by
          rw [← NNReal.coe_inj, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs,
            abs_of_pos (inv_pos.2 hs_pos), inv_mul_cancel₀ hs_pos.ne', NNReal.coe_one]
        simpa only [smul_eq_mul, hnn] using h1
      have htg : LocalCkHolder k α 1 1 (fun x ↦ (t : ℝ)⁻¹ * g x) W := by
        have h1 := hg.const_smul hW_open (t : ℝ)⁻¹
        have hnn : ‖(t : ℝ)⁻¹‖₊ * t = 1 := by
          rw [← NNReal.coe_inj, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs,
            abs_of_pos (inv_pos.2 ht_pos), inv_mul_cancel₀ ht_pos.ne', NNReal.coe_one]
        simpa only [smul_eq_mul, hnn] using h1
      have hfg := hsf.mul hW_open hW_conv hW_bdd hα1 htg
      have hfgh := hfg.mul hW_open hW_conv hW_bdd hα1 hh
      have hscale := hfgh.const_smul hW_open ((s * t : ℝ≥0) : ℝ)
      have hnn : ‖((s * t : ℝ≥0) : ℝ)‖₊ = s * t := by
        rw [← NNReal.coe_inj, coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
      rw [hnn] at hscale
      refine hscale.congr hW_open fun x _ ↦ ?_
      simp only [smul_eq_mul, NNReal.coe_mul]
      field_simp [hs_pos.ne', ht_pos.ne']

/-- **Openness of the `C^{4,α}` Monge–Ampère Dirichlet map** via direct Banach contraction:
around any strictly convex `u₀ : DomainCkHolderSpace 4 α` with uniformly elliptic Hessian and
cofactor on a bounded uniformly convex `C⁵` domain `Ω ⊆ ℝ^{m+1}` (`0 < α < 1`), every right-hand
side `g : DomainCkHolderSpace 2 α` sufficiently close to `g₀ = mongeAmpereDet u₀` admits a
convex `C^{4,α}` solution `u` with `u = u₀` on `frontier Ω` and `mongeAmpereDet u = g` on `Ω`. -/
theorem exists_mongeAmpere_perturb_c4alpha {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (u₀ : DomainCkHolderSpace 4 α ⟨Ω, hΩ.isOpen⟩ ℝ)
    {lam_H Lam_H lam_U Lam_U : ℝ}
    (hlam_H : 0 < lam_H) (hlam_U : 0 < lam_U)
    (hell_H : UniformlyEllipticOn Ω (mongeAmpereHessian u₀.toAmbientFun) lam_H Lam_H)
    (hell_U : UniformlyEllipticOn Ω (mongeAmpereCofactor u₀.toAmbientFun) lam_U Lam_U)
    (g₀ : DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ)
    (hg₀ : ∀ x (hx : x ∈ Ω), mongeAmpereDet u₀.toAmbientFun x = g₀ ⟨x, subset_closure hx⟩) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ g : DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ,
        ‖g - g₀‖ ≤ δ →
        ∃ u : DomainCkHolderSpace 4 α ⟨Ω, hΩ.isOpen⟩ ℝ,
          ConvexOn ℝ Ω u.toAmbientFun ∧
          (∀ x (hx : x ∈ frontier Ω),
            u ⟨x, frontier_subset_closure hx⟩ = u₀ ⟨x, frontier_subset_closure hx⟩) ∧
          (∀ x (hx : x ∈ Ω), mongeAmpereDet u.toAmbientFun x = g ⟨x, subset_closure hx⟩) := by
  classical
  -- Step 1: Embed `u₀` to `C^{2,α}` and build the cofactor elliptic operator `L`.
  let incl24 : DomainCkHolderSpace 4 α ⟨Ω, hΩ.isOpen⟩ ℝ →L[ℝ]
      DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ :=
    (DomainCkHolderSpace.inclusionOrderL (k := 2) hΩ.isBounded hΩ.convex hα1.le).comp
      (DomainCkHolderSpace.inclusionOrderL (k := 3) hΩ.isBounded hΩ.convex hα1.le)
  let u₂₀ : DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ := incl24 u₀
  have hu20_ev : ∀ x ∈ Ω, u₂₀.toAmbientFun =ᶠ[𝓝 x] u₀.toAmbientFun := fun x hx ↦
    Filter.eventually_of_mem (hΩ.isOpen.mem_nhds hx) fun y hy ↦ by
      rw [u₂₀.toAmbientFun_of_mem (subset_closure hy), u₀.toAmbientFun_of_mem (subset_closure hy),
        DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe]
      simp only [u₂₀, incl24, ContinuousLinearMap.comp_apply,
        DomainCkHolderSpace.inclusionOrderL_apply]
  have hu20_hess : ∀ x ∈ Ω, mongeAmpereHessian u₂₀.toAmbientFun x =
      mongeAmpereHessian u₀.toAmbientFun x := fun x hx ↦ by
    ext i j
    rw [mongeAmpereHessian_apply, mongeAmpereHessian_apply, (hu20_ev x hx).fderiv.fderiv_eq]
  have hu20_cof : ∀ x ∈ Ω, mongeAmpereCofactor u₂₀.toAmbientFun x =
      mongeAmpereCofactor u₀.toAmbientFun x := fun x hx ↦ by
    rw [mongeAmpereCofactor_def, mongeAmpereCofactor_def, hu20_hess x hx]
  have hell_U' : UniformlyEllipticOn Ω (mongeAmpereCofactor u₂₀.toAmbientFun) lam_U Lam_U := by
    rw [uniformlyEllipticOn_iff] at hell_U ⊢
    refine ⟨hell_U.1, hell_U.2.1, fun x hx ↦ ?_⟩
    rw [hu20_cof x hx]
    exact hell_U.2.2 hx
  let E : EllipticCoeffs m α Ω := cofactorCoeffs hΩ.isOpen u₂₀ hlam_U hell_U'
  let D : ℝ≥0 := (Metric.diam Ω).toNNReal ^ ((1 : ℝ) - α)
  let p_cof := detBound D 2 (m + 1) (max ‖u₀‖₊ 1) ‖u₀‖₊
  let M_a : ℝ≥0 := max p_cof.1 p_cof.2
  have ha_reg : ∀ i j, LocalCkHolder 2 α M_a M_a (fun x ↦ E.a x i j) Ω := fun i j ↦ by
    have hloc := (localCkHolder_mongeAmpereCofactor_entry hΩ.isOpen hΩ.convex hΩ.isBounded
      hα1.le (k := 2) u₀ i j).mono Subset.rfl (le_max_left p_cof.1 p_cof.2)
      (le_max_right p_cof.1 p_cof.2)
    refine hloc.congr hΩ.isOpen fun x hx ↦ ?_
    change E.a x i j = mongeAmpereCofactor u₀.toAmbientFun x i j
    rw [cofactorCoeffs_a_eq_cofactor hΩ.isOpen u₂₀ hlam_U hell_U' hx, hu20_cof x hx]
  -- Step 2: Invert `L = principalNonDivZeroCLM4` using the open mapping theorem.
  let Z₀ := DomainCkHolderSpace.zeroBoundarySubmodule 4 α ⟨Ω, hΩ.isOpen⟩ ℝ
  let L : Z₀ →L[ℝ] DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ :=
    principalNonDivZeroCLM4 hΩ hα hα1.le E ha_reg
  have hbij : Function.Bijective L :=
    bijective_principalNonDivZeroCLM4 hΩ hα hα1 E
      (fun x _ ↦ cofactorCoeffs_b hΩ.isOpen u₂₀ hlam_U hell_U' x)
      (fun x _ ↦ cofactorCoeffs_c hΩ.isOpen u₂₀ hlam_U hell_U' x) ha_reg
  let e : Z₀ ≃L[ℝ] DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ :=
    ContinuousLinearEquiv.ofBijective L
      (LinearMap.ker_eq_bot.2 hbij.1) (LinearMap.range_eq_top.2 hbij.2)
  let Linv : DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ →L[ℝ] Z₀ := e.symm.toContinuousLinearMap
  have hL_Linv : ∀ y, L (Linv y) = y := fun y ↦
    ContinuousLinearEquiv.ofBijective_apply_symm_apply L _ _ y
  -- Step 3: Build the nonlinear remainder `rem : Z₀ → DomainCkHolderSpace 2 α`.
  let remRaw : Z₀ → Euc m → ℝ := fun v x ↦
    mongeAmpereDet (u₀ + v.val).toAmbientFun x - mongeAmpereDet u₀.toAmbientFun x -
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        mongeAmpereCofactor u₀.toAmbientFun x i j * mongeAmpereHessian v.val.toAmbientFun x i j
  have hrem_exists : ∀ v : Z₀, ∃ f : DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ,
      ∀ x (hx : x ∈ Ω), f ⟨x, subset_closure hx⟩ = remRaw v x := fun v ↦ by
    have hHuv : ∀ i j, LocalCkHolder 2 α ‖u₀ + v.val‖₊ ‖u₀ + v.val‖₊
        (fun x ↦ mongeAmpereHessian (u₀ + v.val).toAmbientFun x i j) Ω :=
      fun i j ↦ localCkHolder_mongeAmpereHessian_entry hΩ.isOpen (u₀ + v.val) i j
    have hdet1 := (LocalCkHolder.matrixDet hΩ.isOpen hΩ.convex hΩ.isBounded hα1.le hHuv).congr
      hΩ.isOpen fun x _ ↦ (det_mongeAmpereHessian _ x).symm
    have hHu0 : ∀ i j, LocalCkHolder 2 α ‖u₀‖₊ ‖u₀‖₊
        (fun x ↦ mongeAmpereHessian u₀.toAmbientFun x i j) Ω :=
      fun i j ↦ localCkHolder_mongeAmpereHessian_entry hΩ.isOpen u₀ i j
    have hdet0 := (LocalCkHolder.matrixDet hΩ.isOpen hΩ.convex hΩ.isBounded hα1.le hHu0).congr
      hΩ.isOpen fun x _ ↦ (det_mongeAmpereHessian _ x).symm
    have hs_loc := LocalCkHolder.sum (s := (Finset.univ : Finset (Fin (m + 1)))) hΩ.isOpen
      fun i _ ↦ LocalCkHolder.sum (s := (Finset.univ : Finset (Fin (m + 1)))) hΩ.isOpen fun j _ ↦
        (localCkHolder_mongeAmpereCofactor_entry hΩ.isOpen hΩ.convex hΩ.isBounded hα1.le
          (k := 2) u₀ i j).mul hΩ.isOpen hΩ.convex hΩ.isBounded hα1.le
          (localCkHolder_mongeAmpereHessian_entry hΩ.isOpen v.val i j)
    have hloc := (hdet1.sub hΩ.isOpen hdet0).sub hΩ.isOpen hs_loc
    obtain ⟨f, hf_eq, _⟩ := exists_domainCkHolder_of_localCkHolder hΩ.isOpen hΩ.convex hα hloc
    exact ⟨f, hf_eq⟩
  let rem : Z₀ → DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ := fun v ↦ (hrem_exists v).choose
  have hrem_mem : ∀ v : Z₀, ∀ x (hx : x ∈ Ω),
      rem v ⟨x, subset_closure hx⟩ = remRaw v x := fun v x hx ↦ (hrem_exists v).choose_spec x hx
  have hrem_zero : rem 0 = 0 := by
    have hdense : Dense {z : closure Ω | z.val ∈ Ω} := dense_open_in_closure Ω
    have hcont : Continuous (fun z : closure Ω ↦ rem 0 z) :=
      (continuousOn_iff_continuous_domRestrict.1 (rem 0).continuousOn_closure).congr fun z ↦ by
        change (rem 0).toAmbientFun z.val = rem 0 z
        rw [(rem 0).toAmbientFun_of_mem z.property, DomainCkHolderSpace.toFun_eq_coe]
    have hcl : IsClosed {z : closure Ω | rem 0 z = 0} := isClosed_eq hcont continuous_const
    have hsub : {z : closure Ω | z.val ∈ Ω} ⊆ {z : closure Ω | rem 0 z = 0} := fun z hz ↦ by
      change rem 0 z = 0
      cases z with
      | mk x hx =>
        rw [hrem_mem 0 x hz]
        dsimp only [remRaw]
        have hadd : (u₀ + (0 : Z₀).val) = u₀ := add_zero u₀
        have hzero_hess : ∀ i j, mongeAmpereHessian (0 : Z₀).val.toAmbientFun x i j = 0 := by
          intro i j
          have hz_ev : (0 : Z₀).val.toAmbientFun =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) :=
            Filter.eventually_of_mem (hΩ.isOpen.mem_nhds hz) fun y hy ↦ by
              rw [(0 : Z₀).val.toAmbientFun_of_mem (subset_closure hy),
                DomainCkHolderSpace.toFun_eq_coe]
              simp only [ZeroMemClass.coe_zero, DomainCkHolderSpace.coe_zero, Pi.zero_apply]
          rw [mongeAmpereHessian_apply, hz_ev.fderiv.fderiv_eq]; simp
        rw [hadd, sub_self, zero_sub, neg_eq_zero]
        exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
          rw [hzero_hess i j, mul_zero]
    refine DomainCkHolderSpace.ext fun z ↦ ?_
    rw [DomainCkHolderSpace.coe_zero, Pi.zero_apply]
    have hmem : z ∈ closure {z : closure Ω | z.val ∈ Ω} := by
        rw [hdense.closure_eq]; exact mem_univ z
    exact closure_minimal hsub hcl hmem
  -- Step 4: Lipschitz estimate `‖rem w - rem v‖ ≤ C_R * r * ‖w - v‖` on `closedBall 0 r` (`r ≤ 1`).
  let B_H : ℝ≥0 := max (‖u₀‖₊ + 1) 1
  let P_prod := finProdBound D 2 (m + 1) B_H B_H
  let p12 := bilinBound D 1 2 1 1 1 1
  let q_term := bilinBound D 1 2 p12.1 p12.2 P_prod.1 P_prod.2
  let N_terms : ℝ≥0 := (Nat.factorial (m + 1) : ℝ≥0) * ((m + 1 : ℕ) : ℝ≥0) * (m : ℝ≥0)
  let C_R : ℝ := 3 * ((N_terms * q_term.1 : ℝ≥0) : ℝ) + ((N_terms * q_term.2 : ℝ≥0) : ℝ)
  have hCR_nn : 0 ≤ C_R := by positivity
  have hrem_lip : ∀ {r : ℝ}, 0 ≤ r → r ≤ 1 →
      ∀ v w : Z₀, v ∈ closedBall (0 : Z₀) r → w ∈ closedBall (0 : Z₀) r →
        ‖rem w - rem v‖ ≤ C_R * r * ‖w - v‖ := by
    intro r hr0 hr1 v w hv hw
    have hv_norm : ‖v.val‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hv
    have hw_norm : ‖w.val‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hw
    have hv_nn : ‖v.val‖₊ ≤ r.toNNReal := by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal r hr0]; exact hv_norm
    have hw_nn : ‖w.val‖₊ ≤ r.toNNReal := by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal r hr0]; exact hw_norm
    have hrem_diff_eq : ∀ x ∈ Ω,
        (rem w - rem v).toAmbientFun x =
          ∑ σ : Equiv.Perm (Fin (m + 1)), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∑ k : Fin (m + 1), ∑ j ∈ Finset.univ.erase k,
              (mongeAmpereHessian (w.val - v.val).toAmbientFun x (σ k) k) *
              (if j < k then mongeAmpereHessian w.val.toAmbientFun x (σ j) j
               else mongeAmpereHessian v.val.toAmbientFun x (σ j) j) *
              ∏ i : Fin (m + 1),
                (if i = k ∨ i = j then (1 : ℝ) else
                  if i < j then
                    (if i < k then
                      mongeAmpereHessian u₀.toAmbientFun x (σ i) i +
                        mongeAmpereHessian w.val.toAmbientFun x (σ i) i
                     else
                      mongeAmpereHessian u₀.toAmbientFun x (σ i) i +
                        mongeAmpereHessian v.val.toAmbientFun x (σ i) i)
                   else mongeAmpereHessian u₀.toAmbientFun x (σ i) i) := by
      intro x hx
      have hsub_val : (rem w - rem v) ⟨x, subset_closure hx⟩ =
          rem w ⟨x, subset_closure hx⟩ - rem v ⟨x, subset_closure hx⟩ := by
        rw [sub_eq_add_neg, ← neg_one_smul ℝ (rem v), DomainCkHolderSpace.coe_add,
          DomainCkHolderSpace.coe_smul]
        simp [sub_eq_add_neg]
      rw [(rem w - rem v).toAmbientFun_of_mem (subset_closure hx),
        DomainCkHolderSpace.toFun_eq_coe, hsub_val, hrem_mem w x hx, hrem_mem v x hx]
      dsimp only [remRaw]
      have hsym : (mongeAmpereHessian u₀.toAmbientFun x).IsSymm :=
        mongeAmpereHessian_isSymm
          ((u₀.contDiffOn.of_le (by norm_num)).contDiffAt (hΩ.isOpen.mem_nhds hx))
      have hHw : mongeAmpereDet (u₀ + w.val).toAmbientFun x =
          (mongeAmpereHessian u₀.toAmbientFun x + mongeAmpereHessian w.val.toAmbientFun x).det := by
        rw [← det_mongeAmpereHessian,
          mongeAmpereHessian_add_domainCk (by omega) hΩ.isOpen u₀ w.val hx]
      have hHv : mongeAmpereDet (u₀ + v.val).toAmbientFun x =
          (mongeAmpereHessian u₀.toAmbientFun x + mongeAmpereHessian v.val.toAmbientFun x).det := by
        rw [← det_mongeAmpereHessian,
          mongeAmpereHessian_add_domainCk (by omega) hΩ.isOpen u₀ v.val hx]
      have hlin_sub :
          (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            mongeAmpereCofactor u₀.toAmbientFun x i j * mongeAmpereHessian w.val.toAmbientFun x i
                j) -
          (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            mongeAmpereCofactor u₀.toAmbientFun x i j * mongeAmpereHessian v.val.toAmbientFun x i
                j) =
          ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            (mongeAmpereHessian u₀.toAmbientFun x).adjugate i j *
              (mongeAmpereHessian w.val.toAmbientFun x i j -
                mongeAmpereHessian v.val.toAmbientFun x i j) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mongeAmpereCofactor_def, ← mul_sub]
      have hstep :
          mongeAmpereDet (u₀ + w.val).toAmbientFun x - mongeAmpereDet u₀.toAmbientFun x -
            ∑ i, ∑ j, mongeAmpereCofactor u₀.toAmbientFun x i j *
              mongeAmpereHessian w.val.toAmbientFun x i j -
          (mongeAmpereDet (u₀ + v.val).toAmbientFun x - mongeAmpereDet u₀.toAmbientFun x -
            ∑ i, ∑ j, mongeAmpereCofactor u₀.toAmbientFun x i j *
              mongeAmpereHessian v.val.toAmbientFun x i j) =
          (mongeAmpereHessian u₀.toAmbientFun x + mongeAmpereHessian w.val.toAmbientFun x).det -
            (mongeAmpereHessian u₀.toAmbientFun x + mongeAmpereHessian v.val.toAmbientFun x).det -
            ∑ i, ∑ j, (mongeAmpereHessian u₀.toAmbientFun x).adjugate i j *
              (mongeAmpereHessian w.val.toAmbientFun x i j -
                mongeAmpereHessian v.val.toAmbientFun x i j) := by
        rw [hHw, hHv, ← hlin_sub]; ring
      rw [hstep, det_add_sub_add_sub_linear hsym
        (mongeAmpereHessian v.val.toAmbientFun x) (mongeAmpereHessian w.val.toAmbientFun x)]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      have hsub_ent : mongeAmpereHessian (w.val - v.val).toAmbientFun x (σ k) k =
          mongeAmpereHessian w.val.toAmbientFun x (σ k) k -
            mongeAmpereHessian v.val.toAmbientFun x (σ k) k := by
        rw [mongeAmpereHessian_sub_domainCk (by omega) hΩ.isOpen w.val v.val hx, Matrix.sub_apply]
      rw [hsub_ent]
      congr 1
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ i = k ∨ i = j)]
      have hfilt1 : ∏ i ∈ Finset.univ.filter (fun i ↦ i = k ∨ i = j),
          (if i = k ∨ i = j then (1 : ℝ) else
            if i < j then
              (if i < k then
                mongeAmpereHessian u₀.toAmbientFun x (σ i) i +
                  mongeAmpereHessian w.val.toAmbientFun x (σ i) i
               else
                mongeAmpereHessian u₀.toAmbientFun x (σ i) i +
                  mongeAmpereHessian v.val.toAmbientFun x (σ i) i)
            else mongeAmpereHessian u₀.toAmbientFun x (σ i) i) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by
          have hmem := (Finset.mem_filter.1 hi).2
          simp only [hmem, ↓reduceIte]
      rw [hfilt1, one_mul]
      have hset : Finset.univ.filter (fun i : Fin (m + 1) ↦ ¬(i = k ∨ i = j)) =
          (Finset.univ.erase k).erase j := by
        ext i; simp [and_comm]
      rw [hset]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hnj : i ≠ j := Finset.ne_of_mem_erase hi
      have hnk : i ≠ k := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
      have hne : ¬(i = k ∨ i = j) := not_or.2 ⟨hnk, hnj⟩
      simp only [hne, ↓reduceIte]
    let s_nn : ℝ≥0 := ‖w - v‖₊
    have hs_eq : ‖w.val - v.val‖₊ = s_nn := rfl
    have hterm_loc : ∀ (σ : Equiv.Perm (Fin (m + 1))) (k : Fin (m + 1))
        (j : Fin (m + 1)), j ∈ Finset.univ.erase k →
        LocalCkHolder 2 α ((s_nn * r.toNNReal) * q_term.1) ((s_nn * r.toNNReal) * q_term.2)
          (fun x ↦
            mongeAmpereHessian (w.val - v.val).toAmbientFun x (σ k) k *
              (if j < k then mongeAmpereHessian w.val.toAmbientFun x (σ j) j
               else mongeAmpereHessian v.val.toAmbientFun x (σ j) j) *
              ∏ i : Fin (m + 1),
                (if i = k ∨ i = j then (1 : ℝ) else
                  if i < j then
                    (if i < k then
                      mongeAmpereHessian u₀.toAmbientFun x (σ i) i +
                        mongeAmpereHessian w.val.toAmbientFun x (σ i) i
                     else
                      mongeAmpereHessian u₀.toAmbientFun x (σ i) i +
                        mongeAmpereHessian v.val.toAmbientFun x (σ i) i)
                   else mongeAmpereHessian u₀.toAmbientFun x (σ i) i)) Ω := by
      intro σ k j _
      have hf_loc : LocalCkHolder 2 α s_nn s_nn
          (fun x ↦ mongeAmpereHessian (w.val - v.val).toAmbientFun x (σ k) k) Ω :=
        hs_eq ▸ localCkHolder_mongeAmpereHessian_entry hΩ.isOpen (w.val - v.val) (σ k) k
      have hg_loc : LocalCkHolder 2 α r.toNNReal r.toNNReal
          (fun x ↦ if j < k then mongeAmpereHessian w.val.toAmbientFun x (σ j) j
            else mongeAmpereHessian v.val.toAmbientFun x (σ j) j) Ω := by
        by_cases hjk : j < k
        · simpa only [hjk, ↓reduceIte] using
            (localCkHolder_mongeAmpereHessian_entry hΩ.isOpen w.val (σ j) j).mono
              Subset.rfl hw_nn hw_nn
        · simpa only [hjk, ↓reduceIte] using
            (localCkHolder_mongeAmpereHessian_entry hΩ.isOpen v.val (σ j) j).mono
              Subset.rfl hv_nn hv_nn
      have hfactor : ∀ i : Fin (m + 1), LocalCkHolder 2 α B_H B_H
          (fun x ↦ if i = k ∨ i = j then (1 : ℝ) else
            if i < j then
              (if i < k then
                mongeAmpereHessian u₀.toAmbientFun x (σ i) i +
                  mongeAmpereHessian w.val.toAmbientFun x (σ i) i
               else
                mongeAmpereHessian u₀.toAmbientFun x (σ i) i +
                  mongeAmpereHessian v.val.toAmbientFun x (σ i) i)
            else mongeAmpereHessian u₀.toAmbientFun x (σ i) i) Ω := fun i ↦ by
        by_cases hij : i = k ∨ i = j
        · simp only [hij, ↓reduceIte]
          exact (LocalCkHolder.const 2 α (1 : ℝ) Ω).mono Subset.rfl
            (by rw [nnNorm_one]; exact le_max_right (‖u₀‖₊ + 1) 1) (zero_le (a := B_H))
        · simp only [hij, ↓reduceIte]
          by_cases hlt : i < j
          · simp only [hlt, ↓reduceIte]
            by_cases hlk : i < k
            · simp only [hlk, ↓reduceIte]
              have hw1 : ‖w.val‖₊ ≤ 1 := by
                rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]; exact hw_norm.trans hr1
              exact ((localCkHolder_mongeAmpereHessian_entry hΩ.isOpen u₀ (σ i) i).add hΩ.isOpen
                (localCkHolder_mongeAmpereHessian_entry hΩ.isOpen w.val (σ i) i)).mono Subset.rfl
                ((add_le_add le_rfl hw1).trans (le_max_left _ _))
                ((add_le_add le_rfl hw1).trans (le_max_left _ _))
            · simp only [hlk, ↓reduceIte]
              have hv1 : ‖v.val‖₊ ≤ 1 := by
                rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]; exact hv_norm.trans hr1
              exact ((localCkHolder_mongeAmpereHessian_entry hΩ.isOpen u₀ (σ i) i).add hΩ.isOpen
                (localCkHolder_mongeAmpereHessian_entry hΩ.isOpen v.val (σ i) i)).mono Subset.rfl
                ((add_le_add le_rfl hv1).trans (le_max_left _ _))
                ((add_le_add le_rfl hv1).trans (le_max_left _ _))
          · simp only [hlt, ↓reduceIte]
            exact (localCkHolder_mongeAmpereHessian_entry hΩ.isOpen u₀ (σ i) i).mono Subset.rfl
              ((le_self_add).trans (le_max_left _ _))
              ((le_self_add).trans (le_max_left _ _))
      have hh_loc := LocalCkHolder.finProd hΩ.isOpen hΩ.convex hΩ.isBounded hα1.le hfactor
      exact localCkHolder_mul3_homog hΩ.isOpen hΩ.convex hΩ.isBounded hα1.le hf_loc hg_loc hh_loc
    have hsum_loc : LocalCkHolder 2 α
        (N_terms * ((s_nn * r.toNNReal) * q_term.1))
        (N_terms * ((s_nn * r.toNNReal) * q_term.2))
        (rem w - rem v).toAmbientFun Ω := by
      have hper : ∀ σ : Equiv.Perm (Fin (m + 1)),
          LocalCkHolder 2 α
            (((m + 1 : ℕ) : ℝ≥0) * (m : ℝ≥0) * ((s_nn * r.toNNReal) * q_term.1))
            (((m + 1 : ℕ) : ℝ≥0) * (m : ℝ≥0) * ((s_nn * r.toNNReal) * q_term.2))
            (fun x ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) *
              ∑ k : Fin (m + 1), ∑ j ∈ Finset.univ.erase k,
                mongeAmpereHessian (w.val - v.val).toAmbientFun x (σ k) k *
                  (if j < k then mongeAmpereHessian w.val.toAmbientFun x (σ j) j
                   else mongeAmpereHessian v.val.toAmbientFun x (σ j) j) *
                  ∏ i : Fin (m + 1),
                    (if i = k ∨ i = j then (1 : ℝ) else
                      if i < j then
                        (if i < k then
                          mongeAmpereHessian u₀.toAmbientFun x (σ i) i +
                            mongeAmpereHessian w.val.toAmbientFun x (σ i) i
                         else
                          mongeAmpereHessian u₀.toAmbientFun x (σ i) i +
                            mongeAmpereHessian v.val.toAmbientFun x (σ i) i)
                       else mongeAmpereHessian u₀.toAmbientFun x (σ i) i)) Ω := fun σ ↦ by
        have hk_sum : LocalCkHolder 2 α
            (∑ k : Fin (m + 1), ∑ _j ∈ Finset.univ.erase k, ((s_nn * r.toNNReal) * q_term.1))
            (∑ k : Fin (m + 1), ∑ _j ∈ Finset.univ.erase k, ((s_nn * r.toNNReal) * q_term.2))
            (fun x ↦ ∑ k : Fin (m + 1), ∑ j ∈ Finset.univ.erase k,
              mongeAmpereHessian (w.val - v.val).toAmbientFun x (σ k) k *
                (if j < k then mongeAmpereHessian w.val.toAmbientFun x (σ j) j
                 else mongeAmpereHessian v.val.toAmbientFun x (σ j) j) *
                ∏ i : Fin (m + 1),
                  (if i = k ∨ i = j then (1 : ℝ) else
                    if i < j then
                      (if i < k then
                        mongeAmpereHessian u₀.toAmbientFun x (σ i) i +
                          mongeAmpereHessian w.val.toAmbientFun x (σ i) i
                       else
                        mongeAmpereHessian u₀.toAmbientFun x (σ i) i +
                          mongeAmpereHessian v.val.toAmbientFun x (σ i) i)
                     else mongeAmpereHessian u₀.toAmbientFun x (σ i) i)) Ω :=
          LocalCkHolder.sum Finset.univ hΩ.isOpen fun k _ ↦
            LocalCkHolder.sum (Finset.univ.erase k) hΩ.isOpen fun j hj ↦ hterm_loc σ k j hj
        have hcard : ∀ c : ℝ≥0,
            ∑ k : Fin (m + 1), ∑ _j ∈ Finset.univ.erase k, c =
              ((m + 1 : ℕ) : ℝ≥0) * (m : ℝ≥0) * c := fun c ↦ by
          simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
          ring
        rw [hcard, hcard] at hk_sum
        have hsm := hk_sum.const_smul hΩ.isOpen ((Equiv.Perm.sign σ : ℤ) : ℝ)
        have hnorm : ‖((Equiv.Perm.sign σ : ℤ) : ℝ)‖₊ = 1 := by
          rw [← NNReal.coe_inj, coe_nnNorm, NNReal.coe_one, Real.norm_eq_abs]
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        simpa only [smul_eq_mul, hnorm, one_mul] using hsm
      have hall := LocalCkHolder.sum (Finset.univ : Finset (Equiv.Perm (Fin (m + 1))))
        hΩ.isOpen fun σ _ ↦ hper σ
      have hcard_all : ∀ c : ℝ≥0,
          ∑ _σ : Equiv.Perm (Fin (m + 1)), (((m + 1 : ℕ) : ℝ≥0) * (m : ℝ≥0) * c) =
            N_terms * c := fun c ↦ by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul, N_terms]
        ring
      rw [hcard_all, hcard_all] at hall
      exact hall.congr hΩ.isOpen hrem_diff_eq
    have hnorm := norm_domainCkHolder_le_of_localCkHolder hΩ.isOpen (rem w - rem v) hsum_loc
    refine hnorm.trans (le_of_eq ?_)
    push_cast
    dsimp only [C_R]
    rw [Real.coe_toNNReal r hr0]
    have hsn : (s_nn : ℝ) = ‖w - v‖ := rfl
    rw [hsn]
    push_cast
    ring
  -- Step 5: Pick radius `r` and perturbation bound `δ`, apply Banach contraction.
  let K_L : ℝ := max ‖Linv‖ 1
  have hKL_pos : 0 < K_L := lt_of_lt_of_le one_pos (le_max_right _ _)
  let C_R' : ℝ := max C_R 1
  have hCR'_pos : 0 < C_R' := lt_of_lt_of_le one_pos (le_max_right _ _)
  let r : ℝ := min 1 (min (lam_H / 2) (1 / (2 * K_L * C_R')))
  have hr_pos : 0 < r := lt_min one_pos (lt_min (half_pos hlam_H) (by positivity))
  have hr_le1 : r ≤ 1 := min_le_left _ _
  have hr_lam : r ≤ lam_H / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr_contr : ‖Linv‖ * C_R * r ≤ 1 / 2 := by
    have hr3 : r ≤ 1 / (2 * K_L * C_R') := (min_le_right _ _).trans (min_le_right _ _)
    have h1 : ‖Linv‖ * C_R * r ≤ K_L * C_R' * r := by
      gcongr
      · exact le_max_left _ _
      · exact le_max_left _ _
    have h2 : K_L * C_R' * (1 / (2 * K_L * C_R')) = 1 / 2 := by
      field_simp [hKL_pos.ne', hCR'_pos.ne']
    calc ‖Linv‖ * C_R * r
        ≤ K_L * C_R' * r := h1
      _ ≤ K_L * C_R' * (1 / (2 * K_L * C_R')) :=
          mul_le_mul_of_nonneg_left hr3 (mul_nonneg hKL_pos.le hCR'_pos.le)
      _ = 1 / 2 := h2
  let δ : ℝ := r / (2 * K_L)
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, fun g hg_close ↦ ?_⟩
  let T : Z₀ → Z₀ := fun v ↦ Linv (rem v - (g - g₀))
  have hmaps : MapsTo T (closedBall (0 : Z₀) r) (closedBall (0 : Z₀) r) := fun v hv ↦ by
    rw [mem_closedBall, dist_zero_right] at hv ⊢
    have hrem0 : ‖rem v‖ ≤ C_R * r * ‖v‖ := by
      have h := hrem_lip hr_pos.le hr_le1 0 v (mem_closedBall_self hr_pos.le)
        (by rwa [mem_closedBall, dist_zero_right])
      rwa [hrem_zero, sub_zero, sub_zero] at h
    have h1 : ‖T v‖ ≤ ‖Linv‖ * (‖rem v‖ + ‖g - g₀‖) :=
      (Linv.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _))
    have h2 : ‖Linv‖ * ‖g - g₀‖ ≤ r / 2 := by
      calc ‖Linv‖ * ‖g - g₀‖
          ≤ K_L * δ := mul_le_mul (le_max_left _ _) hg_close (norm_nonneg _) hKL_pos.le
        _ = r / 2 := by dsimp only [δ]; field_simp [hKL_pos.ne']
    have h3 : ‖Linv‖ * ‖rem v‖ ≤ (1 / 2) * r := by
      calc ‖Linv‖ * ‖rem v‖
          ≤ ‖Linv‖ * (C_R * r * ‖v‖) := mul_le_mul_of_nonneg_left hrem0 (norm_nonneg _)
        _ = (‖Linv‖ * C_R * r) * ‖v‖ := by ring
        _ ≤ (1 / 2) * r := mul_le_mul hr_contr hv (norm_nonneg _) (by norm_num)
    linarith
  have hcontr : ContractingWith (1 / 2 : ℝ≥0)
      (hmaps.restrict T (closedBall (0 : Z₀) r) (closedBall (0 : Z₀) r)) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    change dist (T x.val) (T y.val) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist x.val y.val
    rw [dist_eq_norm, dist_eq_norm]
    have hTdiff : T x.val - T y.val = Linv (rem x.val - rem y.val) := by
      dsimp only [T]
      rw [← map_sub, sub_sub_sub_cancel_right]
    rw [hTdiff]
    have hlip := hrem_lip hr_pos.le hr_le1 y.val x.val y.property x.property
    have hnorm_sym : ‖rem x.val - rem y.val‖ ≤ C_R * r * ‖x.val - y.val‖ := hlip
    have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    rw [hhalf]
    calc ‖Linv (rem x.val - rem y.val)‖
        ≤ ‖Linv‖ * ‖rem x.val - rem y.val‖ := Linv.le_opNorm _
      _ ≤ ‖Linv‖ * (C_R * r * ‖x.val - y.val‖) :=
          mul_le_mul_of_nonneg_left hnorm_sym (norm_nonneg _)
      _ = (‖Linv‖ * C_R * r) * ‖x.val - y.val‖ := by ring
      _ ≤ (1 / 2) * ‖x.val - y.val‖ := mul_le_mul_of_nonneg_right hr_contr (norm_nonneg _)
  obtain ⟨v, hv_ball, hv_fix, -, -⟩ := hcontr.exists_fixedPoint'
    (isClosed_closedBall.isComplete) hmaps (mem_closedBall_self hr_pos.le) (edist_ne_top _ _)
  have hv_norm : ‖v.val‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hv_ball
  have hLv : L v = rem v - (g - g₀) := by
    have hfix : Linv (rem v - (g - g₀)) = v := hv_fix
    calc L v = L (Linv (rem v - (g - g₀))) := by rw [hfix]
      _ = rem v - (g - g₀) := hL_Linv _
  refine ⟨u₀ + v.val, ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · -- Convexity via `convexOn_of_fderiv_fderiv_nonneg` since `‖v.1‖ ≤ r ≤ lam_H / 2`.
    refine convexOn_of_fderiv_fderiv_nonneg hΩ.isOpen hΩ.convex
      ((u₀ + v.val).contDiffOn.of_le (by norm_num)) fun x hx ξ ↦ ?_
    have hhess_sum := mongeAmpereHessian_add_domainCk (by omega) hΩ.isOpen u₀ v.val hx
    have hq_u : fderiv ℝ (fderiv ℝ (u₀ + v.val).toAmbientFun) x ξ ξ =
        (mongeAmpereHessian (u₀ + v.val).toAmbientFun x).toQuadraticForm' ξ := by
      rw [Matrix.toQuadraticForm'_apply, dotProduct_mongeAmpereHessian_mulVec]
    have hq_v : fderiv ℝ (fderiv ℝ v.val.toAmbientFun) x ξ ξ =
        (mongeAmpereHessian v.val.toAmbientFun x).toQuadraticForm' ξ := by
      rw [Matrix.toQuadraticForm'_apply, dotProduct_mongeAmpereHessian_mulVec]
    have hsplit : fderiv ℝ (fderiv ℝ (u₀ + v.val).toAmbientFun) x ξ ξ =
        (mongeAmpereHessian u₀.toAmbientFun x).toQuadraticForm' ξ +
          fderiv ℝ (fderiv ℝ v.val.toAmbientFun) x ξ ξ := by
      rw [hq_u, hhess_sum, hq_v]
      simp only [Matrix.toQuadraticForm'_apply, Matrix.add_mulVec, dotProduct_add]
    have hlow0 : lam_H * ‖ξ‖ ^ 2 ≤ (mongeAmpereHessian u₀.toAmbientFun x).toQuadraticForm' ξ :=
      ((uniformlyEllipticOn_iff.1 hell_H).2.2 hx).1 ξ
    have hv_abs : |fderiv ℝ (fderiv ℝ v.val.toAmbientFun) x ξ ξ| ≤ r * ‖ξ‖ ^ 2 := by
      have h2 : fderiv ℝ (fderiv ℝ v.val.toAmbientFun) x ξ ξ =
          iteratedFDeriv ℝ 2 v.val.toAmbientFun x ![ξ, ξ] := by
        simp [iteratedFDeriv_two_apply]
      rw [h2, ← Real.norm_eq_abs]
      calc ‖iteratedFDeriv ℝ 2 v.val.toAmbientFun x ![ξ, ξ]‖
          ≤ ‖iteratedFDeriv ℝ 2 v.val.toAmbientFun x‖ * ∏ i : Fin 2, ‖(![ξ, ξ] : Fin 2 →
              Euc m) i‖ :=
            (iteratedFDeriv ℝ 2 v.val.toAmbientFun x).le_opNorm _
        _ = ‖iteratedFDeriv ℝ 2 v.val.toAmbientFun x‖ * ‖ξ‖ ^ 2 := by
            simp [Fin.prod_univ_two, sq]
        _ ≤ ‖v.val‖ * ‖ξ‖ ^ 2 := mul_le_mul_of_nonneg_right
            (v.val.norm_iteratedFDeriv_apply_le (i := 2) (by omega) hx) (sq_nonneg _)
        _ ≤ r * ‖ξ‖ ^ 2 := mul_le_mul_of_nonneg_right hv_norm (sq_nonneg _)
    have hneg_v : -(r * ‖ξ‖ ^ 2) ≤ fderiv ℝ (fderiv ℝ v.val.toAmbientFun) x ξ ξ :=
      (neg_le_neg (le_trans (neg_le_abs _) hv_abs)).trans (by simp [neg_neg])
    rw [hsplit]
    have hdiff_nn : 0 ≤ (lam_H - r) * ‖ξ‖ ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  · -- Boundary condition: `v ∈ zeroBoundarySubmodule`.
    have hv0 : v.val ⟨x, frontier_subset_closure hx⟩ = 0 :=
      (DomainCkHolderSpace.mem_zeroBoundarySubmodule_iff.1 v.property) x hx
    simp only [DomainCkHolderSpace.coe_add, Pi.add_apply, hv0, add_zero]
  · -- PDE verification: `L v = rem v - (g - g₀)` gives `mongeAmpereDet (u₀ + v.1) x = g x`.
    have hpt := congrArg (fun f : DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ ↦
      f ⟨x, subset_closure hx⟩) hLv
    have hL_pt : L v ⟨x, subset_closure hx⟩ =
        -∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          mongeAmpereCofactor u₀.toAmbientFun x i j *
            mongeAmpereHessian v.val.toAmbientFun x i j := by
      dsimp only [L]
      rw [principalNonDivZeroCLM4_apply, principalNonDivCLM4_apply_mem hΩ hα hα1.le E ha_reg v.val
          hx]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [cofactorCoeffs_a_eq_cofactor hΩ.isOpen u₂₀ hlam_U hell_U' hx, hu20_cof x hx,
        mongeAmpereHessian_apply]
    have hrhs_pt : (rem v - (g - g₀)) ⟨x, subset_closure hx⟩ =
        remRaw v x - (g ⟨x, subset_closure hx⟩ - g₀ ⟨x, subset_closure hx⟩) := by
      have hsub1 : ∀ a b : DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ,
          (a - b) ⟨x, subset_closure hx⟩ = a ⟨x, subset_closure hx⟩ - b ⟨x, subset_closure hx⟩ :=
        fun a b ↦ by
          rw [sub_eq_add_neg, ← neg_one_smul ℝ b, DomainCkHolderSpace.coe_add,
            DomainCkHolderSpace.coe_smul]
          simp [sub_eq_add_neg]
      rw [hsub1, hsub1, hrem_mem v x hx]
    rw [hL_pt, hrhs_pt] at hpt
    dsimp only [remRaw] at hpt
    have hg0x := hg₀ x hx
    linarith

end Openness

end TauCeti.PDE

end
