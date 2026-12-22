/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Order.Filter.Extr

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Consensus ADMM Operator and Graph Dart Incidence Algebra

This module formalizes the directed-edge (`SimpleGraph.Dart`) operator algebra, local quadratic
subproblem optimality, affine Douglas–Rachford / consensus ADMM transition operator, and
fixed-point consensus properties on finite simple graphs `G : SimpleGraph V` with feature space `F`:

- **Dart swap involution (`PaperLib.Optimization.dartSwapMatrix`)**: permutation matrix on
  `G.Dart × F` sending `(d, r)` to `(d.symm, r)`, satisfying symmetry (`Sᵀ = S`), involution
  (`S * S = 1`), `Equiv.Perm` representation (`PaperLib.Optimization.dartSwapPerm`), and vector
  swap action.
- **Tail incidence matrix (`PaperLib.Optimization.dartIncidenceMatrix`)**:
  `(G.Dart × F) × (V × F)` matrix mapping `(d, r) (i, s) ↦ 1` iff `d.fst = i ∧ r = s`, with
  broadcast action `(D *ᵥ x) (d, r) = x (d.fst, r)`, degree-fiber adjoint aggregation
  `((Dᵀ *ᵥ z) (i, r))`, degree-diagonal Gram identity
  `Dᵀ * D = Matrix.diagonal fun p ↦ (G.degree p.1 : ℝ)`, and adjacency-matrix identity `Dᵀ * S * D`.
- **Vertex-degree resolvent (`PaperLib.Optimization.admmResolventMatrix`)**: diagonal resolvent
  `(I + ρ Dᵀ D)⁻¹` with entries `(1 + ρ * (G.degree p.1 : ℝ))⁻¹`, symmetry, and left/right
  resolvent identities for `0 ≤ ρ`.
- **Local node proxy and variational optimality (`PaperLib.Optimization.admmLocalProxy`,
  `PaperLib.Optimization.admmLocalSubproblemObj`,
  `PaperLib.Optimization.isMinOn_admmLocalProxy_subproblem`)**: exact square-completion identity
  showing that for `0 < ρ`, `fun r ↦ admmLocalProxy G F ρ u z (i, r)` is the unique global
  minimizer of the node-`i` regularized quadratic ADMM subproblem.
- **Consensus ADMM affine transition (`PaperLib.Optimization.consensusAdmmMatrix`,
  `PaperLib.Optimization.consensusAdmmInput`,
  `PaperLib.Optimization.consensusAdmm_step_apply`)**: equivalence between the matrix-vector update
  `M *ᵥ z + b` and the componentwise over-relaxed reflection update
  `(1 - β) * z (d, r) + β * (-z (d.symm, r) + 2 * ρ * admmLocalProxy G F ρ u z (d.snd, r))`,
  together with fixed-point edge consensus, sum conservation, global averaging on connected graphs,
  and a concrete `K₂` benchmark witness.

## Main declarations

- **Dart swap matrix**: `PaperLib.Optimization.dartSwapPerm`,
  `PaperLib.Optimization.dartSwapMatrix`, `PaperLib.Optimization.dartSwapMatrix_def`,
  `PaperLib.Optimization.dartSwapMatrix_apply`, `PaperLib.Optimization.dartSwapMatrix_transpose`,
  `PaperLib.Optimization.dartSwapMatrix_isSymm`, `PaperLib.Optimization.dartSwapMatrix_mul_self`,
  `PaperLib.Optimization.dartSwapMatrix_sq`, `PaperLib.Optimization.dartSwapMatrix_mulVec_apply`.
- **Dart incidence matrix**: `PaperLib.Optimization.dartIncidenceMatrix`,
  `PaperLib.Optimization.dartIncidenceMatrix_def`,
  `PaperLib.Optimization.dartIncidenceMatrix_apply`,
  `PaperLib.Optimization.dartIncidenceMatrix_mulVec_apply`,
  `PaperLib.Optimization.dartIncidenceMatrix_transpose_mulVec_apply`,
  `PaperLib.Optimization.dartIncidenceMatrix_transpose_mul_self`,
  `PaperLib.Optimization.dartIncidenceMatrix_transpose_mul_swap_mul_self_mulVec_apply`.
- **Resolvent and local proxy**: `PaperLib.Optimization.admmResolventMatrix`,
  `PaperLib.Optimization.admmResolventMatrix_def`,
  `PaperLib.Optimization.admmResolventMatrix_apply`,
  `PaperLib.Optimization.admmResolventMatrix_transpose`,
  `PaperLib.Optimization.one_add_mul_admmResolventMatrix`,
  `PaperLib.Optimization.admmResolventMatrix_mul_one_add`,
  `PaperLib.Optimization.admmLocalProxy`, `PaperLib.Optimization.admmLocalProxy_def`,
  `PaperLib.Optimization.admmLocalProxy_apply`.
- **Variational subproblem characterization**: `PaperLib.Optimization.admmLocalSubproblemObj`,
  `PaperLib.Optimization.admmLocalSubproblemObj_def`,
  `PaperLib.Optimization.admmLocalSubproblemObj_eq_add`,
  `PaperLib.Optimization.isMinOn_admmLocalProxy_subproblem`.
- **Consensus ADMM transition and fixed points**: `PaperLib.Optimization.consensusAdmmMatrix`,
  `PaperLib.Optimization.consensusAdmmMatrix_def`, `PaperLib.Optimization.consensusAdmmInput`,
  `PaperLib.Optimization.consensusAdmmInput_def`, `PaperLib.Optimization.consensusAdmm_step_apply`,
  `PaperLib.Optimization.admmLocalProxy_eq_of_isFixedPt_consensusAdmm`,
  `PaperLib.Optimization.sum_admmLocalProxy_eq_of_isFixedPt_consensusAdmm`,
  `PaperLib.Optimization.card_mul_admmLocalProxy_eq_of_preconnected`.

## References

* Mohamed Abdelmouamin Messilem, Guido Carnevale, Ruggero Carli, *Distributed Constraint-Coupled
  Optimization: Harnessing ADMM-consensus for robustness*, arXiv:2502.06763 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Finset Matrix SimpleGraph

namespace PaperLib.Optimization

/-! ### Dart swap involution matrix -/

section DartSwap

/-- The involution permutation on `G.Dart × F` reversing dart orientation `(d, r) ↦ (d.symm, r)`. -/
@[expose] def dartSwapPerm {V : Type*} (G : SimpleGraph V) (F : Type*) :
    Equiv.Perm (G.Dart × F) where
  toFun p := (p.1.symm, p.2)
  invFun p := (p.1.symm, p.2)
  left_inv p := Prod.ext p.1.symm_symm rfl
  right_inv p := Prod.ext p.1.symm_symm rfl

/-- Evaluation of `PaperLib.Optimization.dartSwapPerm` on `(d, r)`. -/
@[simp]
theorem dartSwapPerm_apply {V : Type*} (G : SimpleGraph V) (F : Type*) (d : G.Dart) (r : F) :
    dartSwapPerm G F (d, r) = (d.symm, r) :=
  rfl

/-- `PaperLib.Optimization.dartSwapPerm` is self-inverse. -/
@[simp]
theorem dartSwapPerm_symm {V : Type*} (G : SimpleGraph V) (F : Type*) :
    (dartSwapPerm G F).symm = dartSwapPerm G F :=
  rfl

/-- The `(G.Dart × F) × (G.Dart × F)` real permutation matrix swapping each dart `d` with
`d.symm` while preserving the feature coordinate `r : F`. -/
@[expose] def dartSwapMatrix {V : Type*} (G : SimpleGraph V) (F : Type*)
    [DecidableEq (G.Dart × F)] : Matrix (G.Dart × F) (G.Dart × F) ℝ :=
  Matrix.of fun (d, r) (d', r') ↦ if (d.symm, r) = (d', r') then 1 else 0

/-- Definitional unfolding of `PaperLib.Optimization.dartSwapMatrix`. -/
theorem dartSwapMatrix_def {V : Type*} (G : SimpleGraph V) (F : Type*)
    [DecidableEq (G.Dart × F)] :
    dartSwapMatrix G F =
      Matrix.of fun (d, r) (d', r') ↦ if (d.symm, r) = (d', r') then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `PaperLib.Optimization.dartSwapMatrix`. -/
@[simp, grind =]
theorem dartSwapMatrix_apply {V : Type*} (G : SimpleGraph V) (F : Type*)
    [DecidableEq (G.Dart × F)] [DecidableEq V] [DecidableEq F]
    (d d' : G.Dart) (r r' : F) :
    dartSwapMatrix G F (d, r) (d', r') = if d.symm = d' ∧ r = r' then 1 else 0 := by
  rw [dartSwapMatrix_def, Matrix.of_apply]
  exact ite_congr (propext Prod.ext_iff) (fun _ ↦ rfl) (fun _ ↦ rfl)

private theorem dartSwap_prod_eq_comm {V : Type*} {G : SimpleGraph V} {F : Type*}
    (d d' : G.Dart) (r r' : F) :
    ((d'.symm, r') = (d, r)) ↔ ((d.symm, r) = (d', r')) := by
  simp only [Prod.ext_iff, eq_comm (a := r')]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by rw [← h1, Dart.symm_symm], h2⟩

/-- `PaperLib.Optimization.dartSwapMatrix` is symmetric (`Sᵀ = S`). -/
@[simp]
theorem dartSwapMatrix_transpose {V : Type*} (G : SimpleGraph V) (F : Type*)
    [DecidableEq (G.Dart × F)] :
    (dartSwapMatrix G F)ᵀ = dartSwapMatrix G F := by
  ext ⟨d, r⟩ ⟨d', r'⟩
  rw [Matrix.transpose_apply, dartSwapMatrix_def, Matrix.of_apply, Matrix.of_apply]
  exact ite_congr (propext (dartSwap_prod_eq_comm d d' r r')) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- `PaperLib.Optimization.dartSwapMatrix` satisfies `Matrix.IsSymm`. -/
theorem dartSwapMatrix_isSymm {V : Type*} (G : SimpleGraph V) (F : Type*)
    [DecidableEq (G.Dart × F)] :
    Matrix.IsSymm (dartSwapMatrix G F) :=
  dartSwapMatrix_transpose G F

/-- Action of `PaperLib.Optimization.dartSwapMatrix` on a dart-indexed vector
`z : G.Dart × F → ℝ`. -/
@[simp, grind =]
theorem dartSwapMatrix_mulVec_apply {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype (G.Dart × F)] [DecidableEq (G.Dart × F)]
    (z : G.Dart × F → ℝ) (d : G.Dart) (r : F) :
    (dartSwapMatrix G F *ᵥ z) (d, r) = z (d.symm, r) := by
  rw [Matrix.mulVec_apply_eq_sum,
    Finset.sum_eq_single_of_mem (d.symm, r) (Finset.mem_univ _)]
  · simp [dartSwapMatrix_def]
  · intro q _ hq
    simp [dartSwapMatrix_def, Ne.symm hq]

/-- `PaperLib.Optimization.dartSwapMatrix` is an involution (`S * S = 1`). -/
@[simp]
theorem dartSwapMatrix_mul_self {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype (G.Dart × F)] [DecidableEq (G.Dart × F)] :
    dartSwapMatrix G F * dartSwapMatrix G F = 1 := by
  ext ⟨d, r⟩ ⟨d', r'⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (d.symm, r) (Finset.mem_univ _)]
  · simp only [dartSwapMatrix_def, Matrix.of_apply, ↓reduceIte, one_mul, Matrix.one_apply]
    rw [Dart.symm_symm]
  · intro q _ hq
    simp [dartSwapMatrix_def, Ne.symm hq]

/-- Square of `PaperLib.Optimization.dartSwapMatrix` equals `1`. -/
theorem dartSwapMatrix_sq {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype (G.Dart × F)] [DecidableEq (G.Dart × F)] :
    dartSwapMatrix G F ^ 2 = 1 := by
  rw [sq, dartSwapMatrix_mul_self]

end DartSwap

/-! ### Dart tail-incidence matrix and Gram identities -/

section DartIncidence

/-- The `(G.Dart × F) × (V × F)` tail-incidence matrix mapping `(d, r) (i, s) ↦ 1` iff
`d.fst = i ∧ r = s`, and `0` otherwise. -/
@[expose] def dartIncidenceMatrix {V : Type*} (G : SimpleGraph V) (F : Type*)
    [DecidableEq (V × F)] : Matrix (G.Dart × F) (V × F) ℝ :=
  Matrix.of fun (d, r) (i, s) ↦ if (d.fst, r) = (i, s) then 1 else 0

/-- Definitional unfolding of `PaperLib.Optimization.dartIncidenceMatrix`. -/
theorem dartIncidenceMatrix_def {V : Type*} (G : SimpleGraph V) (F : Type*)
    [DecidableEq (V × F)] :
    dartIncidenceMatrix G F =
      Matrix.of fun (d, r) (i, s) ↦ if (d.fst, r) = (i, s) then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `PaperLib.Optimization.dartIncidenceMatrix`. -/
@[simp, grind =]
theorem dartIncidenceMatrix_apply {V : Type*} (G : SimpleGraph V) (F : Type*)
    [DecidableEq (V × F)] [DecidableEq V] [DecidableEq F]
    (d : G.Dart) (r : F) (i : V) (s : F) :
    dartIncidenceMatrix G F (d, r) (i, s) = if d.fst = i ∧ r = s then 1 else 0 := by
  rw [dartIncidenceMatrix_def, Matrix.of_apply]
  exact ite_congr (propext Prod.ext_iff) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Broadcast action of `PaperLib.Optimization.dartIncidenceMatrix`:
`(D *ᵥ x) (d, r) = x (d.fst, r)`. -/
@[simp, grind =]
theorem dartIncidenceMatrix_mulVec_apply {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype (V × F)] [DecidableEq (V × F)]
    (x : V × F → ℝ) (d : G.Dart) (r : F) :
    (dartIncidenceMatrix G F *ᵥ x) (d, r) = x (d.fst, r) := by
  rw [Matrix.mulVec_apply_eq_sum,
    Finset.sum_eq_single_of_mem (d.fst, r) (Finset.mem_univ _)]
  · simp [dartIncidenceMatrix_def]
  · intro q _ hq
    simp [dartIncidenceMatrix_def, Ne.symm hq]

/-- Adjoint aggregation of `PaperLib.Optimization.dartIncidenceMatrix`:
`((Dᵀ *ᵥ z) (i, r)) = ∑ d : G.Dart with d.fst = i, z (d, r)`. -/
theorem dartIncidenceMatrix_transpose_mulVec_apply {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (z : G.Dart × F → ℝ) (i : V) (r : F) :
    ((dartIncidenceMatrix G F)ᵀ *ᵥ z) (i, r) = ∑ d : G.Dart with d.fst = i, z (d, r) := by
  rw [Matrix.mulVec_apply_eq_sum, Fintype.sum_prod_type]
  simp_rw [Matrix.transpose_apply, dartIncidenceMatrix_apply, ite_and]
  have hinner : ∀ d : G.Dart,
      (∑ s : F, (if d.fst = i then if s = r then (1 : ℝ) else 0 else 0) * z (d, s)) =
        if d.fst = i then z (d, r) else 0 := by
    intro d
    by_cases hd : d.fst = i
    · simp only [hd, ↓reduceIte]
      rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ _)]
      · simp
      · intro s _ hs
        simp [hs]
    · simp [hd]
  simp_rw [hinner, Finset.sum_filter]

/-- Gram identity for `PaperLib.Optimization.dartIncidenceMatrix`:
`Dᵀ * D` is the diagonal matrix with `(i, r)`-entry equal to `(G.degree i : ℝ)`. -/
theorem dartIncidenceMatrix_transpose_mul_self {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F] :
    (dartIncidenceMatrix G F)ᵀ * dartIncidenceMatrix G F =
      Matrix.diagonal fun p : V × F ↦ (G.degree p.1 : ℝ) := by
  ext ⟨i, r⟩ ⟨j, s⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Matrix.transpose_apply, dartIncidenceMatrix_apply]
  by_cases hij : (i, r) = (j, s)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hij
    simp only [Matrix.diagonal_apply_eq]
    have hinner : ∀ d : G.Dart,
        (∑ t : F, (if d.fst = i ∧ t = r then (1 : ℝ) else 0) *
          (if d.fst = i ∧ t = r then (1 : ℝ) else 0)) =
          if d.fst = i then 1 else 0 := by
      intro d
      by_cases hd : d.fst = i
      · simp only [hd, true_and]
        rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ _)]
        · simp
        · intro t _ ht
          simp [ht]
      · simp [hd]
    simp_rw [hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      G.dart_fst_fiber_card_eq_degree i]
  · simp only [Matrix.diagonal_apply_ne _ hij]
    refine Finset.sum_eq_zero fun d _ ↦ Finset.sum_eq_zero fun t _ ↦ ?_
    by_cases h1 : d.fst = i ∧ t = r
    · rcases h1 with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, one_mul, ite_eq_right_iff, one_ne_zero, imp_false]
      exact fun h2 ↦ hij (Prod.ext h2.1 h2.2)
    · simp [h1]

/-- Adjacency-matrix action of `Dᵀ * S * D`:
`(((Dᵀ * S * D) *ᵥ x) (i, r)) = ∑ d : G.Dart with d.fst = i, x (d.snd, r)`. -/
theorem dartIncidenceMatrix_transpose_mul_swap_mul_self_mulVec_apply
    {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (x : V × F → ℝ) (i : V) (r : F) :
    (((dartIncidenceMatrix G F)ᵀ * dartSwapMatrix G F * dartIncidenceMatrix G F) *ᵥ x) (i, r) =
      ∑ d : G.Dart with d.fst = i, x (d.snd, r) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    dartIncidenceMatrix_transpose_mulVec_apply]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [dartSwapMatrix_mulVec_apply, dartIncidenceMatrix_mulVec_apply, Dart.fst_symm]

end DartIncidence

/-! ### Vertex-degree resolvent matrix and local ADMM proxy -/

section ResolventAndProxy

/-- The diagonal vertex-degree resolvent matrix `(I + ρ Dᵀ D)⁻¹` with `(i, r)`-diagonal entry
`(1 + ρ * (G.degree i : ℝ))⁻¹`. -/
@[expose] noncomputable def admmResolventMatrix {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (F : Type*) [DecidableEq (V × F)] (ρ : ℝ) : Matrix (V × F) (V × F) ℝ :=
  Matrix.diagonal fun p : V × F ↦ (1 + ρ * (G.degree p.1 : ℝ))⁻¹

/-- Definitional unfolding of `PaperLib.Optimization.admmResolventMatrix`. -/
theorem admmResolventMatrix_def {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (F : Type*) [DecidableEq (V × F)] (ρ : ℝ) :
    admmResolventMatrix G F ρ =
      Matrix.diagonal fun p : V × F ↦ (1 + ρ * (G.degree p.1 : ℝ))⁻¹ :=
  rfl

/-- Entrywise evaluation of `PaperLib.Optimization.admmResolventMatrix`. -/
@[simp, grind =]
theorem admmResolventMatrix_apply {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (F : Type*) [DecidableEq (V × F)] (ρ : ℝ) (p q : V × F) :
    admmResolventMatrix G F ρ p q =
      if p = q then (1 + ρ * (G.degree p.1 : ℝ))⁻¹ else 0 :=
  rfl

/-- `PaperLib.Optimization.admmResolventMatrix` is symmetric. -/
@[simp]
theorem admmResolventMatrix_transpose {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (F : Type*) [DecidableEq (V × F)] (ρ : ℝ) :
    (admmResolventMatrix G F ρ)ᵀ = admmResolventMatrix G F ρ :=
  Matrix.diagonal_transpose _

private lemma one_add_mul_degree_pos {V : Type*} (G : SimpleGraph V)
    {v : V} [Fintype (G.neighborSet v)] {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 < 1 + ρ * (G.degree v : ℝ) := by
  have hdeg : (0 : ℝ) ≤ (G.degree v : ℝ) := Nat.cast_nonneg _
  linarith [mul_nonneg hρ hdeg]

/-- Left inverse identity `(1 + ρ • (Dᵀ * D)) * R = 1` for `0 ≤ ρ`. -/
theorem one_add_mul_admmResolventMatrix {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (1 + ρ • ((dartIncidenceMatrix G F)ᵀ * dartIncidenceMatrix G F)) *
      admmResolventMatrix G F ρ = 1 := by
  rw [dartIncidenceMatrix_transpose_mul_self, admmResolventMatrix_def,
    ← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_add,
    Matrix.diagonal_mul_diagonal]
  have hdiag : (fun p : V × F ↦
      ((1 : ℝ) + (ρ • fun q : V × F ↦ (G.degree q.1 : ℝ)) p) *
        (1 + ρ * (G.degree p.1 : ℝ))⁻¹) = fun _ ↦ 1 := by
    ext p
    exact mul_inv_cancel₀ (one_add_mul_degree_pos G hρ).ne'
  rw [hdiag, Matrix.diagonal_one]

/-- Right inverse identity `R * (1 + ρ • (Dᵀ * D)) = 1` for `0 ≤ ρ`. -/
theorem admmResolventMatrix_mul_one_add {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    admmResolventMatrix G F ρ *
      (1 + ρ • ((dartIncidenceMatrix G F)ᵀ * dartIncidenceMatrix G F)) = 1 := by
  rw [dartIncidenceMatrix_transpose_mul_self, admmResolventMatrix_def,
    ← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_add,
    Matrix.diagonal_mul_diagonal]
  have hdiag : (fun p : V × F ↦
      (1 + ρ * (G.degree p.1 : ℝ))⁻¹ *
        ((1 : ℝ) + (ρ • fun q : V × F ↦ (G.degree q.1 : ℝ)) p)) = fun _ ↦ 1 := by
    ext p
    exact inv_mul_cancel₀ (one_add_mul_degree_pos G hρ).ne'
  rw [hdiag, Matrix.diagonal_one]

/-- The local primal proxy vector `admmResolventMatrix G F ρ *ᵥ (u + Dᵀ *ᵥ z)` on `V × F`. -/
@[expose] noncomputable def admmLocalProxy {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (ρ : ℝ) (u : V × F → ℝ) (z : G.Dart × F → ℝ) : V × F → ℝ :=
  admmResolventMatrix G F ρ *ᵥ (u + (dartIncidenceMatrix G F)ᵀ *ᵥ z)

/-- Definitional unfolding of `PaperLib.Optimization.admmLocalProxy`. -/
theorem admmLocalProxy_def {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (ρ : ℝ) (u : V × F → ℝ) (z : G.Dart × F → ℝ) :
    admmLocalProxy G F ρ u z =
      admmResolventMatrix G F ρ *ᵥ (u + (dartIncidenceMatrix G F)ᵀ *ᵥ z) :=
  rfl

/-- Componentwise formula for `PaperLib.Optimization.admmLocalProxy` at vertex `i`
and feature `r`. -/
theorem admmLocalProxy_apply {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (ρ : ℝ) (u : V × F → ℝ) (z : G.Dart × F → ℝ) (i : V) (r : F) :
    admmLocalProxy G F ρ u z (i, r) =
      (1 + ρ * (G.degree i : ℝ))⁻¹ *
        (u (i, r) + ∑ d : G.Dart with d.fst = i, z (d, r)) := by
  rw [admmLocalProxy_def, admmResolventMatrix_def, Matrix.mulVec_diagonal,
    Pi.add_apply, dartIncidenceMatrix_transpose_mulVec_apply]

end ResolventAndProxy

/-! ### Variational subproblem characterization -/

section SubproblemOptimality

/-- The strongly convex quadratic local ADMM subproblem objective at vertex `i : V` as a
function of `s : F → ℝ`. -/
@[expose] noncomputable def admmLocalSubproblemObj {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F]
    (ρ : ℝ) (u : V × F → ℝ) (z : G.Dart × F → ℝ) (i : V) (s : F → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ r : F, (s r - u (i, r)) ^ 2 -
    ∑ r : F, s r * (∑ d : G.Dart with d.fst = i, z (d, r)) +
    (ρ * (G.degree i : ℝ) / 2) * ∑ r : F, s r ^ 2

/-- Definitional unfolding of `PaperLib.Optimization.admmLocalSubproblemObj`. -/
theorem admmLocalSubproblemObj_def {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F]
    (ρ : ℝ) (u : V × F → ℝ) (z : G.Dart × F → ℝ) (i : V) (s : F → ℝ) :
    admmLocalSubproblemObj G F ρ u z i s =
      (1 / 2 : ℝ) * ∑ r : F, (s r - u (i, r)) ^ 2 -
        ∑ r : F, s r * (∑ d : G.Dart with d.fst = i, z (d, r)) +
        (ρ * (G.degree i : ℝ) / 2) * ∑ r : F, s r ^ 2 :=
  rfl

/-- Exact algebraic square-completion identity for `PaperLib.Optimization.admmLocalSubproblemObj`
around `fun r ↦ admmLocalProxy G F ρ u z (i, r)` whenever `0 ≤ ρ`. -/
theorem admmLocalSubproblemObj_eq_add {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    {ρ : ℝ} (hρ : 0 ≤ ρ) (u : V × F → ℝ) (z : G.Dart × F → ℝ) (i : V) (s : F → ℝ) :
    admmLocalSubproblemObj G F ρ u z i s =
      admmLocalSubproblemObj G F ρ u z i (fun r ↦ admmLocalProxy G F ρ u z (i, r)) +
        ((1 + ρ * (G.degree i : ℝ)) / 2) *
          ∑ r : F, (s r - admmLocalProxy G F ρ u z (i, r)) ^ 2 := by
  set x : F → ℝ := fun r ↦ admmLocalProxy G F ρ u z (i, r)
  set a : ℝ := 1 + ρ * (G.degree i : ℝ)
  have ha_ne : a ≠ 0 := (one_add_mul_degree_pos G hρ).ne'
  have hz_sum : ∀ r : F,
      (∑ d : G.Dart with d.fst = i, z (d, r)) = a * x r - u (i, r) := by
    intro r
    have hx : x r = a⁻¹ * (u (i, r) + ∑ d : G.Dart with d.fst = i, z (d, r)) :=
      admmLocalProxy_apply G F ρ u z i r
    have hmul : a * x r = u (i, r) + ∑ d : G.Dart with d.fst = i, z (d, r) := by
      rw [hx, ← mul_assoc, mul_inv_cancel₀ ha_ne, one_mul]
    linarith
  simp only [admmLocalSubproblemObj_def, hz_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  change (1 / 2 : ℝ) * (s r - u (i, r)) ^ 2 - s r * (a * x r - u (i, r)) +
      (ρ * (G.degree i : ℝ) / 2) * s r ^ 2 =
    ((1 / 2 : ℝ) * (x r - u (i, r)) ^ 2 - x r * (a * x r - u (i, r)) +
      (ρ * (G.degree i : ℝ) / 2) * x r ^ 2) +
      (a / 2) * (s r - x r) ^ 2
  dsimp [a]
  ring

/-- Variational optimality characterization: for `0 < ρ`,
`fun r ↦ admmLocalProxy G F ρ u z (i, r)` is the unique global minimizer of
`PaperLib.Optimization.admmLocalSubproblemObj G F ρ u z i` over `Set.univ`. -/
theorem isMinOn_admmLocalProxy_subproblem {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    {ρ : ℝ} (hρ : 0 < ρ) (u : V × F → ℝ) (z : G.Dart × F → ℝ) (i : V) :
    IsMinOn (admmLocalSubproblemObj G F ρ u z i) Set.univ
        (fun r ↦ admmLocalProxy G F ρ u z (i, r)) ∧
      ∀ s : F → ℝ, IsMinOn (admmLocalSubproblemObj G F ρ u z i) Set.univ s →
        s = fun r ↦ admmLocalProxy G F ρ u z (i, r) := by
  have ha_pos : 0 < (1 + ρ * (G.degree i : ℝ)) / 2 :=
    half_pos (one_add_mul_degree_pos G hρ.le)
  refine ⟨isMinOn_univ_iff.mpr fun s ↦ ?_, fun s hs ↦ funext fun r ↦ ?_⟩
  · rw [admmLocalSubproblemObj_eq_add G F hρ.le u z i s]
    have hsq : 0 ≤ ((1 + ρ * (G.degree i : ℝ)) / 2) *
        ∑ r : F, (s r - admmLocalProxy G F ρ u z (i, r)) ^ 2 :=
      mul_nonneg ha_pos.le (Finset.sum_nonneg fun r _ ↦ sq_nonneg _)
    linarith
  · have hle : admmLocalSubproblemObj G F ρ u z i s ≤
        admmLocalSubproblemObj G F ρ u z i (fun r ↦ admmLocalProxy G F ρ u z (i, r)) :=
      isMinOn_univ_iff.mp hs _
    rw [admmLocalSubproblemObj_eq_add G F hρ.le u z i s] at hle
    have hmul_nonpos : ((1 + ρ * (G.degree i : ℝ)) / 2) *
        ∑ r : F, (s r - admmLocalProxy G F ρ u z (i, r)) ^ 2 ≤ 0 := by linarith
    have hsum_nonpos : ∑ r : F, (s r - admmLocalProxy G F ρ u z (i, r)) ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hmul_nonpos ha_pos
    have hsum_eq : ∑ r : F, (s r - admmLocalProxy G F ρ u z (i, r)) ^ 2 = 0 :=
      le_antisymm hsum_nonpos (Finset.sum_nonneg fun r _ ↦ sq_nonneg _)
    have hr_sq : (s r - admmLocalProxy G F ρ u z (i, r)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ sq_nonneg _).mp hsum_eq r
        (Finset.mem_univ r)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hr_sq)

end SubproblemOptimality

/-! ### Consensus ADMM affine transition operator and fixed-point consensus -/

section ConsensusAdmmOperator

/-- The `(G.Dart × F) × (G.Dart × F)` linear transition matrix of relaxed consensus ADMM:
`I - β • (I + S - (2 * ρ) • (S * D * R * Dᵀ))`. -/
@[expose] noncomputable def consensusAdmmMatrix {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (ρ β : ℝ) : Matrix (G.Dart × F) (G.Dart × F) ℝ :=
  1 - β • (1 + dartSwapMatrix G F -
    (2 * ρ) • (dartSwapMatrix G F * dartIncidenceMatrix G F *
      admmResolventMatrix G F ρ * (dartIncidenceMatrix G F)ᵀ))

/-- Definitional unfolding of `PaperLib.Optimization.consensusAdmmMatrix`. -/
theorem consensusAdmmMatrix_def {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (ρ β : ℝ) :
    consensusAdmmMatrix G F ρ β =
      1 - β • (1 + dartSwapMatrix G F -
        (2 * ρ) • (dartSwapMatrix G F * dartIncidenceMatrix G F *
          admmResolventMatrix G F ρ * (dartIncidenceMatrix G F)ᵀ)) :=
  rfl

/-- The affine input vector `(2 * β * ρ) • ((S * D * R) *ᵥ u)` in `G.Dart × F → ℝ`. -/
@[expose] noncomputable def consensusAdmmInput {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (ρ β : ℝ) (u : V × F → ℝ) : G.Dart × F → ℝ :=
  (2 * β * ρ) •
    ((dartSwapMatrix G F * dartIncidenceMatrix G F * admmResolventMatrix G F ρ) *ᵥ u)

/-- Definitional unfolding of `PaperLib.Optimization.consensusAdmmInput`. -/
theorem consensusAdmmInput_def {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (ρ β : ℝ) (u : V × F → ℝ) :
    consensusAdmmInput G F ρ β u =
      (2 * β * ρ) •
        ((dartSwapMatrix G F * dartIncidenceMatrix G F * admmResolventMatrix G F ρ) *ᵥ u) :=
  rfl

/-- Componentwise equivalence between the matrix-vector affine consensus ADMM step and the
over-relaxed dart-reflection update using `PaperLib.Optimization.admmLocalProxy`. -/
theorem consensusAdmm_step_apply {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (ρ β : ℝ) (u : V × F → ℝ) (z : G.Dart × F → ℝ) (d : G.Dart) (r : F) :
    (consensusAdmmMatrix G F ρ β *ᵥ z + consensusAdmmInput G F ρ β u) (d, r) =
      (1 - β) * z (d, r) +
        β * (-z (d.symm, r) + 2 * ρ * admmLocalProxy G F ρ u z (d.snd, r)) := by
  have hproxy : ((dartSwapMatrix G F * dartIncidenceMatrix G F) *ᵥ
      admmLocalProxy G F ρ u z) (d, r) = admmLocalProxy G F ρ u z (d.snd, r) := by
    rw [← Matrix.mulVec_mulVec, dartSwapMatrix_mulVec_apply,
      dartIncidenceMatrix_mulVec_apply, Dart.fst_symm]
  have hexpand : ((dartSwapMatrix G F * dartIncidenceMatrix G F *
      admmResolventMatrix G F ρ * (dartIncidenceMatrix G F)ᵀ) *ᵥ z +
      (dartSwapMatrix G F * dartIncidenceMatrix G F * admmResolventMatrix G F ρ) *ᵥ u) (d, r) =
      admmLocalProxy G F ρ u z (d.snd, r) := by
    rw [← hproxy, admmLocalProxy_def]
    simp_rw [← Matrix.mulVec_mulVec, Matrix.mulVec_add, Pi.add_apply]
    rw [add_comm]
  rw [consensusAdmmMatrix_def, consensusAdmmInput_def]
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dartSwapMatrix_mulVec_apply]
  have hcomb : z (d, r) - β * (z (d, r) + z (d.symm, r) -
      (2 * ρ) * ((dartSwapMatrix G F * dartIncidenceMatrix G F *
        admmResolventMatrix G F ρ * (dartIncidenceMatrix G F)ᵀ) *ᵥ z) (d, r)) +
      (2 * β * ρ) * ((dartSwapMatrix G F * dartIncidenceMatrix G F *
        admmResolventMatrix G F ρ) *ᵥ u) (d, r) =
      (1 - β) * z (d, r) - β * z (d.symm, r) +
        (2 * β * ρ) * ((dartSwapMatrix G F * dartIncidenceMatrix G F *
          admmResolventMatrix G F ρ * (dartIncidenceMatrix G F)ᵀ) *ᵥ z +
          (dartSwapMatrix G F * dartIncidenceMatrix G F *
            admmResolventMatrix G F ρ) *ᵥ u) (d, r) := by
    rw [Pi.add_apply]
    ring
  rw [hcomb, hexpand]
  ring

private lemma dart_add_symm_eq_of_isFixedPt {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    {ρ β : ℝ} (hβ : β ≠ 0) (u : V × F → ℝ) {z : G.Dart × F → ℝ}
    (hfix : consensusAdmmMatrix G F ρ β *ᵥ z + consensusAdmmInput G F ρ β u = z)
    (d : G.Dart) (r : F) :
    z (d, r) + z (d.symm, r) = 2 * ρ * admmLocalProxy G F ρ u z (d.snd, r) := by
  have hstep := congr_fun hfix (d, r)
  rw [consensusAdmm_step_apply] at hstep
  have hzero : β * (2 * ρ * admmLocalProxy G F ρ u z (d.snd, r) -
      (z (d, r) + z (d.symm, r))) = 0 := by linarith
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hβ)).symm

/-- At any fixed point `z` of the consensus ADMM operator with `β ≠ 0` and `ρ ≠ 0`, adjacent
vertices share identical `PaperLib.Optimization.admmLocalProxy` values across every edge of `G`. -/
theorem admmLocalProxy_eq_of_isFixedPt_consensusAdmm {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    {ρ β : ℝ} (hρ : ρ ≠ 0) (hβ : β ≠ 0) (u : V × F → ℝ) {z : G.Dart × F → ℝ}
    (hfix : consensusAdmmMatrix G F ρ β *ᵥ z + consensusAdmmInput G F ρ β u = z)
    {i j : V} (hij : G.Adj i j) (r : F) :
    admmLocalProxy G F ρ u z (i, r) = admmLocalProxy G F ρ u z (j, r) := by
  let d : G.Dart := ⟨(i, j), hij⟩
  have h1 := dart_add_symm_eq_of_isFixedPt G F hβ u hfix d r
  have h2 := dart_add_symm_eq_of_isFixedPt G F hβ u hfix d.symm r
  rw [Dart.symm_symm, add_comm (z (d.symm, r)) (z (d, r))] at h2
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hρ) (h2.symm.trans h1)

private lemma sum_dart_symm_eq {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableRel G.Adj] (z : G.Dart × F → ℝ) (r : F) :
    (∑ d : G.Dart, z (d.symm, r)) = ∑ d : G.Dart, z (d, r) :=
  Fintype.sum_bijective Dart.symm Dart.symm_involutive.bijective _ _ fun _ ↦ rfl

/-- At any fixed point `z` of the consensus ADMM operator with `β ≠ 0` and `0 ≤ ρ`, the vertex
sum of `PaperLib.Optimization.admmLocalProxy` equals the vertex sum of the input `u`. -/
theorem sum_admmLocalProxy_eq_of_isFixedPt_consensusAdmm {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    {ρ β : ℝ} (hρ : 0 ≤ ρ) (hβ : β ≠ 0) (u : V × F → ℝ) {z : G.Dart × F → ℝ}
    (hfix : consensusAdmmMatrix G F ρ β *ᵥ z + consensusAdmmInput G F ρ β u = z) (r : F) :
    (∑ i : V, admmLocalProxy G F ρ u z (i, r)) = ∑ i : V, u (i, r) := by
  have hsum_dart : 2 * (∑ d : G.Dart, z (d, r)) =
      2 * ρ * ∑ i : V, (G.degree i : ℝ) * admmLocalProxy G F ρ u z (i, r) := by
    have hsum1 : (∑ d : G.Dart, (z (d, r) + z (d.symm, r))) =
        2 * ∑ d : G.Dart, z (d, r) := by
      rw [Finset.sum_add_distrib, sum_dart_symm_eq, two_mul]
    have hsum2 : (∑ d : G.Dart, 2 * ρ * admmLocalProxy G F ρ u z (d.snd, r)) =
        2 * ρ * ∑ i : V, (G.degree i : ℝ) * admmLocalProxy G F ρ u z (i, r) := by
      rw [← Finset.mul_sum]
      refine congrArg (fun t ↦ 2 * ρ * t) ?_
      have hreidx : (∑ d : G.Dart, admmLocalProxy G F ρ u z (d.snd, r)) =
          ∑ d : G.Dart, admmLocalProxy G F ρ u z (d.fst, r) :=
        Fintype.sum_bijective Dart.symm Dart.symm_involutive.bijective _ _ fun d ↦ by
          rw [Dart.fst_symm]
      have hfib : (∑ i : V, ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = i),
          admmLocalProxy G F ρ u z (d.fst, r)) =
          ∑ d : G.Dart, admmLocalProxy G F ρ u z (d.fst, r) :=
        Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset G.Dart))
          (t := (Finset.univ : Finset V)) (fun _ _ ↦ Finset.mem_univ _) _
      rw [hreidx, ← hfib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hconst : (∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = i),
          admmLocalProxy G F ρ u z (d.fst, r)) =
          ∑ _d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = i),
            admmLocalProxy G F ρ u z (i, r) :=
        Finset.sum_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul, G.dart_fst_fiber_card_eq_degree i]
    rw [← hsum1, ← hsum2]
    exact Finset.sum_congr rfl fun d _ ↦ dart_add_symm_eq_of_isFixedPt G F hβ u hfix d r
  have hz_total : (∑ i : V, ∑ d : G.Dart with d.fst = i, z (d, r)) =
      ρ * ∑ i : V, (G.degree i : ℝ) * admmLocalProxy G F ρ u z (i, r) := by
    have hfib : (∑ i : V, ∑ d : G.Dart with d.fst = i, z (d, r)) = ∑ d : G.Dart, z (d, r) :=
      Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset G.Dart))
        (t := (Finset.univ : Finset V)) (fun _ _ ↦ Finset.mem_univ _) _
    linarith
  have hproxy_sum : ∀ i : V,
      admmLocalProxy G F ρ u z (i, r) +
          ρ * ((G.degree i : ℝ) * admmLocalProxy G F ρ u z (i, r)) =
        u (i, r) + ∑ d : G.Dart with d.fst = i, z (d, r) := by
    intro i
    have hne : 1 + ρ * (G.degree i : ℝ) ≠ 0 := (one_add_mul_degree_pos G hρ).ne'
    have hx := admmLocalProxy_apply G F ρ u z i r
    have hmul : (1 + ρ * (G.degree i : ℝ)) * admmLocalProxy G F ρ u z (i, r) =
        u (i, r) + ∑ d : G.Dart with d.fst = i, z (d, r) := by
      rw [hx, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    linarith
  have htot := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hproxy_sum i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at htot
  linarith

/-- On a preconnected graph, any fixed point `z` of the consensus ADMM operator with `0 < ρ` and
`β ≠ 0` yields the exact global node average `(Fintype.card V : ℝ) * x (i, r) = ∑ j, u (j, r)`. -/
theorem card_mul_admmLocalProxy_eq_of_preconnected {V : Type*} (G : SimpleGraph V) (F : Type*)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [Fintype F] [DecidableEq F]
    (hG : G.Preconnected) {ρ β : ℝ} (hρ : 0 < ρ) (hβ : β ≠ 0) (u : V × F → ℝ)
    {z : G.Dart × F → ℝ}
    (hfix : consensusAdmmMatrix G F ρ β *ᵥ z + consensusAdmmInput G F ρ β u = z)
    (i : V) (r : F) :
    (Fintype.card V : ℝ) * admmLocalProxy G F ρ u z (i, r) = ∑ j : V, u (j, r) := by
  have hconst : ∀ j : V, admmLocalProxy G F ρ u z (j, r) = admmLocalProxy G F ρ u z (i, r) := by
    intro j
    obtain ⟨w⟩ := hG j i
    induction w with
    | nil => rfl
    | @cons a b c hab _ ih =>
      exact (admmLocalProxy_eq_of_isFixedPt_consensusAdmm G F hρ.ne' hβ u hfix hab r).trans ih
  have hsum := sum_admmLocalProxy_eq_of_isFixedPt_consensusAdmm G F hρ.le hβ u hfix r
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  exact hsum

private lemma completeFinTwo_dart_sum_eq (z : (⊤ : SimpleGraph (Fin 2)).Dart × Unit → ℝ)
    (i j : Fin 2) (hij : i ≠ j) :
    (∑ d : (⊤ : SimpleGraph (Fin 2)).Dart with d.fst = i, z (d, ())) =
      z (⟨(i, j), hij⟩, ()) := by
  let d0 : (⊤ : SimpleGraph (Fin 2)).Dart := ⟨(i, j), hij⟩
  refine Finset.sum_eq_single_of_mem d0 (by simp [d0]) fun d hd hne ↦ ?_
  exfalso
  rw [Finset.mem_filter] at hd
  obtain ⟨⟨a, b⟩, hadj⟩ := d
  have hadj' : a ≠ b := hadj
  have hfst : a = i := hd.2
  have hbj : b = j := Fin.ext (by omega)
  exact hne (Dart.ext _ _ (Prod.ext hfst hbj))

/-- Concrete benchmark witness on `K₂` (`⊤ : SimpleGraph (Fin 2)`) with `F = Unit`, `ρ = 1`, and
`β = 1 / 2`: for any node inputs `u`, the opposite-vertex dart vector `z (d, ()) = u (d.snd, ())`
is a fixed point of the consensus ADMM operator whose local proxy equals the exact average
`(u (0, ()) + u (1, ())) / 2` at both vertices. -/
private theorem completeFinTwo_consensusAdmm_witness (u : Fin 2 × Unit → ℝ) :
    let G : SimpleGraph (Fin 2) := ⊤
    let z : G.Dart × Unit → ℝ := fun p ↦ u (p.1.snd, p.2)
    (consensusAdmmMatrix G Unit 1 (1 / 2) *ᵥ z + consensusAdmmInput G Unit 1 (1 / 2) u = z) ∧
      ∀ i : Fin 2, admmLocalProxy G Unit 1 u z (i, ()) = (u (0, ()) + u (1, ())) / 2 := by
  intro G z
  have hproxy : ∀ i : Fin 2,
      admmLocalProxy G Unit 1 u z (i, ()) = (u (0, ()) + u (1, ())) / 2 := by
    intro i
    rw [admmLocalProxy_apply]
    have hdeg : G.degree i = 1 := by simp [G, complete_graph_degree]
    rw [hdeg]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue]
      rw [completeFinTwo_dart_sum_eq z 0 1 (by decide)]
      simp [z]
      ring
    · simp only [Fin.mk_one, Fin.isValue]
      rw [completeFinTwo_dart_sum_eq z 1 0 (by decide)]
      simp [z]
      ring
  refine ⟨funext fun ⟨d, r⟩ ↦ ?_, hproxy⟩
  rcases r with ⟨⟩
  rw [consensusAdmm_step_apply, hproxy d.snd]
  obtain ⟨⟨a, b⟩, hadj⟩ := d
  fin_cases a <;> fin_cases b
  · exact absurd rfl hadj
  · simp [z]; ring
  · simp [z]; ring
  · exact absurd rfl hadj

end ConsensusAdmmOperator

end PaperLib.Optimization

end
