module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Ring

/-!
# Weighted Graph Laplacian and Two-Terminal Discrete Dirichlet Problem

This module defines the combinatorial Laplacian matrix `SimpleGraph.edgeWeightLapMatrix` associated
with a symmetric non-negative edge-weight function `w : V → V → R` on a finite vertex set `V`,
establishes its symmetry, quadratic form, positive semidefiniteness, and null-space
characterization on connected support graphs, and proves existence, uniqueness, a discrete
maximum principle, and boundary-swap duality for the two-terminal discrete Dirichlet boundary-value
problem.

## Main declarations

- `SimpleGraph.edgeWeightLapMatrix`: Laplacian matrix $L_w$ with off-diagonal entries $-w(i, j)$
  and diagonal entries $\sum_{k \ne i} w(i, k)$.
- `SimpleGraph.weightedSupportGraph`: simple graph on `V` with adjacency
  `i ≠ j ∧ 0 < w(i, j)`.
- `SimpleGraph.isSymm_edgeWeightLapMatrix`: symmetry of `edgeWeightLapMatrix w` for symmetric `w`.
- `SimpleGraph.edgeWeightLapMatrix_mulVec_one_eq_zero`: the all-ones vector lies in $\ker(L_w)$.
- `SimpleGraph.edgeWeightLapMatrix_toLinearMap₂'`: quadratic form identity
  $x^\top L_w x = \bigl(\sum_{i, j} w(i, j)(x_i - x_j)^2\bigr) / 2$.
- `SimpleGraph.posSemidef_edgeWeightLapMatrix`: positive semidefiniteness of `edgeWeightLapMatrix w`
  for symmetric non-negative weights over an ordered field.
- `SimpleGraph.edgeWeightLapMatrix_mulVec_eq_zero_iff_forall_reachable`: characterization of
  $\ker(L_w)$ via reachability in `weightedSupportGraph w`.
- `SimpleGraph.ker_toLin'_edgeWeightLapMatrix_eq_span_one_of_connected`: $\ker(L_w) =
  \mathrm{span}\{\mathbf{1}\}$ when `weightedSupportGraph w` is connected.
- `SimpleGraph.discreteHeatStep`: explicit Euler discrete heat diffusion step
  $x \mapsto x - \alpha L_w x$.
- `SimpleGraph.IsDiscreteDirichlet`: predicate for two-terminal discrete Dirichlet solutions
  with prescribed boundary values $a_0, a_1$ at $i_0, i_1$ and $(L_w x)_k = 0$ for
  $k \notin \{i_0, i_1\}$.
- `SimpleGraph.existsUnique_isDiscreteDirichlet`: existence and uniqueness of a discrete Dirichlet
  solution on a connected weighted graph for distinct terminals $i_0 \ne i_1$.
- `SimpleGraph.discreteDirichletSolution`: canonical unique discrete Dirichlet solution, with
  maximum principle `SimpleGraph.discreteDirichletSolution_mem_Icc` and boundary-swap duality
  `SimpleGraph.one_sub_discreteDirichletSolution`.

## References

* İlker Bayram, *Time-Series Estimation from Randomly Time-Warped Observations*,
  arXiv:2112.01464 (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset Matrix Module

namespace SimpleGraph

section SupportGraph

variable {V : Type*} {R : Type*}

/-- The undirected support graph induced by symmetric weights `w : V → V → R`, connecting
distinct vertices `i ≠ j` with strictly positive weight `0 < w i j`. -/
def weightedSupportGraph [Preorder R] [Zero R] {w : V → V → R}
    (hw_symm : ∀ i j, w i j = w j i) : SimpleGraph V where
  Adj i j := i ≠ j ∧ 0 < w i j
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, hw_symm _ _ ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization in `weightedSupportGraph`. -/
@[simp]
theorem weightedSupportGraph_adj [Preorder R] [Zero R] {w : V → V → R}
    (hw_symm : ∀ i j, w i j = w j i) (i j : V) :
    (weightedSupportGraph hw_symm).Adj i j ↔ i ≠ j ∧ 0 < w i j :=
  Iff.rfl

end SupportGraph

section WeightedLaplacianDefs

variable {V : Type*} [Fintype V] [DecidableEq V] {R : Type*}

/-- The combinatorial weighted Laplacian matrix $L_w$ associated with an edge-weight function
`w : V → V → R`, defined by $L_w(i, j) = -w(i, j)$ for $i \ne j$ and
$L_w(i, i) = \sum_{k \ne i} w(i, k)$. -/
@[expose]
def edgeWeightLapMatrix [AddCommMonoid R] [Neg R] (w : V → V → R) : Matrix V V R :=
  Matrix.of fun i j ↦ if i = j then ∑ k ∈ univ.erase i, w i k else -w i j

/-- Off-diagonal entries of `edgeWeightLapMatrix w` equal `-w i j`. -/
@[simp]
theorem edgeWeightLapMatrix_apply_of_ne [AddCommMonoid R] [Neg R] (w : V → V → R)
    {i j : V} (hij : i ≠ j) :
    edgeWeightLapMatrix w i j = -w i j := by
  simp [edgeWeightLapMatrix, hij]

/-- Diagonal entries of `edgeWeightLapMatrix w` equal the sum of incident off-diagonal weights. -/
@[simp]
theorem edgeWeightLapMatrix_apply_self [AddCommMonoid R] [Neg R] (w : V → V → R) (i : V) :
    edgeWeightLapMatrix w i i = ∑ k ∈ univ.erase i, w i k := by
  simp [edgeWeightLapMatrix]

/-- Unfolded formula for `edgeWeightLapMatrix`. -/
theorem edgeWeightLapMatrix_def [AddCommMonoid R] [Neg R] (w : V → V → R) :
    edgeWeightLapMatrix w =
      Matrix.of fun i j ↦ if i = j then ∑ k ∈ univ.erase i, w i k else -w i j :=
  rfl

/-- Symmetry of `edgeWeightLapMatrix w` when the weight function `w` is symmetric. -/
theorem isSymm_edgeWeightLapMatrix [AddCommMonoid R] [Neg R] {w : V → V → R}
    (hw : ∀ i j, w i j = w j i) :
    (edgeWeightLapMatrix w).IsSymm := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rfl
  · simp [hij, Ne.symm hij, hw j i]

/-- Action of `edgeWeightLapMatrix w` on a vector `x : V → R`. -/
theorem edgeWeightLapMatrix_mulVec_apply [CommRing R] (w : V → V → R) (x : V → R) (i : V) :
    (edgeWeightLapMatrix w *ᵥ x) i = ∑ j : V, w i j * (x i - x j) := by
  rw [mulVec, dotProduct, ← Finset.add_sum_erase _ _ (mem_univ i)]
  simp only [edgeWeightLapMatrix_apply_self]
  have hdiag : (∑ k ∈ univ.erase i, w i k) * x i = ∑ j ∈ univ.erase i, w i j * x i :=
    Finset.sum_mul _ _ _
  have hoff : ∑ j ∈ univ.erase i, edgeWeightLapMatrix w i j * x j =
      ∑ j ∈ univ.erase i, (-w i j) * x j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [edgeWeightLapMatrix_apply_of_ne w (Ne.symm (Finset.ne_of_mem_erase hj))]
  rw [hdiag, hoff, ← Finset.sum_add_distrib]
  symm
  rw [← Finset.add_sum_erase _ _ (mem_univ i)]
  simp only [sub_self, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The all-ones vector lies in the kernel of `edgeWeightLapMatrix w`. -/
theorem edgeWeightLapMatrix_mulVec_one_eq_zero [CommRing R] (w : V → V → R) :
    edgeWeightLapMatrix w *ᵥ (1 : V → R) = 0 := by
  ext i
  simp [edgeWeightLapMatrix_mulVec_apply]

/-- Quadratic form identity for a symmetric weighted Laplacian:
$x^\top L_w x = \bigl(\sum_{i, j} w(i, j)(x_i - x_j)^2\bigr) / 2$. -/
theorem edgeWeightLapMatrix_toLinearMap₂' [Field R] [CharZero R] {w : V → V → R}
    (hw : ∀ i j, w i j = w j i) (x : V → R) :
    Matrix.toLinearMap₂' R (edgeWeightLapMatrix w) x x =
      (∑ i : V, ∑ j : V, w i j * (x i - x j) ^ 2) / 2 := by
  rw [Matrix.toLinearMap₂'_apply', dotProduct]
  simp_rw [edgeWeightLapMatrix_mulVec_apply, Finset.mul_sum]
  have hswap : (∑ i : V, ∑ j : V, x i * (w i j * (x i - x j))) =
      ∑ i : V, ∑ j : V, x j * (w i j * (x j - x i)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hw j i]
  rw [← add_self_div_two (∑ i : V, ∑ j : V, x i * (w i j * (x i - x j)))]
  conv_lhs => enter [1, 2]; rw [hswap]
  rw [← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The weighted Laplacian matrix of symmetric non-negative weights over an ordered field is
positive semidefinite. -/
theorem posSemidef_edgeWeightLapMatrix [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [StarRing R] [TrivialStar R] {w : V → V → R}
    (hw_symm : ∀ i j, w i j = w j i) (hw_nonneg : ∀ i j, 0 ≤ w i j) :
    (edgeWeightLapMatrix w).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg ?_ (fun x ↦ ?_)
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, isSymm_edgeWeightLapMatrix hw_symm]
  · rw [star_trivial, ← Matrix.toLinearMap₂'_apply', edgeWeightLapMatrix_toLinearMap₂' hw_symm]
    have hnonneg : ∀ i ∈ univ, ∀ j ∈ univ, 0 ≤ w i j * (x i - x j) ^ 2 := fun i _ j _ ↦
      mul_nonneg (hw_nonneg i j) (sq_nonneg _)
    exact div_nonneg (Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg (hnonneg i hi)) (by positivity)

end WeightedLaplacianDefs

section KernelAndDirichlet

variable {V : Type*} [Fintype V] [DecidableEq V] {R : Type*}
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The quadratic form $x^\top L_w x$ vanishes if and only if $x$ is constant across every edge
of `weightedSupportGraph hw_symm`. -/
theorem edgeWeightLapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_adj {w : V → V → R}
    (hw_symm : ∀ i j, w i j = w j i) (hw_nonneg : ∀ i j, 0 ≤ w i j) (x : V → R) :
    Matrix.toLinearMap₂' R (edgeWeightLapMatrix w) x x = 0 ↔
      ∀ i j : V, (weightedSupportGraph hw_symm).Adj i j → x i = x j := by
  rw [edgeWeightLapMatrix_toLinearMap₂' hw_symm]
  constructor
  · intro h0 i j hadj
    have hsum0 : ∑ a : V, ∑ b : V, w a b * (x a - x b) ^ 2 = 0 := by linarith
    have houter := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
      mul_nonneg (hw_nonneg a b) (sq_nonneg _)).mp hsum0 i (mem_univ i)
    have hinner := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
      mul_nonneg (hw_nonneg i b) (sq_nonneg _)).mp houter j (mem_univ j)
    rcases mul_eq_zero.mp hinner with hw0 | hsq0
    · exact False.elim (ne_of_gt hadj.2 hw0)
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · intro hconst
    have hzero : ∑ i : V, ∑ j : V, w i j * (x i - x j) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp
      · by_cases hwpos : 0 < w i j
        · rw [hconst i j ⟨hij, hwpos⟩, sub_self, sq, mul_zero, mul_zero]
        · have hw0 : w i j = 0 := le_antisymm (not_lt.mp hwpos) (hw_nonneg i j)
          rw [hw0, zero_mul]
    rw [hzero, zero_div]

/-- The quadratic form $x^\top L_w x$ vanishes if and only if $x$ is constant on connected
components of `weightedSupportGraph hw_symm`. -/
theorem edgeWeightLapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_reachable {w : V → V → R}
    (hw_symm : ∀ i j, w i j = w j i) (hw_nonneg : ∀ i j, 0 ≤ w i j) (x : V → R) :
    Matrix.toLinearMap₂' R (edgeWeightLapMatrix w) x x = 0 ↔
      ∀ i j : V, (weightedSupportGraph hw_symm).Reachable i j → x i = x j := by
  rw [edgeWeightLapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_adj hw_symm hw_nonneg]
  refine ⟨?_, fun h i j hadj ↦ h i j hadj.reachable⟩
  intro h i j ⟨p⟩
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (h _ _ hadj).trans ih

/-- A vector lies in $\ker(L_w)$ if and only if it is constant on every connected component of
`weightedSupportGraph hw_symm`. -/
theorem edgeWeightLapMatrix_mulVec_eq_zero_iff_forall_reachable
    {w : V → V → R} (hw_symm : ∀ i j, w i j = w j i) (hw_nonneg : ∀ i j, 0 ≤ w i j)
    (x : V → R) :
    edgeWeightLapMatrix w *ᵥ x = 0 ↔
      ∀ i j : V, (weightedSupportGraph hw_symm).Reachable i j → x i = x j := by
  rw [← edgeWeightLapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_reachable hw_symm hw_nonneg]
  refine ⟨fun hx ↦ by rw [Matrix.toLinearMap₂'_apply', hx, dotProduct_zero], fun hq ↦ ?_⟩
  have hconst := (edgeWeightLapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_adj
    hw_symm hw_nonneg x).mp hq
  ext i
  rw [edgeWeightLapMatrix_mulVec_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hwpos : 0 < w i j
    · rw [hconst i j ⟨hij, hwpos⟩, sub_self, mul_zero]
    · have hw0 : w i j = 0 := le_antisymm (not_lt.mp hwpos) (hw_nonneg i j)
      rw [hw0, zero_mul]

/-- When `weightedSupportGraph hw_symm` is connected, the kernel of `edgeWeightLapMatrix w` is
the one-dimensional subspace spanned by the all-ones vector. -/
theorem ker_toLin'_edgeWeightLapMatrix_eq_span_one_of_connected
    {w : V → V → R} (hw_symm : ∀ i j, w i j = w j i) (hw_nonneg : ∀ i j, 0 ≤ w i j)
    (hconn : (weightedSupportGraph hw_symm).Connected) :
    LinearMap.ker (Matrix.toLin' (edgeWeightLapMatrix w)) = Submodule.span R {(1 : V → R)} := by
  apply le_antisymm
  · intro x hx
    rw [LinearMap.mem_ker, Matrix.toLin'_apply', Matrix.mulVecLin_apply,
      edgeWeightLapMatrix_mulVec_eq_zero_iff_forall_reachable hw_symm hw_nonneg] at hx
    rcases hconn.nonempty with ⟨v₀⟩
    have hx_eq : x = x v₀ • (1 : V → R) := by
      ext v
      simp [hx v v₀ (hconn v v₀)]
    rw [hx_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, Matrix.toLin'_apply',
      Matrix.mulVecLin_apply]
    exact edgeWeightLapMatrix_mulVec_one_eq_zero w

end KernelAndDirichlet

section HeatAndDirichletDefs

variable {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [CommRing R]

/-- Explicit Euler discrete heat diffusion step $x \mapsto x - \alpha L_w x$. -/
@[expose]
def discreteHeatStep (α : R) (w : V → V → R) (x : V → R) : V → R :=
  x - α • (edgeWeightLapMatrix w *ᵥ x)

/-- Unfolded formula for `discreteHeatStep`. -/
theorem discreteHeatStep_def (α : R) (w : V → V → R) (x : V → R) :
    discreteHeatStep α w x = x - α • (edgeWeightLapMatrix w *ᵥ x) :=
  rfl

/-- For $\alpha \ne 0$, a vector $x$ is a fixed point of `discreteHeatStep α w` if and only if
$L_w x = 0$. -/
theorem discreteHeatStep_eq_self_iff [IsDomain R] {α : R} (hα : α ≠ 0) (w : V → V → R)
    (x : V → R) :
    discreteHeatStep α w x = x ↔ edgeWeightLapMatrix w *ᵥ x = 0 := by
  rw [discreteHeatStep_def, sub_eq_self]
  constructor
  · intro h
    ext i
    have hi := congr_fun h i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left hα
  · intro h
    rw [h, smul_zero]

/-- Predicate asserting that `x : V → R` solves the two-terminal discrete Dirichlet problem on
`w` with boundary conditions `x i₀ = a₀`, `x i₁ = a₁`, and discrete harmonicity
`(edgeWeightLapMatrix w *ᵥ x) k = 0` at every interior vertex `k ∉ {i₀, i₁}`. -/
def IsDiscreteDirichlet (w : V → V → R) (i₀ i₁ : V) (a₀ a₁ : R) (x : V → R) : Prop :=
  x i₀ = a₀ ∧ x i₁ = a₁ ∧ ∀ k : V, k ≠ i₀ → k ≠ i₁ → (edgeWeightLapMatrix w *ᵥ x) k = 0

/-- Unfolded characterization of `IsDiscreteDirichlet`. -/
theorem isDiscreteDirichlet_iff (w : V → V → R) (i₀ i₁ : V) (a₀ a₁ : R) (x : V → R) :
    IsDiscreteDirichlet w i₀ i₁ a₀ a₁ x ↔
      x i₀ = a₀ ∧ x i₁ = a₁ ∧ ∀ k : V, k ≠ i₀ → k ≠ i₁ → (edgeWeightLapMatrix w *ᵥ x) k = 0 :=
  Iff.rfl

end HeatAndDirichletDefs

section DirichletUniqueness

variable {V : Type*} [Fintype V] [DecidableEq V] {R : Type*}
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]

private abbrev interiorType (i₀ i₁ : V) : Type _ :=
  {v : V // v ≠ i₀ ∧ v ≠ i₁}

private def extendZero (i₀ i₁ : V) (y : interiorType i₀ i₁ → R) (v : V) : R :=
  if hv : v ≠ i₀ ∧ v ≠ i₁ then y ⟨v, hv⟩ else 0

private def interiorLapMatrix (w : V → V → R) (i₀ i₁ : V) :
    Matrix (interiorType i₀ i₁) (interiorType i₀ i₁) R :=
  Matrix.of fun u v ↦ edgeWeightLapMatrix w u.val v.val

omit [LinearOrder R] [IsStrictOrderedRing R] in
private lemma interiorLapMatrix_mulVec (w : V → V → R) (i₀ i₁ : V)
    (y : interiorType i₀ i₁ → R) (u : interiorType i₀ i₁) :
    (interiorLapMatrix w i₀ i₁ *ᵥ y) u = (edgeWeightLapMatrix w *ᵥ extendZero i₀ i₁ y) u.val := by
  simp only [interiorLapMatrix, mulVec, dotProduct, of_apply, extendZero]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun v : V ↦ v ≠ i₀ ∧ v ≠ i₁)
    (fun v : V ↦ edgeWeightLapMatrix w u.val v * if hv : v ≠ i₀ ∧ v ≠ i₁ then y ⟨v, hv⟩ else 0)]
  have hzero : (∑ v : {v : V // ¬(v ≠ i₀ ∧ v ≠ i₁)},
      edgeWeightLapMatrix w u.val v.val * if hv : v.val ≠ i₀ ∧
        v.val ≠ i₁ then y ⟨v.val, hv⟩ else 0) = 0 := by
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    simp [v.property]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp [v.property]

private lemma ker_toLin'_interiorLapMatrix_eq_bot
    {w : V → V → R} (hw_symm : ∀ i j, w i j = w j i) (hw_nonneg : ∀ i j, 0 ≤ w i j)
    (hconn : (weightedSupportGraph hw_symm).Connected) (i₀ i₁ : V) :
    LinearMap.ker (Matrix.toLin' (interiorLapMatrix w i₀ i₁)) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro y hy
  rw [LinearMap.mem_ker, Matrix.toLin'_apply', Matrix.mulVecLin_apply] at hy
  have hdot : extendZero i₀ i₁ y ⬝ᵥ (edgeWeightLapMatrix w *ᵥ extendZero i₀ i₁ y) = 0 := by
    rw [dotProduct]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases hv : v ≠ i₀ ∧ v ≠ i₁
    · have hyu : (edgeWeightLapMatrix w *ᵥ extendZero i₀ i₁ y) v = 0 := by
        have := congr_fun hy ⟨v, hv⟩
        rwa [interiorLapMatrix_mulVec] at this
      simp [extendZero, hv, hyu]
    · simp [extendZero, hv]
  have hquad : Matrix.toLinearMap₂' R (edgeWeightLapMatrix w)
      (extendZero i₀ i₁ y) (extendZero i₀ i₁ y) = 0 := by
    rw [Matrix.toLinearMap₂'_apply', hdot]
  have hreach := (edgeWeightLapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_reachable
    hw_symm hw_nonneg (extendZero i₀ i₁ y)).mp hquad
  ext u
  have heq0 : extendZero i₀ i₁ y u.val = extendZero i₀ i₁ y i₀ := hreach u.val i₀ (hconn u.val i₀)
  have hu1 : extendZero i₀ i₁ y u.val = y u := by simp [extendZero, u.property]
  have hi0 : extendZero i₀ i₁ y i₀ = 0 := by simp [extendZero]
  simp only [Pi.zero_apply]
  rw [← hu1, heq0, hi0]

/-- On a connected weighted graph, the two-terminal discrete Dirichlet problem with distinct
boundary vertices `i₀ ≠ i₁` and arbitrary boundary values `a₀, a₁ : R` admits a unique
solution. -/
theorem existsUnique_isDiscreteDirichlet {w : V → V → R}
    (hw_symm : ∀ i j, w i j = w j i) (hw_nonneg : ∀ i j, 0 ≤ w i j)
    (hconn : (weightedSupportGraph hw_symm).Connected) {i₀ i₁ : V} (hne : i₀ ≠ i₁)
    (a₀ a₁ : R) :
    ∃! x : V → R, IsDiscreteDirichlet w i₀ i₁ a₀ a₁ x := by
  have hker : LinearMap.ker (Matrix.toLin' (interiorLapMatrix w i₀ i₁)) = ⊥ :=
    ker_toLin'_interiorLapMatrix_eq_bot hw_symm hw_nonneg hconn i₀ i₁
  have hsurj : Function.Surjective (Matrix.toLin' (interiorLapMatrix w i₀ i₁)) :=
    LinearMap.ker_eq_bot_iff_range_eq_top.mp hker |> fun htop ↦
      LinearMap.range_eq_top.mp htop
  let bdy : V → R := fun v ↦ if v = i₀ then a₀ else if v = i₁ then a₁ else 0
  let rhs : interiorType i₀ i₁ → R := fun u ↦ -(edgeWeightLapMatrix w *ᵥ bdy) u.val
  obtain ⟨y, hy⟩ := hsurj rhs
  let x : V → R := bdy + extendZero i₀ i₁ y
  have hx_sol : IsDiscreteDirichlet w i₀ i₁ a₀ a₁ x := by
    refine ⟨?_, ?_, ?_⟩
    · simp [x, bdy, extendZero]
    · simp [x, bdy, extendZero, hne.symm]
    · intro k hk0 hk1
      have hlin : edgeWeightLapMatrix w *ᵥ x =
          edgeWeightLapMatrix w *ᵥ bdy + edgeWeightLapMatrix w *ᵥ extendZero i₀ i₁ y :=
        Matrix.mulVec_add _ _ _
      rw [hlin, Pi.add_apply]
      have hyk := congr_fun hy ⟨k, ⟨hk0, hk1⟩⟩
      rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply, interiorLapMatrix_mulVec] at hyk
      simp only [rhs] at hyk
      linarith
  refine ⟨x, hx_sol, ?_⟩
  intro x' hx'
  let d : V → R := x' - x
  have hd0 : d i₀ = 0 := sub_eq_zero.mpr (hx'.1.trans hx_sol.1.symm)
  have hd1 : d i₁ = 0 := sub_eq_zero.mpr (hx'.2.1.trans hx_sol.2.1.symm)
  let yd : interiorType i₀ i₁ → R := fun u ↦ d u.val
  have hext : extendZero i₀ i₁ yd = d := by
    ext v
    by_cases hv0 : v = i₀
    · subst hv0; simp [extendZero, hd0]
    · by_cases hv1 : v = i₁
      · subst hv1; simp [extendZero, hd1]
      · simp [extendZero, yd, hv0, hv1]
  have hyd_ker : yd ∈ LinearMap.ker (Matrix.toLin' (interiorLapMatrix w i₀ i₁)) := by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply', Matrix.mulVecLin_apply]
    ext u
    rw [interiorLapMatrix_mulVec, hext]
    simp only [d, Matrix.mulVec_sub, Pi.sub_apply, Pi.zero_apply]
    rw [hx'.2.2 u.val u.property.1 u.property.2, hx_sol.2.2 u.val u.property.1 u.property.2,
      sub_self]
  rw [hker, Submodule.mem_bot] at hyd_ker
  have hd_zero : d = 0 := by
    rw [← hext, hyd_ker]
    ext v
    simp [extendZero]
  exact sub_eq_zero.mp hd_zero

/-- The unique solution to the two-terminal discrete Dirichlet problem on a connected weighted
graph with distinct boundary vertices `i₀ ≠ i₁` and boundary values `a₀, a₁ : R`. -/
noncomputable def discreteDirichletSolution {w : V → V → R}
    (hw_symm : ∀ i j, w i j = w j i) (hw_nonneg : ∀ i j, 0 ≤ w i j)
    (hconn : (weightedSupportGraph hw_symm).Connected) {i₀ i₁ : V} (hne : i₀ ≠ i₁)
    (a₀ a₁ : R) : V → R :=
  (existsUnique_isDiscreteDirichlet hw_symm hw_nonneg hconn hne a₀ a₁).choose

/-- Specification satisfied by `discreteDirichletSolution`. -/
theorem discreteDirichletSolution_spec {w : V → V → R}
    (hw_symm : ∀ i j, w i j = w j i) (hw_nonneg : ∀ i j, 0 ≤ w i j)
    (hconn : (weightedSupportGraph hw_symm).Connected) {i₀ i₁ : V} (hne : i₀ ≠ i₁)
    (a₀ a₁ : R) :
    IsDiscreteDirichlet w i₀ i₁ a₀ a₁
      (discreteDirichletSolution hw_symm hw_nonneg hconn hne a₀ a₁) :=
  (existsUnique_isDiscreteDirichlet hw_symm hw_nonneg hconn hne a₀ a₁).choose_spec.1

/-- Any solution of `IsDiscreteDirichlet` on a connected weighted graph equals
`discreteDirichletSolution`. -/
theorem discreteDirichletSolution_eq {w : V → V → R}
    (hw_symm : ∀ i j, w i j = w j i) (hw_nonneg : ∀ i j, 0 ≤ w i j)
    (hconn : (weightedSupportGraph hw_symm).Connected) {i₀ i₁ : V} (hne : i₀ ≠ i₁)
    (a₀ a₁ : R) {x : V → R} (hx : IsDiscreteDirichlet w i₀ i₁ a₀ a₁ x) :
    x = discreteDirichletSolution hw_symm hw_nonneg hconn hne a₀ a₁ :=
  (existsUnique_isDiscreteDirichlet hw_symm hw_nonneg hconn hne a₀ a₁).unique hx
    (discreteDirichletSolution_spec hw_symm hw_nonneg hconn hne a₀ a₁)

private lemma harmonic_lower_bound {w : V → V → R}
    (hw_symm : ∀ i j, w i j = w j i) (hw_nonneg : ∀ i j, 0 ≤ w i j)
    (hconn : (weightedSupportGraph hw_symm).Connected) {i₀ i₁ : V}
    {a₀ a₁ : R} (ha : a₀ ≤ a₁) {x : V → R} (hx : IsDiscreteDirichlet w i₀ i₁ a₀ a₁ x)
    (v : V) :
    a₀ ≤ x v := by
  have hne_univ : (univ : Finset V).Nonempty := ⟨v, mem_univ v⟩
  let m : R := univ.inf' hne_univ x
  have hm_le : ∀ u : V, m ≤ x u := fun u ↦ Finset.inf'_le x (mem_univ u)
  by_cases hma : a₀ ≤ m
  · exact hma.trans (hm_le v)
  · push Not at hma
    exfalso
    have hi0_not : x i₀ ≠ m := by rw [hx.1]; exact ne_of_gt hma
    have hi1_not : x i₁ ≠ m := by rw [hx.2.1]; exact ne_of_gt (lt_of_lt_of_le hma ha)
    obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_eq_inf' hne_univ x
    have hreach := hconn u₀ i₀
    obtain ⟨p⟩ := hreach
    have hstep : ∀ {a b : V} (q : (weightedSupportGraph hw_symm).Walk a b),
        x a = m → x b ≠ m → ∃ u, x u = m ∧ u ≠ i₀ ∧ u ≠ i₁ ∧
          ∃ z, (weightedSupportGraph hw_symm).Adj u z ∧ x z ≠ m := by
      intro a b q
      induction q with
      | nil => intro h1 h2; exact False.elim (h2 h1)
      | @cons a c b hadj q' ih =>
        intro ha_m hb_nm
        by_cases hc_m : x c = m
        · exact ih hc_m hb_nm
        · refine ⟨a, ha_m, ?_, ?_, c, hadj, hc_m⟩
          · intro hai0; subst hai0; exact hi0_not ha_m
          · intro hai1; subst hai1; exact hi1_not ha_m
    obtain ⟨u, hu_m, hu0, hu1, z, hadj_uz, hz_nm⟩ := hstep p hu₀.symm hi0_not
    have hlap0 : (edgeWeightLapMatrix w *ᵥ x) u = 0 := hx.2.2 u hu0 hu1
    rw [edgeWeightLapMatrix_mulVec_apply] at hlap0
    have hterm_nonpos : ∀ j ∈ univ, w u j * (x u - x j) ≤ 0 := fun j _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hw_nonneg u j) (sub_nonpos.mpr (hu_m ▸ hm_le j))
    have hterm_neg : w u z * (x u - x z) < 0 := by
      refine mul_neg_of_pos_of_neg hadj_uz.2 (sub_neg.mpr ?_)
      rw [hu_m]
      exact lt_of_le_of_ne (hm_le z) (Ne.symm hz_nm)
    have hsum_neg : ∑ j : V, w u j * (x u - x j) < 0 := by
      simpa using Finset.sum_lt_sum hterm_nonpos ⟨z, mem_univ z, hterm_neg⟩
    linarith

private lemma harmonic_upper_bound {w : V → V → R}
    (hw_symm : ∀ i j, w i j = w j i) (hw_nonneg : ∀ i j, 0 ≤ w i j)
    (hconn : (weightedSupportGraph hw_symm).Connected) {i₀ i₁ : V}
    {a₀ a₁ : R} (ha : a₀ ≤ a₁) {x : V → R} (hx : IsDiscreteDirichlet w i₀ i₁ a₀ a₁ x)
    (v : V) :
    x v ≤ a₁ := by
  have hneg : IsDiscreteDirichlet w i₁ i₀ (-a₁) (-a₀) (-x) := by
    refine ⟨?_, ?_, ?_⟩
    · simp [hx.2.1]
    · simp [hx.1]
    · intro k hk1 hk0
      rw [Matrix.mulVec_neg, Pi.neg_apply, hx.2.2 k hk0 hk1, neg_zero]
  have hlb := harmonic_lower_bound hw_symm hw_nonneg hconn (neg_le_neg ha) hneg v
  simp only [Pi.neg_apply, neg_le_neg_iff] at hlb
  exact hlb

/-- Discrete maximum and minimum principle: when `a₀ ≤ a₁`, the discrete Dirichlet solution on a
connected weighted graph takes all values in the closed interval `[a₀, a₁]`. -/
theorem discreteDirichletSolution_mem_Icc {w : V → V → R}
    (hw_symm : ∀ i j, w i j = w j i) (hw_nonneg : ∀ i j, 0 ≤ w i j)
    (hconn : (weightedSupportGraph hw_symm).Connected) {i₀ i₁ : V} (hne : i₀ ≠ i₁)
    {a₀ a₁ : R} (ha : a₀ ≤ a₁) (v : V) :
    discreteDirichletSolution hw_symm hw_nonneg hconn hne a₀ a₁ v ∈ Set.Icc a₀ a₁ := by
  have hspec := discreteDirichletSolution_spec hw_symm hw_nonneg hconn hne a₀ a₁
  exact ⟨harmonic_lower_bound hw_symm hw_nonneg hconn ha hspec v,
    harmonic_upper_bound hw_symm hw_nonneg hconn ha hspec v⟩

/-- Boundary-swap duality for the `(0, 1)` discrete Dirichlet problem: if $x$ solves the
Dirichlet problem with $x(i_0) = 0$ and $x(i_1) = 1$, then $\mathbf{1} - x$ solves the
Dirichlet problem with swapped boundary terminals $(i_1, i_0)$. -/
theorem one_sub_discreteDirichletSolution {w : V → V → R}
    (hw_symm : ∀ i j, w i j = w j i) (hw_nonneg : ∀ i j, 0 ≤ w i j)
    (hconn : (weightedSupportGraph hw_symm).Connected) {i₀ i₁ : V} (hne : i₀ ≠ i₁) :
    (1 : V → R) - discreteDirichletSolution hw_symm hw_nonneg hconn hne 0 1 =
      discreteDirichletSolution hw_symm hw_nonneg hconn hne.symm 0 1 := by
  have hspec := discreteDirichletSolution_spec hw_symm hw_nonneg hconn hne 0 1
  apply discreteDirichletSolution_eq hw_symm hw_nonneg hconn hne.symm 0 1
  refine ⟨?_, ?_, ?_⟩
  · simp [hspec.2.1]
  · simp [hspec.1]
  · intro k hk1 hk0
    rw [Matrix.mulVec_sub, edgeWeightLapMatrix_mulVec_one_eq_zero, zero_sub, Pi.neg_apply,
      hspec.2.2 k hk0 hk1, neg_zero]

end DirichletUniqueness

end SimpleGraph
