/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.WeightedGraph.FormalOperator
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Finite-Graph Differential Calculus, Implicit Laplacian Resolvent, and Simplex Wasserstein Gradient

This module develops discrete differential calculus on finite weighted graphs, the implicit
Laplacian resolvent $S_\tau = (I - \tau \Delta_G)^{-1}$, and affine simplex geometry with
Wasserstein gradients on the probability simplex, using bare graph weights
$\omega : V \to V \to \mathbb{R}$ (`WeightedGraph.IsGraphWeight`) and canonical Hilbert-space
carriers `EuclideanSpace ℝ V` and `WeightedGraph.skewEdgeSubmodule V`.

## Main declarations

- **Skew-symmetric edge fields and edge inner product**: `WeightedGraph.isGraphWeight_finite_iff`,
  `WeightedGraph.IsSkewEdgeField`, `WeightedGraph.skewEdgeFunSubmodule`, `WeightedGraph.edgeInner`,
  `WeightedGraph.edgeNormSq`, `WeightedGraph.edgeNorm`, `WeightedGraph.skewEdgeSubmodule`,
  `WeightedGraph.edgeInnerE`, `WeightedGraph.edgeNormSqE`, `WeightedGraph.edgeNormE`,
  `WeightedGraph.abs_edgeInner_le_edgeNorm_mul`.
- **Discrete gradient, divergence, Laplacian, and integration by parts**:
  `WeightedGraph.graphGrad`, `WeightedGraph.graphDiv`, `WeightedGraph.graphLaplacian`,
  `WeightedGraph.graphLaplacian_eq_graphDiv_graphGrad`,
  `WeightedGraph.graphLaplacian_eq_neg_formalLaplacian`,
  `WeightedGraph.sum_mul_graphDiv_eq_neg_edgeInner`,
  `WeightedGraph.sum_mul_graphLaplacian_eq_neg_edgeInner`,
  `WeightedGraph.graphGrad_eq_zero_iff_exists_const`,
  `WeightedGraph.edgeNormSq_graphGrad_eq_zero_iff_exists_const`,
  `WeightedGraph.graphLaplacian_eq_zero_iff_exists_const`,
  `WeightedGraph.graphGradCLM`, `WeightedGraph.graphDivCLM`, `WeightedGraph.graphLaplacianCLM`.
- **Implicit resolvent $S_\tau = (I - \tau \Delta_G)^{-1}$**:
  `WeightedGraph.resolventLeftCLM`, `WeightedGraph.resolventEquiv`, `WeightedGraph.graphResolvent`,
  `WeightedGraph.norm_graphResolvent_le`, `WeightedGraph.opNorm_graphResolvent_le`,
  `WeightedGraph.sum_graphResolvent`, `WeightedGraph.graphResolvent_const`,
  `WeightedGraph.le_graphResolvent_of_forall_le`, `WeightedGraph.graphResolvent_le_of_forall_le`,
  `WeightedGraph.lt_graphResolvent_of_forall_lt`, `WeightedGraph.abs_graphResolvent_le_sup`.
- **Simplex affine geometry, Wasserstein gradient, and witnesses**:
  `WeightedGraph.zeroSumSubmodule`, `WeightedGraph.zeroSumProj`,
  `WeightedGraph.unitSumHyperplane`, `WeightedGraph.probSimplex`,
  `WeightedGraph.probSimplexInterior`, `WeightedGraph.trimmedSimplex`,
  `WeightedGraph.trimmedSimplexInterior`, `WeightedGraph.convex_trimmedSimplex`,
  `WeightedGraph.isCompact_trimmedSimplex`, `WeightedGraph.simplexGrad`,
  `WeightedGraph.wassersteinGrad`, `WeightedGraph.wassersteinGrad_eq_graphGrad_of_fderiv`,
  `WeightedGraph.exists_connected_graphResolvent_fin2`,
  `WeightedGraph.exists_not_isSkewEdgeField_fin2`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace WeightedGraph

/-! ### Finite-Graph Weights, Skew-Symmetric Edge Fields, and Edge Inner Product -/

section SkewEdgeFields

variable {V : Type*}

/-- On a finite vertex set $V$, summability in the second variable is automatic, so `IsGraphWeight`
reduces to nonnegativity, symmetry, and vanishing diagonal. -/
theorem isGraphWeight_finite_iff [Finite V] (ω : V → V → ℝ) :
    IsGraphWeight ω ↔ (∀ i j, 0 ≤ ω i j) ∧ (∀ i j, ω i j = ω j i) ∧ ∀ i, ω i i = 0 := by
  have : Fintype V := Fintype.ofFinite V
  have hsum : ∀ x : V, Summable (ω x) := fun x ↦
    summable_of_ne_finset_zero (s := Finset.univ) fun y hy ↦ (hy (Finset.mem_univ y)).elim
  simp [isGraphWeight_iff, hsum]

/-- An edge field $p : V \to V \to \mathbb{R}$ is skew-symmetric if $p(i, j) = -p(j, i)$ for all
$i, j \in V$. -/
def IsSkewEdgeField (p : V → V → ℝ) : Prop := ∀ i j, p i j = -p j i

lemma isSkewEdgeField_def (p : V → V → ℝ) : IsSkewEdgeField p = ∀ i j, p i j = -p j i := rfl

@[simp, grind =] lemma isSkewEdgeField_iff (p : V → V → ℝ) :
    IsSkewEdgeField p ↔ ∀ i j, p i j = -p j i := Iff.rfl

lemma isSkewEdgeField_zero : IsSkewEdgeField (0 : V → V → ℝ) := fun _ _ ↦ by simp

lemma isSkewEdgeField_add {p q : V → V → ℝ}
    (hp : IsSkewEdgeField p) (hq : IsSkewEdgeField q) : IsSkewEdgeField (p + q) := fun i j ↦ by
  simp only [Pi.add_apply, hp i j, hq i j]; ring

lemma isSkewEdgeField_neg {p : V → V → ℝ} (hp : IsSkewEdgeField p) :
    IsSkewEdgeField (-p) := fun i j ↦ by simp only [Pi.neg_apply, hp i j]

lemma isSkewEdgeField_sub {p q : V → V → ℝ}
    (hp : IsSkewEdgeField p) (hq : IsSkewEdgeField q) : IsSkewEdgeField (p - q) := fun i j ↦ by
  simp only [Pi.sub_apply, hp i j, hq i j]; ring

lemma isSkewEdgeField_smul (c : ℝ) {p : V → V → ℝ} (hp : IsSkewEdgeField p) :
    IsSkewEdgeField (c • p) := fun i j ↦ by simp only [Pi.smul_apply, smul_eq_mul, hp i j]; ring

lemma isSkewEdgeField_diag {p : V → V → ℝ} (hp : IsSkewEdgeField p) (i : V) : p i i = 0 := by
  linarith [hp i i]

/-- The $\mathbb{R}$-submodule of skew-symmetric edge fields inside $V \to V \to \mathbb{R}$. -/
def skewEdgeFunSubmodule (V : Type*) : Submodule ℝ (V → V → ℝ) where
  carrier := {p | IsSkewEdgeField p}
  zero_mem' := isSkewEdgeField_zero
  add_mem' hp hq := isSkewEdgeField_add hp hq
  smul_mem' c _ hp := isSkewEdgeField_smul c hp

@[simp, grind =] lemma mem_skewEdgeFunSubmodule_iff {p : V → V → ℝ} :
    p ∈ skewEdgeFunSubmodule V ↔ IsSkewEdgeField p := Iff.rfl

end SkewEdgeFields

section EdgeInner

/-- The Hilbert subspace $\mathbb{S}^{V \times V} \subseteq \ell^2(V \times V; \mathbb{R})$ of
skew-symmetric edge fields, inheriting `NormedAddCommGroup`, `InnerProductSpace ℝ`,
`FiniteDimensional ℝ`, and `CompleteSpace` directly from `Submodule` of `EuclideanSpace`. -/
def skewEdgeSubmodule (V : Type*) : Submodule ℝ (EuclideanSpace ℝ (V × V)) where
  carrier := {p | ∀ i j : V, p (i, j) = -p (j, i)}
  zero_mem' := by simp
  add_mem' hp hq i j := by simp only [PiLp.add_apply, hp i j, hq i j]; ring
  smul_mem' c _ hp i j := by simp only [PiLp.smul_apply, smul_eq_mul, hp i j]; ring

variable {V : Type*}

@[simp, grind =] lemma mem_skewEdgeSubmodule_iff {p : EuclideanSpace ℝ (V × V)} :
    p ∈ skewEdgeSubmodule V ↔ ∀ i j : V, p (i, j) = -p (j, i) := Iff.rfl

lemma isSkewEdgeField_curry_of_mem {p : EuclideanSpace ℝ (V × V)} (hp : p ∈ skewEdgeSubmodule V) :
    IsSkewEdgeField (fun i j ↦ p (i, j)) := hp

variable [Fintype V]

/-- The discrete edge inner product $\langle p, q \rangle_E = \frac{1}{2} \sum_{i, j \in V}
p(i, j) q(i, j)$ on edge fields $V \to V \to \mathbb{R}$. -/
noncomputable def edgeInner (p q : V → V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, p i j * q i j

lemma edgeInner_def (p q : V → V → ℝ) :
    edgeInner p q = (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, p i j * q i j := rfl

/-- The squared discrete edge norm $\|p\|_E^2 = \langle p, p \rangle_E$. -/
noncomputable def edgeNormSq (p : V → V → ℝ) : ℝ := edgeInner p p

lemma edgeNormSq_def (p : V → V → ℝ) : edgeNormSq p = edgeInner p p := rfl

lemma edgeNormSq_eq_half_sum_sq (p : V → V → ℝ) :
    edgeNormSq p = (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, (p i j) ^ 2 := by
  simp only [edgeNormSq_def, edgeInner_def, sq]

/-- The discrete edge norm $\|p\|_E = \sqrt{\langle p, p \rangle_E}$. -/
noncomputable def edgeNorm (p : V → V → ℝ) : ℝ := Real.sqrt (edgeNormSq p)

lemma edgeNorm_def (p : V → V → ℝ) : edgeNorm p = Real.sqrt (edgeNormSq p) := rfl

lemma edgeInner_symm (p q : V → V → ℝ) : edgeInner p q = edgeInner q p := by
  simp only [edgeInner_def]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

@[simp, grind =] lemma edgeInner_zero_left (q : V → V → ℝ) : edgeInner 0 q = 0 := by
  simp [edgeInner_def]

@[simp, grind =] lemma edgeInner_zero_right (p : V → V → ℝ) : edgeInner p 0 = 0 := by
  simp [edgeInner_def]

lemma edgeInner_add_left (p₁ p₂ q : V → V → ℝ) :
    edgeInner (p₁ + p₂) q = edgeInner p₁ q + edgeInner p₂ q := by
  simp only [edgeInner_def, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

lemma edgeInner_add_right (p q₁ q₂ : V → V → ℝ) :
    edgeInner p (q₁ + q₂) = edgeInner p q₁ + edgeInner p q₂ := by
  rw [edgeInner_symm, edgeInner_add_left, edgeInner_symm p q₁, edgeInner_symm p q₂]

lemma edgeInner_smul_left (c : ℝ) (p q : V → V → ℝ) :
    edgeInner (c • p) q = c * edgeInner p q := by
  simp only [edgeInner_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring

lemma edgeInner_smul_right (c : ℝ) (p q : V → V → ℝ) :
    edgeInner p (c • q) = c * edgeInner p q := by
  rw [edgeInner_symm, edgeInner_smul_left, edgeInner_symm]

lemma edgeInner_neg_left (p q : V → V → ℝ) : edgeInner (-p) q = -edgeInner p q := by
  simpa using edgeInner_smul_left (-1) p q

lemma edgeInner_neg_right (p q : V → V → ℝ) : edgeInner p (-q) = -edgeInner p q := by
  simpa using edgeInner_smul_right (-1) p q

lemma edgeInner_sub_left (p₁ p₂ q : V → V → ℝ) :
    edgeInner (p₁ - p₂) q = edgeInner p₁ q - edgeInner p₂ q := by
  rw [sub_eq_add_neg, edgeInner_add_left, edgeInner_neg_left, sub_eq_add_neg]

lemma edgeInner_sub_right (p q₁ q₂ : V → V → ℝ) :
    edgeInner p (q₁ - q₂) = edgeInner p q₁ - edgeInner p q₂ := by
  rw [sub_eq_add_neg, edgeInner_add_right, edgeInner_neg_right, sub_eq_add_neg]

@[simp, grind =] lemma edgeNormSq_zero : edgeNormSq (0 : V → V → ℝ) = 0 := by simp [edgeNormSq_def]

@[simp, grind =] lemma edgeNorm_zero : edgeNorm (0 : V → V → ℝ) = 0 := by simp [edgeNorm_def]

lemma edgeNormSq_nonneg (p : V → V → ℝ) : 0 ≤ edgeNormSq p := by
  rw [edgeNormSq_eq_half_sum_sq]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

lemma edgeNorm_nonneg (p : V → V → ℝ) : 0 ≤ edgeNorm p := Real.sqrt_nonneg _

lemma sq_edgeNorm (p : V → V → ℝ) : (edgeNorm p) ^ 2 = edgeNormSq p :=
  Real.sq_sqrt (edgeNormSq_nonneg p)

@[simp] lemma edgeNormSq_eq_zero_iff {p : V → V → ℝ} : edgeNormSq p = 0 ↔ p = 0 := by
  rw [edgeNormSq_eq_half_sum_sq]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  have hsum : ∑ i : V, ∑ j : V, (p i j) ^ 2 = 0 := by linarith
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ sq_nonneg (p i j)).mp hsum
  ext i j
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (p i k)).mp
    (h1 i (Finset.mem_univ i)) j (Finset.mem_univ j))

@[simp] lemma edgeNorm_eq_zero_iff {p : V → V → ℝ} : edgeNorm p = 0 ↔ p = 0 := by
  rw [edgeNorm_def, Real.sqrt_eq_zero (edgeNormSq_nonneg p), edgeNormSq_eq_zero_iff]

/-- The discrete edge inner product $\langle p, q \rangle_E = \frac{1}{2} \langle p, q \rangle$ on
`EuclideanSpace ℝ (V × V)`. -/
noncomputable def edgeInnerE (p q : EuclideanSpace ℝ (V × V)) : ℝ := (1 / 2 : ℝ) * ⟪p, q⟫_ℝ

lemma edgeInnerE_def (p q : EuclideanSpace ℝ (V × V)) : edgeInnerE p q = (1 / 2 : ℝ) * ⟪p, q⟫_ℝ :=
  rfl

/-- The squared discrete edge norm on `EuclideanSpace ℝ (V × V)`. -/
noncomputable def edgeNormSqE (p : EuclideanSpace ℝ (V × V)) : ℝ := edgeInnerE p p

lemma edgeNormSqE_def (p : EuclideanSpace ℝ (V × V)) : edgeNormSqE p = edgeInnerE p p := rfl

/-- The discrete edge norm on `EuclideanSpace ℝ (V × V)`. -/
noncomputable def edgeNormE (p : EuclideanSpace ℝ (V × V)) : ℝ := Real.sqrt (edgeNormSqE p)

lemma edgeNormE_def (p : EuclideanSpace ℝ (V × V)) : edgeNormE p = Real.sqrt (edgeNormSqE p) := rfl

/-- Compatibility between `edgeInnerE` on `EuclideanSpace ℝ (V × V)` and `edgeInner`. -/
theorem edgeInnerE_eq_edgeInner (p q : EuclideanSpace ℝ (V × V)) :
    edgeInnerE p q = edgeInner (fun i j ↦ p (i, j)) (fun i j ↦ q (i, j)) := by
  rw [edgeInnerE_def, edgeInner_def, PiLp.inner_apply, Fintype.sum_prod_type]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

lemma edgeNormSqE_eq_edgeNormSq (p : EuclideanSpace ℝ (V × V)) :
    edgeNormSqE p = edgeNormSq (fun i j ↦ p (i, j)) := edgeInnerE_eq_edgeInner p p

lemma edgeNormE_eq_edgeNorm (p : EuclideanSpace ℝ (V × V)) :
    edgeNormE p = edgeNorm (fun i j ↦ p (i, j)) := by
  rw [edgeNormE_def, edgeNorm_def, edgeNormSqE_eq_edgeNormSq]

lemma edgeNormSqE_eq_half_norm_sq (p : EuclideanSpace ℝ (V × V)) :
    edgeNormSqE p = (1 / 2 : ℝ) * ‖p‖ ^ 2 := by
  rw [edgeNormSqE_def, edgeInnerE_def, real_inner_self_eq_norm_sq]

/-- Exact norm proportionality $\|p\|_E = 2^{-1/2} \|p\|$ on `EuclideanSpace ℝ (V × V)`. -/
theorem edgeNormE_eq_inv_sqrt_two_mul_norm (p : EuclideanSpace ℝ (V × V)) :
    edgeNormE p = (Real.sqrt 2)⁻¹ * ‖p‖ := by
  rw [edgeNormE_def, edgeNormSqE_eq_half_norm_sq, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (norm_nonneg p), one_div, Real.sqrt_inv]

/-- Cauchy–Schwarz inequality for the discrete edge inner product:
$|\langle p, q \rangle_E| \le \|p\|_E \|q\|_E$. -/
theorem abs_edgeInner_le_edgeNorm_mul (p q : V → V → ℝ) :
    |edgeInner p q| ≤ edgeNorm p * edgeNorm q := by
  let pE : EuclideanSpace ℝ (V × V) := WithLp.toLp 2 (fun e : V × V ↦ p e.1 e.2)
  let qE : EuclideanSpace ℝ (V × V) := WithLp.toLp 2 (fun e : V × V ↦ q e.1 e.2)
  have hp : (fun i j ↦ pE (i, j)) = p := rfl
  have hq : (fun i j ↦ qE (i, j)) = q := rfl
  rw [← hp, ← hq, ← edgeInnerE_eq_edgeInner, ← edgeNormE_eq_edgeNorm, ← edgeNormE_eq_edgeNorm,
    edgeInnerE_def, edgeNormE_eq_inv_sqrt_two_mul_norm, edgeNormE_eq_inv_sqrt_two_mul_norm,
    abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity), one_div]
  have hinv : (Real.sqrt 2)⁻¹ * ‖pE‖ * ((Real.sqrt 2)⁻¹ * ‖qE‖) =
      (1 / 2 : ℝ) * (‖pE‖ * ‖qE‖) := by
    calc (Real.sqrt 2)⁻¹ * ‖pE‖ * ((Real.sqrt 2)⁻¹ * ‖qE‖)
        = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * (‖pE‖ * ‖qE‖) := by ring
      _ = (1 / 2 : ℝ) * (‖pE‖ * ‖qE‖) := by rw [h2]
  rw [hinv]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm pE qE) (by positivity)

end EdgeInner

/-! ### Finite-Graph Gradient, Divergence, Laplacian, and Integration by Parts -/

section DiscreteOperators
variable {V : Type*}

/-- The weighted discrete gradient $(\nabla_G v)(i, j) = \sqrt{\omega(i, j)} (v(i) - v(j))$ of a
vertex function $v : V \to \mathbb{R}$. -/
noncomputable def graphGrad (ω : V → V → ℝ) (v : V → ℝ) (i j : V) : ℝ :=
  Real.sqrt (ω i j) * (v i - v j)

lemma graphGrad_def (ω : V → V → ℝ) (v : V → ℝ) (i j : V) :
    graphGrad ω v i j = Real.sqrt (ω i j) * (v i - v j) := rfl

@[simp, grind =] lemma graphGrad_apply (ω : V → V → ℝ) (v : V → ℝ) (i j : V) :
    graphGrad ω v i j = Real.sqrt (ω i j) * (v i - v j) := rfl

@[simp] lemma graphGrad_zero (ω : V → V → ℝ) : graphGrad ω (0 : V → ℝ) = 0 := by ext i j; simp

@[simp] lemma graphGrad_const (ω : V → V → ℝ) (c : ℝ) : graphGrad ω (fun _ ↦ c) = 0 := by
  ext i j; simp

lemma graphGrad_add (ω : V → V → ℝ) (v w : V → ℝ) :
    graphGrad ω (v + w) = graphGrad ω v + graphGrad ω w := by
  ext i j; simp only [graphGrad_apply, Pi.add_apply]; ring

lemma graphGrad_neg (ω : V → V → ℝ) (v : V → ℝ) :
    graphGrad ω (-v) = -graphGrad ω v := by
  ext i j; simp only [graphGrad_apply, Pi.neg_apply]; ring

lemma graphGrad_sub (ω : V → V → ℝ) (v w : V → ℝ) :
    graphGrad ω (v - w) = graphGrad ω v - graphGrad ω w := by
  ext i j; simp only [graphGrad_apply, Pi.sub_apply]; ring

lemma graphGrad_smul (ω : V → V → ℝ) (c : ℝ) (v : V → ℝ) :
    graphGrad ω (c • v) = c • graphGrad ω v := by
  ext i j; simp only [graphGrad_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- When $\omega$ is symmetric, $\nabla_G v$ is a skew-symmetric edge field for every $v$. -/
theorem isSkewEdgeField_graphGrad {ω : V → V → ℝ} (hω : ∀ i j, ω i j = ω j i) (v : V → ℝ) :
    IsSkewEdgeField (graphGrad ω v) := fun i j ↦ by simp only [graphGrad_apply, hω i j]; ring

section FintypeOperators
variable [Fintype V]

/-- The weighted discrete divergence $(\mathrm{div}_G p)(i) = -\sum_{j \in V} \sqrt{\omega(i, j)}
p(i, j)$ of an edge field $p : V \to V \to \mathbb{R}$. -/
noncomputable def graphDiv (ω : V → V → ℝ) (p : V → V → ℝ) (i : V) : ℝ :=
  -∑ j : V, Real.sqrt (ω i j) * p i j

lemma graphDiv_def (ω : V → V → ℝ) (p : V → V → ℝ) (i : V) :
    graphDiv ω p i = -∑ j : V, Real.sqrt (ω i j) * p i j := rfl

@[simp, grind =] lemma graphDiv_apply (ω : V → V → ℝ) (p : V → V → ℝ) (i : V) :
    graphDiv ω p i = -∑ j : V, Real.sqrt (ω i j) * p i j := rfl

@[simp] lemma graphDiv_zero (ω : V → V → ℝ) : graphDiv ω (0 : V → V → ℝ) = 0 := by ext i; simp

lemma graphDiv_add (ω : V → V → ℝ) (p q : V → V → ℝ) :
    graphDiv ω (p + q) = graphDiv ω p + graphDiv ω q := by
  ext i; simp only [graphDiv_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring

lemma graphDiv_neg (ω : V → V → ℝ) (p : V → V → ℝ) :
    graphDiv ω (-p) = -graphDiv ω p := by
  ext i; simp only [graphDiv_apply, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_neg]

lemma graphDiv_sub (ω : V → V → ℝ) (p q : V → V → ℝ) :
    graphDiv ω (p - q) = graphDiv ω p - graphDiv ω q := by
  ext i; simp only [graphDiv_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring

lemma graphDiv_smul (ω : V → V → ℝ) (c : ℝ) (p : V → V → ℝ) :
    graphDiv ω (c • p) = c • graphDiv ω p := by
  ext i; simp only [graphDiv_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum]
  ring

/-- The negative-semidefinite weighted graph Laplacian
$(\Delta_G v)(i) = \sum_{j \in V} \omega(i, j) (v(j) - v(i))$ on a finite vertex set $V$. -/
noncomputable def graphLaplacian (ω : V → V → ℝ) (v : V → ℝ) (i : V) : ℝ :=
  ∑ j : V, ω i j * (v j - v i)

lemma graphLaplacian_def (ω : V → V → ℝ) (v : V → ℝ) (i : V) :
    graphLaplacian ω v i = ∑ j : V, ω i j * (v j - v i) := rfl

@[simp, grind =] lemma graphLaplacian_apply (ω : V → V → ℝ) (v : V → ℝ) (i : V) :
    graphLaplacian ω v i = ∑ j : V, ω i j * (v j - v i) := rfl

@[simp] lemma graphLaplacian_zero (ω : V → V → ℝ) : graphLaplacian ω (0 : V → ℝ) = 0 := by
  ext i; simp

@[simp] lemma graphLaplacian_const (ω : V → V → ℝ) (c : ℝ) : graphLaplacian ω (fun _ ↦ c) = 0 := by
  ext i; simp

lemma graphLaplacian_add (ω : V → V → ℝ) (v w : V → ℝ) :
    graphLaplacian ω (v + w) = graphLaplacian ω v + graphLaplacian ω w := by
  ext i; simp only [graphLaplacian_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma graphLaplacian_neg (ω : V → V → ℝ) (v : V → ℝ) :
    graphLaplacian ω (-v) = -graphLaplacian ω v := by
  ext i; simp only [graphLaplacian_apply, Pi.neg_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma graphLaplacian_sub (ω : V → V → ℝ) (v w : V → ℝ) :
    graphLaplacian ω (v - w) = graphLaplacian ω v - graphLaplacian ω w := by
  ext i; simp only [graphLaplacian_apply, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma graphLaplacian_smul (ω : V → V → ℝ) (c : ℝ) (v : V → ℝ) :
    graphLaplacian ω (c • v) = c • graphLaplacian ω v := by
  ext i; simp only [graphLaplacian_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- For nonnegative weights $\omega \ge 0$, the graph Laplacian factors as
$\Delta_G v = \mathrm{div}_G (\nabla_G v)$. -/
theorem graphLaplacian_eq_graphDiv_graphGrad {ω : V → V → ℝ} (hω : ∀ i j, 0 ≤ ω i j)
    (v : V → ℝ) (i : V) :
    graphDiv ω (graphGrad ω v) i = graphLaplacian ω v i := by
  rw [graphDiv_apply, graphLaplacian_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [graphGrad_apply, ← mul_assoc, Real.mul_self_sqrt (hω i j)]; ring

/-- Bridge between the negative-semidefinite PDE graph Laplacian $\Delta_G$ and the
positive-semidefinite formal Laplacian $L_\omega$ from `FormalOperator.lean`:
$\Delta_G v = -L_\omega v$. -/
theorem graphLaplacian_eq_neg_formalLaplacian (ω : V → V → ℝ) (v : V → ℝ) (i : V) :
    graphLaplacian ω v i = -formalLaplacian ω v i := by
  rw [graphLaplacian_apply, formalLaplacian_def, tsum_fintype, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Discrete integration by parts**: for symmetric edge weights $\omega$ and a skew-symmetric
edge field $p$, $\sum_i v_i (\mathrm{div}_G p)_i = -\langle \nabla_G v, p \rangle_E$. -/
theorem sum_mul_graphDiv_eq_neg_edgeInner {ω : V → V → ℝ} (hω : ∀ i j, ω i j = ω j i)
    {p : V → V → ℝ} (hp : IsSkewEdgeField p) (v : V → ℝ) :
    ∑ i : V, v i * graphDiv ω p i = -edgeInner (graphGrad ω v) p := by
  have h1 : ∑ i : V, v i * graphDiv ω p i =
      -∑ i : V, ∑ j : V, v i * Real.sqrt (ω i j) * p i j := by
    simp only [graphDiv_apply, mul_neg, Finset.sum_neg_distrib, neg_inj, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hswap : ∑ i : V, ∑ j : V, v j * Real.sqrt (ω i j) * p i j =
      -∑ i : V, ∑ j : V, v i * Real.sqrt (ω i j) * p i j := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hω i j, hp i j]; ring
  have hdiff : ∑ i : V, ∑ j : V, graphGrad ω v i j * p i j =
      (∑ i : V, ∑ j : V, v i * Real.sqrt (ω i j) * p i j) -
        ∑ i : V, ∑ j : V, v j * Real.sqrt (ω i j) * p i j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [graphGrad_apply]; ring
  rw [h1, edgeInner_def, hdiff, hswap]; ring

/-- Commuted discrete integration by parts:
$\sum_i (\mathrm{div}_G p)_i v_i = -\langle p, \nabla_G v \rangle_E$. -/
theorem sum_graphDiv_mul_eq_neg_edgeInner {ω : V → V → ℝ} (hω : ∀ i j, ω i j = ω j i)
    {p : V → V → ℝ} (hp : IsSkewEdgeField p) (v : V → ℝ) :
    ∑ i : V, graphDiv ω p i * v i = -edgeInner p (graphGrad ω v) := by
  calc ∑ i : V, graphDiv ω p i * v i
      = ∑ i : V, v i * graphDiv ω p i := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ = -edgeInner (graphGrad ω v) p := sum_mul_graphDiv_eq_neg_edgeInner hω hp v
    _ = -edgeInner p (graphGrad ω v) := by rw [edgeInner_symm]

/-- Mass conservation for discrete divergence: $\sum_{i \in V} (\mathrm{div}_G p)_i = 0$ for any
symmetric weight $\omega$ and skew-symmetric edge field $p$. -/
theorem sum_graphDiv_eq_zero {ω : V → V → ℝ} (hω : ∀ i j, ω i j = ω j i)
    {p : V → V → ℝ} (hp : IsSkewEdgeField p) :
    ∑ i : V, graphDiv ω p i = 0 := by
  simpa using sum_mul_graphDiv_eq_neg_edgeInner hω hp (fun _ ↦ 1)

/-- Mass conservation for the graph Laplacian: $\sum_{i \in V} (\Delta_G v)_i = 0$ whenever
$\omega$ is symmetric. -/
theorem sum_graphLaplacian_eq_zero {ω : V → V → ℝ} (hω : ∀ i j, ω i j = ω j i) (v : V → ℝ) :
    ∑ i : V, graphLaplacian ω v i = 0 := by
  have hswap : ∑ i : V, ∑ j : V, ω i j * (v j - v i) =
      -∑ i : V, ∑ j : V, ω i j * (v j - v i) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hω j i]; ring
  have h0 : ∑ i : V, ∑ j : V, ω i j * (v j - v i) = 0 := by linarith
  simpa only [graphLaplacian_apply] using h0

/-- Dirichlet Green identity for the graph Laplacian:
$\sum_i v_i (\Delta_G w)_i = -\langle \nabla_G v, \nabla_G w \rangle_E$. -/
theorem sum_mul_graphLaplacian_eq_neg_edgeInner {ω : V → V → ℝ} (hω : IsGraphWeight ω)
    (v w : V → ℝ) :
    ∑ i : V, v i * graphLaplacian ω w i = -edgeInner (graphGrad ω v) (graphGrad ω w) := by
  have hlap : ∀ i, graphLaplacian ω w i = graphDiv ω (graphGrad ω w) i := fun i ↦
    (graphLaplacian_eq_graphDiv_graphGrad hω.nonneg w i).symm
  simp_rw [hlap]
  exact sum_mul_graphDiv_eq_neg_edgeInner hω.symm (isSkewEdgeField_graphGrad hω.symm w) v

/-- Symmetry of the graph Laplacian on $\ell^2(V)$:
$\sum_i v_i (\Delta_G w)_i = \sum_i w_i (\Delta_G v)_i$ for symmetric weights $\omega$. -/
theorem sum_mul_graphLaplacian_symm {ω : V → V → ℝ} (hω : ∀ i j, ω i j = ω j i)
    (v w : V → ℝ) :
    ∑ i : V, v i * graphLaplacian ω w i = ∑ i : V, w i * graphLaplacian ω v i := by
  have h1 : ∀ f g : V → ℝ, ∑ i : V, f i * graphLaplacian ω g i =
      -(1 / 2 : ℝ) * ∑ i : V, ∑ j : V, ω i j * (f i - f j) * (g i - g j) := fun f g ↦ by
    have hswap : ∑ i : V, ∑ j : V, f j * ω i j * (g j - g i) =
        -∑ i : V, ∑ j : V, f i * ω i j * (g j - g i) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hω j i]; ring
    have hlhs : ∑ i : V, f i * graphLaplacian ω g i =
        ∑ i : V, ∑ j : V, f i * ω i j * (g j - g i) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [graphLaplacian_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hrhs : ∑ i : V, ∑ j : V, ω i j * (f i - f j) * (g i - g j) =
        -(∑ i : V, ∑ j : V, f i * ω i j * (g j - g i)) +
          ∑ i : V, ∑ j : V, f j * ω i j * (g j - g i) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hlhs, hrhs, hswap]; ring
  rw [h1 v w, h1 w v]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Negative semidefiniteness of the graph Laplacian:
$\sum_i v_i (\Delta_G v)_i \le 0$ for any graph weight $\omega$. -/
theorem sum_mul_graphLaplacian_self_nonpos {ω : V → V → ℝ} (hω : IsGraphWeight ω) (v : V → ℝ) :
    ∑ i : V, v i * graphLaplacian ω v i ≤ 0 := by
  rw [sum_mul_graphLaplacian_eq_neg_edgeInner hω, ← edgeNormSq_def]
  exact neg_nonpos.mpr (edgeNormSq_nonneg _)

end FintypeOperators

/-! ### Connectedness Kernel Characterizations -/

private lemma eq_of_walk_of_graphGrad_eq_zero {ω : V → V → ℝ} (hω : IsGraphWeight ω)
    {v : V → ℝ} (hv : graphGrad ω v = 0) {x y : V} (p : (supportGraph ω hω).Walk x y) :
    v x = v y := by
  induction p with
  | nil => rfl
  | @cons a b _ hadj _ ih =>
    have hsqrt : Real.sqrt (ω a b) ≠ 0 :=
      (Real.sqrt_pos.mpr ((supportGraph_adj ω hω a b).mp hadj)).ne'
    have h0 : Real.sqrt (ω a b) * (v a - v b) = 0 := by
      simpa [graphGrad_apply] using congrFun₂ hv a b
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hsqrt)).trans ih

/-- On a connected weighted graph, the kernel of $\nabla_G$ consists precisely of the constant
functions. -/
theorem graphGrad_eq_zero_iff_exists_const {ω : V → V → ℝ} (hω : IsGraphWeight ω)
    (hconn : (supportGraph ω hω).Connected) (v : V → ℝ) :
    graphGrad ω v = 0 ↔ ∃ c : ℝ, ∀ i : V, v i = c := by
  refine ⟨fun hv ↦ ?_, fun ⟨c, hc⟩ ↦ by rw [funext hc, graphGrad_const]⟩
  obtain ⟨i₀⟩ := hconn.nonempty
  exact ⟨v i₀, fun i ↦ (hconn i i₀).elim fun p ↦ eq_of_walk_of_graphGrad_eq_zero hω hv p⟩

/-- On a connected finite weighted graph, $\|\nabla_G v\|_E^2 = 0$ if and only if $v$ is
constant. -/
theorem edgeNormSq_graphGrad_eq_zero_iff_exists_const [Fintype V] {ω : V → V → ℝ}
    (hω : IsGraphWeight ω) (hconn : (supportGraph ω hω).Connected) (v : V → ℝ) :
    edgeNormSq (graphGrad ω v) = 0 ↔ ∃ c : ℝ, ∀ i : V, v i = c := by
  rw [edgeNormSq_eq_zero_iff, graphGrad_eq_zero_iff_exists_const hω hconn]

/-- On a connected finite weighted graph, $\Delta_G v = 0$ if and only if $v$ is constant. -/
theorem graphLaplacian_eq_zero_iff_exists_const [Fintype V] {ω : V → V → ℝ}
    (hω : IsGraphWeight ω) (hconn : (supportGraph ω hω).Connected) (v : V → ℝ) :
    graphLaplacian ω v = 0 ↔ ∃ c : ℝ, ∀ i : V, v i = c := by
  refine ⟨fun hlap ↦ ?_, fun ⟨c, hc⟩ ↦ by rw [funext hc, graphLaplacian_const]⟩
  have h := sum_mul_graphLaplacian_eq_neg_edgeInner hω v v
  rw [hlap] at h; simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h
  exact (edgeNormSq_graphGrad_eq_zero_iff_exists_const hω hconn v).mp
    (by linarith [edgeNormSq_def (graphGrad ω v)])

end DiscreteOperators

/-! ### Continuous Linear Operators on `EuclideanSpace ℝ V` and `skewEdgeSubmodule V` -/

section ContinuousLinearOperators
variable {V : Type*} [Fintype V]

/-- The discrete gradient as a continuous linear map
$\nabla_G : \ell^2(V; \mathbb{R}) \to \mathbb{S}^{V \times V}$. -/
noncomputable def graphGradCLM (ω : V → V → ℝ) (hω_symm : ∀ i j, ω i j = ω j i) :
    EuclideanSpace ℝ V →L[ℝ] skewEdgeSubmodule V :=
  LinearMap.toContinuousLinearMap
    { toFun v := ⟨WithLp.toLp 2 (fun e : V × V ↦ graphGrad ω v e.1 e.2), fun i j ↦
        isSkewEdgeField_graphGrad hω_symm v i j⟩
      map_add' v w := by ext ⟨i, j⟩; exact congrFun₂ (graphGrad_add ω v w) i j
      map_smul' c v := by ext ⟨i, j⟩; exact congrFun₂ (graphGrad_smul ω c v) i j }

lemma graphGradCLM_def (ω : V → V → ℝ) (hω_symm : ∀ i j, ω i j = ω j i)
    (v : EuclideanSpace ℝ V) :
    (graphGradCLM ω hω_symm v : EuclideanSpace ℝ (V × V)) =
      WithLp.toLp 2 (fun e : V × V ↦ graphGrad ω v e.1 e.2) := rfl

@[simp, grind =] lemma graphGradCLM_apply (ω : V → V → ℝ) (hω_symm : ∀ i j, ω i j = ω j i)
    (v : EuclideanSpace ℝ V) (i j : V) :
    (graphGradCLM ω hω_symm v : EuclideanSpace ℝ (V × V)) (i, j) = graphGrad ω v i j := rfl

/-- The discrete divergence as a continuous linear map
$\mathrm{div}_G : \mathbb{S}^{V \times V} \to \ell^2(V; \mathbb{R})$. -/
noncomputable def graphDivCLM (ω : V → V → ℝ) :
    skewEdgeSubmodule V →L[ℝ] EuclideanSpace ℝ V :=
  LinearMap.toContinuousLinearMap
    { toFun p := WithLp.toLp 2 (graphDiv ω fun i j ↦ (p : EuclideanSpace ℝ (V × V)) (i, j))
      map_add' p q := by
        ext i; exact congrFun (graphDiv_add ω (fun a b ↦ p.val (a, b)) (fun a b ↦ q.val (a, b))) i
      map_smul' c p := by
        ext i; exact congrFun (graphDiv_smul ω c (fun a b ↦ p.val (a, b))) i }

lemma graphDivCLM_def (ω : V → V → ℝ) (p : skewEdgeSubmodule V) :
    graphDivCLM ω p =
      WithLp.toLp 2 (graphDiv ω fun i j ↦ (p : EuclideanSpace ℝ (V × V)) (i, j)) := rfl

@[simp, grind =] lemma graphDivCLM_apply (ω : V → V → ℝ) (p : skewEdgeSubmodule V) (i : V) :
    graphDivCLM ω p i = graphDiv ω (fun a b ↦ (p : EuclideanSpace ℝ (V × V)) (a, b)) i := rfl

/-- The graph Laplacian as a continuous linear operator on `EuclideanSpace ℝ V`. -/
noncomputable def graphLaplacianCLM (ω : V → V → ℝ) :
    EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V :=
  LinearMap.toContinuousLinearMap
    { toFun v := WithLp.toLp 2 (graphLaplacian ω v)
      map_add' v w := by ext i; exact congrFun (graphLaplacian_add ω v w) i
      map_smul' c v := by ext i; exact congrFun (graphLaplacian_smul ω c v) i }

lemma graphLaplacianCLM_def (ω : V → V → ℝ) (v : EuclideanSpace ℝ V) :
    graphLaplacianCLM ω v = WithLp.toLp 2 (graphLaplacian ω v) := rfl

@[simp, grind =] lemma graphLaplacianCLM_apply (ω : V → V → ℝ) (v : EuclideanSpace ℝ V) (i : V) :
    graphLaplacianCLM ω v i = graphLaplacian ω v i := rfl

/-- Adjointness of `graphDivCLM` and `graphGradCLM` with respect to `inner` and `edgeInnerE`:
$\langle \mathrm{div}_G p, v \rangle = -\langle p, \nabla_G v \rangle_E$. -/
theorem inner_graphDivCLM_eq_neg_edgeInnerE {ω : V → V → ℝ} (hω_symm : ∀ i j, ω i j = ω j i)
    (p : skewEdgeSubmodule V) (v : EuclideanSpace ℝ V) :
    ⟪graphDivCLM ω p, v⟫_ℝ =
      -edgeInnerE (p : EuclideanSpace ℝ (V × V)) (graphGradCLM ω hω_symm v) := by
  rw [PiLp.inner_apply, edgeInnerE_eq_edgeInner]
  have hsum : ∑ i : V, ⟪graphDivCLM ω p i, v i⟫_ℝ =
      ∑ i : V, graphDiv ω (fun a b ↦ (p : EuclideanSpace ℝ (V × V)) (a, b)) i * v i :=
    Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
  rw [hsum,
    sum_graphDiv_mul_eq_neg_edgeInner hω_symm (isSkewEdgeField_curry_of_mem p.property) v]; rfl

/-- Factorization $\Delta_G = \mathrm{div}_G \circ \nabla_G$ as continuous linear maps. -/
theorem graphLaplacianCLM_eq_comp {ω : V → V → ℝ} (hω : IsGraphWeight ω) :
    graphLaplacianCLM ω = (graphDivCLM ω).comp (graphGradCLM ω hω.symm) := by
  ext v i; rw [ContinuousLinearMap.comp_apply, graphLaplacianCLM_apply, graphDivCLM_apply]
  exact (graphLaplacian_eq_graphDiv_graphGrad hω.nonneg v i).symm

/-- Inner-product Green identity for `graphLaplacianCLM`:
$\langle v, \Delta_G w \rangle = -\langle \nabla_G v, \nabla_G w \rangle_E$. -/
theorem inner_graphLaplacianCLM_eq_neg_edgeInnerE {ω : V → V → ℝ} (hω : IsGraphWeight ω)
    (v w : EuclideanSpace ℝ V) :
    ⟪v, graphLaplacianCLM ω w⟫_ℝ =
      -edgeInnerE (graphGradCLM ω hω.symm v : EuclideanSpace ℝ (V × V))
        (graphGradCLM ω hω.symm w : EuclideanSpace ℝ (V × V)) := by
  rw [PiLp.inner_apply, edgeInnerE_eq_edgeInner]
  have hsum : ∑ i : V, ⟪v i, graphLaplacianCLM ω w i⟫_ℝ = ∑ i : V, v i * graphLaplacian ω w i :=
    Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
  rw [hsum, sum_mul_graphLaplacian_eq_neg_edgeInner hω v w]; rfl

/-- Symmetry of `graphLaplacianCLM` on `EuclideanSpace ℝ V`. -/
theorem inner_graphLaplacianCLM_symm {ω : V → V → ℝ} (hω_symm : ∀ i j, ω i j = ω j i)
    (v w : EuclideanSpace ℝ V) :
    ⟪v, graphLaplacianCLM ω w⟫_ℝ = ⟪w, graphLaplacianCLM ω v⟫_ℝ := by
  simp only [PiLp.inner_apply, graphLaplacianCLM_apply, RCLike.inner_apply, conj_trivial]
  calc ∑ i : V, graphLaplacian ω w i * v i
      = ∑ i : V, v i * graphLaplacian ω w i := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ = ∑ i : V, w i * graphLaplacian ω v i := sum_mul_graphLaplacian_symm hω_symm v w
    _ = ∑ i : V, graphLaplacian ω v i * w i := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Negative semidefiniteness of `graphLaplacianCLM`: $\langle v, \Delta_G v \rangle \le 0$. -/
theorem inner_graphLaplacianCLM_self_nonpos {ω : V → V → ℝ} (hω : IsGraphWeight ω)
    (v : EuclideanSpace ℝ V) :
    ⟪v, graphLaplacianCLM ω v⟫_ℝ ≤ 0 := by
  rw [inner_graphLaplacianCLM_eq_neg_edgeInnerE hω, edgeInnerE_eq_edgeInner, ← edgeNormSq_def]
  exact neg_nonpos.mpr (edgeNormSq_nonneg _)

end ContinuousLinearOperators

/-! ### Implicit Laplacian Resolvent $S_\tau = (I - \tau \Delta_G)^{-1}$ -/

section ImplicitResolvent
variable {V : Type*} [Fintype V]

/-- The elliptic operator $I - \tau \Delta_G$ as a continuous linear map on
`EuclideanSpace ℝ V`. -/
noncomputable def resolventLeftCLM (ω : V → V → ℝ) (τ : ℝ) :
    EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ V) - τ • graphLaplacianCLM ω

lemma resolventLeftCLM_def (ω : V → V → ℝ) (τ : ℝ) :
    resolventLeftCLM ω τ =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ V) - τ • graphLaplacianCLM ω := rfl

@[simp, grind =] lemma resolventLeftCLM_apply (ω : V → V → ℝ) (τ : ℝ) (x : EuclideanSpace ℝ V)
    (i : V) : resolventLeftCLM ω τ x i = x i - τ * graphLaplacian ω x i := by
  simp [resolventLeftCLM_def]

@[simp] lemma resolventLeftCLM_zero_step (ω : V → V → ℝ) :
    resolventLeftCLM ω 0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ V) := by
  simp [resolventLeftCLM_def]

/-- Exact energy identity for $I - \tau \Delta_G$:
$\langle x, (I - \tau \Delta_G) x \rangle = \|x\|^2 + \tau \|\nabla_G x\|_E^2$. -/
theorem inner_resolventLeftCLM_self {ω : V → V → ℝ} (hω : IsGraphWeight ω) (τ : ℝ)
    (x : EuclideanSpace ℝ V) :
    ⟪x, resolventLeftCLM ω τ x⟫_ℝ = ‖x‖ ^ 2 + τ * edgeNormSq (graphGrad ω x) := by
  have happ : resolventLeftCLM ω τ x = x - τ • graphLaplacianCLM ω x := rfl
  rw [happ, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_smul_right,
    inner_graphLaplacianCLM_eq_neg_edgeInnerE hω, edgeInnerE_eq_edgeInner]
  dsimp only [graphGradCLM_apply]; rw [← edgeNormSq_def]; ring

/-- Coercivity lower bound $\langle x, (I - \tau \Delta_G) x \rangle \ge \|x\|^2$ for
$\tau \ge 0$. -/
theorem norm_sq_le_inner_resolventLeftCLM {ω : V → V → ℝ} (hω : IsGraphWeight ω) {τ : ℝ}
    (hτ : 0 ≤ τ) (x : EuclideanSpace ℝ V) : ‖x‖ ^ 2 ≤ ⟪x, resolventLeftCLM ω τ x⟫_ℝ := by
  rw [inner_resolventLeftCLM_self hω]
  exact le_add_of_nonneg_right (mul_nonneg hτ (edgeNormSq_nonneg _))

/-- Norm expansion lower bound $\|x\| \le \|(I - \tau \Delta_G) x\|$ for $\tau \ge 0$. -/
theorem norm_le_norm_resolventLeftCLM {ω : V → V → ℝ} (hω : IsGraphWeight ω) {τ : ℝ}
    (hτ : 0 ≤ τ) (x : EuclideanSpace ℝ V) : ‖x‖ ≤ ‖resolventLeftCLM ω τ x‖ := by
  by_cases hx : x = 0
  · subst hx; simp
  · refine le_of_mul_le_mul_left ?_ (norm_pos_iff.mpr hx)
    calc ‖x‖ * ‖x‖ = ‖x‖ ^ 2 := (sq ‖x‖).symm
      _ ≤ ⟪x, resolventLeftCLM ω τ x⟫_ℝ := norm_sq_le_inner_resolventLeftCLM hω hτ x
      _ ≤ ‖x‖ * ‖resolventLeftCLM ω τ x‖ := real_inner_le_norm x _

lemma injective_resolventLeftCLM {ω : V → V → ℝ} (hω : IsGraphWeight ω) {τ : ℝ} (hτ : 0 ≤ τ) :
    Function.Injective (resolventLeftCLM ω τ) := fun x y hxy ↦ by
  have h0 : ‖x - y‖ ≤ 0 := (norm_le_norm_resolventLeftCLM hω hτ (x - y)).trans_eq
    (by rw [map_sub, hxy, sub_self, norm_zero])
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

/-- For $\tau \ge 0$ and any finite graph weight $\omega$, $I - \tau \Delta_G$ is a continuous
linear equivalence on `EuclideanSpace ℝ V`. -/
noncomputable def resolventEquiv (ω : V → V → ℝ) (hω : IsGraphWeight ω) {τ : ℝ} (hτ : 0 ≤ τ) :
    EuclideanSpace ℝ V ≃L[ℝ] EuclideanSpace ℝ V :=
  (LinearEquiv.ofBijective (resolventLeftCLM ω τ).toLinearMap
    ⟨injective_resolventLeftCLM hω hτ,
      LinearMap.injective_iff_surjective.mp (injective_resolventLeftCLM hω hτ)⟩
    ).toContinuousLinearEquiv

lemma resolventEquiv_def (ω : V → V → ℝ) (hω : IsGraphWeight ω) {τ : ℝ} (hτ : 0 ≤ τ) :
    (resolventEquiv ω hω hτ : EuclideanSpace ℝ V → EuclideanSpace ℝ V) = resolventLeftCLM ω τ :=
  rfl

@[simp, grind =] lemma resolventEquiv_apply (ω : V → V → ℝ) (hω : IsGraphWeight ω) {τ : ℝ}
    (hτ : 0 ≤ τ) (x : EuclideanSpace ℝ V) : resolventEquiv ω hω hτ x = resolventLeftCLM ω τ x :=
  rfl

/-- The implicit Laplacian resolvent $S_\tau = (I - \tau \Delta_G)^{-1}$ as a continuous linear map
on `EuclideanSpace ℝ V` for $\tau \ge 0$. -/
noncomputable def graphResolvent (ω : V → V → ℝ) (hω : IsGraphWeight ω) {τ : ℝ} (hτ : 0 ≤ τ) :
    EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V :=
  (resolventEquiv ω hω hτ).symm.toContinuousLinearMap

lemma graphResolvent_def (ω : V → V → ℝ) (hω : IsGraphWeight ω) {τ : ℝ} (hτ : 0 ≤ τ) :
    graphResolvent ω hω hτ = (resolventEquiv ω hω hτ).symm.toContinuousLinearMap := rfl

/-- Right-inverse identity $(I - \tau \Delta_G) (S_\tau z) = z$. -/
@[simp] theorem resolventLeftCLM_graphResolvent (ω : V → V → ℝ) (hω : IsGraphWeight ω) {τ : ℝ}
    (hτ : 0 ≤ τ) (z : EuclideanSpace ℝ V) :
    resolventLeftCLM ω τ (graphResolvent ω hω hτ z) = z :=
  (resolventEquiv ω hω hτ).apply_symm_apply z

/-- Left-inverse identity $S_\tau ((I - \tau \Delta_G) x) = x$. -/
@[simp] theorem graphResolvent_resolventLeftCLM (ω : V → V → ℝ) (hω : IsGraphWeight ω) {τ : ℝ}
    (hτ : 0 ≤ τ) (x : EuclideanSpace ℝ V) :
    graphResolvent ω hω hτ (resolventLeftCLM ω τ x) = x :=
  (resolventEquiv ω hω hτ).symm_apply_apply x

@[simp] lemma graphResolvent_zero_step (ω : V → V → ℝ) (hω : IsGraphWeight ω) :
    graphResolvent ω hω (le_refl (0 : ℝ)) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ V) := by
  ext z i
  have h := resolventLeftCLM_graphResolvent ω hω (le_refl (0 : ℝ)) z
  rw [resolventLeftCLM_zero_step, ContinuousLinearMap.id_apply] at h; simp [h]

/-- Resolvent defect identity $S_\tau z - z = \tau \Delta_G (S_\tau z)$. -/
theorem graphResolvent_sub_self_eq_smul_laplacian (ω : V → V → ℝ) (hω : IsGraphWeight ω) {τ : ℝ}
    (hτ : 0 ≤ τ) (z : EuclideanSpace ℝ V) :
    graphResolvent ω hω hτ z - z = τ • graphLaplacianCLM ω (graphResolvent ω hω hτ z) := by
  ext i
  have hi := congrArg (fun u : EuclideanSpace ℝ V ↦ u i)
    (resolventLeftCLM_graphResolvent ω hω hτ z)
  rw [resolventLeftCLM_apply] at hi
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, graphLaplacianCLM_apply]; linarith

/-- Commutativity of $\Delta_G$ and $S_\tau$: $\Delta_G (S_\tau z) = S_\tau (\Delta_G z)$. -/
theorem graphLaplacianCLM_graphResolvent_comm (ω : V → V → ℝ) (hω : IsGraphWeight ω) {τ : ℝ}
    (hτ : 0 ≤ τ) (z : EuclideanSpace ℝ V) :
    graphLaplacianCLM ω (graphResolvent ω hω hτ z) =
      graphResolvent ω hω hτ (graphLaplacianCLM ω z) := by
  apply injective_resolventLeftCLM hω hτ
  rw [resolventLeftCLM_graphResolvent]
  calc resolventLeftCLM ω τ (graphLaplacianCLM ω (graphResolvent ω hω hτ z))
      = graphLaplacianCLM ω (resolventLeftCLM ω τ (graphResolvent ω hω hτ z)) := by
        simp [resolventLeftCLM_def, map_sub, map_smul]
    _ = graphLaplacianCLM ω z := by rw [resolventLeftCLM_graphResolvent]

/-- Commuted resolvent defect identity $S_\tau z - z = \tau S_\tau (\Delta_G z)$. -/
theorem graphResolvent_sub_self_eq_smul_resolvent_laplacian (ω : V → V → ℝ) (hω : IsGraphWeight ω)
    {τ : ℝ} (hτ : 0 ≤ τ) (z : EuclideanSpace ℝ V) :
    graphResolvent ω hω hτ z - z = τ • graphResolvent ω hω hτ (graphLaplacianCLM ω z) := by
  rw [graphResolvent_sub_self_eq_smul_laplacian, graphLaplacianCLM_graphResolvent_comm]

/-- Nonexpansiveness of the resolvent in $\ell^2$: $\|S_\tau z\| \le \|z\|$. -/
theorem norm_graphResolvent_le (ω : V → V → ℝ) (hω : IsGraphWeight ω) {τ : ℝ} (hτ : 0 ≤ τ)
    (z : EuclideanSpace ℝ V) : ‖graphResolvent ω hω hτ z‖ ≤ ‖z‖ :=
  (norm_le_norm_resolventLeftCLM hω hτ _).trans_eq (by rw [resolventLeftCLM_graphResolvent])

/-- Operator-norm bound $\|S_\tau\|_{\mathrm{op}} \le 1$. -/
theorem opNorm_graphResolvent_le (ω : V → V → ℝ) (hω : IsGraphWeight ω) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖graphResolvent ω hω hτ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
    simpa using norm_graphResolvent_le ω hω hτ z

/-- Time-step error bound $\|S_\tau z - z\| \le \tau \|\Delta_G z\|$. -/
theorem norm_graphResolvent_sub_self_le (ω : V → V → ℝ) (hω : IsGraphWeight ω) {τ : ℝ}
    (hτ : 0 ≤ τ) (z : EuclideanSpace ℝ V) :
    ‖graphResolvent ω hω hτ z - z‖ ≤ τ * ‖graphLaplacianCLM ω z‖ := by
  rw [graphResolvent_sub_self_eq_smul_resolvent_laplacian, norm_smul, Real.norm_of_nonneg hτ]
  exact mul_le_mul_of_nonneg_left (norm_graphResolvent_le ω hω hτ _) hτ

/-- Symmetry of $S_\tau$ with respect to the $\ell^2$ inner product:
$\langle S_\tau x, y \rangle = \langle x, S_\tau y \rangle$. -/
theorem inner_graphResolvent_symm (ω : V → V → ℝ) (hω : IsGraphWeight ω) {τ : ℝ} (hτ : 0 ≤ τ)
    (x y : EuclideanSpace ℝ V) :
    ⟪graphResolvent ω hω hτ x, y⟫_ℝ = ⟪x, graphResolvent ω hω hτ y⟫_ℝ := by
  let u := graphResolvent ω hω hτ x; let v := graphResolvent ω hω hτ y
  have hx : x = u - τ • graphLaplacianCLM ω u := (resolventLeftCLM_graphResolvent ω hω hτ x).symm
  have hy : y = v - τ • graphLaplacianCLM ω v := (resolventLeftCLM_graphResolvent ω hω hτ y).symm
  change ⟪u, y⟫_ℝ = ⟪x, v⟫_ℝ
  rw [hx, hy, inner_sub_right, inner_sub_left, real_inner_smul_right, real_inner_smul_left,
    inner_graphLaplacianCLM_symm hω.symm u v, real_inner_comm v (graphLaplacianCLM ω u)]

/-- Mass conservation for the resolvent: $\sum_{i \in V} (S_\tau z)_i = \sum_{i \in V} z_i$. -/
theorem sum_graphResolvent (ω : V → V → ℝ) (hω : IsGraphWeight ω) {τ : ℝ} (hτ : 0 ≤ τ)
    (z : EuclideanSpace ℝ V) : ∑ i : V, graphResolvent ω hω hτ z i = ∑ i : V, z i := by
  have hsum : ∑ i : V, resolventLeftCLM ω τ (graphResolvent ω hω hτ z) i = ∑ i : V, z i := by
    rw [resolventLeftCLM_graphResolvent]
  simp only [resolventLeftCLM_apply, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_graphLaplacian_eq_zero hω.symm, mul_zero, sub_zero] at hsum
  exact hsum

/-- Constant-vector fixed-point property $S_\tau (c \mathbf{1}) = c \mathbf{1}$. -/
@[simp] theorem graphResolvent_const (ω : V → V → ℝ) (hω : IsGraphWeight ω) {τ : ℝ} (hτ : 0 ≤ τ)
    (c : ℝ) :
    graphResolvent ω hω hτ (WithLp.toLp 2 fun _ : V ↦ c) = WithLp.toLp 2 fun _ : V ↦ c := by
  have hc : resolventLeftCLM ω τ (WithLp.toLp 2 fun _ : V ↦ c) = WithLp.toLp 2 fun _ : V ↦ c := by
    ext i; simp [resolventLeftCLM_apply]
  simpa [hc] using graphResolvent_resolventLeftCLM ω hω hτ (WithLp.toLp 2 fun _ : V ↦ c)

/-- Discrete minimum principle for $S_\tau$: if $z_i \ge c$ for all $i \in V$, then
$(S_\tau z)_i \ge c$ for all $i \in V$. -/
theorem le_graphResolvent_of_forall_le (ω : V → V → ℝ) (hω : IsGraphWeight ω) {τ : ℝ}
    (hτ : 0 ≤ τ) {z : EuclideanSpace ℝ V} {c : ℝ} (hz : ∀ i : V, c ≤ z i) (i : V) :
    c ≤ graphResolvent ω hω hτ z i := by
  have : Nonempty V := ⟨i⟩
  let y := graphResolvent ω hω hτ z
  obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ (fun j : V ↦ y j) Finset.univ_nonempty
  have hlap : 0 ≤ graphLaplacian ω y k := by
    rw [graphLaplacian_apply]
    exact Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hω.nonneg k j) (sub_nonneg.mpr (hk j (Finset.mem_univ j)))
  have hzk : z k = y k - τ * graphLaplacian ω y k := by
    have hk_eq := congrArg (fun u : EuclideanSpace ℝ V ↦ u k)
      (resolventLeftCLM_graphResolvent ω hω hτ z)
    rw [resolventLeftCLM_apply] at hk_eq; exact hk_eq.symm
  exact (by nlinarith [hz k] : c ≤ y k).trans (hk i (Finset.mem_univ i))

/-- Discrete maximum principle for $S_\tau$: if $z_i \le c$ for all $i \in V$, then
$(S_\tau z)_i \le c$ for all $i \in V$. -/
theorem graphResolvent_le_of_forall_le (ω : V → V → ℝ) (hω : IsGraphWeight ω) {τ : ℝ}
    (hτ : 0 ≤ τ) {z : EuclideanSpace ℝ V} {c : ℝ} (hz : ∀ i : V, z i ≤ c) (i : V) :
    graphResolvent ω hω hτ z i ≤ c := by
  have h := le_graphResolvent_of_forall_le ω hω hτ (z := -z) (c := -c) (fun j ↦ by simp [hz j]) i
  rw [map_neg, PiLp.neg_apply] at h; linarith

/-- Strict discrete minimum principle for $S_\tau$: if $z_i > c$ for all $i \in V$, then
$(S_\tau z)_i > c$ for all $i \in V$. -/
theorem lt_graphResolvent_of_forall_lt [Nonempty V] (ω : V → V → ℝ) (hω : IsGraphWeight ω)
    {τ : ℝ} (hτ : 0 ≤ τ) {z : EuclideanSpace ℝ V} {c : ℝ} (hz : ∀ i : V, c < z i) (i : V) :
    c < graphResolvent ω hω hτ z i := by
  obtain ⟨m, _, hm⟩ := Finset.exists_min_image Finset.univ (fun j : V ↦ z j) Finset.univ_nonempty
  exact (hz m).trans_le (le_graphResolvent_of_forall_le ω hω hτ
    (fun j ↦ hm j (Finset.mem_univ j)) i)

/-- $\ell^\infty$ contraction of the resolvent:
$|(S_\tau z)_i| \le \sup_{j \in V} |z_j|$ for all $i \in V$. -/
theorem abs_graphResolvent_le_sup [Nonempty V] (ω : V → V → ℝ) (hω : IsGraphWeight ω) {τ : ℝ}
    (hτ : 0 ≤ τ) (z : EuclideanSpace ℝ V) (i : V) :
    |graphResolvent ω hω hτ z i| ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |z j|) := by
  set M := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |z j|)
  have hM_upper : ∀ j : V, z j ≤ M := fun j ↦
    (le_abs_self (z j)).trans (Finset.le_sup' (fun k ↦ |z k|) (Finset.mem_univ j))
  have hM_lower : ∀ j : V, -M ≤ z j := fun j ↦ by
    linarith [(neg_le_abs (z j)).trans (Finset.le_sup' (fun k ↦ |z k|) (Finset.mem_univ j))]
  exact abs_le.mpr ⟨le_graphResolvent_of_forall_le ω hω hτ hM_lower i,
    graphResolvent_le_of_forall_le ω hω hτ hM_upper i⟩

end ImplicitResolvent

/-! ### Simplex Affine Geometry, Zero-Sum Projection, and Wasserstein Gradient -/

section SimplexDefs

/-- The zero-sum tangent hyperplane $\mathbb{R}_0^V = \{v \in \mathbb{R}^V \mid \sum_i v_i = 0\}$
in `EuclideanSpace ℝ V`. -/
def zeroSumSubmodule (V : Type*) [Fintype V] : Submodule ℝ (EuclideanSpace ℝ V) where
  carrier := {v | ∑ i : V, v i = 0}
  zero_mem' := by simp
  add_mem' {v w} hv hw := by
    have hv' : ∑ i : V, v i = 0 := hv; have hw' : ∑ i : V, w i = 0 := hw
    change ∑ i : V, (v + w) i = 0; simp [Finset.sum_add_distrib, hv', hw']
  smul_mem' c {v} hv := by
    have hv' : ∑ i : V, v i = 0 := hv
    change ∑ i : V, (c • v) i = 0; simp [← Finset.mul_sum, hv']

/-- Orthogonal projection $P_0(v) = v - \bigl(|V|^{-1} \sum_j v_j\bigr) \mathbf{1}$ onto the
zero-sum subspace `zeroSumSubmodule V`. -/
noncomputable def zeroSumProj (V : Type*) [Fintype V] :
    EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V :=
  LinearMap.toContinuousLinearMap
    { toFun v := WithLp.toLp 2 (fun i : V ↦ v i - ((Fintype.card V : ℝ)⁻¹ * ∑ j : V, v j))
      map_add' v w := by ext i; simp only [PiLp.add_apply, Finset.sum_add_distrib]; ring
      map_smul' c v := by
        ext i; simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, RingHom.id_apply]; ring }

/-- The affine unit-sum hyperplane $\mathbb{R}_1^V = \{\rho \in \mathbb{R}^V \mid
\sum_i \rho_i = 1\}$. -/
def unitSumHyperplane (V : Type*) [Fintype V] : Set (EuclideanSpace ℝ V) := {ρ | ∑ i : V, ρ i = 1}

/-- The closed probability simplex $\mathcal{P}(V) = \{\rho \in \mathbb{R}^V \mid
(\forall i, 0 \le \rho_i) \wedge \sum_i \rho_i = 1\}$. -/
def probSimplex (V : Type*) [Fintype V] : Set (EuclideanSpace ℝ V) :=
  {ρ | (∀ i : V, 0 ≤ ρ i) ∧ ∑ i : V, ρ i = 1}

/-- The relative interior of the probability simplex
$\mathcal{P}^\circ(V) = \{\rho \in \mathbb{R}^V \mid (\forall i, 0 < \rho_i) \wedge
\sum_i \rho_i = 1\}$. -/
def probSimplexInterior (V : Type*) [Fintype V] : Set (EuclideanSpace ℝ V) :=
  {ρ | (∀ i : V, 0 < ρ i) ∧ ∑ i : V, ρ i = 1}

/-- The $\varepsilon$-trimmed simplex $\mathcal{P}_\varepsilon(V) = \{\rho \in \mathbb{R}^V \mid
(\forall i, \varepsilon \le \rho_i) \wedge \sum_i \rho_i = 1\}$. -/
def trimmedSimplex (V : Type*) [Fintype V] (ε : ℝ) : Set (EuclideanSpace ℝ V) :=
  {ρ | (∀ i : V, ε ≤ ρ i) ∧ ∑ i : V, ρ i = 1}

/-- The relative interior of the $\varepsilon$-trimmed simplex
$\mathcal{P}_\varepsilon^\circ(V) = \{\rho \in \mathbb{R}^V \mid (\forall i, \varepsilon < \rho_i)
\wedge \sum_i \rho_i = 1\}$. -/
def trimmedSimplexInterior (V : Type*) [Fintype V] (ε : ℝ) : Set (EuclideanSpace ℝ V) :=
  {ρ | (∀ i : V, ε < ρ i) ∧ ∑ i : V, ρ i = 1}

end SimplexDefs

section SimplexGeometry
variable {V : Type*} [Fintype V]

@[simp, grind =] lemma mem_zeroSumSubmodule_iff {v : EuclideanSpace ℝ V} :
    v ∈ zeroSumSubmodule V ↔ ∑ i : V, v i = 0 := Iff.rfl

lemma zeroSumProj_def (v : EuclideanSpace ℝ V) :
    zeroSumProj V v =
      WithLp.toLp 2 (fun i : V ↦ v i - ((Fintype.card V : ℝ)⁻¹ * ∑ j : V, v j)) := rfl

@[simp, grind =] lemma zeroSumProj_apply (v : EuclideanSpace ℝ V) (i : V) :
    zeroSumProj V v i = v i - ((Fintype.card V : ℝ)⁻¹ * ∑ j : V, v j) := rfl

/-- On a nonempty finite vertex set $V$, `zeroSumProj V` maps every vector into
`zeroSumSubmodule V`. -/
theorem zeroSumProj_mem_zeroSumSubmodule [Nonempty V] (v : EuclideanSpace ℝ V) :
    zeroSumProj V v ∈ zeroSumSubmodule V := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mem_zeroSumSubmodule_iff]
  simp only [zeroSumProj_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hcard, one_mul, sub_self]

/-- `zeroSumProj V` acts as the identity on `zeroSumSubmodule V`. -/
@[simp] theorem zeroSumProj_of_mem {v : EuclideanSpace ℝ V} (hv : v ∈ zeroSumSubmodule V) :
    zeroSumProj V v = v := by
  ext i; rw [mem_zeroSumSubmodule_iff] at hv; simp [zeroSumProj_apply, hv]

/-- Idempotence $P_0(P_0 v) = P_0 v$ on any nonempty finite vertex set $V$. -/
theorem zeroSumProj_idem [Nonempty V] (v : EuclideanSpace ℝ V) :
    zeroSumProj V (zeroSumProj V v) = zeroSumProj V v :=
  zeroSumProj_of_mem (zeroSumProj_mem_zeroSumSubmodule v)

/-- Self-adjointness $\langle P_0 u, v \rangle = \langle u, P_0 v \rangle$. -/
theorem inner_zeroSumProj_symm (u v : EuclideanSpace ℝ V) :
    ⟪zeroSumProj V u, v⟫_ℝ = ⟪u, zeroSumProj V v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, zeroSumProj_apply,
    mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- Pairing with any zero-sum vector $\eta \in \mathbb{R}_0^V$ ignores `zeroSumProj V`. -/
theorem inner_zeroSumProj_of_mem_zeroSumSubmodule {u η : EuclideanSpace ℝ V}
    (hη : η ∈ zeroSumSubmodule V) : ⟪zeroSumProj V u, η⟫_ℝ = ⟪u, η⟫_ℝ := by
  rw [inner_zeroSumProj_symm, zeroSumProj_of_mem hη]

/-- Orthogonal-projection norm bound $\|P_0 v\| \le \|v\|$. -/
theorem norm_zeroSumProj_le [Nonempty V] (v : EuclideanSpace ℝ V) : ‖zeroSumProj V v‖ ≤ ‖v‖ := by
  have hdiff : ⟪zeroSumProj V v, v - zeroSumProj V v⟫_ℝ = 0 := by
    have h1 : ⟪zeroSumProj V v, zeroSumProj V v⟫_ℝ = ⟪zeroSumProj V v, v⟫_ℝ := by
      calc ⟪zeroSumProj V v, zeroSumProj V v⟫_ℝ
          = ⟪zeroSumProj V (zeroSumProj V v), v⟫_ℝ :=
            (inner_zeroSumProj_symm (zeroSumProj V v) v).symm
        _ = ⟪zeroSumProj V v, v⟫_ℝ := by rw [zeroSumProj_idem]
    rw [inner_sub_right, h1, sub_self]
  have hpyth : ‖v‖ ^ 2 = ‖zeroSumProj V v‖ ^ 2 + ‖v - zeroSumProj V v‖ ^ 2 := by
    have hv : v = zeroSumProj V v + (v - zeroSumProj V v) := by abel
    conv_lhs => rw [hv]
    rw [norm_add_sq_real, hdiff]; ring
  nlinarith [sq_nonneg ‖v - zeroSumProj V v‖, norm_nonneg (zeroSumProj V v), norm_nonneg v]

lemma unitSumHyperplane_def :
    unitSumHyperplane V = {ρ : EuclideanSpace ℝ V | ∑ i : V, ρ i = 1} := rfl

@[simp, grind =] lemma mem_unitSumHyperplane_iff {ρ : EuclideanSpace ℝ V} :
    ρ ∈ unitSumHyperplane V ↔ ∑ i : V, ρ i = 1 := Iff.rfl

lemma probSimplex_def :
    probSimplex V = {ρ : EuclideanSpace ℝ V | (∀ i : V, 0 ≤ ρ i) ∧ ∑ i : V, ρ i = 1} := rfl

@[simp, grind =] lemma mem_probSimplex_iff {ρ : EuclideanSpace ℝ V} :
    ρ ∈ probSimplex V ↔ (∀ i : V, 0 ≤ ρ i) ∧ ∑ i : V, ρ i = 1 := Iff.rfl

lemma probSimplexInterior_def :
    probSimplexInterior V = {ρ : EuclideanSpace ℝ V | (∀ i : V, 0 < ρ i) ∧ ∑ i : V, ρ i = 1} :=
  rfl

@[simp, grind =] lemma mem_probSimplexInterior_iff {ρ : EuclideanSpace ℝ V} :
    ρ ∈ probSimplexInterior V ↔ (∀ i : V, 0 < ρ i) ∧ ∑ i : V, ρ i = 1 := Iff.rfl

lemma trimmedSimplex_def (ε : ℝ) :
    trimmedSimplex V ε = {ρ : EuclideanSpace ℝ V | (∀ i : V, ε ≤ ρ i) ∧ ∑ i : V, ρ i = 1} := rfl

@[simp, grind =] lemma mem_trimmedSimplex_iff {ε : ℝ} {ρ : EuclideanSpace ℝ V} :
    ρ ∈ trimmedSimplex V ε ↔ (∀ i : V, ε ≤ ρ i) ∧ ∑ i : V, ρ i = 1 := Iff.rfl

lemma trimmedSimplexInterior_def (ε : ℝ) :
    trimmedSimplexInterior V ε =
      {ρ : EuclideanSpace ℝ V | (∀ i : V, ε < ρ i) ∧ ∑ i : V, ρ i = 1} := rfl

@[simp, grind =] lemma mem_trimmedSimplexInterior_iff {ε : ℝ} {ρ : EuclideanSpace ℝ V} :
    ρ ∈ trimmedSimplexInterior V ε ↔ (∀ i : V, ε < ρ i) ∧ ∑ i : V, ρ i = 1 := Iff.rfl

@[simp] lemma trimmedSimplex_zero : trimmedSimplex V 0 = probSimplex V := rfl

@[simp] lemma trimmedSimplexInterior_zero : trimmedSimplexInterior V 0 = probSimplexInterior V :=
  rfl

/-- Inclusion $\mathcal{P}_\varepsilon(V) \subseteq \mathcal{P}(V)$ for $\varepsilon \ge 0$. -/
theorem trimmedSimplex_subset_probSimplex {ε : ℝ} (hε : 0 ≤ ε) :
    trimmedSimplex V ε ⊆ probSimplex V := fun _ ⟨h1, h2⟩ ↦ ⟨fun i ↦ hε.trans (h1 i), h2⟩

/-- Strict-margin inclusion $\mathcal{P}_\varepsilon(V) \subseteq \mathcal{P}^\circ(V)$ for
$\varepsilon > 0$. -/
theorem trimmedSimplex_subset_probSimplexInterior {ε : ℝ} (hε : 0 < ε) :
    trimmedSimplex V ε ⊆ probSimplexInterior V := fun _ ⟨h1, h2⟩ ↦
  ⟨fun i ↦ hε.trans_le (h1 i), h2⟩

/-- Convexity of the $\varepsilon$-trimmed simplex $\mathcal{P}_\varepsilon(V)$. -/
theorem convex_trimmedSimplex (ε : ℝ) : Convex ℝ (trimmedSimplex V ε) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc ε = a * ε + b * ε := by rw [← add_mul, hab, one_mul]
      _ ≤ a * x i + b * y i := add_le_add
          (mul_le_mul_of_nonneg_left (hx.1 i) ha) (mul_le_mul_of_nonneg_left (hy.1 i) hb)
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2, hy.2, mul_one, hab]

/-- Convexity of the closed probability simplex $\mathcal{P}(V)$. -/
theorem convex_probSimplex : Convex ℝ (probSimplex V) := convex_trimmedSimplex 0

/-- Convexity of the open probability simplex $\mathcal{P}^\circ(V)$. -/
theorem convex_probSimplexInterior : Convex ℝ (probSimplexInterior V) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [show b = 1 by linarith, zero_mul, zero_add, one_mul]; exact hy.1 i
    · linarith [mul_pos ha' (hx.1 i), mul_nonneg hb (hy.1 i).le]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2, hy.2, mul_one, hab]

/-- Closedness of the $\varepsilon$-trimmed simplex $\mathcal{P}_\varepsilon(V)$. -/
theorem isClosed_trimmedSimplex (ε : ℝ) : IsClosed (trimmedSimplex V ε) := by
  have h1 : IsClosed (⋂ i : V, {ρ : EuclideanSpace ℝ V | ε ≤ ρ i}) :=
    isClosed_iInter fun i ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)
  have hcont : Continuous (fun ρ : EuclideanSpace ℝ V ↦ ∑ i : V, ρ i) := by fun_prop
  have heq : trimmedSimplex V ε =
      (⋂ i : V, {ρ : EuclideanSpace ℝ V | ε ≤ ρ i}) ∩
        {ρ : EuclideanSpace ℝ V | ∑ i : V, ρ i = 1} := by ext ρ; simp
  rw [heq]; exact h1.inter (isClosed_eq hcont continuous_const)

/-- Compactness of the $\varepsilon$-trimmed simplex $\mathcal{P}_\varepsilon(V)$. -/
theorem isCompact_trimmedSimplex (ε : ℝ) : IsCompact (trimmedSimplex V ε) := by
  classical
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_trimmedSimplex ε) ?_
  let B : ℝ := (Fintype.card V : ℝ) * (|ε| + 1) + 1
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ V)]
  refine ⟨(Fintype.card V : ℝ) * B, fun ρ hρ ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hbound : ∀ i : V, |ρ i| ≤ B := fun i ↦ by
    have hlow : ε ≤ ρ i := hρ.1 i
    have h1_nat : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
    have h1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h1_nat
    have hupper : ρ i ≤ 1 - ((Fintype.card V : ℝ) - 1) * ε := by
      have hsum : ∑ j ∈ Finset.univ.erase i, ε ≤ ∑ j ∈ Finset.univ.erase i, ρ j :=
        Finset.sum_le_sum fun j _ ↦ hρ.1 j
      have hsplit : ρ i + ∑ j ∈ Finset.univ.erase i, ρ j = 1 := by
        rw [Finset.add_sum_erase _ _ (Finset.mem_univ i), hρ.2]
      have hcard_erase : ((Finset.univ.erase i).card : ℝ) = (Fintype.card V : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Nat.cast_sub h1_nat, Nat.cast_one]
      rw [Finset.sum_const, nsmul_eq_mul, hcard_erase] at hsum; linarith
    have : |ε| ≤ (Fintype.card V : ℝ) * (|ε| + 1) := by nlinarith [abs_nonneg ε]
    have : -((Fintype.card V : ℝ) - 1) * ε ≤ ((Fintype.card V : ℝ) - 1) * |ε| := by
      nlinarith [neg_le_abs ε]
    exact abs_le.mpr ⟨by linarith [neg_abs_le ε], by nlinarith [abs_nonneg ε]⟩
  have hB_nonneg : 0 ≤ B := by positivity
  rw [EuclideanSpace.norm_eq]
  have hsq : ∑ i : V, ‖ρ i‖ ^ 2 ≤ (Fintype.card V : ℝ) * B ^ 2 := by
    refine (Finset.sum_le_sum (g := fun _ : V ↦ B ^ 2) fun i _ ↦ ?_).trans_eq (by simp)
    rw [Real.norm_eq_abs]
    exact sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hB_nonneg]; exact hbound i)
  have hcard_le : ∑ i : V, ‖ρ i‖ ^ 2 ≤ ((Fintype.card V : ℝ) * B) ^ 2 := by
    by_cases hV : Fintype.card V = 0
    · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV; simp
    · have h1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hV
      nlinarith [sq_nonneg B]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hcard_le⟩

/-- Compactness of the closed probability simplex $\mathcal{P}(V)$. -/
theorem isCompact_probSimplex : IsCompact (probSimplex V) := isCompact_trimmedSimplex 0

/-- The implicit resolvent preserves every trimmed simplex $\mathcal{P}_\varepsilon(V)$. -/
theorem graphResolvent_mem_trimmedSimplex (ω : V → V → ℝ) (hω : IsGraphWeight ω) {τ : ℝ}
    (hτ : 0 ≤ τ) {ε : ℝ} {ρ : EuclideanSpace ℝ V} (hρ : ρ ∈ trimmedSimplex V ε) :
    graphResolvent ω hω hτ ρ ∈ trimmedSimplex V ε :=
  ⟨fun i ↦ le_graphResolvent_of_forall_le ω hω hτ hρ.1 i, by rw [sum_graphResolvent, hρ.2]⟩

/-- The implicit resolvent preserves every open trimmed simplex
$\mathcal{P}_\varepsilon^\circ(V)$. -/
theorem graphResolvent_mem_trimmedSimplexInterior [Nonempty V] (ω : V → V → ℝ)
    (hω : IsGraphWeight ω) {τ : ℝ} (hτ : 0 ≤ τ) {ε : ℝ} {ρ : EuclideanSpace ℝ V}
    (hρ : ρ ∈ trimmedSimplexInterior V ε) :
    graphResolvent ω hω hτ ρ ∈ trimmedSimplexInterior V ε :=
  ⟨fun i ↦ lt_graphResolvent_of_forall_lt ω hω hτ hρ.1 i, by rw [sum_graphResolvent, hρ.2]⟩

/-- The implicit resolvent preserves the zero-sum tangent space $\mathbb{R}_0^V$. -/
theorem graphResolvent_mem_zeroSumSubmodule (ω : V → V → ℝ) (hω : IsGraphWeight ω) {τ : ℝ}
    (hτ : 0 ≤ τ) {η : EuclideanSpace ℝ V} (hη : η ∈ zeroSumSubmodule V) :
    graphResolvent ω hω hτ η ∈ zeroSumSubmodule V := by
  rw [mem_zeroSumSubmodule_iff, sum_graphResolvent, mem_zeroSumSubmodule_iff.mp hη]

/-- Discrete divergence maps every skew-symmetric edge field into the zero-sum tangent space
$\mathbb{R}_0^V$. -/
theorem graphDivCLM_mem_zeroSumSubmodule {ω : V → V → ℝ} (hω_symm : ∀ i j, ω i j = ω j i)
    (p : skewEdgeSubmodule V) : graphDivCLM ω p ∈ zeroSumSubmodule V :=
  sum_graphDiv_eq_zero hω_symm (isSkewEdgeField_curry_of_mem p.property)

/-- The graph Laplacian maps every vertex vector into the zero-sum tangent space
$\mathbb{R}_0^V$. -/
theorem graphLaplacianCLM_mem_zeroSumSubmodule {ω : V → V → ℝ} (hω_symm : ∀ i j, ω i j = ω j i)
    (v : EuclideanSpace ℝ V) : graphLaplacianCLM ω v ∈ zeroSumSubmodule V :=
  sum_graphLaplacian_eq_zero hω_symm v

/-- The canonical zero-sum gradient $q_u(\rho) = P_0 \bigl(\mathrm{toDual}^{-1}(D u(\rho))\bigr)$
of a function $u : \ell^2(V; \mathbb{R}) \to \mathbb{R}$ at $\rho$. -/
noncomputable def simplexGrad (u : EuclideanSpace ℝ V → ℝ) (ρ : EuclideanSpace ℝ V) :
    EuclideanSpace ℝ V :=
  zeroSumProj V ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ V)).symm (fderiv ℝ u ρ))

lemma simplexGrad_def (u : EuclideanSpace ℝ V → ℝ) (ρ : EuclideanSpace ℝ V) :
    simplexGrad u ρ =
      zeroSumProj V ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ V)).symm (fderiv ℝ u ρ)) := rfl

/-- The discrete Wasserstein gradient $\nabla_{\mathcal{W}} u(\rho) = \nabla_G (q_u(\rho))$ of a
function $u : \ell^2(V; \mathbb{R}) \to \mathbb{R}$ on a weighted graph $(V, \omega)$. -/
noncomputable def wassersteinGrad (ω : V → V → ℝ) (u : EuclideanSpace ℝ V → ℝ)
    (ρ : EuclideanSpace ℝ V) : V → V → ℝ :=
  graphGrad ω (simplexGrad u ρ)

lemma wassersteinGrad_def (ω : V → V → ℝ) (u : EuclideanSpace ℝ V → ℝ) (ρ : EuclideanSpace ℝ V) :
    wassersteinGrad ω u ρ = graphGrad ω (simplexGrad u ρ) := rfl

@[simp, grind =] lemma wassersteinGrad_apply (ω : V → V → ℝ) (u : EuclideanSpace ℝ V → ℝ)
    (ρ : EuclideanSpace ℝ V) (i j : V) :
    wassersteinGrad ω u ρ i j = graphGrad ω (simplexGrad u ρ) i j := rfl

/-- On a nonempty finite vertex set $V$, `simplexGrad u ρ` lies in `zeroSumSubmodule V`. -/
theorem simplexGrad_mem_zeroSumSubmodule [Nonempty V] (u : EuclideanSpace ℝ V → ℝ)
    (ρ : EuclideanSpace ℝ V) : simplexGrad u ρ ∈ zeroSumSubmodule V :=
  zeroSumProj_mem_zeroSumSubmodule _

/-- Along any zero-sum tangent vector $\eta \in \mathbb{R}_0^V$, the simplex gradient represents
the Fréchet derivative: $\langle q_u(\rho), \eta \rangle = D u(\rho)[\eta]$. -/
theorem inner_simplexGrad_eq_fderiv (u : EuclideanSpace ℝ V → ℝ) (ρ : EuclideanSpace ℝ V)
    {η : EuclideanSpace ℝ V} (hη : η ∈ zeroSumSubmodule V) :
    ⟪simplexGrad u ρ, η⟫_ℝ = fderiv ℝ u ρ η := by
  rw [simplexGrad_def, inner_zeroSumProj_of_mem_zeroSumSubmodule hη,
    InnerProductSpace.toDual_symm_apply]

/-- Independence of representative for the discrete Wasserstein gradient: if any vector
$q \in \ell^2(V; \mathbb{R})$ satisfies $D u(\rho)[\eta] = \langle q, \eta \rangle$ for all
$\eta \in \mathbb{R}_0^V$, then $\nabla_G q = \nabla_{\mathcal{W}} u(\rho)$. -/
theorem wassersteinGrad_eq_graphGrad_of_fderiv (ω : V → V → ℝ)
    (u : EuclideanSpace ℝ V → ℝ) (ρ q : EuclideanSpace ℝ V)
    (hq : ∀ η ∈ zeroSumSubmodule V, fderiv ℝ u ρ η = ⟪q, η⟫_ℝ) :
    graphGrad ω q = wassersteinGrad ω u ρ := by
  classical
  ext i j; rw [wassersteinGrad_apply, graphGrad_apply, graphGrad_apply]; congr 1
  let η : EuclideanSpace ℝ V :=
    EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)
  have hη_mem : η ∈ zeroSumSubmodule V := by
    rw [mem_zeroSumSubmodule_iff]; simp [η, Finset.sum_sub_distrib]
  have h1 : ⟪simplexGrad u ρ, η⟫_ℝ = ⟪q, η⟫_ℝ := by
    rw [inner_simplexGrad_eq_fderiv u ρ hη_mem, hq η hη_mem]
  have h2 : ∀ v : EuclideanSpace ℝ V, ⟪v, η⟫_ℝ = v i - v j := fun v ↦ by
    simp [η, inner_sub_right, EuclideanSpace.inner_single_right]
  rw [h2 (simplexGrad u ρ), h2 q] at h1; exact h1.symm

end SimplexGeometry

/-! ### Nontrivial Witnesses on `Fin 2` -/

section Witnesses

private def fin2CompleteWeight (i j : Fin 2) : ℝ := if i = j then 0 else 1

/-- Positive nontrivial witness: the unit-weight complete graph $K_2$ on `Fin 2` is a connected
weighted graph with explicit Laplacian and resolvent formula
$(S_\tau x)_0 = \frac{(1 + \tau) x_0 + \tau x_1}{1 + 2\tau}$. -/
theorem exists_connected_graphResolvent_fin2 :
    ∃ (ω : Fin 2 → Fin 2 → ℝ) (hω : IsGraphWeight ω),
      (supportGraph ω hω).Connected ∧
      (∀ v : Fin 2 → ℝ, graphLaplacian ω v 0 = v 1 - v 0 ∧ graphLaplacian ω v 1 = v 0 - v 1) ∧
      ∀ (τ : ℝ) (hτ : 0 ≤ τ) (x : EuclideanSpace ℝ (Fin 2)),
        graphResolvent ω hω hτ x 0 = ((1 + τ) * x 0 + τ * x 1) / (1 + 2 * τ) ∧
        graphResolvent ω hω hτ x 1 = (τ * x 0 + (1 + τ) * x 1) / (1 + 2 * τ) := by
  have hω : IsGraphWeight fin2CompleteWeight := by
    rw [isGraphWeight_finite_iff]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i ↦ by simp [fin2CompleteWeight]⟩
    · dsimp only [fin2CompleteWeight]; split_ifs <;> norm_num
    · dsimp only [fin2CompleteWeight]; by_cases h : i = j <;> simp [h, eq_comm]
  have hconn : (supportGraph fin2CompleteWeight hω).Connected := ⟨fun i j ↦ by
    by_cases hij : i = j
    · subst hij; exact SimpleGraph.Reachable.refl i
    · exact ((supportGraph_adj _ hω i j).mpr (by simp [fin2CompleteWeight, hij])).reachable⟩
  have hlap : ∀ v : Fin 2 → ℝ,
      graphLaplacian fin2CompleteWeight v 0 = v 1 - v 0 ∧
      graphLaplacian fin2CompleteWeight v 1 = v 0 - v 1 := fun v ↦ by
    constructor <;> simp [graphLaplacian_apply, Fin.sum_univ_two, fin2CompleteWeight]
  refine ⟨fin2CompleteWeight, hω, hconn, hlap, fun τ hτ x ↦ ?_⟩
  have hden : 1 + 2 * τ ≠ 0 := by linarith
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i : Fin 2 ↦
    if i = 0 then ((1 + τ) * x 0 + τ * x 1) / (1 + 2 * τ)
    else (τ * x 0 + (1 + τ) * x 1) / (1 + 2 * τ)
  have hy0 : y 0 = ((1 + τ) * x 0 + τ * x 1) / (1 + 2 * τ) := rfl
  have hy1 : y 1 = (τ * x 0 + (1 + τ) * x 1) / (1 + 2 * τ) := rfl
  have hy_eq : resolventLeftCLM fin2CompleteWeight τ y = x := by
    ext i; rw [resolventLeftCLM_apply]; fin_cases i
    · change y 0 - τ * graphLaplacian fin2CompleteWeight y 0 = x 0
      rw [(hlap y).1, hy0, hy1]; field_simp [hden]; ring
    · change y 1 - τ * graphLaplacian fin2CompleteWeight y 1 = x 1
      rw [(hlap y).2, hy0, hy1]; field_simp [hden]; ring
  rw [show graphResolvent fin2CompleteWeight hω hτ x = y from by
    rw [← hy_eq, graphResolvent_resolventLeftCLM]]
  exact ⟨rfl, rfl⟩

/-- Negative witness for `IsSkewEdgeField`: a symmetric nonzero edge field on `Fin 2`. -/
theorem exists_not_isSkewEdgeField_fin2 : ∃ p : Fin 2 → Fin 2 → ℝ, ¬ IsSkewEdgeField p :=
  ⟨fun _ _ ↦ 1, fun hp ↦ by have h := hp 0 0; norm_num at h⟩

end Witnesses

end WeightedGraph
