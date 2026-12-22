/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.WeightedGraph.FormalOperator
public import PaperLib.Combinatorics.WeightedGraph.HardyRellich
public import PaperLib.Combinatorics.WeightedGraph.Metric
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Intrinsic Pseudometrics, Normalized Operators, and Lipschitz Cutoffs on Weighted Graphs

This module develops the intrinsic metric and normalized operator framework on locally summable
weighted graphs $(X, b, m)$ equipped with a positive vertex measure $m : X \to (0, \infty)$, under
standard Lean axioms. Following the discrete Dirichlet-space theory of Keller, Lenz, and
Wojciechowski, we formalize subset vertex measures, normalized weighted vertex degrees, the
measure-normalized formal Laplacian and pointwise squared gradient, weighted Green's formulas,
single-vertex indicator Rayleigh identities, intrinsic pseudometrics, jump sizes, intrinsic balls
and set-distance neighborhoods, canonical walk-metric constructions (including the normalizing
combinatorial metric and the degree-weighted path metric), locally finite `SimpleGraph` bridges,
and the Lipschitz distance-cutoff energy estimate together with sharp half-line benchmarks.

## Main declarations

- **Vertex measures and normalized operators**: `WeightedGraph.IsVertexMeasure`,
  `WeightedGraph.subsetMeasure`, `WeightedGraph.normWeightedDegree`,
  `WeightedGraph.weightedFormalLaplacian`, `WeightedGraph.weighted_green_formula`,
  `WeightedGraph.weighted_green_formula_finsupp`, `WeightedGraph.weighted_green_formula_finset`,
  `WeightedGraph.weighted_green_formula_finset_sum`, `WeightedGraph.pointwiseGradSq`,
  `WeightedGraph.pointwiseGradSq_eq_sum_toFinset`,
  `WeightedGraph.pointwiseGradSq_eq_two_mul_inv_mul_gradNormSq`,
  `WeightedGraph.tsum_mul_pointwiseGradSq_indicator_singleton`,
  `WeightedGraph.tsum_mul_pointwiseGradSq_indicator_singleton_div`.
- **Intrinsic pseudometrics, jump size, balls, and diameter**: `WeightedGraph.IsPseudometric`,
  `WeightedGraph.pseudoMetricSpaceOfIsPseudometric`, `WeightedGraph.isPseudometric_dist`,
  `WeightedGraph.isPseudometric_combDist`, `WeightedGraph.IsIntrinsicPseudometric`,
  `WeightedGraph.isIntrinsicPseudometric_iff_finset_sum_le`,
  `WeightedGraph.convex_setOf_isIntrinsicPseudometric`,
  `WeightedGraph.isIntrinsicPseudometric_of_tendsto`,
  `WeightedGraph.pointwiseGradSq_le_of_lipschitz`, `WeightedGraph.HasFiniteJumpSize`,
  `WeightedGraph.jumpSize`, `WeightedGraph.intrinsicBall`, `WeightedGraph.infDistToSet`,
  `WeightedGraph.abs_infDistToSet_sub_le`, `WeightedGraph.intrinsicNeighborhood`,
  `WeightedGraph.intrinsicDiam`, `WeightedGraph.exists_gt_of_lt_intrinsicDiam`.
- **Path-metric and locally finite `SimpleGraph` bridges**:
  `WeightedGraph.isPseudometric_weightedDist_of_nonneg`,
  `WeightedGraph.isPseudometric_weightedDist`, `WeightedGraph.isIntrinsicPseudometric_weightedDist`,
  `WeightedGraph.isIntrinsicPseudometric_weightedDist_of_locallyFinite`,
  `WeightedGraph.isIntrinsicPseudometric_weightedDist_one`,
  `WeightedGraph.jumpSize_weightedDist_one_eq_one`, `WeightedGraph.degreePathWeight`,
  `WeightedGraph.isPosEdgeWeight_degreePathWeight`,
  `WeightedGraph.isIntrinsicPseudometric_degreePathWeight`,
  `WeightedGraph.simpleGraphEdgeWeight`,
  `WeightedGraph.isIntrinsicPseudometric_simpleGraphEdgeWeight_iff`,
  `WeightedGraph.isIntrinsicPseudometric_simpleGraphEdgeWeight_combDist`.
- **Lipschitz distance-cutoff and benchmarks**: `WeightedGraph.intrinsicCutoff`,
  `WeightedGraph.intrinsicCutoff_bounds`, `WeightedGraph.intrinsicCutoff_eq_one_of_mem`,
  `WeightedGraph.indicator_le_intrinsicCutoff`,
  `WeightedGraph.mem_intrinsicNeighborhood_of_intrinsicCutoff_ne_zero`,
  `WeightedGraph.intrinsicCutoff_le_indicator_intrinsicNeighborhood`,
  `WeightedGraph.abs_intrinsicCutoff_sub_le`, `WeightedGraph.pointwiseGradSq_intrinsicCutoff_le`,
  `WeightedGraph.isIntrinsicPseudometric_natRayGraph_abs`,
  `WeightedGraph.jumpSize_natRayGraph_abs_eq_one`,
  `WeightedGraph.not_isIntrinsicPseudometric_natRayGraph_two_mul_abs`,
  `WeightedGraph.exists_not_hasFiniteJumpSize_nat`.

## References

- M. Keller, D. Lenz, and R. K. Wojciechowski, *Graphs and Discrete Dirichlet Spaces*,
  Grundlehren der mathematischen Wissenschaften 358, Springer, 2021, Chapter 11.
- X. Huang, *On Stochastic Completeness of Weighted Graphs*, Ph.D. thesis, Universität Jena, 2011.
- M. Folz, *Volume growth and stochastic completeness of graphs*, Trans. Amer. Math. Soc. 366
  (2014), 2089–2119.
* Christian Rose, *Gaussian upper heat kernel bounds and Faber-Krahn inequalities on graphs*,
  arXiv:2410.11715 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped ENNReal

namespace WeightedGraph

/-! ### Positive Vertex Measures, Subset Measures, and Normalized Operators -/

section VertexMeasureAndOperators

variable {X : Type*}

/-- A function $m : X \to \mathbb{R}$ is a positive vertex measure if $m(x) > 0$ at every vertex
$x \in X$. -/
@[expose] def IsVertexMeasure (m : X → ℝ) : Prop := ∀ x, 0 < m x

lemma isVertexMeasure_def (m : X → ℝ) : IsVertexMeasure m = ∀ x, 0 < m x := rfl

@[simp, grind =] lemma isVertexMeasure_iff (m : X → ℝ) : IsVertexMeasure m ↔ ∀ x, 0 < m x :=
  Iff.rfl

lemma IsVertexMeasure.pos {m : X → ℝ} (hm : IsVertexMeasure m) (x : X) : 0 < m x := hm x

lemma IsVertexMeasure.nonneg {m : X → ℝ} (hm : IsVertexMeasure m) (x : X) : 0 ≤ m x := (hm x).le

lemma IsVertexMeasure.ne_zero {m : X → ℝ} (hm : IsVertexMeasure m) (x : X) : m x ≠ 0 := (hm x).ne'

/-- Any strictly positive constant defines a positive vertex measure on $X$. -/
theorem isVertexMeasure_const {c : ℝ} (hc : 0 < c) : IsVertexMeasure (fun _ : X ↦ c) := fun _ ↦ hc

/-- The vertex measure $m(U) = \sum_{x \in U} m(x)$ of a subset $U \subseteq X$. -/
@[expose] noncomputable def subsetMeasure (m : X → ℝ) (U : Set X) : ℝ := ∑' x : U, m x

lemma subsetMeasure_def (m : X → ℝ) (U : Set X) : subsetMeasure m U = ∑' x : U, m x := rfl

/-- On `s : Finset X`, `subsetMeasure` coincides with the finite sum $\sum_{x \in s} m(x)$. -/
@[simp, grind =] theorem subsetMeasure_coe_finset (m : X → ℝ) (s : Finset X) :
    subsetMeasure m (s : Set X) = ∑ x ∈ s, m x := Finset.tsum_subtype s m

/-- The subset measure of the empty set vanishes. -/
@[simp, grind =] theorem subsetMeasure_empty (m : X → ℝ) : subsetMeasure m ∅ = 0 := by
  simpa using subsetMeasure_coe_finset m ∅

/-- The subset measure of a singleton $\{x\}$ equals $m(x)$. -/
@[simp, grind =] theorem subsetMeasure_singleton (m : X → ℝ) (x : X) :
    subsetMeasure m {x} = m x := by simpa using subsetMeasure_coe_finset m {x}

/-- For a nonnegative weight $m \ge 0$, every subset $U \subseteq X$ has nonnegative measure. -/
theorem subsetMeasure_nonneg {m : X → ℝ} (hm : ∀ x, 0 ≤ m x) (U : Set X) :
    0 ≤ subsetMeasure m U := tsum_nonneg fun x ↦ hm x.val

/-- Under a positive vertex measure $m$, every nonempty finite subset $U \subseteq X$ has strictly
positive subset measure $m(U) > 0$. -/
theorem subsetMeasure_pos_of_nonempty_finite {m : X → ℝ} (hm : IsVertexMeasure m) {U : Set X}
    (hne : U.Nonempty) (hfin : U.Finite) : 0 < subsetMeasure m U := by
  rw [← hfin.coe_toFinset, subsetMeasure_coe_finset]
  exact Finset.sum_pos (fun x _ ↦ hm.pos x) (hfin.toFinset_nonempty.mpr hne)

/-- Monotonicity of `subsetMeasure` inside a finite ambient subset $V$ when $m \ge 0$. -/
theorem subsetMeasure_mono_of_finite {m : X → ℝ} (hm : ∀ x, 0 ≤ m x) {U V : Set X}
    (hV : V.Finite) (hUV : U ⊆ V) : subsetMeasure m U ≤ subsetMeasure m V := by
  have hU : U.Finite := hV.subset hUV
  have hsub : hU.toFinset ⊆ hV.toFinset := fun x hx ↦
    hV.mem_toFinset.mpr (hUV (hU.mem_toFinset.mp hx))
  rw [← hU.coe_toFinset, ← hV.coe_toFinset, subsetMeasure_coe_finset, subsetMeasure_coe_finset]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ hm x

/-- The normalized weighted vertex degree $\deg_{b, m}(x) = \deg_b(x) / m(x)$. -/
@[expose] noncomputable def normWeightedDegree (b : X → X → ℝ) (m : X → ℝ) (x : X) : ℝ :=
  weightedDegree b x / m x

lemma normWeightedDegree_def (b : X → X → ℝ) (m : X → ℝ) :
    normWeightedDegree b m = fun x ↦ weightedDegree b x / m x := rfl

@[simp, grind =] lemma normWeightedDegree_apply (b : X → X → ℝ) (m : X → ℝ) (x : X) :
    normWeightedDegree b m x = weightedDegree b x / m x := rfl

/-- Nonnegativity of `normWeightedDegree` for a graph weight $b$ and $m \ge 0$. -/
theorem normWeightedDegree_nonneg {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 ≤ m x) (x : X) : 0 ≤ normWeightedDegree b m x :=
  div_nonneg (weightedDegree_nonneg hb x) (hm x)

/-- With respect to the normalizing measure $m = \deg_b$, every vertex $x$ with $\deg_b(x) > 0$
has unit normalized weighted degree $\deg_{b, \deg_b}(x) = 1$. -/
theorem normWeightedDegree_self_eq_one {b : X → X → ℝ} {x : X} (hx : 0 < weightedDegree b x) :
    normWeightedDegree b (weightedDegree b) x = 1 := by
  rw [normWeightedDegree_apply, div_self hx.ne']

/-- The measure-normalized formal Laplacian
$(\mathcal{L}_{b, m} f)(x) = m(x)^{-1} \sum_{y \in X} b(x, y)(f(x) - f(y))$. -/
@[expose] noncomputable def weightedFormalLaplacian (b : X → X → ℝ) (m : X → ℝ)
    (f : X → ℝ) (x : X) : ℝ :=
  (m x)⁻¹ * formalLaplacian b f x

lemma weightedFormalLaplacian_def (b : X → X → ℝ) (m : X → ℝ) :
    weightedFormalLaplacian b m = fun f x ↦ (m x)⁻¹ * formalLaplacian b f x := rfl

lemma weightedFormalLaplacian_apply (b : X → X → ℝ) (m : X → ℝ) (f : X → ℝ) (x : X) :
    weightedFormalLaplacian b m f x = (m x)⁻¹ * formalLaplacian b f x := rfl

@[simp, grind =] lemma weightedFormalLaplacian_zero (b : X → X → ℝ) (m : X → ℝ) (x : X) :
    weightedFormalLaplacian b m 0 x = 0 := by simp [weightedFormalLaplacian_apply]

@[simp] lemma weightedFormalLaplacian_const (b : X → X → ℝ) (m : X → ℝ) (c : ℝ) (x : X) :
    weightedFormalLaplacian b m (fun _ ↦ c) x = 0 := by simp [weightedFormalLaplacian_apply]

lemma weightedFormalLaplacian_add {b : X → X → ℝ} (hb : IsGraphWeight b) (m : X → ℝ)
    {f g : X → ℝ} (hf : InFormalDomain b f) (hg : InFormalDomain b g) (x : X) :
    weightedFormalLaplacian b m (f + g) x =
      weightedFormalLaplacian b m f x + weightedFormalLaplacian b m g x := by
  rw [weightedFormalLaplacian_apply, weightedFormalLaplacian_apply, weightedFormalLaplacian_apply,
    formalLaplacian_add hb hf hg, mul_add]

lemma weightedFormalLaplacian_smul (b : X → X → ℝ) (m : X → ℝ) (c : ℝ) (f : X → ℝ) (x : X) :
    weightedFormalLaplacian b m (c • f) x = c * weightedFormalLaplacian b m f x := by
  rw [weightedFormalLaplacian_apply, weightedFormalLaplacian_apply, formalLaplacian_smul]; ring

lemma weightedFormalLaplacian_neg (b : X → X → ℝ) (m : X → ℝ) (f : X → ℝ) (x : X) :
    weightedFormalLaplacian b m (-f) x = -weightedFormalLaplacian b m f x := by
  rw [weightedFormalLaplacian_apply, weightedFormalLaplacian_apply, formalLaplacian_neg, mul_neg]

lemma weightedFormalLaplacian_sub {b : X → X → ℝ} (hb : IsGraphWeight b) (m : X → ℝ)
    {f g : X → ℝ} (hf : InFormalDomain b f) (hg : InFormalDomain b g) (x : X) :
    weightedFormalLaplacian b m (f - g) x =
      weightedFormalLaplacian b m f x - weightedFormalLaplacian b m g x := by
  rw [weightedFormalLaplacian_apply, weightedFormalLaplacian_apply, weightedFormalLaplacian_apply,
    formalLaplacian_sub hb hf hg, mul_sub]

/-- Multiplying the weighted formal Laplacian by a positive vertex measure $m(x)$ recovers the
unnormalized formal Laplacian $(L_b f)(x)$. -/
theorem mul_weightedFormalLaplacian {m : X → ℝ} (hm : IsVertexMeasure m) (b : X → X → ℝ)
    (f : X → ℝ) (x : X) : m x * weightedFormalLaplacian b m f x = formalLaplacian b f x := by
  rw [weightedFormalLaplacian_apply, mul_inv_cancel_left₀ (hm.ne_zero x)]

/-- On a locally finite graph weight, `formalLaplacian` reduces to a finite neighbor sum. -/
theorem formalLaplacian_eq_sum_toFinset {b : X → X → ℝ} (hfin : IsLocallyFiniteWeight b)
    (f : X → ℝ) (x : X) :
    formalLaplacian b f x = ∑ y ∈ (hfin x).toFinset, b x y * (f x - f y) := by
  rw [formalLaplacian_def, tsum_eq_sum (s := (hfin x).toFinset)]
  intro y hy
  have hb0 : b x y = 0 := by by_contra hne; exact hy ((hfin x).mem_toFinset.mpr hne)
  rw [hb0, zero_mul]

/-- On a locally finite graph weight, `weightedFormalLaplacian` reduces to a finite neighbor sum
multiplied by $m(x)^{-1}$. -/
theorem weightedFormalLaplacian_eq_sum_toFinset {b : X → X → ℝ} (hfin : IsLocallyFiniteWeight b)
    (m : X → ℝ) (f : X → ℝ) (x : X) :
    weightedFormalLaplacian b m f x =
      (m x)⁻¹ * ∑ y ∈ (hfin x).toFinset, b x y * (f x - f y) := by
  rw [weightedFormalLaplacian_apply, formalLaplacian_eq_sum_toFinset hfin]

/-- **Weighted Green's formula** (`Finsupp` test function): for $g \in F(X)$ and
$\varphi \in C_c(X)$ under a positive vertex measure $m$,
$\sum_x m(x) \varphi(x) (\mathcal{L}_{b, m} g)(x) =
\frac{1}{2} \sum_{x, y} b(x, y)(\varphi(x) - \varphi(y))(g(x) - g(y))$. -/
theorem weighted_green_formula {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : IsVertexMeasure m) {g : X → ℝ} (hg : InFormalDomain b g) (φ : X →₀ ℝ) :
    ∑ x ∈ φ.support, m x * φ x * weightedFormalLaplacian b m g x =
      (1 / 2) * ∑' p : X × X, b p.1 p.2 * (φ p.1 - φ p.2) * (g p.1 - g p.2) := by
  have hlhs : ∑ x ∈ φ.support, m x * φ x * weightedFormalLaplacian b m g x =
      ∑ x ∈ φ.support, φ x * formalSchrodinger b 0 g x := Finset.sum_congr rfl fun x _ ↦ by
    rw [formalSchrodinger_zero_pot, mul_comm (m x) (φ x), mul_assoc,
      mul_weightedFormalLaplacian hm]
  rw [hlhs, green_formula (q := 0) hb hg φ]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  congr 1; exact tsum_congr fun _ ↦ by ring

/-- Weighted Green's formula for two finitely supported functions $\varphi, \psi \in C_c(X)$. -/
theorem weighted_green_formula_finsupp {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : IsVertexMeasure m) (φ ψ : X →₀ ℝ) :
    ∑ x ∈ φ.support, m x * φ x * weightedFormalLaplacian b m ψ x = schrodingerBilin b 0 φ ψ := by
  rw [weighted_green_formula hb hm (inFormalDomain_finsupp b ψ) φ, schrodingerBilin_def]; simp

/-- Weighted Green's formula on `s : Finset X` for $f$ vanishing outside `s` and $g \in F(X)$. -/
theorem weighted_green_formula_finset {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : IsVertexMeasure m) {s : Finset X} {f g : X → ℝ} (hf : ∀ x ∉ s, f x = 0)
    (hg : InFormalDomain b g) :
    ∑ x ∈ s, m x * f x * weightedFormalLaplacian b m g x =
      (1 / 2) * ∑' p : X × X, b p.1 p.2 * (f p.1 - f p.2) * (g p.1 - g p.2) := by
  classical
  let φ : X →₀ ℝ := Finsupp.onFinset s f fun x hx ↦ by by_contra hns; exact hx (hf x hns)
  have hφ : ∀ x, (φ : X → ℝ) x = f x := fun _ ↦ rfl
  have hsum : ∑ x ∈ s, m x * f x * weightedFormalLaplacian b m g x =
      ∑ x ∈ φ.support, m x * φ x * weightedFormalLaplacian b m g x := by
    rw [← Finset.sum_subset (s₁ := φ.support) (s₂ := s) Finsupp.support_onFinset_subset]
    · exact Finset.sum_congr rfl fun _ _ ↦ rfl
    · intro x _ hx; rw [← hφ x, Finsupp.notMem_support_iff.mp hx, mul_zero, zero_mul]
  rw [hsum, weighted_green_formula hb hm hg φ]; simp only [hφ]

/-- Finite double-sum form of the weighted Green's formula on a locally finite weighted graph: if
$f$ vanishes outside `s` and `t` contains `s` together with all neighbors of vertices in `s`, then
$\sum_{x \in s} m(x) f(x) (\mathcal{L}_{b, m} g)(x) =
\frac{1}{2} \sum_{x \in t} \sum_{y \in t} b(x, y)(f(x) - f(y))(g(x) - g(y))$. -/
theorem weighted_green_formula_finset_sum {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) {m : X → ℝ} (hm : IsVertexMeasure m) {s t : Finset X}
    {f g : X → ℝ} (hf : ∀ x ∉ s, f x = 0) (hst : s ⊆ t)
    (hnb : ∀ x ∈ s, (hfin x).toFinset ⊆ t) :
    ∑ x ∈ s, m x * f x * weightedFormalLaplacian b m g x =
      (1 / 2) * ∑ x ∈ t, ∑ y ∈ t, b x y * (f x - f y) * (g x - g y) := by
  rw [weighted_green_formula_finset hb hm hf (hfin.inFormalDomain g)]
  congr 1; rw [tsum_eq_sum (s := t ×ˢ t), Finset.sum_product]
  intro p hp
  by_cases hp1 : p.1 ∈ s
  · have hp2 : p.2 ∉ t := fun h2 ↦ hp (Finset.mem_product.mpr ⟨hst hp1, h2⟩)
    have hb0 : b p.1 p.2 = 0 := by
      by_contra hne; exact hp2 (hnb p.1 hp1 ((hfin p.1).mem_toFinset.mpr hne))
    rw [hb0, zero_mul, zero_mul]
  · by_cases hp2 : p.2 ∈ s
    · have hp1' : p.1 ∉ t := fun h1 ↦ hp (Finset.mem_product.mpr ⟨h1, hst hp2⟩)
      have hb0 : b p.2 p.1 = 0 := by
        by_contra hne; exact hp1' (hnb p.2 hp2 ((hfin p.2).mem_toFinset.mpr hne))
      rw [hb.symm p.1 p.2, hb0, zero_mul, zero_mul]
    · rw [hf p.1 hp1, hf p.2 hp2, sub_self, mul_zero, zero_mul]

/-- The measure-normalized pointwise squared gradient
$|\nabla_{b, m} f|^2(x) = m(x)^{-1} \sum_{y \in X} b(x, y)(f(x) - f(y))^2$. -/
@[expose] noncomputable def pointwiseGradSq (b : X → X → ℝ) (m : X → ℝ)
    (f : X → ℝ) (x : X) : ℝ :=
  (m x)⁻¹ * ∑' y, b x y * (f x - f y) ^ 2

lemma pointwiseGradSq_def (b : X → X → ℝ) (m : X → ℝ) :
    pointwiseGradSq b m = fun f x ↦ (m x)⁻¹ * ∑' y, b x y * (f x - f y) ^ 2 := rfl

lemma pointwiseGradSq_apply (b : X → X → ℝ) (m : X → ℝ) (f : X → ℝ) (x : X) :
    pointwiseGradSq b m f x = (m x)⁻¹ * ∑' y, b x y * (f x - f y) ^ 2 := rfl

/-- Nonnegativity of the pointwise squared gradient for a graph weight $b$ and $m \ge 0$. -/
theorem pointwiseGradSq_nonneg {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 ≤ m x) (f : X → ℝ) (x : X) : 0 ≤ pointwiseGradSq b m f x :=
  mul_nonneg (inv_nonneg.mpr (hm x))
    (tsum_nonneg fun y ↦ mul_nonneg (hb.nonneg x y) (sq_nonneg _))

@[simp, grind =] lemma pointwiseGradSq_zero (b : X → X → ℝ) (m : X → ℝ) (x : X) :
    pointwiseGradSq b m 0 x = 0 := by simp [pointwiseGradSq_apply]

@[simp] lemma pointwiseGradSq_const (b : X → X → ℝ) (m : X → ℝ) (c : ℝ) (x : X) :
    pointwiseGradSq b m (fun _ ↦ c) x = 0 := by simp [pointwiseGradSq_apply]

lemma pointwiseGradSq_smul (b : X → X → ℝ) (m : X → ℝ) (c : ℝ) (f : X → ℝ) (x : X) :
    pointwiseGradSq b m (c • f) x = c ^ 2 * pointwiseGradSq b m f x := by
  have htsum : (∑' y, b x y * ((c • f) x - (c • f) y) ^ 2) =
      c ^ 2 * ∑' y, b x y * (f x - f y) ^ 2 := by
    rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [pointwiseGradSq_apply, pointwiseGradSq_apply, htsum]; ring

lemma pointwiseGradSq_neg (b : X → X → ℝ) (m : X → ℝ) (f : X → ℝ) (x : X) :
    pointwiseGradSq b m (-f) x = pointwiseGradSq b m f x := by
  simpa using pointwiseGradSq_smul b m (-1) f x

/-- On a locally finite graph weight, `pointwiseGradSq` reduces to a finite neighbor sum
multiplied by $m(x)^{-1}$. -/
theorem pointwiseGradSq_eq_sum_toFinset {b : X → X → ℝ} (hfin : IsLocallyFiniteWeight b)
    (m : X → ℝ) (f : X → ℝ) (x : X) :
    pointwiseGradSq b m f x =
      (m x)⁻¹ * ∑ y ∈ (hfin x).toFinset, b x y * (f x - f y) ^ 2 := by
  rw [pointwiseGradSq_apply, tsum_eq_sum (s := (hfin x).toFinset)]
  intro y hy
  have hb0 : b x y = 0 := by by_contra hne; exact hy ((hfin x).mem_toFinset.mpr hne)
  rw [hb0, zero_mul]

/-- Bridge between `pointwiseGradSq` (normalized without a factor of $\frac{1}{2}$) and the
unnormalized discrete gradient norm squared `gradNormSq` (carrying a factor of $\frac{1}{2}$):
$|\nabla_{b, m} f|^2(x) = 2 m(x)^{-1} |\nabla f|^2(x)$. -/
theorem pointwiseGradSq_eq_two_mul_inv_mul_gradNormSq (b : X → X → ℝ) (m : X → ℝ) (f : X → ℝ)
    (x : X) : pointwiseGradSq b m f x = 2 * (m x)⁻¹ * gradNormSq b f x := by
  rw [pointwiseGradSq_apply, gradNormSq_eq]; ring

/-- Total weighted squared-gradient energy of the single-vertex indicator $\mathbf{1}_{\{o\}}$:
$\sum_{x \in X} m(x) |\nabla_{b, m} \mathbf{1}_{\{o\}}|^2(x) = 2 \deg_b(o)$. -/
theorem tsum_mul_pointwiseGradSq_indicator_singleton {b : X → X → ℝ} (hb : IsGraphWeight b)
    {m : X → ℝ} (hm : IsVertexMeasure m) (o : X) :
    (∑' x, m x * pointwiseGradSq b m (Set.indicator {o} 1) x) = 2 * weightedDegree b o := by
  classical
  let δ : X → ℝ := Set.indicator {o} 1
  have hpoint : ∀ x, m x * pointwiseGradSq b m δ x =
      b o x + if x = o then weightedDegree b o else 0 := fun x ↦ by
    rw [pointwiseGradSq_apply, mul_inv_cancel_left₀ (hm.ne_zero x)]
    by_cases hxo : x = o
    · subst hxo; simp only [↓reduceIte, hb.diag x, zero_add, weightedDegree_def]
      refine tsum_congr fun y ↦ ?_
      by_cases hyx : y = x
      · subst hyx; rw [hb.diag y, zero_mul]
      · simp [δ, hyx]
    · simp only [hxo, ↓reduceIte, add_zero]
      rw [tsum_eq_single o, hb.symm x o]
      · simp [δ, hxo]
      · intro y hyo; simp [δ, hxo, hyo]
  have hs1 : Summable (fun x ↦ b o x) := hb.summable o
  have hs2 : Summable (fun x ↦ if x = o then weightedDegree b o else 0) :=
    summable_of_ne_finset_zero (s := {o}) fun x hx ↦
      ite_eq_right_iff.mpr fun hxo ↦ False.elim (hx (Finset.mem_singleton.mpr hxo))
  calc (∑' x, m x * pointwiseGradSq b m δ x)
      = ∑' x, (b o x + if x = o then weightedDegree b o else 0) := tsum_congr hpoint
    _ = (∑' x, b o x) + ∑' x, (if x = o then weightedDegree b o else 0) := hs1.tsum_add hs2
    _ = weightedDegree b o + weightedDegree b o := by rw [← weightedDegree_def, tsum_ite_eq]
    _ = 2 * weightedDegree b o := by ring

/-- Rayleigh-quotient identity for the single-vertex indicator $\mathbf{1}_{\{o\}}$:
$\bigl(\sum_{x \in X} m(x) |\nabla_{b, m} \mathbf{1}_{\{o\}}|^2(x)\bigr) / m(o) =
2 \deg_{b, m}(o)$. -/
theorem tsum_mul_pointwiseGradSq_indicator_singleton_div {b : X → X → ℝ} (hb : IsGraphWeight b)
    {m : X → ℝ} (hm : IsVertexMeasure m) (o : X) :
    (∑' x, m x * pointwiseGradSq b m (Set.indicator {o} 1) x) / m o =
      2 * normWeightedDegree b m o := by
  rw [tsum_mul_pointwiseGradSq_indicator_singleton hb hm o, normWeightedDegree_apply,
    mul_div_assoc]

end VertexMeasureAndOperators

/-! ### Intrinsic Pseudometrics, Jump Size, Balls, Set Distance, and Path Metrics -/

section IntrinsicMetrics

variable {X : Type*}

/-- A function $\rho : X \to X \to \mathbb{R}$ is a pseudometric on $X$ if it is nonnegative,
vanishes on the diagonal, is symmetric, and satisfies the triangle inequality. -/
@[expose] def IsPseudometric (ρ : X → X → ℝ) : Prop :=
  (∀ x y, 0 ≤ ρ x y) ∧ (∀ x, ρ x x = 0) ∧ (∀ x y, ρ x y = ρ y x) ∧
    ∀ x y z, ρ x z ≤ ρ x y + ρ y z

lemma isPseudometric_def (ρ : X → X → ℝ) :
    IsPseudometric ρ = ((∀ x y, 0 ≤ ρ x y) ∧ (∀ x, ρ x x = 0) ∧ (∀ x y, ρ x y = ρ y x) ∧
      ∀ x y z, ρ x z ≤ ρ x y + ρ y z) := rfl

@[simp, grind =] lemma isPseudometric_iff (ρ : X → X → ℝ) :
    IsPseudometric ρ ↔ (∀ x y, 0 ≤ ρ x y) ∧ (∀ x, ρ x x = 0) ∧ (∀ x y, ρ x y = ρ y x) ∧
      ∀ x y z, ρ x z ≤ ρ x y + ρ y z := Iff.rfl

lemma IsPseudometric.nonneg {ρ : X → X → ℝ} (hρ : IsPseudometric ρ) (x y : X) : 0 ≤ ρ x y :=
  hρ.1 x y

lemma IsPseudometric.self {ρ : X → X → ℝ} (hρ : IsPseudometric ρ) (x : X) : ρ x x = 0 := hρ.2.1 x

lemma IsPseudometric.symm {ρ : X → X → ℝ} (hρ : IsPseudometric ρ) (x y : X) : ρ x y = ρ y x :=
  hρ.2.2.1 x y

lemma IsPseudometric.triangle {ρ : X → X → ℝ} (hρ : IsPseudometric ρ) (x y z : X) :
    ρ x z ≤ ρ x y + ρ y z := hρ.2.2.2 x y z

/-- Reverse triangle inequality in the first argument for a pseudometric $\rho$. -/
theorem IsPseudometric.abs_sub_le {ρ : X → X → ℝ} (hρ : IsPseudometric ρ) (x y z : X) :
    |ρ x z - ρ y z| ≤ ρ x y :=
  abs_sub_le_iff.mpr ⟨by linarith [hρ.triangle x y z],
    by linarith [hρ.triangle y x z, hρ.symm x y]⟩

/-- Reverse triangle inequality in the second argument for a pseudometric $\rho$. -/
theorem IsPseudometric.abs_sub_le_right {ρ : X → X → ℝ} (hρ : IsPseudometric ρ) (z x y : X) :
    |ρ z x - ρ z y| ≤ ρ x y := by rw [hρ.symm z x, hρ.symm z y]; exact hρ.abs_sub_le x y z

/-- The zero function is a pseudometric on any type $X$. -/
theorem isPseudometric_zero : IsPseudometric (fun _ _ : X ↦ (0 : ℝ)) :=
  ⟨fun _ _ ↦ le_rfl, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ by norm_num⟩

/-- Pointwise sum of two pseudometrics is a pseudometric. -/
theorem IsPseudometric.add {ρ σ : X → X → ℝ} (hρ : IsPseudometric ρ) (hσ : IsPseudometric σ) :
    IsPseudometric (ρ + σ) :=
  ⟨fun x y ↦ add_nonneg (hρ.nonneg x y) (hσ.nonneg x y),
   fun x ↦ by simp [hρ.self x, hσ.self x],
   fun x y ↦ by simp [hρ.symm x y, hσ.symm x y],
   fun x y z ↦ by
     simp only [Pi.add_apply]
     linarith [hρ.triangle x y z, hσ.triangle x y z]⟩

/-- Nonnegative scalar multiple of a pseudometric is a pseudometric. -/
theorem IsPseudometric.smul {ρ : X → X → ℝ} (hρ : IsPseudometric ρ) {c : ℝ} (hc : 0 ≤ c) :
    IsPseudometric (c • ρ) :=
  ⟨fun x y ↦ mul_nonneg hc (hρ.nonneg x y),
   fun x ↦ by simp [hρ.self x],
   fun x y ↦ by simp [hρ.symm x y],
   fun x y z ↦ by
     simp only [Pi.smul_apply, smul_eq_mul, ← mul_add]
     exact mul_le_mul_of_nonneg_left (hρ.triangle x y z) hc⟩

/-- Convex combination $t \rho + (1 - t) \sigma$ ($0 \le t \le 1$) of two pseudometrics. -/
theorem IsPseudometric.convex_comb {ρ σ : X → X → ℝ} (hρ : IsPseudometric ρ)
    (hσ : IsPseudometric σ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsPseudometric (t • ρ + (1 - t) • σ) :=
  (hρ.smul ht0).add (hσ.smul (sub_nonneg.mpr ht1))

/-- Pointwise maximum of two pseudometrics is a pseudometric. -/
theorem IsPseudometric.sup {ρ σ : X → X → ℝ} (hρ : IsPseudometric ρ) (hσ : IsPseudometric σ) :
    IsPseudometric (fun x y ↦ max (ρ x y) (σ x y)) :=
  ⟨fun x y ↦ le_max_of_le_left (hρ.nonneg x y),
   fun x ↦ by simp [hρ.self x, hσ.self x],
   fun x y ↦ by dsimp only; rw [hρ.symm x y, hσ.symm x y],
   fun x y z ↦ max_le
     ((hρ.triangle x y z).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
     ((hσ.triangle x y z).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))⟩

/-- A pointwise limit of pseudometrics along a nontrivial filter is a pseudometric. -/
theorem isPseudometric_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {ρseq : ι → X → X → ℝ} {ρ : X → X → ℝ} (hseq : ∀ n, IsPseudometric (ρseq n))
    (htend : ∀ x y, Filter.Tendsto (fun n ↦ ρseq n x y) l (nhds (ρ x y))) :
    IsPseudometric ρ := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · exact ge_of_tendsto (htend x y) (Filter.Eventually.of_forall fun n ↦ (hseq n).nonneg x y)
  · have h0 : Filter.Tendsto (fun n ↦ ρseq n x x) l (nhds 0) := by
      simp [fun n ↦ (hseq n).self x]
    exact tendsto_nhds_unique (htend x x) h0
  · have hsymm : Filter.Tendsto (fun n ↦ ρseq n x y) l (nhds (ρ y x)) := by
      simpa [fun n ↦ (hseq n).symm x y] using htend y x
    exact tendsto_nhds_unique (htend x y) hsymm
  · exact le_of_tendsto_of_tendsto (htend x z) ((htend x y).add (htend y z))
      (Filter.Eventually.of_forall fun n ↦ (hseq n).triangle x y z)

/-- The `PseudoMetricSpace` structure on $X$ induced by a pseudometric $\rho$. -/
@[expose, instance_reducible]
noncomputable def pseudoMetricSpaceOfIsPseudometric {ρ : X → X → ℝ} (hρ : IsPseudometric ρ) :
    PseudoMetricSpace X where
  dist := ρ
  dist_self := hρ.self
  dist_comm := hρ.symm
  dist_triangle := hρ.triangle

@[simp]
lemma pseudoMetricSpaceOfIsPseudometric_dist_eq {ρ : X → X → ℝ} (hρ : IsPseudometric ρ)
    (x y : X) : @dist X (pseudoMetricSpaceOfIsPseudometric hρ).toDist x y = ρ x y := rfl

/-- The distance function of any `PseudoMetricSpace` satisfies `WeightedGraph.IsPseudometric`. -/
theorem isPseudometric_dist [PseudoMetricSpace X] : IsPseudometric (Dist.dist : X → X → ℝ) :=
  ⟨fun _ _ ↦ dist_nonneg, _root_.dist_self, _root_.dist_comm, dist_triangle⟩

/-- The real-valued combinatorial graph distance on a connected simple graph is a pseudometric. -/
theorem isPseudometric_combDist {G : SimpleGraph X} (hG : G.Connected) :
    IsPseudometric (fun x y ↦ (G.dist x y : ℝ)) := by
  refine ⟨fun x y ↦ Nat.cast_nonneg _, fun x ↦ by simp,
    fun x y ↦ by dsimp only; rw [G.dist_comm], fun x y z ↦ ?_⟩
  dsimp only
  exact_mod_cast hG.dist_triangle (u := x) (v := y) (w := z)

/-- Any nonnegative symmetric edge weight on a connected simple graph induces a pseudometric via
`SimpleGraph.weightedDist`. -/
theorem isPseudometric_weightedDist_of_nonneg {G : SimpleGraph X} (hG : G.Connected)
    {w : X → X → ℝ} (hw : ∀ ⦃x y : X⦄, G.Adj x y → 0 ≤ w x y) (hsymm : ∀ x y, w x y = w y x) :
    IsPseudometric (G.weightedDist w) :=
  ⟨G.weightedDist_nonneg hw, G.weightedDist_self hw,
    G.weightedDist_symm hsymm, G.weightedDist_triangle hG hw⟩

/-- A pseudometric $\rho$ on $X$ is an intrinsic pseudometric for $(b, m)$ if at every vertex
$x \in X$ the series $y \mapsto b(x, y) \rho(x, y)^2$ is summable and bounded above by $m(x)$. -/
@[expose] def IsIntrinsicPseudometric (b : X → X → ℝ) (m : X → ℝ) (ρ : X → X → ℝ) : Prop :=
  IsPseudometric ρ ∧ ∀ x, Summable (fun y ↦ b x y * (ρ x y) ^ 2) ∧ ∑' y, b x y * (ρ x y) ^ 2 ≤ m x

lemma isIntrinsicPseudometric_def (b : X → X → ℝ) (m : X → ℝ) (ρ : X → X → ℝ) :
    IsIntrinsicPseudometric b m ρ = (IsPseudometric ρ ∧
      ∀ x, Summable (fun y ↦ b x y * (ρ x y) ^ 2) ∧ ∑' y, b x y * (ρ x y) ^ 2 ≤ m x) := rfl

@[simp, grind =] lemma isIntrinsicPseudometric_iff (b : X → X → ℝ) (m : X → ℝ) (ρ : X → X → ℝ) :
    IsIntrinsicPseudometric b m ρ ↔ IsPseudometric ρ ∧
      ∀ x, Summable (fun y ↦ b x y * (ρ x y) ^ 2) ∧ ∑' y, b x y * (ρ x y) ^ 2 ≤ m x := Iff.rfl

lemma IsIntrinsicPseudometric.isPseudometric {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hρ : IsIntrinsicPseudometric b m ρ) : IsPseudometric ρ := hρ.1

lemma IsIntrinsicPseudometric.summable {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hρ : IsIntrinsicPseudometric b m ρ) (x : X) :
    Summable (fun y ↦ b x y * (ρ x y) ^ 2) := (hρ.2 x).1

lemma IsIntrinsicPseudometric.sum_le {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hρ : IsIntrinsicPseudometric b m ρ) (x : X) :
    ∑' y, b x y * (ρ x y) ^ 2 ≤ m x := (hρ.2 x).2

/-- For any weight $b$ and $m \ge 0$, the zero pseudometric is intrinsic. -/
theorem isIntrinsicPseudometric_zero (b : X → X → ℝ) {m : X → ℝ} (hm : ∀ x, 0 ≤ m x) :
    IsIntrinsicPseudometric b m (fun _ _ ↦ 0) :=
  ⟨isPseudometric_zero, fun x ↦ ⟨by simp, by simpa using hm x⟩⟩

/-- Finite-subset partial-sum characterization of `IsIntrinsicPseudometric` for a graph weight
$b$. -/
theorem isIntrinsicPseudometric_iff_finset_sum_le {b : X → X → ℝ} (hb : IsGraphWeight b)
    (m : X → ℝ) (ρ : X → X → ℝ) :
    IsIntrinsicPseudometric b m ρ ↔
      IsPseudometric ρ ∧ ∀ x (s : Finset X), ∑ y ∈ s, b x y * ρ x y ^ 2 ≤ m x := by
  refine ⟨fun hρ ↦ ⟨hρ.isPseudometric, fun x s ↦ ?_⟩, fun ⟨hρ, hfin⟩ ↦ ⟨hρ, fun x ↦ ?_⟩⟩
  · exact ((hρ.summable x).sum_le_tsum s fun y _ ↦
      mul_nonneg (hb.nonneg x y) (sq_nonneg _)).trans (hρ.sum_le x)
  · have hsum : Summable (fun y ↦ b x y * ρ x y ^ 2) :=
      summable_of_sum_le (fun y ↦ mul_nonneg (hb.nonneg x y) (sq_nonneg _)) (hfin x)
    exact ⟨hsum, hsum.tsum_le_of_sum_le (hfin x)⟩

/-- Comparison criterion for `IsIntrinsicPseudometric`: any pseudometric bounded on positive-weight
edges by a weight $w$ satisfying the intrinsic sum bound is itself intrinsic. -/
theorem isIntrinsicPseudometric_of_adj_le {b : X → X → ℝ} (hb : IsGraphWeight b) (m : X → ℝ)
    {ρ w : X → X → ℝ} (hρ : IsPseudometric ρ) (hadj : ∀ x y, 0 < b x y → ρ x y ≤ w x y)
    (hsum : ∀ x, Summable (fun y ↦ b x y * w x y ^ 2))
    (hle : ∀ x, ∑' y, b x y * w x y ^ 2 ≤ m x) :
    IsIntrinsicPseudometric b m ρ := by
  have hterm : ∀ x y, b x y * ρ x y ^ 2 ≤ b x y * w x y ^ 2 := fun x y ↦ by
    rcases eq_or_lt_of_le (hb.nonneg x y) with h0 | hpos
    · simp [← h0]
    · exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hρ.nonneg x y) (hadj x y hpos) 2) hpos.le
  have hsum_ρ : ∀ x, Summable (fun y ↦ b x y * ρ x y ^ 2) := fun x ↦
    Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (hb.nonneg x y) (sq_nonneg _))
      (hterm x) (hsum x)
  exact ⟨hρ, fun x ↦ ⟨hsum_ρ x, ((hsum_ρ x).tsum_le_tsum (hterm x) (hsum x)).trans (hle x)⟩⟩

/-- The set of intrinsic pseudometrics on $(X, b, m)$ is convex. -/
theorem convex_setOf_isIntrinsicPseudometric {b : X → X → ℝ} (hb : IsGraphWeight b) (m : X → ℝ) :
    Convex ℝ {ρ : X → X → ℝ | IsIntrinsicPseudometric b m ρ} := by
  intro ρ hρ σ hσ a c ha hc hac
  rw [Set.mem_ofPred_eq, isIntrinsicPseudometric_iff_finset_sum_le hb m] at hρ hσ ⊢
  refine ⟨(hρ.1.smul ha).add (hσ.1.smul hc), fun x s ↦ ?_⟩
  have hterm : ∀ y ∈ s, b x y * ((a • ρ + c • σ) x y) ^ 2 ≤
      a * (b x y * ρ x y ^ 2) + c * (b x y * σ x y ^ 2) := fun y _ ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hconv : (a * ρ x y + c * σ x y) ^ 2 ≤ a * ρ x y ^ 2 + c * σ x y ^ 2 := by
      nlinarith [mul_nonneg ha hc, sq_nonneg (ρ x y - σ x y)]
    calc b x y * (a * ρ x y + c * σ x y) ^ 2
        ≤ b x y * (a * ρ x y ^ 2 + c * σ x y ^ 2) :=
          mul_le_mul_of_nonneg_left hconv (hb.nonneg x y)
      _ = a * (b x y * ρ x y ^ 2) + c * (b x y * σ x y ^ 2) := by ring
  calc ∑ y ∈ s, b x y * ((a • ρ + c • σ) x y) ^ 2
      ≤ ∑ y ∈ s, (a * (b x y * ρ x y ^ 2) + c * (b x y * σ x y ^ 2)) :=
        Finset.sum_le_sum hterm
    _ = a * (∑ y ∈ s, b x y * ρ x y ^ 2) + c * (∑ y ∈ s, b x y * σ x y ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ a * m x + c * m x :=
        add_le_add (mul_le_mul_of_nonneg_left (hρ.2 x s) ha)
          (mul_le_mul_of_nonneg_left (hσ.2 x s) hc)
    _ = m x := by rw [← add_mul, hac, one_mul]

/-- A pointwise limit of intrinsic pseudometrics along a nontrivial filter is intrinsic. -/
theorem isIntrinsicPseudometric_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {b : X → X → ℝ} (hb : IsGraphWeight b) (m : X → ℝ)
    {ρseq : ι → X → X → ℝ} {ρ : X → X → ℝ}
    (hseq : ∀ n, IsIntrinsicPseudometric b m (ρseq n))
    (htend : ∀ x y, Filter.Tendsto (fun n ↦ ρseq n x y) l (nhds (ρ x y))) :
    IsIntrinsicPseudometric b m ρ := by
  rw [isIntrinsicPseudometric_iff_finset_sum_le hb m]
  refine ⟨isPseudometric_of_tendsto (fun n ↦ (hseq n).isPseudometric) htend, fun x s ↦ ?_⟩
  have hlim : Filter.Tendsto (fun n ↦ ∑ y ∈ s, b x y * ρseq n x y ^ 2) l
      (nhds (∑ y ∈ s, b x y * ρ x y ^ 2)) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
    | @insert a s' ha ih =>
      simp only [Finset.sum_insert ha]
      exact (((htend x a).pow 2).const_mul (b x a)).add ih
  exact le_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦
    ((isIntrinsicPseudometric_iff_finset_sum_le hb m (ρseq n)).mp (hseq n)).2 x s)

/-- Summability of edge-weighted squared differences for an edge-Lipschitz function with respect
to an intrinsic pseudometric. -/
theorem summable_mul_sq_of_lipschitz {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hρ : IsIntrinsicPseudometric b m ρ) {x : X} (hb : ∀ y, 0 ≤ b x y) {f : X → ℝ} {L : ℝ}
    (hf : ∀ y, 0 < b x y → |f x - f y| ≤ L * ρ x y) :
    Summable (fun y ↦ b x y * (f x - f y) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (hb y) (sq_nonneg _)) (fun y ↦ ?_)
    ((hρ.summable x).mul_left (L ^ 2))
  rcases eq_or_lt_of_le (hb y) with h0 | hpos
  · simp [← h0]
  · have hsq : (f x - f y) ^ 2 ≤ L ^ 2 * (ρ x y) ^ 2 := by
      calc (f x - f y) ^ 2 = |f x - f y| ^ 2 := (sq_abs _).symm
        _ ≤ (L * ρ x y) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hf y hpos) 2
        _ = L ^ 2 * (ρ x y) ^ 2 := mul_pow L (ρ x y) 2
    calc b x y * (f x - f y) ^ 2 ≤ b x y * (L ^ 2 * (ρ x y) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq hpos.le
      _ = L ^ 2 * (b x y * (ρ x y) ^ 2) := by ring

/-- **Discrete Rademacher Property** for `pointwiseGradSq`: if $\rho$ is an intrinsic pseudometric
for $(b, m)$, $m(x) > 0$, $b(x, \cdot) \ge 0$, and $|f(x) - f(y)| \le L \rho(x, y)$ on edges
$b(x, y) > 0$, then $|\nabla_{b, m} f|^2(x) \le L^2$. -/
theorem pointwiseGradSq_le_of_lipschitz {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hρ : IsIntrinsicPseudometric b m ρ) {x : X} (hm : 0 < m x) (hb : ∀ y, 0 ≤ b x y)
    {f : X → ℝ} {L : ℝ} (hf : ∀ y, 0 < b x y → |f x - f y| ≤ L * ρ x y) :
    pointwiseGradSq b m f x ≤ L ^ 2 := by
  have hterm : ∀ y, b x y * (f x - f y) ^ 2 ≤ L ^ 2 * (b x y * (ρ x y) ^ 2) := fun y ↦ by
    rcases eq_or_lt_of_le (hb y) with h0 | hpos
    · simp [← h0]
    · have hsq : (f x - f y) ^ 2 ≤ L ^ 2 * (ρ x y) ^ 2 := by
        calc (f x - f y) ^ 2 = |f x - f y| ^ 2 := (sq_abs _).symm
          _ ≤ (L * ρ x y) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hf y hpos) 2
          _ = L ^ 2 * (ρ x y) ^ 2 := mul_pow L (ρ x y) 2
      calc b x y * (f x - f y) ^ 2 ≤ b x y * (L ^ 2 * (ρ x y) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq hpos.le
        _ = L ^ 2 * (b x y * (ρ x y) ^ 2) := by ring
  have hs := summable_mul_sq_of_lipschitz hρ hb hf
  have hdom := (hρ.summable x).mul_left (L ^ 2)
  rw [pointwiseGradSq_apply]
  calc (m x)⁻¹ * ∑' y, b x y * (f x - f y) ^ 2
      ≤ (m x)⁻¹ * ∑' y, L ^ 2 * (b x y * (ρ x y) ^ 2) :=
        mul_le_mul_of_nonneg_left (hs.tsum_le_tsum hterm hdom) (inv_nonneg.mpr hm.le)
    _ = (m x)⁻¹ * (L ^ 2 * ∑' y, b x y * (ρ x y) ^ 2) := by rw [tsum_mul_left]
    _ ≤ (m x)⁻¹ * (L ^ 2 * m x) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hρ.sum_le x) (sq_nonneg L))
          (inv_nonneg.mpr hm.le)
    _ = L ^ 2 := by rw [mul_comm (L ^ 2) (m x), inv_mul_cancel_left₀ hm.ne']

/-- Predicate that $\rho$ has uniformly bounded jump length across edges with $b(x, y) > 0$. -/
@[expose] def HasFiniteJumpSize (b : X → X → ℝ) (ρ : X → X → ℝ) : Prop :=
  BddAbove {r : ℝ | ∃ x y, 0 < b x y ∧ ρ x y = r}

lemma hasFiniteJumpSize_def (b : X → X → ℝ) (ρ : X → X → ℝ) :
    HasFiniteJumpSize b ρ = BddAbove {r : ℝ | ∃ x y, 0 < b x y ∧ ρ x y = r} := rfl

@[simp, grind =] lemma hasFiniteJumpSize_iff (b : X → X → ℝ) (ρ : X → X → ℝ) :
    HasFiniteJumpSize b ρ ↔ BddAbove {r : ℝ | ∃ x y, 0 < b x y ∧ ρ x y = r} := Iff.rfl

/-- The jump size $s(b, \rho) = \sup (\{0\} \cup \{\rho(x, y) \mid b(x, y) > 0\})$. -/
@[expose] noncomputable def jumpSize (b : X → X → ℝ) (ρ : X → X → ℝ) : ℝ :=
  sSup ({0} ∪ {r : ℝ | ∃ x y, 0 < b x y ∧ ρ x y = r})

lemma jumpSize_def (b : X → X → ℝ) (ρ : X → X → ℝ) :
    jumpSize b ρ = sSup ({0} ∪ {r : ℝ | ∃ x y, 0 < b x y ∧ ρ x y = r}) := rfl

/-- The jump size $s(b, \rho)$ is always nonnegative. -/
theorem jumpSize_nonneg (b : X → X → ℝ) (ρ : X → X → ℝ) : 0 ≤ jumpSize b ρ := by
  rw [jumpSize_def]
  by_cases hbdd : BddAbove ({0} ∪ {r : ℝ | ∃ x y, 0 < b x y ∧ ρ x y = r})
  · exact le_csSup hbdd (Set.mem_union_left _ rfl)
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- Under `HasFiniteJumpSize b ρ`, every edge $b(x, y) > 0$ obeys $\rho(x, y) \le s(b, \rho)$. -/
theorem le_jumpSize_of_pos_weight {b : X → X → ℝ} {ρ : X → X → ℝ} (h : HasFiniteJumpSize b ρ)
    {x y : X} (hb : 0 < b x y) : ρ x y ≤ jumpSize b ρ := by
  obtain ⟨M, hM⟩ := h
  have hbdd : BddAbove ({0} ∪ {r : ℝ | ∃ x y, 0 < b x y ∧ ρ x y = r}) := by
    refine ⟨max 0 M, ?_⟩
    rintro r (rfl | hr)
    · exact le_max_left 0 M
    · exact (hM hr).trans (le_max_right 0 M)
  rw [jumpSize_def]; exact le_csSup hbdd (Or.inr ⟨x, y, hb, rfl⟩)

/-- Least-upper-bound criterion for `jumpSize` under `HasFiniteJumpSize b ρ` and $M \ge 0$. -/
theorem jumpSize_le_iff {b : X → X → ℝ} {ρ : X → X → ℝ} (h : HasFiniteJumpSize b ρ) {M : ℝ}
    (hM : 0 ≤ M) : jumpSize b ρ ≤ M ↔ ∀ x y, 0 < b x y → ρ x y ≤ M := by
  refine ⟨fun hle x y hxy ↦ (le_jumpSize_of_pos_weight h hxy).trans hle, fun hle ↦ ?_⟩
  rw [jumpSize_def]; refine csSup_le ⟨0, Set.mem_union_left _ rfl⟩ ?_
  rintro r (rfl | ⟨x, y, hxy, rfl⟩)
  · exact hM
  · exact hle x y hxy

/-- The closed intrinsic ball $B_\rho(x, r) = \{y \in X \mid \rho(x, y) \le r\}$. -/
@[expose] def intrinsicBall (ρ : X → X → ℝ) (x : X) (r : ℝ) : Set X := {y | ρ x y ≤ r}

lemma intrinsicBall_def (ρ : X → X → ℝ) (x : X) (r : ℝ) :
    intrinsicBall ρ x r = {y | ρ x y ≤ r} := rfl

@[simp, grind =] lemma mem_intrinsicBall {ρ : X → X → ℝ} {x y : X} {r : ℝ} :
    y ∈ intrinsicBall ρ x r ↔ ρ x y ≤ r := Iff.rfl

/-- Every vertex $x$ belongs to its closed intrinsic ball $B_\rho(x, r)$ of radius $r \ge 0$. -/
theorem self_mem_intrinsicBall {ρ : X → X → ℝ} (hρ : IsPseudometric ρ) (x : X) {r : ℝ}
    (hr : 0 ≤ r) : x ∈ intrinsicBall ρ x r := by rw [mem_intrinsicBall, hρ.self x]; exact hr

/-- Monotonicity of intrinsic closed balls in the radius. -/
theorem intrinsicBall_mono {ρ : X → X → ℝ} {x : X} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    intrinsicBall ρ x r₁ ⊆ intrinsicBall ρ x r₂ := fun _ hy ↦ le_trans hy h

/-- Triangle-inequality inclusion of intrinsic closed balls: if $\rho(x, y) + r_1 \le r_2$, then
$B_\rho(x, r_1) \subseteq B_\rho(y, r_2)$. -/
theorem intrinsicBall_subset_of_le {ρ : X → X → ℝ} (hρ : IsPseudometric ρ) {x y : X} {r₁ r₂ : ℝ}
    (h : ρ x y + r₁ ≤ r₂) : intrinsicBall ρ x r₁ ⊆ intrinsicBall ρ y r₂ := by
  intro z hz; rw [mem_intrinsicBall] at hz ⊢; linarith [hρ.triangle y x z, hρ.symm x y]

/-- The infimum distance $\rho(x, A) = \inf \{\rho(x, a) \mid a \in A\}$ from $x$ to $A$. -/
@[expose] noncomputable def infDistToSet (ρ : X → X → ℝ) (x : X) (A : Set X) : ℝ := sInf (ρ x '' A)

lemma infDistToSet_def (ρ : X → X → ℝ) (x : X) (A : Set X) :
    infDistToSet ρ x A = sInf (ρ x '' A) := rfl

/-- Nonnegativity of $\rho(x, A)$ for any pseudometric $\rho$ and any subset $A \subseteq X$. -/
theorem infDistToSet_nonneg {ρ : X → X → ℝ} (hρ : IsPseudometric ρ) (x : X) (A : Set X) :
    0 ≤ infDistToSet ρ x A := by
  rw [infDistToSet_def]
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  · refine le_csInf (hA.image (ρ x)) ?_; rintro _ ⟨a, _, rfl⟩; exact hρ.nonneg x a

/-- For any $a \in A$, the distance $\rho(x, A)$ is at most $\rho(x, a)$. -/
theorem infDistToSet_le_of_mem {ρ : X → X → ℝ} (hρ : IsPseudometric ρ) (x : X) {A : Set X}
    {a : X} (ha : a ∈ A) : infDistToSet ρ x A ≤ ρ x a :=
  csInf_le ⟨0, by rintro _ ⟨b, _, rfl⟩; exact hρ.nonneg x b⟩ ⟨a, ha, rfl⟩

/-- At any vertex $x \in A$, the distance $\rho(x, A)$ vanishes. -/
theorem infDistToSet_eq_zero_of_mem {ρ : X → X → ℝ} (hρ : IsPseudometric ρ) {x : X} {A : Set X}
    (hx : x ∈ A) : infDistToSet ρ x A = 0 :=
  le_antisymm (by simpa [hρ.self x] using infDistToSet_le_of_mem hρ x hx)
    (infDistToSet_nonneg hρ x A)

/-- Subtype-indexed infimum representation of `infDistToSet`. -/
theorem infDistToSet_eq_ciInf (ρ : X → X → ℝ) (x : X) (A : Set X) :
    infDistToSet ρ x A = ⨅ a : A, ρ x a := by rw [infDistToSet_def, sInf_image']

/-- **Lipschitz continuity of the set distance**: for a pseudometric $\rho$ and a nonempty subset
$A \subseteq X$, $|\rho(x, A) - \rho(y, A)| \le \rho(x, y)$ for all $x, y \in X$. -/
theorem abs_infDistToSet_sub_le {ρ : X → X → ℝ} (hρ : IsPseudometric ρ) {A : Set X}
    (hA : A.Nonempty) (x y : X) : |infDistToSet ρ x A - infDistToSet ρ y A| ≤ ρ x y := by
  have hbound : ∀ u v : X, infDistToSet ρ u A - ρ u v ≤ infDistToSet ρ v A := fun u v ↦ by
    change infDistToSet ρ u A - ρ u v ≤ sInf (ρ v '' A)
    refine le_csInf (hA.image (ρ v)) ?_
    rintro _ ⟨a, ha, rfl⟩; linarith [infDistToSet_le_of_mem hρ u ha, hρ.triangle u v a]
  exact abs_sub_le_iff.mpr ⟨by linarith [hbound x y], by linarith [hbound y x, hρ.symm x y]⟩

/-- The closed $R$-neighborhood $\mathcal{N}_\rho(A, R) = \{x \in X \mid \rho(x, A) \le R\}$. -/
@[expose] def intrinsicNeighborhood (ρ : X → X → ℝ) (A : Set X) (R : ℝ) : Set X :=
  {x | infDistToSet ρ x A ≤ R}

lemma intrinsicNeighborhood_def (ρ : X → X → ℝ) (A : Set X) (R : ℝ) :
    intrinsicNeighborhood ρ A R = {x | infDistToSet ρ x A ≤ R} := rfl

@[simp, grind =] lemma mem_intrinsicNeighborhood {ρ : X → X → ℝ} {A : Set X} {R : ℝ} {x : X} :
    x ∈ intrinsicNeighborhood ρ A R ↔ infDistToSet ρ x A ≤ R := Iff.rfl

/-- Every subset $A \subseteq X$ is contained in its closed $R$-neighborhood for $R \ge 0$. -/
theorem subset_intrinsicNeighborhood {ρ : X → X → ℝ} (hρ : IsPseudometric ρ) (A : Set X) {R : ℝ}
    (hR : 0 ≤ R) : A ⊆ intrinsicNeighborhood ρ A R :=
  fun _ hx ↦ (infDistToSet_eq_zero_of_mem hρ hx).trans_le hR

/-- The closed $R$-neighborhood of $\{x\}$ equals the closed intrinsic ball $B_\rho(x, R)$. -/
theorem intrinsicNeighborhood_singleton {ρ : X → X → ℝ} (hρ : IsPseudometric ρ) (x : X) (R : ℝ) :
    intrinsicNeighborhood ρ {x} R = intrinsicBall ρ x R := by
  ext y; simp [intrinsicNeighborhood_def, infDistToSet_def, hρ.symm y x]

/-- The extended-nonnegative-real diameter
$\mathrm{diam}(\rho) = \sup_{x, y \in X} \mathrm{ofReal}(\rho(x, y)) \in [0, \infty]$. -/
@[expose] noncomputable def intrinsicDiam (ρ : X → X → ℝ) : ℝ≥0∞ :=
  ⨆ (x : X) (y : X), ENNReal.ofReal (ρ x y)

lemma intrinsicDiam_def (ρ : X → X → ℝ) :
    intrinsicDiam ρ = ⨆ (x : X) (y : X), ENNReal.ofReal (ρ x y) := rfl

/-- Every pairwise distance $\rho(x, y)$ is bounded above in $\mathbb{R}_{\ge 0}^\infty$ by
`intrinsicDiam ρ`. -/
theorem ofReal_le_intrinsicDiam (ρ : X → X → ℝ) (x y : X) :
    ENNReal.ofReal (ρ x y) ≤ intrinsicDiam ρ :=
  le_iSup₂ (f := fun x y : X ↦ ENNReal.ofReal (ρ x y)) x y

/-- Any threshold $r \in \mathbb{R}$ with $\mathrm{ofReal}(r) < \mathrm{diam}(\rho)$ is strictly
exceeded by $\rho(x, y)$ for some pair of vertices $x, y \in X$. -/
theorem exists_gt_of_lt_intrinsicDiam {ρ : X → X → ℝ} {r : ℝ}
    (hlt : ENNReal.ofReal r < intrinsicDiam ρ) : ∃ x y : X, r < ρ x y := by
  rw [intrinsicDiam_def, lt_iSup_iff] at hlt
  obtain ⟨x, hx⟩ := hlt; rw [lt_iSup_iff] at hx; obtain ⟨y, hy⟩ := hx
  exact ⟨x, y, lt_of_not_ge fun hle ↦ (ENNReal.ofReal_le_ofReal hle).not_gt hy⟩

/-- For any connected simple graph $G$ and positive symmetric edge weight $w$, the induced walk
distance `G.weightedDist w` is a pseudometric on $X$. -/
theorem isPseudometric_weightedDist {G : SimpleGraph X} (hG : G.Connected) {w : X → X → ℝ}
    (hw : G.IsPosEdgeWeight w) : IsPseudometric (G.weightedDist w) :=
  isPseudometric_weightedDist_of_nonneg hG (fun _ _ h ↦ hw.nonneg h) hw.symm

/-- On a connected locally summable weighted graph $(X, b)$, a positive symmetric edge weight $w$
on `supportGraph b hb` satisfying $\sum_y b(x, y) w(x, y)^2 \le m(x)$ (with summable majorant)
induces an intrinsic walk pseudometric `(supportGraph b hb).weightedDist w`. -/
theorem isIntrinsicPseudometric_weightedDist {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hconn : (supportGraph b hb).Connected) {w : X → X → ℝ}
    (hw : (supportGraph b hb).IsPosEdgeWeight w)
    (hsum : ∀ x, Summable (fun y ↦ b x y * (w x y) ^ 2))
    (hle : ∀ x, ∑' y, b x y * (w x y) ^ 2 ≤ m x) :
    IsIntrinsicPseudometric b m ((supportGraph b hb).weightedDist w) := by
  refine ⟨isPseudometric_weightedDist hconn hw, fun x ↦ ?_⟩
  have hterm : ∀ y, b x y * ((supportGraph b hb).weightedDist w x y) ^ 2 ≤
      b x y * (w x y) ^ 2 := fun y ↦ by
    rcases eq_or_lt_of_le (hb.nonneg x y) with hb0 | hbpos
    · rw [← hb0, zero_mul, zero_mul]
    · have hadj : (supportGraph b hb).Adj x y := hbpos
      have hd0 := (supportGraph b hb).weightedDist_nonneg (fun _ _ h ↦ hw.nonneg h) x y
      have hdw := (supportGraph b hb).weightedDist_adj_le (fun _ _ h ↦ hw.nonneg h) hadj
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd0 hdw 2) hbpos.le
  have hs : Summable (fun y ↦ b x y * ((supportGraph b hb).weightedDist w x y) ^ 2) :=
    Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (hb.nonneg x y) (sq_nonneg _)) hterm (hsum x)
  exact ⟨hs, (hs.tsum_le_tsum hterm (hsum x)).trans (hle x)⟩

/-- Locally finite specialization of `isIntrinsicPseudometric_weightedDist`, where summability of
$y \mapsto b(x, y) w(x, y)^2$ is automatic. -/
theorem isIntrinsicPseudometric_weightedDist_of_locallyFinite {b : X → X → ℝ}
    (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b) {m : X → ℝ}
    (hconn : (supportGraph b hb).Connected) {w : X → X → ℝ}
    (hw : (supportGraph b hb).IsPosEdgeWeight w)
    (hle : ∀ x, ∑' y, b x y * (w x y) ^ 2 ≤ m x) :
    IsIntrinsicPseudometric b m ((supportGraph b hb).weightedDist w) := by
  refine isIntrinsicPseudometric_weightedDist hb hconn hw (fun x ↦ ?_) hle
  refine summable_of_ne_finset_zero (s := (hfin x).toFinset) fun y hy ↦ ?_
  have hb0 : b x y = 0 := by by_contra hne; exact hy ((hfin x).mem_toFinset.mpr hne)
  rw [hb0, zero_mul]

/-- The combinatorial walk distance ($w \equiv 1$) on a connected locally summable graph is an
intrinsic pseudometric for the normalizing vertex measure $m = \deg_b$. -/
theorem isIntrinsicPseudometric_weightedDist_one {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hconn : (supportGraph b hb).Connected) :
    IsIntrinsicPseudometric b (weightedDegree b)
      ((supportGraph b hb).weightedDist (fun _ _ ↦ 1)) :=
  isIntrinsicPseudometric_weightedDist hb hconn
    ((supportGraph b hb).isPosEdgeWeight_const zero_lt_one)
    (fun x ↦ by simpa using hb.summable x) (fun x ↦ by simp [weightedDegree_def])

private lemma weightedDist_one_eq_one_of_adj {G : SimpleGraph X} {x y : X} (hadj : G.Adj x y) :
    G.weightedDist (fun _ _ ↦ 1) x y = 1 := by
  refine le_antisymm (G.weightedDist_adj_le (fun _ _ _ ↦ zero_le_one) hadj) ?_
  rw [SimpleGraph.weightedDist_def]; refine le_csInf ⟨1, hadj.toWalk, by simp⟩ ?_
  rintro _ ⟨p, rfl⟩
  cases p with
  | nil => exact False.elim (hadj.ne rfl)
  | cons h q =>
    rw [SimpleGraph.Walk.weight_cons]
    linarith [SimpleGraph.Walk.weight_nonneg (w := fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ zero_le_one) q]

/-- The combinatorial walk distance always has finite jump size (bounded above by $1$). -/
theorem hasFiniteJumpSize_weightedDist_one {b : X → X → ℝ} (hb : IsGraphWeight b) :
    HasFiniteJumpSize b ((supportGraph b hb).weightedDist (fun _ _ ↦ 1)) := by
  refine ⟨1, ?_⟩
  rintro r ⟨x, y, hxy, rfl⟩
  exact (supportGraph b hb).weightedDist_adj_le (fun _ _ _ ↦ zero_le_one) hxy

/-- The jump size of the combinatorial walk distance is at most $1$. -/
theorem jumpSize_weightedDist_one_le_one {b : X → X → ℝ} (hb : IsGraphWeight b) :
    jumpSize b ((supportGraph b hb).weightedDist (fun _ _ ↦ 1)) ≤ 1 := by
  rw [jumpSize_le_iff (hasFiniteJumpSize_weightedDist_one hb) zero_le_one]
  exact fun x y hxy ↦ (supportGraph b hb).weightedDist_adj_le (fun _ _ _ ↦ zero_le_one) hxy

/-- Whenever $(X, b)$ has at least one edge $b(x, y) > 0$, the combinatorial walk distance has
jump size equal to $1$. -/
theorem jumpSize_weightedDist_one_eq_one {b : X → X → ℝ} (hb : IsGraphWeight b)
    (hedge : ∃ x y, 0 < b x y) :
    jumpSize b ((supportGraph b hb).weightedDist (fun _ _ ↦ 1)) = 1 := by
  obtain ⟨x, y, hxy⟩ := hedge
  refine le_antisymm (jumpSize_weightedDist_one_le_one hb) ?_
  have h1 := weightedDist_one_eq_one_of_adj (G := supportGraph b hb) hxy
  linarith [le_jumpSize_of_pos_weight (hasFiniteJumpSize_weightedDist_one hb) hxy]

/-- The canonical degree-path edge weight
$w_{b, m}(x, y) = \bigl(\max(\deg_{b, m}(x), \deg_{b, m}(y))\bigr)^{-1/2}$ inducing an intrinsic
walk metric on arbitrary connected weighted graphs with positive vertex measure. -/
@[expose] noncomputable def degreePathWeight (b : X → X → ℝ) (m : X → ℝ) (x y : X) : ℝ :=
  (max (normWeightedDegree b m x) (normWeightedDegree b m y)) ^ (-(1 / 2 : ℝ))

lemma degreePathWeight_def (b : X → X → ℝ) (m : X → ℝ) :
    degreePathWeight b m = fun x y ↦
      (max (normWeightedDegree b m x) (normWeightedDegree b m y)) ^ (-(1 / 2 : ℝ)) := rfl

@[simp, grind =] lemma degreePathWeight_apply (b : X → X → ℝ) (m : X → ℝ) (x y : X) :
    degreePathWeight b m x y =
      (max (normWeightedDegree b m x) (normWeightedDegree b m y)) ^ (-(1 / 2 : ℝ)) := rfl

lemma degreePathWeight_symm (b : X → X → ℝ) (m : X → ℝ) (x y : X) :
    degreePathWeight b m x y = degreePathWeight b m y x := by
  rw [degreePathWeight_apply, degreePathWeight_apply, max_comm]

theorem degreePathWeight_nonneg {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : ∀ x, 0 ≤ m x) (x y : X) : 0 ≤ degreePathWeight b m x y :=
  Real.rpow_nonneg (le_trans (normWeightedDegree_nonneg hb hm x) (le_max_left _ _)) _

/-- Under a positive vertex measure $m$, `degreePathWeight b m` is a strictly positive symmetric
edge weight on `supportGraph b hb`. -/
theorem isPosEdgeWeight_degreePathWeight {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : IsVertexMeasure m) :
    (supportGraph b hb).IsPosEdgeWeight (degreePathWeight b m) := by
  refine ⟨fun x y hxy ↦ ?_, degreePathWeight_symm b m⟩
  have hdeg : 0 < weightedDegree b x :=
    lt_of_lt_of_le hxy (hb.summable x |>.le_tsum y fun z _ ↦ hb.nonneg x z)
  exact Real.rpow_pos_of_pos (lt_of_lt_of_le (div_pos hdeg (hm.pos x)) (le_max_left _ _)) _

/-- On any connected locally summable weighted graph $(X, b)$ with positive vertex measure $m$,
the walk metric induced by `degreePathWeight b m` is an intrinsic pseudometric for $(b, m)$. -/
theorem isIntrinsicPseudometric_degreePathWeight {b : X → X → ℝ} (hb : IsGraphWeight b)
    {m : X → ℝ} (hm : IsVertexMeasure m) (hconn : (supportGraph b hb).Connected) :
    IsIntrinsicPseudometric b m ((supportGraph b hb).weightedDist (degreePathWeight b m)) := by
  have hdom : ∀ x, (∀ y, b x y * (degreePathWeight b m x y) ^ 2 ≤
      b x y * (m x / weightedDegree b x)) ∧
      ∑' y, b x y * (m x / weightedDegree b x) ≤ m x := fun x ↦ by
    rcases eq_or_lt_of_le (weightedDegree_nonneg hb x) with hd0 | hdpos
    · refine ⟨fun y ↦ ?_, by simp [← hd0, hm.nonneg x]⟩
      have hby : b x y = 0 := le_antisymm
        ((hb.summable x |>.le_tsum y fun z _ ↦ hb.nonneg x z).trans hd0.symm.le) (hb.nonneg x y)
      rw [hby, zero_mul, zero_mul]
    · refine ⟨fun y ↦ ?_, ?_⟩
      · have hnx : 0 < normWeightedDegree b m x := div_pos hdpos (hm.pos x)
        set M := max (normWeightedDegree b m x) (normWeightedDegree b m y)
        have hM : 0 < M := lt_of_lt_of_le hnx (le_max_left _ _)
        have hsq : (degreePathWeight b m x y) ^ 2 = M⁻¹ := by
          calc (M ^ (-(1 / 2 : ℝ))) ^ 2 = M ^ (-(1 / 2 : ℝ)) * M ^ (-(1 / 2 : ℝ)) := sq _
            _ = M ^ (-(1 / 2 : ℝ) + -(1 / 2 : ℝ)) := (Real.rpow_add hM _ _).symm
            _ = M ^ (-1 : ℝ) := by norm_num
            _ = M⁻¹ := Real.rpow_neg_one M
        have hinv : M⁻¹ ≤ m x / weightedDegree b x :=
          (inv_anti₀ hnx (le_max_left _ _)).trans_eq (inv_div _ _)
        rw [hsq]; exact mul_le_mul_of_nonneg_left hinv (hb.nonneg x y)
      · rw [tsum_mul_right, ← weightedDegree_def, mul_div_cancel₀ _ hdpos.ne']
  refine isIntrinsicPseudometric_weightedDist hb hconn (isPosEdgeWeight_degreePathWeight hb hm)
    (fun x ↦ Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (hb.nonneg x y) (sq_nonneg _))
      (hdom x).1 ((hb.summable x).mul_right _))
    (fun x ↦ ?_)
  have hs : Summable (fun y ↦ b x y * (degreePathWeight b m x y) ^ 2) :=
    Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (hb.nonneg x y) (sq_nonneg _))
      (hdom x).1 ((hb.summable x).mul_right _)
  exact (hs.tsum_le_tsum (hdom x).1 ((hb.summable x).mul_right _)).trans (hdom x).2

/-! ### Locally Finite `SimpleGraph` Bridges -/

section SimpleGraphBridges

/-- Edge weight $b_G(x, y) = \mathbf{1}_{G.\mathrm{Adj}\ x\ y}\, b(x, y)$ obtained by restricting a
weight function $b : X \to X \to \mathbb{R}$ to the edges of a `SimpleGraph` $G$. -/
@[expose] noncomputable def simpleGraphEdgeWeight (G : SimpleGraph X)
    (b : X → X → ℝ) (x y : X) : ℝ := by
  classical exact if G.Adj x y then b x y else 0

lemma simpleGraphEdgeWeight_def (G : SimpleGraph X) (b : X → X → ℝ) :
    simpleGraphEdgeWeight G b = fun x y ↦ by
      classical exact if G.Adj x y then b x y else 0 := rfl

lemma simpleGraphEdgeWeight_apply (G : SimpleGraph X) (b : X → X → ℝ) (x y : X) :
    simpleGraphEdgeWeight G b x y = by
      classical exact if G.Adj x y then b x y else 0 := rfl

lemma simpleGraphEdgeWeight_eq_ite (G : SimpleGraph X) [DecidableRel G.Adj]
    (b : X → X → ℝ) (x y : X) :
    simpleGraphEdgeWeight G b x y = if G.Adj x y then b x y else 0 := by
  classical rw [simpleGraphEdgeWeight_apply]; split_ifs <;> rfl

@[simp, grind =] lemma simpleGraphEdgeWeight_of_adj {G : SimpleGraph X} {b : X → X → ℝ}
    {x y : X} (h : G.Adj x y) : simpleGraphEdgeWeight G b x y = b x y := by
  classical simp [simpleGraphEdgeWeight_eq_ite, h]

@[simp, grind =] lemma simpleGraphEdgeWeight_of_not_adj {G : SimpleGraph X} {b : X → X → ℝ}
    {x y : X} (h : ¬ G.Adj x y) : simpleGraphEdgeWeight G b x y = 0 := by
  classical simp [simpleGraphEdgeWeight_eq_ite, h]

theorem tsum_simpleGraphEdgeWeight_mul_eq_sum (G : SimpleGraph X) [G.LocallyFinite]
    (b : X → X → ℝ) (f : X → ℝ) (x : X) :
    (∑' y, simpleGraphEdgeWeight G b x y * f y) = ∑ y ∈ G.neighborFinset x, b x y * f y := by
  rw [tsum_eq_sum (s := G.neighborFinset x)]
  · exact Finset.sum_congr rfl fun y hy ↦ by
      rw [simpleGraphEdgeWeight_of_adj ((G.mem_neighborFinset x y).mp hy)]
  · intro y hy
    rw [simpleGraphEdgeWeight_of_not_adj (fun h ↦ hy ((G.mem_neighborFinset x y).mpr h)), zero_mul]

theorem summable_simpleGraphEdgeWeight_mul (G : SimpleGraph X) [G.LocallyFinite]
    (b : X → X → ℝ) (f : X → ℝ) (x : X) :
    Summable (fun y ↦ simpleGraphEdgeWeight G b x y * f y) := by
  refine summable_of_ne_finset_zero (s := G.neighborFinset x) fun y hy ↦ ?_
  rw [simpleGraphEdgeWeight_of_not_adj (fun h ↦ hy ((G.mem_neighborFinset x y).mpr h)), zero_mul]

theorem isGraphWeight_simpleGraphEdgeWeight {G : SimpleGraph X} [G.LocallyFinite]
    {b : X → X → ℝ} (hb_nonneg : ∀ ⦃x y⦄, G.Adj x y → 0 ≤ b x y)
    (hb_symm : ∀ ⦃x y⦄, G.Adj x y → b x y = b y x) :
    IsGraphWeight (simpleGraphEdgeWeight G b) := by
  classical
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · by_cases h : G.Adj x y
    · rw [simpleGraphEdgeWeight_of_adj h]; exact hb_nonneg h
    · rw [simpleGraphEdgeWeight_of_not_adj h]
  · by_cases h : G.Adj x y
    · rw [simpleGraphEdgeWeight_of_adj h, simpleGraphEdgeWeight_of_adj h.symm]; exact hb_symm h
    · rw [simpleGraphEdgeWeight_of_not_adj h,
        simpleGraphEdgeWeight_of_not_adj (fun h' ↦ h h'.symm)]
  · rw [simpleGraphEdgeWeight_of_not_adj (G.loopless.irrefl x)]
  · exact (summable_simpleGraphEdgeWeight_mul G b (fun _ ↦ 1) x).congr fun y ↦ mul_one _

theorem normWeightedDegree_simpleGraphEdgeWeight (G : SimpleGraph X) [G.LocallyFinite]
    (b : X → X → ℝ) (m : X → ℝ) (x : X) :
    normWeightedDegree (simpleGraphEdgeWeight G b) m x =
      (1 / m x) * ∑ y ∈ G.neighborFinset x, b x y := by
  rw [normWeightedDegree_apply, weightedDegree_def]
  have hsum : (∑' y, simpleGraphEdgeWeight G b x y) = ∑ y ∈ G.neighborFinset x, b x y := by
    have h := tsum_simpleGraphEdgeWeight_mul_eq_sum G b (fun _ ↦ 1) x
    simpa only [mul_one] using h
  rw [hsum, one_div, div_eq_inv_mul]

theorem pointwiseGradSq_simpleGraphEdgeWeight (G : SimpleGraph X) [G.LocallyFinite]
    (b : X → X → ℝ) (m : X → ℝ) (f : X → ℝ) (x : X) :
    pointwiseGradSq (simpleGraphEdgeWeight G b) m f x =
      (m x)⁻¹ * ∑ y ∈ G.neighborFinset x, b x y * (f x - f y) ^ 2 := by
  rw [pointwiseGradSq_apply, tsum_simpleGraphEdgeWeight_mul_eq_sum]

/-- Equivalence between the `WeightedGraph.IsIntrinsicPseudometric` condition for the restricted
weight `simpleGraphEdgeWeight G b` and the finite neighbor-sum inequality on a locally finite
`SimpleGraph` $G$. -/
theorem isIntrinsicPseudometric_simpleGraphEdgeWeight_iff (G : SimpleGraph X) [G.LocallyFinite]
    (b : X → X → ℝ) (m : X → ℝ) (ρ : X → X → ℝ) :
    IsIntrinsicPseudometric (simpleGraphEdgeWeight G b) m ρ ↔
      IsPseudometric ρ ∧ ∀ x : X, ∑ y ∈ G.neighborFinset x, b x y * (ρ x y) ^ 2 ≤ m x := by
  constructor
  · intro hρ
    refine ⟨hρ.isPseudometric, fun x ↦ ?_⟩
    have hsum := hρ.sum_le x
    rwa [tsum_simpleGraphEdgeWeight_mul_eq_sum] at hsum
  · rintro ⟨hρ, hsum⟩
    refine ⟨hρ, fun x ↦ ⟨summable_simpleGraphEdgeWeight_mul G b (fun y ↦ (ρ x y) ^ 2) x, ?_⟩⟩
    rw [tsum_simpleGraphEdgeWeight_mul_eq_sum]
    exact hsum x

/-- On a connected locally finite `SimpleGraph` $G$, the combinatorial graph distance `G.dist`
is an intrinsic pseudometric for `(simpleGraphEdgeWeight G b, m)` whenever
$\sum_{y \in N(x)} b(x, y) \le m(x)$ at every vertex $x$. -/
theorem isIntrinsicPseudometric_simpleGraphEdgeWeight_combDist {G : SimpleGraph X}
    [G.LocallyFinite] (hG : G.Connected) {b : X → X → ℝ} {m : X → ℝ}
    (hm : ∀ x : X, ∑ y ∈ G.neighborFinset x, b x y ≤ m x) :
    IsIntrinsicPseudometric (simpleGraphEdgeWeight G b) m (fun x y ↦ (G.dist x y : ℝ)) := by
  rw [isIntrinsicPseudometric_simpleGraphEdgeWeight_iff]
  refine ⟨isPseudometric_combDist hG, fun x ↦ ?_⟩
  have hsum : (∑ y ∈ G.neighborFinset x, b x y * (G.dist x y : ℝ) ^ 2) =
      ∑ y ∈ G.neighborFinset x, b x y :=
    Finset.sum_congr rfl fun y hy ↦ by
      simp [G.dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset x y).mp hy)]
  rw [hsum]; exact hm x

end SimpleGraphBridges

end IntrinsicMetrics

/-! ### Lipschitz Distance-Cutoff Function and Concrete Half-Line Benchmarks -/

section CutoffAndWitnesses

variable {X : Type*}

/-- The intrinsic Lipschitz distance-cutoff function
$\eta_{A, R}(x) = \max\bigl(1 - \rho(x, A) / R,\, 0\bigr)$ for a subset $A \subseteq X$ and scale
$R \in \mathbb{R}$. -/
@[expose] noncomputable def intrinsicCutoff (ρ : X → X → ℝ) (A : Set X) (R : ℝ) (x : X) : ℝ :=
  max (1 - infDistToSet ρ x A / R) 0

lemma intrinsicCutoff_def (ρ : X → X → ℝ) (A : Set X) (R : ℝ) :
    intrinsicCutoff ρ A R = fun x ↦ max (1 - infDistToSet ρ x A / R) 0 := rfl

lemma intrinsicCutoff_apply (ρ : X → X → ℝ) (A : Set X) (R : ℝ) (x : X) :
    intrinsicCutoff ρ A R x = max (1 - infDistToSet ρ x A / R) 0 := rfl

/-- Nonnegativity of `intrinsicCutoff`. -/
theorem intrinsicCutoff_nonneg (ρ : X → X → ℝ) (A : Set X) (R : ℝ) (x : X) :
    0 ≤ intrinsicCutoff ρ A R x := le_max_right _ 0

/-- For a pseudometric $\rho$ and $R \ge 0$, `intrinsicCutoff ρ A R x` is bounded above by $1$. -/
theorem intrinsicCutoff_le_one {ρ : X → X → ℝ} (hρ : IsPseudometric ρ) (A : Set X) {R : ℝ}
    (hR : 0 ≤ R) (x : X) : intrinsicCutoff ρ A R x ≤ 1 := by
  rw [intrinsicCutoff_apply]
  exact max_le (by linarith [div_nonneg (infDistToSet_nonneg hρ x A) hR]) zero_le_one

/-- Range bounds $0 \le \eta_{A, R}(x) \le 1$ for `intrinsicCutoff` ($R \ge 0$). -/
theorem intrinsicCutoff_bounds {ρ : X → X → ℝ} (hρ : IsPseudometric ρ) (A : Set X) {R : ℝ}
    (hR : 0 ≤ R) (x : X) : 0 ≤ intrinsicCutoff ρ A R x ∧ intrinsicCutoff ρ A R x ≤ 1 :=
  ⟨intrinsicCutoff_nonneg ρ A R x, intrinsicCutoff_le_one hρ A hR x⟩

/-- On the target set $A$, `intrinsicCutoff ρ A R` takes the constant value $1$. -/
theorem intrinsicCutoff_eq_one_of_mem {ρ : X → X → ℝ} (hρ : IsPseudometric ρ) {A : Set X}
    (R : ℝ) {x : X} (hx : x ∈ A) : intrinsicCutoff ρ A R x = 1 := by
  rw [intrinsicCutoff_apply, infDistToSet_eq_zero_of_mem hρ hx, zero_div, sub_zero,
    max_eq_left zero_le_one]

/-- Pointwise lower bound $\mathbf{1}_A(x) \le \eta_{A, R}(x)$ for any pseudometric $\rho$. -/
theorem indicator_le_intrinsicCutoff {ρ : X → X → ℝ} (hρ : IsPseudometric ρ) (A : Set X)
    (R : ℝ) (x : X) : Set.indicator A (1 : X → ℝ) x ≤ intrinsicCutoff ρ A R x := by
  by_cases hx : x ∈ A
  · simp [hx, intrinsicCutoff_eq_one_of_mem hρ R hx]
  · simp [hx, intrinsicCutoff_nonneg ρ A R x]

/-- Outside the closed $R$-neighborhood $\mathcal{N}_\rho(A, R)$ ($R > 0$), `intrinsicCutoff`
vanishes. -/
theorem intrinsicCutoff_eq_zero_of_notMem_intrinsicNeighborhood {ρ : X → X → ℝ} {A : Set X}
    {R : ℝ} (hR : 0 < R) {x : X} (hx : x ∉ intrinsicNeighborhood ρ A R) :
    intrinsicCutoff ρ A R x = 0 := by
  rw [mem_intrinsicNeighborhood, not_le] at hx
  rw [intrinsicCutoff_apply, max_eq_right_iff]
  linarith [(one_lt_div hR).mpr hx]

/-- Support inclusion for `intrinsicCutoff` when $R > 0$: if $\eta_{A, R}(x) \ne 0$, then
$x \in \mathcal{N}_\rho(A, R)$. -/
theorem mem_intrinsicNeighborhood_of_intrinsicCutoff_ne_zero {ρ : X → X → ℝ} {A : Set X} {R : ℝ}
    (hR : 0 < R) {x : X} (hx : intrinsicCutoff ρ A R x ≠ 0) :
    x ∈ intrinsicNeighborhood ρ A R := by
  by_contra hnot; exact hx (intrinsicCutoff_eq_zero_of_notMem_intrinsicNeighborhood hR hnot)

/-- Pointwise upper bound $\eta_{A, R}(x) \le \mathbf{1}_{\mathcal{N}_\rho(A, R)}(x)$
for $R > 0$. -/
theorem intrinsicCutoff_le_indicator_intrinsicNeighborhood {ρ : X → X → ℝ} (hρ : IsPseudometric ρ)
    (A : Set X) {R : ℝ} (hR : 0 < R) (x : X) :
    intrinsicCutoff ρ A R x ≤ Set.indicator (intrinsicNeighborhood ρ A R) (1 : X → ℝ) x := by
  by_cases hx : x ∈ intrinsicNeighborhood ρ A R
  · simp [hx, intrinsicCutoff_le_one hρ A hR.le x]
  · simp [hx, intrinsicCutoff_eq_zero_of_notMem_intrinsicNeighborhood hR hx]

private lemma abs_max_zero_sub_max_zero_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · rw [max_eq_right ha, max_eq_right hb, sub_self, abs_zero]; exact abs_nonneg _
  · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb,
      abs_of_nonpos (by linarith)]; linarith
  · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha,
      abs_of_nonneg (by linarith)]; linarith
  · rw [max_eq_left ha, max_eq_left hb]

/-- **Lipschitz estimate for `intrinsicCutoff`**: for a pseudometric $\rho$, nonempty $A$, and
$R > 0$, $|\eta_{A, R}(x) - \eta_{A, R}(y)| \le \rho(x, y) / R$. -/
theorem abs_intrinsicCutoff_sub_le {ρ : X → X → ℝ} (hρ : IsPseudometric ρ) {A : Set X}
    (hA : A.Nonempty) {R : ℝ} (hR : 0 < R) (x y : X) :
    |intrinsicCutoff ρ A R x - intrinsicCutoff ρ A R y| ≤ ρ x y / R := by
  calc |intrinsicCutoff ρ A R x - intrinsicCutoff ρ A R y|
      ≤ |(1 - infDistToSet ρ x A / R) - (1 - infDistToSet ρ y A / R)| :=
        abs_max_zero_sub_max_zero_le _ _
    _ = |(infDistToSet ρ y A - infDistToSet ρ x A) / R| := by congr 1; ring
    _ = |infDistToSet ρ x A - infDistToSet ρ y A| / R := by
        rw [abs_div, abs_sub_comm, abs_of_pos hR]
    _ ≤ ρ x y / R := div_le_div_of_nonneg_right (abs_infDistToSet_sub_le hρ hA x y) hR.le

/-- **Squared-gradient energy bound for `intrinsicCutoff`**: if $\rho$ is an intrinsic
pseudometric for $(b, m)$, $A \subseteq X$ is nonempty, and $R > 0$, then
$|\nabla_{b, m} \eta_{A, R}|^2(x) \le 1 / R^2$ at every vertex $x \in X$. -/
theorem pointwiseGradSq_intrinsicCutoff_le {b : X → X → ℝ} (hb : IsGraphWeight b) {m : X → ℝ}
    (hm : IsVertexMeasure m) {ρ : X → X → ℝ} (hρ : IsIntrinsicPseudometric b m ρ) {A : Set X}
    (hA : A.Nonempty) {R : ℝ} (hR : 0 < R) (x : X) :
    pointwiseGradSq b m (intrinsicCutoff ρ A R) x ≤ 1 / R ^ 2 := by
  have h := pointwiseGradSq_le_of_lipschitz hρ (hm.pos x) (hb.nonneg x) (L := 1 / R)
    (fun y _ ↦ by
      simpa [one_div, inv_mul_eq_div] using abs_intrinsicCutoff_sub_le hρ.isPseudometric hA hR x y)
  exact h.trans_eq (by ring)

private lemma isPseudometric_scale_nat_abs {c : ℝ} (hc : 0 ≤ c) :
    IsPseudometric (fun k l : ℕ ↦ c * |(k : ℝ) - (l : ℝ)|) := by
  refine ⟨fun k l ↦ mul_nonneg hc (abs_nonneg _), fun k ↦ by simp,
    fun k l ↦ by dsimp only; rw [abs_sub_comm], fun k l n ↦ ?_⟩
  rw [← mul_add]; exact mul_le_mul_of_nonneg_left (abs_sub_le (k : ℝ) (l : ℝ) (n : ℝ)) hc

private lemma tsum_simpleGraphWeight_natRayGraph_mul_sq (c : ℝ) (k : ℕ) :
    (∑' l : ℕ, simpleGraphWeight SimpleGraph.natRayGraph k l *
        (c * |(k : ℝ) - (l : ℝ)|) ^ 2) = if k = 0 then c ^ 2 else 2 * c ^ 2 := by
  rw [tsum_eq_sum (s := SimpleGraph.natRayGraph.neighborFinset k)]
  · cases k with
    | zero =>
      simp only [↓reduceIte, SimpleGraph.natRayGraph_neighborFinset_zero, Finset.sum_singleton]
      rw [simpleGraphWeight_of_adj (Or.inl rfl)]; norm_num
    | succ n =>
      have hne : n ≠ n + 2 := by omega
      simp only [Nat.succ_ne_zero n, ↓reduceIte, SimpleGraph.natRayGraph_neighborFinset_succ,
        Finset.sum_pair hne]
      rw [simpleGraphWeight_of_adj (Or.inr rfl), simpleGraphWeight_of_adj (Or.inl rfl)]
      push_cast
      have h1 : |(n : ℝ) + 1 - (n : ℝ)| = 1 := by
        rw [show (n : ℝ) + 1 - (n : ℝ) = 1 by ring]; norm_num
      have h2 : |(n : ℝ) + 1 - ((n : ℝ) + 2)| = 1 := by
        rw [show (n : ℝ) + 1 - ((n : ℝ) + 2) = -1 by ring]; norm_num
      rw [h1, h2]; ring
  · intro l hl
    have hnadj : ¬ SimpleGraph.natRayGraph.Adj k l :=
      fun h ↦ hl ((SimpleGraph.natRayGraph.mem_neighborFinset k l).mpr h)
    rw [simpleGraphWeight_of_not_adj hnadj, zero_mul]

/-- Positive half-line benchmark: on $\mathbb{N}$ with nearest-neighbor unit graph weight and
constant vertex measure $m \equiv 2$, the Euclidean metric $\rho(k, \ell) = |k - \ell|$ is an
intrinsic pseudometric. -/
theorem isIntrinsicPseudometric_natRayGraph_abs :
    IsIntrinsicPseudometric (simpleGraphWeight SimpleGraph.natRayGraph) (fun _ ↦ 2)
      (fun k l : ℕ ↦ |(k : ℝ) - (l : ℝ)|) := by
  refine ⟨by simpa using isPseudometric_scale_nat_abs zero_le_one, fun k ↦ ⟨?_, ?_⟩⟩
  · refine summable_of_ne_finset_zero (s := SimpleGraph.natRayGraph.neighborFinset k)
      fun l hl ↦ ?_
    rw [simpleGraphWeight_of_not_adj
      (fun h ↦ hl ((SimpleGraph.natRayGraph.mem_neighborFinset k l).mpr h)), zero_mul]
  · have h := tsum_simpleGraphWeight_natRayGraph_mul_sq 1 k
    simp only [one_mul, one_pow, mul_one] at h; rw [h]; split_ifs <;> norm_num

/-- On the nearest-neighbor half-line $\mathbb{N}$, the Euclidean metric $|k - \ell|$ has jump
size equal to $1$. -/
theorem jumpSize_natRayGraph_abs_eq_one :
    jumpSize (simpleGraphWeight SimpleGraph.natRayGraph)
      (fun k l : ℕ ↦ |(k : ℝ) - (l : ℝ)|) = 1 := by
  have hedge : ∀ k l : ℕ, 0 < simpleGraphWeight SimpleGraph.natRayGraph k l →
      |(k : ℝ) - (l : ℝ)| = 1 := by
    intro k l hpos
    have hadj : SimpleGraph.natRayGraph.Adj k l := by
      by_contra hnadj; rw [simpleGraphWeight_of_not_adj hnadj] at hpos; exact lt_irrefl 0 hpos
    rcases SimpleGraph.natRayGraph_adj k l |>.mp hadj with rfl | rfl
    · push_cast; rw [show (k : ℝ) - ((k : ℝ) + 1) = -1 by ring]; norm_num
    · push_cast; rw [show (l : ℝ) + 1 - (l : ℝ) = 1 by ring]; norm_num
  have hfin : HasFiniteJumpSize (simpleGraphWeight SimpleGraph.natRayGraph)
      (fun k l : ℕ ↦ |(k : ℝ) - (l : ℝ)|) :=
    ⟨1, by rintro r ⟨k, l, hkl, rfl⟩; linarith [hedge k l hkl]⟩
  have hle : jumpSize (simpleGraphWeight SimpleGraph.natRayGraph)
      (fun k l : ℕ ↦ |(k : ℝ) - (l : ℝ)|) ≤ 1 := by
    rw [jumpSize_le_iff hfin zero_le_one]; exact fun k l hkl ↦ (hedge k l hkl).le
  have h01 : 0 < simpleGraphWeight SimpleGraph.natRayGraph 0 1 := by
    rw [simpleGraphWeight_of_adj (Or.inl rfl)]; exact zero_lt_one
  have hge := le_jumpSize_of_pos_weight hfin h01
  norm_num at hge; exact le_antisymm hle hge

/-- Negative half-line benchmark: scaling the Euclidean metric on $\mathbb{N}$ by a factor of $2$
yields a genuine pseudometric that fails to be intrinsic for $m \equiv 2$. -/
theorem not_isIntrinsicPseudometric_natRayGraph_two_mul_abs :
    IsPseudometric (fun k l : ℕ ↦ 2 * |(k : ℝ) - (l : ℝ)|) ∧
      ¬ IsIntrinsicPseudometric (simpleGraphWeight SimpleGraph.natRayGraph) (fun _ ↦ 2)
          (fun k l : ℕ ↦ 2 * |(k : ℝ) - (l : ℝ)|) := by
  refine ⟨isPseudometric_scale_nat_abs (by norm_num), fun hintr ↦ ?_⟩
  have h1 := hintr.sum_le 1
  rw [tsum_simpleGraphWeight_natRayGraph_mul_sq 2 1] at h1; norm_num at h1

/-- Negative jump-size benchmark: there exists a locally summable graph weight on $\mathbb{N}$
(an infinite star with geometric weights $2^{-n}$) for which the Euclidean metric $|k - \ell|$
does not have finite jump size. -/
theorem exists_not_hasFiniteJumpSize_nat :
    ∃ b : ℕ → ℕ → ℝ, IsGraphWeight b ∧
      ¬ HasFiniteJumpSize b (fun k l : ℕ ↦ |(k : ℝ) - (l : ℝ)|) := by
  let b : ℕ → ℕ → ℝ := fun k l ↦
    if k = 0 ∧ 0 < l then (1 / 2 : ℝ) ^ l else if l = 0 ∧ 0 < k then (1 / 2 : ℝ) ^ k else 0
  have hb : IsGraphWeight b := by
    refine ⟨fun k l ↦ by dsimp only [b]; split_ifs <;> positivity, fun k l ↦ ?_,
      fun k ↦ ?_, fun k ↦ ?_⟩
    · dsimp only [b]
      by_cases h1 : k = 0 ∧ 0 < l
      · simp [h1]
      · by_cases h2 : l = 0 ∧ 0 < k <;> simp [h1, h2]
    · have hnot : ¬ (k = 0 ∧ 0 < k) := by omega
      dsimp only [b]; simp [hnot]
    · by_cases hk : k = 0
      · subst hk
        refine Summable.of_nonneg_of_le (fun l ↦ by dsimp only [b]; split_ifs <;> positivity)
          (fun l ↦ ?_) summable_geometric_two
        dsimp only [b]
        split_ifs with h1 h2
        · exact le_rfl
        · omega
        · positivity
      · refine summable_of_ne_finset_zero (s := {0}) fun l hl ↦ ?_
        have hl0 : l ≠ 0 := Finset.notMem_singleton.mp hl; dsimp only [b]; simp [hk, hl0]
  refine ⟨b, hb, ?_⟩
  rintro ⟨M, hM⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max M 1)
  have hn_pos : 0 < n := by
    exact_mod_cast lt_trans zero_lt_one (lt_of_le_of_lt (le_max_right M 1) hn)
  have hb0n : 0 < b 0 n := by
    have hval : b 0 n = (1 / 2 : ℝ) ^ n := by dsimp only [b]; simp [hn_pos]
    rw [hval]; positivity
  have hle : |((0 : ℕ) : ℝ) - (n : ℝ)| ≤ M := hM ⟨0, n, hb0n, rfl⟩
  push_cast at hle; rw [zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)] at hle
  linarith [le_max_left M 1]

end CutoffAndWitnesses

end WeightedGraph
