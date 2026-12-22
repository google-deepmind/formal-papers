module

public import PaperLib.Probability.ContactProcessPhaseTransition.RegularTree
public import PaperLib.Probability.TreeHeatKernel.HeatSemigroup
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space

import PaperLib.Combinatorics.SimpleGraph.TreeBoundary
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Operator.ApproximatePointSpectrum

/-!
# Kesten's Spectral Theorem and Generalized Laplacians on Regular Trees

This module develops the $\ell^2$ spectral theory of adjacency operators, unnormalized
combinatorial Laplacians, and two-parameter generalized Laplacians on locally finite simple graphs
and $(q + 1)$-regular trees ($q \ge 1$):

1. **Pointwise graph operators**: `SimpleGraph.adjOp` ($A_G$), `SimpleGraph.combLaplacian`
   ($\Delta_G = \deg_G \cdot I - A_G$), and `SimpleGraph.genCombLaplacian`
   ($\Delta_G^{a,b} = b \Delta_G - a I$) on locally finite simple graphs, with
   $\mathbb{R}$-linearity, constant-mode formulas, isomorphism equivariance, and scaling bridges to
   `SimpleGraph.graphMeanOp` and `SimpleGraph.graphLaplacian` on $d$-regular graphs.
2. **Bounded self-adjoint realizations on $\ell^2(V, \mathbb{R})$**: `SimpleGraph.adjOpCLM`,
   `SimpleGraph.combLaplacianCLM`, and `SimpleGraph.genCombLaplacianCLM` on
   `lp (fun _ : V ↦ ℝ) 2` for $d$-regular graphs, with coordinatewise evaluation and
   inner-product symmetry.
3. **Kesten's spectral theorem on $(q + 1)$-regular trees ($q \ge 1$)**: parent--child weighted
   Cauchy--Schwarz bound `|⟪G.adjOpCLM hreg f, f⟫_ℝ| ≤ 2 * Real.sqrt q * ‖f‖ ^ 2`, truncated
   radial approximate eigenfunctions on root balls, exact real spectra and operator norms for
   $A_G$, $\Delta_G$, and $\Delta_G^{a,b}$, and the positive-semidefiniteness criterion
   `(∀ f, 0 ≤ ⟪G.genCombLaplacianCLM hreg a b f, f⟫_ℝ) ↔ 2 * |b| * Real.sqrt q ≤ b * (q + 1) - a`.
4. **Canonical regular tree witnesses**: specializations to `SimpleGraph.regularTreeGraph (q + 1)`
   on $\mathbb{T}^2$ ($q = 1$) and $\mathbb{T}^3$ ($q = 2$), together with the two-point spectrum
   `{-1, 1}` on $\mathbb{T}^1 \cong K_2$ ($q = 0$) demonstrating sharpness of `1 ≤ q`.

## Main declarations

* `SimpleGraph.adjOp`, `SimpleGraph.adjOp_def`, `SimpleGraph.combLaplacian`,
  `SimpleGraph.combLaplacian_def`, `SimpleGraph.genCombLaplacian`,
  `SimpleGraph.genCombLaplacian_def`, `SimpleGraph.adjOp_eq_degree_mul_graphMeanOp`,
  `SimpleGraph.combLaplacian_eq_degree_mul_graphLaplacian`.
* `SimpleGraph.adjOpCLM`, `SimpleGraph.adjOpCLM_def`, `SimpleGraph.adjOpCLM_apply`,
  `SimpleGraph.combLaplacianCLM`, `SimpleGraph.combLaplacianCLM_def`,
  `SimpleGraph.combLaplacianCLM_apply`, `SimpleGraph.genCombLaplacianCLM`,
  `SimpleGraph.genCombLaplacianCLM_def`, `SimpleGraph.genCombLaplacianCLM_apply`,
  `SimpleGraph.inner_adjOpCLM_eq`, `SimpleGraph.inner_combLaplacianCLM_eq`,
  `SimpleGraph.inner_genCombLaplacianCLM_eq`.
* `SimpleGraph.abs_inner_adjOpCLM_le`, `SimpleGraph.norm_adjOpCLM_le`,
  `SimpleGraph.spectrum_adjOpCLM_subset`, `SimpleGraph.spectrum_adjOpCLM`,
  `SimpleGraph.norm_adjOpCLM_eq`, `SimpleGraph.spectrum_combLaplacianCLM`,
  `SimpleGraph.norm_combLaplacianCLM_eq`, `SimpleGraph.inner_combLaplacianCLM_ge`,
  `SimpleGraph.spectrum_genCombLaplacianCLM`, `SimpleGraph.norm_genCombLaplacianCLM`,
  `SimpleGraph.inner_genCombLaplacianCLM_nonneg_iff`.
* `SimpleGraph.spectrum_adjOpCLM_regularTreeGraph`,
  `SimpleGraph.spectrum_adjOpCLM_regularTreeGraph_two`,
  `SimpleGraph.norm_adjOpCLM_regularTreeGraph_two`,
  `SimpleGraph.spectrum_combLaplacianCLM_regularTreeGraph_two`,
  `SimpleGraph.spectrum_adjOpCLM_regularTreeGraph_three`,
  `SimpleGraph.norm_adjOpCLM_regularTreeGraph_three`,
  `SimpleGraph.spectrum_combLaplacianCLM_regularTreeGraph_three`,
  `SimpleGraph.spectrum_adjOpCLM_regularTreeGraph_one`,
  `SimpleGraph.norm_adjOpCLM_regularTreeGraph_one`,
  `SimpleGraph.spectrum_adjOpCLM_regularTreeGraph_one_ne_Icc`.

## References

* Amar Bašić, Lejla Smajlović, Zenan Šabanac, *Discrete Space-Time Wave Kernels on Regular
  Trees*, arXiv:2606.27083 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset
open scoped ENNReal InnerProductSpace Topology

namespace SimpleGraph

/-! ### 1. Pointwise Adjacency and Generalized Combinatorial Laplacians -/

section PointwiseOperators

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

/-- The pointwise adjacency operator $A_G$ of a locally finite simple graph `G`, defined by
$(A_G f)(x) = \sum_{y \in N_G(x)} f(y)$. -/
@[expose]
noncomputable def adjOp (f : V → ℝ) (x : V) : ℝ :=
  ∑ y ∈ G.neighborFinset x, f y

/-- Definitional unfolding of `SimpleGraph.adjOp`. -/
theorem adjOp_def (f : V → ℝ) (x : V) :
    G.adjOp f x = ∑ y ∈ G.neighborFinset x, f y := rfl

/-- The unnormalized combinatorial Laplacian $\Delta_G$ of a locally finite simple graph `G`,
defined by $(\Delta_G f)(x) = \deg_G(x) f(x) - (A_G f)(x)$. -/
@[expose]
noncomputable def combLaplacian (f : V → ℝ) (x : V) : ℝ :=
  (G.degree x : ℝ) * f x - G.adjOp f x

/-- Definitional unfolding of `SimpleGraph.combLaplacian`. -/
theorem combLaplacian_def (f : V → ℝ) (x : V) :
    G.combLaplacian f x = (G.degree x : ℝ) * f x - G.adjOp f x := rfl

/-- The two-parameter generalized combinatorial Laplacian $\Delta_G^{a,b} = b \Delta_G - a I$ of a
locally finite simple graph `G`, defined by $(\Delta_G^{a,b} f)(x) = b (\Delta_G f)(x) - a f(x)$. -/
@[expose]
noncomputable def genCombLaplacian (a b : ℝ) (f : V → ℝ) (x : V) : ℝ :=
  b * G.combLaplacian f x - a * f x

/-- Definitional unfolding of `SimpleGraph.genCombLaplacian`. -/
theorem genCombLaplacian_def (a b : ℝ) (f : V → ℝ) (x : V) :
    G.genCombLaplacian a b f x = b * G.combLaplacian f x - a * f x := rfl

@[simp, grind =]
theorem adjOp_zero : G.adjOp 0 = 0 := by ext x; simp [adjOp_def]

@[simp, grind =]
theorem combLaplacian_zero : G.combLaplacian 0 = 0 := by ext x; simp [combLaplacian_def]

@[simp, grind =]
theorem genCombLaplacian_zero (a b : ℝ) : G.genCombLaplacian a b 0 = 0 := by
  ext x; simp [genCombLaplacian_def]

/-- Additivity of `SimpleGraph.adjOp`. -/
@[simp, grind =]
theorem adjOp_add (f g : V → ℝ) : G.adjOp (f + g) = G.adjOp f + G.adjOp g := by
  ext x; simp [adjOp_def, Finset.sum_add_distrib]

/-- Negation equivariance of `SimpleGraph.adjOp`. -/
@[simp, grind =]
theorem adjOp_neg (f : V → ℝ) : G.adjOp (-f) = -G.adjOp f := by
  ext x; simp [adjOp_def]

/-- Subtraction equivariance of `SimpleGraph.adjOp`. -/
@[simp, grind =]
theorem adjOp_sub (f g : V → ℝ) : G.adjOp (f - g) = G.adjOp f - G.adjOp g := by
  ext x; simp [adjOp_def, Finset.sum_sub_distrib]

/-- Scalar-multiplication equivariance of `SimpleGraph.adjOp`. -/
@[simp, grind =]
theorem adjOp_smul (c : ℝ) (f : V → ℝ) : G.adjOp (c • f) = c • G.adjOp f := by
  ext x; simp [adjOp_def, ← Finset.mul_sum]

/-- Additivity of `SimpleGraph.combLaplacian`. -/
@[simp, grind =]
theorem combLaplacian_add (f g : V → ℝ) :
    G.combLaplacian (f + g) = G.combLaplacian f + G.combLaplacian g := by
  ext x; simp only [Pi.add_apply, combLaplacian_def, adjOp_add]; ring

/-- Negation equivariance of `SimpleGraph.combLaplacian`. -/
@[simp, grind =]
theorem combLaplacian_neg (f : V → ℝ) : G.combLaplacian (-f) = -G.combLaplacian f := by
  ext x; simp only [Pi.neg_apply, combLaplacian_def, adjOp_neg]; ring

/-- Subtraction equivariance of `SimpleGraph.combLaplacian`. -/
@[simp, grind =]
theorem combLaplacian_sub (f g : V → ℝ) :
    G.combLaplacian (f - g) = G.combLaplacian f - G.combLaplacian g := by
  ext x; simp only [Pi.sub_apply, combLaplacian_def, adjOp_sub]; ring

/-- Scalar-multiplication equivariance of `SimpleGraph.combLaplacian`. -/
@[simp, grind =]
theorem combLaplacian_smul (c : ℝ) (f : V → ℝ) :
    G.combLaplacian (c • f) = c • G.combLaplacian f := by
  ext x; simp only [Pi.smul_apply, smul_eq_mul, combLaplacian_def, adjOp_smul]; ring

/-- Additivity of `SimpleGraph.genCombLaplacian`. -/
@[simp, grind =]
theorem genCombLaplacian_add (a b : ℝ) (f g : V → ℝ) :
    G.genCombLaplacian a b (f + g) = G.genCombLaplacian a b f + G.genCombLaplacian a b g := by
  ext x; simp only [Pi.add_apply, genCombLaplacian_def, combLaplacian_add]; ring

/-- Negation equivariance of `SimpleGraph.genCombLaplacian`. -/
@[simp, grind =]
theorem genCombLaplacian_neg (a b : ℝ) (f : V → ℝ) :
    G.genCombLaplacian a b (-f) = -G.genCombLaplacian a b f := by
  ext x; simp only [Pi.neg_apply, genCombLaplacian_def, combLaplacian_neg]; ring

/-- Subtraction equivariance of `SimpleGraph.genCombLaplacian`. -/
@[simp, grind =]
theorem genCombLaplacian_sub (a b : ℝ) (f g : V → ℝ) :
    G.genCombLaplacian a b (f - g) = G.genCombLaplacian a b f - G.genCombLaplacian a b g := by
  ext x; simp only [Pi.sub_apply, genCombLaplacian_def, combLaplacian_sub]; ring

/-- Scalar-multiplication equivariance of `SimpleGraph.genCombLaplacian`. -/
@[simp, grind =]
theorem genCombLaplacian_smul (a b c : ℝ) (f : V → ℝ) :
    G.genCombLaplacian a b (c • f) = c • G.genCombLaplacian a b f := by
  ext x; simp only [Pi.smul_apply, smul_eq_mul, genCombLaplacian_def, combLaplacian_smul]; ring

/-- Action of `SimpleGraph.adjOp` on a constant function `fun _ ↦ c`. -/
theorem adjOp_const (c : ℝ) (x : V) :
    G.adjOp (fun _ ↦ c) x = (G.degree x : ℝ) * c := by
  rw [adjOp_def, Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree]

/-- `SimpleGraph.combLaplacian` annihilates every constant function. -/
theorem combLaplacian_const (c : ℝ) (x : V) :
    G.combLaplacian (fun _ ↦ c) x = 0 := by
  rw [combLaplacian_def, G.adjOp_const, sub_self]

/-- Action of `SimpleGraph.genCombLaplacian` on a constant function `fun _ ↦ c`. -/
theorem genCombLaplacian_const (a b c : ℝ) (x : V) :
    G.genCombLaplacian a b (fun _ ↦ c) x = -a * c := by
  rw [genCombLaplacian_def, G.combLaplacian_const, mul_zero, zero_sub, neg_mul]

/-- At `(a, b) = (0, 1)`, `SimpleGraph.genCombLaplacian` specializes to
`SimpleGraph.combLaplacian`. -/
@[simp, grind =]
theorem genCombLaplacian_zero_one (f : V → ℝ) :
    G.genCombLaplacian 0 1 f = G.combLaplacian f := by
  ext x; simp [genCombLaplacian_def]

/-- At `(a, b) = (0, 0)`, `SimpleGraph.genCombLaplacian` vanishes identically. -/
@[simp, grind =]
theorem genCombLaplacian_zero_zero (f : V → ℝ) :
    G.genCombLaplacian 0 0 f = 0 := by
  ext x; simp [genCombLaplacian_def]

/-- Graph isomorphisms intertwine `SimpleGraph.adjOp`. -/
@[simp, grind =]
theorem adjOp_comp_iso {W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    [G.LocallyFinite] [G'.LocallyFinite] (φ : G ≃g G') (f : W → ℝ) (x : V) :
    G.adjOp (f ∘ φ) x = G'.adjOp f (φ x) := by
  have hmem (y : V) : y ∈ G.neighborFinset x ↔ φ y ∈ G'.neighborFinset (φ x) := by
    simpa only [mem_neighborFinset, RelIso.coe_fn_toEquiv] using φ.map_adj_iff.symm
  simp only [adjOp_def, Function.comp_apply]
  exact Finset.sum_equiv φ.toEquiv hmem fun _ _ ↦ rfl

/-- Graph isomorphisms intertwine `SimpleGraph.combLaplacian`. -/
@[simp, grind =]
theorem combLaplacian_comp_iso {W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    [G.LocallyFinite] [G'.LocallyFinite] (φ : G ≃g G') (f : W → ℝ) (x : V) :
    G.combLaplacian (f ∘ φ) x = G'.combLaplacian f (φ x) := by
  have hmem (y : V) : y ∈ G.neighborFinset x ↔ φ y ∈ G'.neighborFinset (φ x) := by
    simpa only [mem_neighborFinset, RelIso.coe_fn_toEquiv] using φ.map_adj_iff.symm
  have hdeg : G.degree x = G'.degree (φ x) := by
    rw [← G.card_neighborFinset_eq_degree, ← G'.card_neighborFinset_eq_degree]
    exact Finset.card_equiv φ.toEquiv hmem
  simp only [combLaplacian_def, Function.comp_apply, hdeg, adjOp_comp_iso]

/-- Graph isomorphisms intertwine `SimpleGraph.genCombLaplacian`. -/
@[simp, grind =]
theorem genCombLaplacian_comp_iso {W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    [G.LocallyFinite] [G'.LocallyFinite] (φ : G ≃g G') (a b : ℝ) (f : W → ℝ) (x : V) :
    G.genCombLaplacian a b (f ∘ φ) x = G'.genCombLaplacian a b f (φ x) := by
  simp only [genCombLaplacian_def, Function.comp_apply, combLaplacian_comp_iso]

/-- On a `d`-regular graph, `combLaplacian` acts as `d * f x - adjOp f x`. -/
theorem combLaplacian_of_isRegularOfDegree {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (f : V → ℝ) (x : V) :
    G.combLaplacian f x = (d : ℝ) * f x - G.adjOp f x := by
  rw [combLaplacian_def, hreg x]

/-- On a `d`-regular graph, `genCombLaplacian a b` acts as `(b * d - a) * f x - b * adjOp f x`. -/
theorem genCombLaplacian_of_isRegularOfDegree {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (a b : ℝ) (f : V → ℝ) (x : V) :
    G.genCombLaplacian a b f x = (b * (d : ℝ) - a) * f x - b * G.adjOp f x := by
  rw [genCombLaplacian_def, G.combLaplacian_of_isRegularOfDegree hreg]; ring

/-- Bridge identity on a `d`-regular graph: `G.adjOp f x = (d : ℝ) * G.graphMeanOp f x`. -/
theorem adjOp_eq_degree_mul_graphMeanOp {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (f : V → ℝ) (x : V) :
    G.adjOp f x = (d : ℝ) * G.graphMeanOp f x := by
  rw [adjOp_def, G.graphMeanOp_def, G.card_neighborFinset_eq_degree, hreg x]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hemp : G.neighborFinset x = ∅ :=
      Finset.card_eq_zero.mp ((G.card_neighborFinset_eq_degree x).trans (hreg x))
    simp [hemp]
  · rw [mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hd.ne')]

/-- Bridge identity on a `d`-regular graph:
`G.combLaplacian f x = (d : ℝ) * G.graphLaplacian f x`. -/
theorem combLaplacian_eq_degree_mul_graphLaplacian {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (f : V → ℝ) (x : V) :
    G.combLaplacian f x = (d : ℝ) * G.graphLaplacian f x := by
  rw [G.combLaplacian_of_isRegularOfDegree hreg, G.graphLaplacian_def,
    G.adjOp_eq_degree_mul_graphMeanOp hreg, mul_sub]

end PointwiseOperators

/-! ### 2. Bounded Self-Adjoint Realizations on $\ell^2(V, \mathbb{R})$ -/

section BoundedOperators

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

/-- The bounded adjacency operator $A_G$ on $\ell^2(V, \mathbb{R})$ for a `d`-regular simple
graph `G`. -/
@[expose]
noncomputable def adjOpCLM {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    lp (fun _ : V ↦ ℝ) 2 →L[ℝ] lp (fun _ : V ↦ ℝ) 2 :=
  (d : ℝ) • G.graphMeanOpCLM hreg 2

/-- Definitional unfolding of `SimpleGraph.adjOpCLM`. -/
theorem adjOpCLM_def {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    G.adjOpCLM hreg = (d : ℝ) • G.graphMeanOpCLM hreg 2 := rfl

/-- Coordinatewise evaluation of `SimpleGraph.adjOpCLM`. -/
@[simp, grind =]
theorem adjOpCLM_apply {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (f : lp (fun _ : V ↦ ℝ) 2) (x : V) :
    (G.adjOpCLM hreg f : V → ℝ) x = G.adjOp f x := by
  rw [adjOpCLM_def, smul_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    G.graphMeanOpCLM_apply, G.adjOp_eq_degree_mul_graphMeanOp hreg]

/-- The bounded unnormalized combinatorial Laplacian $\Delta_G = d I - A_G$ on
$\ell^2(V, \mathbb{R})$ for a `d`-regular simple graph `G`. -/
@[expose]
noncomputable def combLaplacianCLM {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    lp (fun _ : V ↦ ℝ) 2 →L[ℝ] lp (fun _ : V ↦ ℝ) 2 :=
  (d : ℝ) • ContinuousLinearMap.id ℝ (lp (fun _ : V ↦ ℝ) 2) - G.adjOpCLM hreg

/-- Definitional unfolding of `SimpleGraph.combLaplacianCLM`. -/
theorem combLaplacianCLM_def {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    G.combLaplacianCLM hreg =
      (d : ℝ) • ContinuousLinearMap.id ℝ (lp (fun _ : V ↦ ℝ) 2) - G.adjOpCLM hreg := rfl

/-- Coordinatewise evaluation of `SimpleGraph.combLaplacianCLM`. -/
@[simp, grind =]
theorem combLaplacianCLM_apply {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (f : lp (fun _ : V ↦ ℝ) 2) (x : V) :
    (G.combLaplacianCLM hreg f : V → ℝ) x = G.combLaplacian f x := by
  rw [combLaplacianCLM_def, sub_apply, smul_apply, ContinuousLinearMap.id_apply, FunLike.coe_sub,
    Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, G.adjOpCLM_apply,
    G.combLaplacian_of_isRegularOfDegree hreg]

/-- Bridge identity identifying `combLaplacianCLM` with `(d : ℝ) • graphLaplacianCLM` on
$\ell^2(V, \mathbb{R})$. -/
theorem combLaplacianCLM_eq_smul_graphLaplacianCLM {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    G.combLaplacianCLM hreg = (d : ℝ) • G.graphLaplacianCLM hreg 2 := by
  rw [combLaplacianCLM_def, adjOpCLM_def, G.graphLaplacianCLM_def, smul_sub]

/-- The bounded two-parameter generalized combinatorial Laplacian
$\Delta_G^{a,b} = b \Delta_G - a I$ on $\ell^2(V, \mathbb{R})$ for a `d`-regular graph `G`. -/
@[expose]
noncomputable def genCombLaplacianCLM {d : ℕ} (hreg : G.IsRegularOfDegree d) (a b : ℝ) :
    lp (fun _ : V ↦ ℝ) 2 →L[ℝ] lp (fun _ : V ↦ ℝ) 2 :=
  b • G.combLaplacianCLM hreg - a • ContinuousLinearMap.id ℝ (lp (fun _ : V ↦ ℝ) 2)

/-- Definitional unfolding of `SimpleGraph.genCombLaplacianCLM`. -/
theorem genCombLaplacianCLM_def {d : ℕ} (hreg : G.IsRegularOfDegree d) (a b : ℝ) :
    G.genCombLaplacianCLM hreg a b =
      b • G.combLaplacianCLM hreg - a • ContinuousLinearMap.id ℝ (lp (fun _ : V ↦ ℝ) 2) := rfl

/-- Coordinatewise evaluation of `SimpleGraph.genCombLaplacianCLM`. -/
@[simp, grind =]
theorem genCombLaplacianCLM_apply {d : ℕ} (hreg : G.IsRegularOfDegree d) (a b : ℝ)
    (f : lp (fun _ : V ↦ ℝ) 2) (x : V) :
    (G.genCombLaplacianCLM hreg a b f : V → ℝ) x = G.genCombLaplacian a b f x := by
  rw [genCombLaplacianCLM_def, sub_apply, smul_apply, smul_apply, ContinuousLinearMap.id_apply,
    FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, G.combLaplacianCLM_apply, G.genCombLaplacian_def]

/-- At `(a, b) = (0, 1)`, `genCombLaplacianCLM` equals `combLaplacianCLM`. -/
@[simp, grind =]
theorem genCombLaplacianCLM_zero_one {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    G.genCombLaplacianCLM hreg 0 1 = G.combLaplacianCLM hreg := by
  ext f x; simp

/-- Expansion of `genCombLaplacianCLM` as `(b * d - a) • 1 - b • adjOpCLM` in the operator algebra
on $\ell^2(V, \mathbb{R})$. -/
theorem genCombLaplacianCLM_eq_algebraMap_sub_smul_adjOpCLM {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (a b : ℝ) :
    G.genCombLaplacianCLM hreg a b =
      algebraMap ℝ (lp (fun _ : V ↦ ℝ) 2 →L[ℝ] lp (fun _ : V ↦ ℝ) 2) (b * (d : ℝ) - a) -
        b • G.adjOpCLM hreg := by
  ext f x
  rw [G.genCombLaplacianCLM_apply hreg, G.genCombLaplacian_of_isRegularOfDegree hreg, sub_apply,
    Algebra.algebraMap_eq_smul_one, smul_apply, smul_apply, one_apply_eq_self, FunLike.coe_sub,
    Pi.sub_apply, FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, G.adjOpCLM_apply]

/-- Trivial degree bound `‖G.adjOpCLM hreg‖ ≤ d` on any `d`-regular simple graph. -/
theorem norm_adjOpCLM_le_degree {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    ‖G.adjOpCLM hreg‖ ≤ d := by
  rw [adjOpCLM_def, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg d)]
  exact mul_le_of_le_one_right (Nat.cast_nonneg d) (G.norm_graphMeanOpCLM_le hreg 2)

private lemma adjOp_single_apply [DecidableEq V] (u : V) (r : ℝ) (v : V) :
    G.adjOp (Pi.single u r) v = if u ∈ G.neighborFinset v then r else 0 := by
  rw [adjOp_def]
  by_cases hvu : u ∈ G.neighborFinset v
  · rw [ite_eq_left hvu, Finset.sum_eq_single u
      (fun w _ hwu ↦ Pi.single_eq_of_ne (M := fun _ : V ↦ ℝ) hwu r)
      (fun hnot ↦ absurd hvu hnot), Pi.single_eq_same]
  · rw [ite_eq_right hvu]
    exact Finset.sum_eq_zero fun w hw ↦
      Pi.single_eq_of_ne (M := fun _ : V ↦ ℝ) (fun hwu : w = u ↦ hvu (hwu ▸ hw)) r

/-- Inner-product symmetry (self-adjointness) of `SimpleGraph.adjOpCLM` on
$\ell^2(V, \mathbb{R})$. -/
theorem inner_adjOpCLM_eq {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (f g : lp (fun _ : V ↦ ℝ) 2) :
    ⟪G.adjOpCLM hreg f, g⟫_ℝ = ⟪f, G.adjOpCLM hreg g⟫_ℝ := by
  classical
  let T := G.adjOpCLM hreg
  have hsingle (u v : V) (r s : ℝ) :
      ⟪T (lp.single 2 u r), lp.single 2 v s⟫_ℝ = ⟪lp.single 2 u r, T (lp.single 2 v s)⟫_ℝ := by
    rw [lp.inner_single_right, lp.inner_single_left]
    simp only [T, adjOpCLM_apply, lp.coeFn_single, adjOp_single_apply, RCLike.inner_apply,
      conj_trivial]
    have hmem_symm : u ∈ G.neighborFinset v ↔ v ∈ G.neighborFinset u := by
      rw [G.mem_neighborFinset, G.mem_neighborFinset, G.adj_comm]
    by_cases h : v ∈ G.neighborFinset u
    · rw [ite_eq_left (hmem_symm.mpr h), ite_eq_left h]
    · rw [ite_eq_right (h ∘ hmem_symm.mp), ite_eq_right h]; ring
  have hright_single (v : V) (s : ℝ) :
      ⟪T f, lp.single 2 v s⟫_ℝ = ⟪f, T (lp.single 2 v s)⟫_ℝ := by
    have hsum := lp.hasSum_single (p := 2) (by simp) f
    have hL : Tendsto (fun F : Finset V ↦ ⟪T (∑ u ∈ F, lp.single 2 u (f u)), lp.single 2 v s⟫_ℝ)
        atTop (𝓝 ⟪T f, lp.single 2 v s⟫_ℝ) :=
      ((T.continuous.tendsto f).comp hsum).inner tendsto_const_nhds
    have hR : Tendsto (fun F : Finset V ↦ ⟪∑ u ∈ F, lp.single 2 u (f u), T (lp.single 2 v s)⟫_ℝ)
        atTop (𝓝 ⟪f, T (lp.single 2 v s)⟫_ℝ) :=
      hsum.inner tendsto_const_nhds
    refine tendsto_nhds_unique hL (hR.congr fun F ↦ ?_)
    rw [map_sum, sum_inner, sum_inner]
    exact Finset.sum_congr rfl fun u _ ↦ (hsingle u v (f u) s).symm
  have hsum_g := lp.hasSum_single (p := 2) (by simp) g
  have hL : Tendsto (fun F : Finset V ↦ ⟪T f, ∑ v ∈ F, lp.single 2 v (g v)⟫_ℝ)
      atTop (𝓝 ⟪T f, g⟫_ℝ) := tendsto_const_nhds.inner hsum_g
  have hR : Tendsto (fun F : Finset V ↦ ⟪f, T (∑ v ∈ F, lp.single 2 v (g v))⟫_ℝ)
      atTop (𝓝 ⟪f, T g⟫_ℝ) := tendsto_const_nhds.inner ((T.continuous.tendsto g).comp hsum_g)
  refine tendsto_nhds_unique hL (hR.congr fun F ↦ ?_)
  rw [map_sum, inner_sum, inner_sum]
  exact Finset.sum_congr rfl fun v _ ↦ (hright_single v (g v)).symm

/-- Inner-product symmetry (self-adjointness) of `SimpleGraph.combLaplacianCLM` on
$\ell^2(V, \mathbb{R})$. -/
theorem inner_combLaplacianCLM_eq {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (f g : lp (fun _ : V ↦ ℝ) 2) :
    ⟪G.combLaplacianCLM hreg f, g⟫_ℝ = ⟪f, G.combLaplacianCLM hreg g⟫_ℝ := by
  simp only [combLaplacianCLM_def, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    G.inner_adjOpCLM_eq hreg f g]

/-- Inner-product symmetry (self-adjointness) of `SimpleGraph.genCombLaplacianCLM` on
$\ell^2(V, \mathbb{R})$. -/
theorem inner_genCombLaplacianCLM_eq {d : ℕ} (hreg : G.IsRegularOfDegree d) (a b : ℝ)
    (f g : lp (fun _ : V ↦ ℝ) 2) :
    ⟪G.genCombLaplacianCLM hreg a b f, g⟫_ℝ = ⟪f, G.genCombLaplacianCLM hreg a b g⟫_ℝ := by
  simp only [genCombLaplacianCLM_def, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    G.inner_combLaplacianCLM_eq hreg f g]

end BoundedOperators

/-! ### 3. Kesten's Spectral Theorem and Generalized Laplacians on Regular Trees -/

section RegularTreeSpectrum

private lemma opNorm_le_of_abs_inner_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →L[ℝ] E} (hsym : ∀ x y : E, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hquad : ∀ x : E, |⟪T x, x⟫_ℝ| ≤ C * ‖x‖ ^ 2) : ‖T‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_of_re_inner_le hC fun x y hx hy ↦ ?_
  rw [RCLike.re_to_real]
  have hpol : 4 * ⟪T x, y⟫_ℝ = ⟪T (x + y), x + y⟫_ℝ - ⟪T (x - y), x - y⟫_ℝ := by
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      hsym y x, real_inner_comm y (T x)]
    ring
  have h1 : ⟪T (x + y), x + y⟫_ℝ ≤ C * ‖x + y‖ ^ 2 := (le_abs_self _).trans (hquad (x + y))
  have h2 : -⟪T (x - y), x - y⟫_ℝ ≤ C * ‖x - y‖ ^ 2 := (neg_le_abs _).trans (hquad (x - y))
  have hpar : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 4 := by
    have hp := parallelogram_law_with_norm ℝ x y; rw [hx, hy] at hp; nlinarith
  linarith [show C * ‖x + y‖ ^ 2 + C * ‖x - y‖ ^ 2 = 4 * C by rw [← mul_add, hpar, mul_comm]]

private lemma coeFn_sum_single {V : Type*} [DecidableEq V] (s : Finset V) (a : V → ℝ) (x : V) :
    ((∑ y ∈ s, lp.single (E := fun _ : V ↦ ℝ) 2 y (a y) : lp (fun _ : V ↦ ℝ) 2) : V → ℝ) x =
      if x ∈ s then a x else 0 := by
  have heval := map_sum (lp.evalCLM ℝ (fun _ : V ↦ ℝ) 2 x)
    (fun y ↦ lp.single (E := fun _ : V ↦ ℝ) 2 y (a y)) s
  change lp.evalCLM ℝ (fun _ : V ↦ ℝ) 2 x _ = _
  rw [heval]
  simp only [lp.evalCLM_apply, lp.coeFn_single]
  by_cases hx : x ∈ s
  · rw [ite_eq_left hx, Finset.sum_eq_single x
      (fun y _ hyx ↦ Pi.single_eq_of_ne (M := fun _ : V ↦ ℝ) hyx.symm (a y))
      (fun hnot ↦ absurd hx hnot), Pi.single_eq_same]
  · rw [ite_eq_right hx]
    exact Finset.sum_eq_zero fun y hy ↦
      Pi.single_eq_of_ne (M := fun _ : V ↦ ℝ) (fun hxy : x = y ↦ hx (hxy ▸ hy)) (a y)

private lemma eq_sum_single_of_support_subset {V : Type*} [DecidableEq V]
    (f : lp (fun _ : V ↦ ℝ) 2) (s : Finset V) (hs : ∀ x, x ∉ s → (f : V → ℝ) x = 0) :
    f = ∑ x ∈ s, lp.single 2 x (f x) := by
  ext x
  rw [coeFn_sum_single]
  by_cases hx : x ∈ s
  · rw [ite_eq_left hx]
  · rw [ite_eq_right hx, hs x hx]

private lemma not_isChild_symm {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) {o x y : V}
    (h : hG.IsChild o x y) : ¬hG.IsChild o y x := by
  intro hyx
  have h1 := h.vertexLength_eq; have h2 := hyx.vertexLength_eq; omega

private lemma neighborFinset_root_eq_childrenFinset {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : G.IsTree) (o : V) :
    G.neighborFinset o = hG.childrenFinset o o := by
  ext y
  simp only [mem_neighborFinset, hG.mem_childrenFinset_iff, hG.isChild_def]
  exact ⟨fun h ↦ ⟨h, hG.isAncestor_root o y⟩, fun h ↦ h.1⟩

private lemma neighborFinset_ne_root_eq_insert {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] [DecidableEq V] (hG : G.IsTree) {o x : V} (hx : x ≠ o) :
    G.neighborFinset x = insert (hG.treeParent o x) (hG.childrenFinset o x) ∧
      hG.treeParent o x ∉ hG.childrenFinset o x := by
  refine ⟨?_, ?_⟩
  · ext y
    simp only [mem_neighborFinset, Finset.mem_insert, hG.mem_childrenFinset_iff,
      hG.adj_iff_isChild_or_isChild (o := o), ← hG.treeParent_eq_iff hx]
    tauto
  · rw [hG.mem_childrenFinset_iff]
    intro hc
    have h1 := hc.vertexLength_eq; have h2 := hG.vertexLength_treeParent_add_one hx; omega

/-- **Kesten's parent--child weighted Cauchy--Schwarz bound**: on any $(q + 1)$-regular tree with
$q \ge 1$, the adjacency quadratic form satisfies
$|\langle A_G f, f \rangle_{\ell^2}| \le 2\sqrt{q}\,\|f\|_{\ell^2}^2$ for all
$f \in \ell^2(V, \mathbb{R})$. -/
theorem abs_inner_adjOpCLM_le {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (hG : G.IsTree)
    {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1))
    (f : lp (fun _ : V ↦ ℝ) 2) :
    |⟪G.adjOpCLM hreg f, f⟫_ℝ| ≤ 2 * Real.sqrt q * ‖f‖ ^ 2 := by
  classical
  obtain ⟨o⟩ := hG.connected.nonempty
  let T := G.adjOpCLM hreg
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  have hsq : Real.sqrt q ^ 2 = (q : ℝ) := Real.sq_sqrt hq_pos.le
  let w : V → V → ℝ := fun x y ↦ if hG.IsChild o x y then 1 else (q : ℝ)
  have hw_adj {x y : V} (hadj : G.Adj x y) (a b : ℝ) :
      2 * Real.sqrt q * |a * b| ≤ w x y * a ^ 2 + w y x * b ^ 2 := by
    rw [abs_mul]
    rcases (hG.adj_iff_isChild_or_isChild (o := o)).mp hadj with hxy | hyx
    · simp only [w, hxy, not_isChild_symm hG hxy, ↓reduceIte]
      nlinarith [sq_nonneg (|a| - Real.sqrt q * |b|), sq_abs a, sq_abs b]
    · simp only [w, hyx, not_isChild_symm hG hyx, ↓reduceIte]
      nlinarith [sq_nonneg (Real.sqrt q * |a| - |b|), sq_abs a, sq_abs b]
  have hw_sum (x : V) : ∑ y ∈ G.neighborFinset x, w x y ≤ 2 * (q : ℝ) := by
    by_cases hxo : x = o
    · rw [hxo]
      have hch : ∑ y ∈ hG.childrenFinset o o, w o y = ∑ _ ∈ hG.childrenFinset o o, (1 : ℝ) :=
        Finset.sum_congr rfl fun y hy ↦ ite_eq_left ((hG.mem_childrenFinset_iff).mp hy)
      rw [neighborFinset_root_eq_childrenFinset hG o, hch, Finset.sum_const, nsmul_eq_mul, mul_one,
        hG.card_childrenFinset_root hreg o]
      push_cast; linarith [Nat.one_le_cast (α := ℝ).mpr hq]
    · obtain ⟨hins, hnotmem⟩ := neighborFinset_ne_root_eq_insert hG hxo
      rw [hins, Finset.sum_insert hnotmem]
      have hpar_w : w x (hG.treeParent o x) = q :=
        ite_eq_right (not_isChild_symm hG (hG.isChild_treeParent hxo))
      have hch_eq : ∑ y ∈ hG.childrenFinset o x, w x y = ∑ _ ∈ hG.childrenFinset o x, (1 : ℝ) :=
        Finset.sum_congr rfl fun y hy ↦ ite_eq_left ((hG.mem_childrenFinset_iff).mp hy)
      rw [hpar_w, hch_eq, Finset.sum_const, nsmul_eq_mul, mul_one,
        hG.card_childrenFinset_ne_root hreg o hxo]
      linarith
  have hfin (F : Finset V) :
      |⟪T (∑ x ∈ F, lp.single 2 x (f x)), ∑ x ∈ F, lp.single 2 x (f x)⟫_ℝ| ≤
        2 * Real.sqrt q * ‖∑ x ∈ F, lp.single 2 x (f x)‖ ^ 2 := by
    let g : lp (fun _ : V ↦ ℝ) 2 := ∑ x ∈ F, lp.single 2 x (f x)
    have hg_val (z : V) : (g : V → ℝ) z = if z ∈ F then f z else 0 := coeFn_sum_single F f z
    have hinner : ⟪T g, g⟫_ℝ = ∑ x ∈ F, ∑ y ∈ G.neighborFinset x ∩ F, (g : V → ℝ) x * g y := by
      conv_lhs => rw [show g = ∑ x ∈ F, lp.single 2 x (f x) from rfl, inner_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hgx : (g : V → ℝ) x = f x := by rw [hg_val, ite_eq_left hx]
      have hTgx : (T g : V → ℝ) x = ∑ y ∈ G.neighborFinset x, (g : V → ℝ) y := by
        rw [G.adjOpCLM_apply hreg g x, G.adjOp_def]
      rw [lp.inner_single_right, RCLike.inner_apply, conj_trivial, ← hgx, hTgx, mul_comm,
        Finset.sum_mul, ← Finset.sum_subset Finset.inter_subset_left fun y hy hyF ↦ by
          rw [hg_val y, ite_eq_right fun h ↦ hyF (Finset.mem_inter.mpr ⟨hy, h⟩), zero_mul]]
      exact Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
    have hsym_pair :
        ∑ x ∈ F, ∑ y ∈ G.neighborFinset x ∩ F, w y x * (g y) ^ 2 =
          ∑ x ∈ F, ∑ y ∈ G.neighborFinset x ∩ F, w x y * (g x) ^ 2 := by
      have h1 (x : V) (_ : x ∈ F) : ∑ y ∈ G.neighborFinset x ∩ F, w y x * (g y) ^ 2 =
          ∑ y ∈ F, if G.Adj x y then w y x * (g y) ^ 2 else 0 := by
        rw [← Finset.sum_filter]
        exact Finset.sum_congr (by ext y; simp [Finset.mem_inter, mem_neighborFinset, and_comm])
          fun _ _ ↦ rfl
      have h2 (y : V) (_ : y ∈ F) : ∑ x ∈ G.neighborFinset y ∩ F, w y x * (g y) ^ 2 =
          ∑ x ∈ F, if G.Adj x y then w y x * (g y) ^ 2 else 0 := by
        rw [← Finset.sum_filter]
        exact Finset.sum_congr
          (by ext x; simp [Finset.mem_inter, mem_neighborFinset, G.adj_comm, and_comm])
          fun _ _ ↦ rfl
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      exact (Finset.sum_congr rfl h2).symm
    have hsum_gf : ∑ x ∈ F, ((g : V → ℝ) x) ^ 2 = ∑ x ∈ F, (f x) ^ 2 :=
      Finset.sum_congr rfl fun x hx ↦ by rw [hg_val, ite_eq_left hx]
    have hscaled : 2 * Real.sqrt q * |⟪T g, g⟫_ℝ| ≤
        2 * Real.sqrt q * (2 * Real.sqrt q * ‖g‖ ^ 2) := by
      calc 2 * Real.sqrt q * |⟪T g, g⟫_ℝ|
          ≤ 2 * Real.sqrt q * ∑ x ∈ F, ∑ y ∈ G.neighborFinset x ∩ F, |(g : V → ℝ) x * g y| := by
            gcongr; rw [hinner]
            exact (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun x _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ = ∑ x ∈ F, ∑ y ∈ G.neighborFinset x ∩ F, 2 * Real.sqrt q * |(g : V → ℝ) x * g y| := by
            simp_rw [Finset.mul_sum]
        _ ≤ ∑ x ∈ F, ∑ y ∈ G.neighborFinset x ∩ F, (w x y * (g x) ^ 2 + w y x * (g y) ^ 2) :=
            Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y hy ↦
              hw_adj ((G.mem_neighborFinset x y).mp (Finset.mem_inter.mp hy).1) (g x) (g y)
        _ = 2 * ∑ x ∈ F, (∑ y ∈ G.neighborFinset x ∩ F, w x y) * (g x) ^ 2 := by
            simp_rw [Finset.sum_add_distrib, hsym_pair, ← two_mul, ← Finset.sum_mul]
        _ ≤ 2 * ∑ x ∈ F, (2 * (q : ℝ)) * (g x) ^ 2 := by
            gcongr with x _
            exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
              fun y _ _ ↦ by dsimp only [w]; split_ifs <;> positivity).trans (hw_sum x)
        _ = 4 * (q : ℝ) * ∑ x ∈ F, (f x) ^ 2 := by
            rw [← Finset.mul_sum, hsum_gf]; ring
        _ = 2 * Real.sqrt q * (2 * Real.sqrt q * ‖g‖ ^ 2) := by
            have hgnorm : ‖g‖ ^ 2 = ∑ x ∈ F, (f x) ^ 2 := by
              simpa [g, Real.norm_eq_abs, sq_abs] using lp.norm_sum_single_sq f F
            rw [hgnorm]; nlinarith [hsq]
    exact le_of_mul_le_mul_left hscaled (by positivity)
  have hsum := lp.hasSum_single (p := 2) (by simp) f
  exact le_of_tendsto_of_tendsto
    ((((T.continuous.tendsto f).comp hsum).inner hsum).abs)
    (tendsto_const_nhds.mul (hsum.norm.pow 2))
    (Eventually.of_forall hfin)

/-- On any $(q + 1)$-regular tree with $q \ge 1$, the $\ell^2 \to \ell^2$ operator norm of
`SimpleGraph.adjOpCLM` is at most $2\sqrt{q}$. -/
theorem norm_adjOpCLM_le {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (hG : G.IsTree)
    {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) :
    ‖G.adjOpCLM hreg‖ ≤ 2 * Real.sqrt q :=
  opNorm_le_of_abs_inner_le (G.inner_adjOpCLM_eq hreg) (by positivity)
    (G.abs_inner_adjOpCLM_le hG hq hreg)

private lemma nontrivial_l2_of_isTree {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) :
    Nontrivial (lp (fun _ : V ↦ ℝ) 2) := by
  classical
  obtain ⟨o⟩ := hG.connected.nonempty
  refine ⟨⟨lp.single 2 o 1, 0, fun h ↦ ?_⟩⟩
  have h1 := congrArg (fun f : lp (fun _ : V ↦ ℝ) 2 ↦ (f : V → ℝ) o) h
  simp at h1

/-- On any $(q + 1)$-regular tree with $q \ge 1$, the real spectrum of `SimpleGraph.adjOpCLM` is
contained in $[-2\sqrt{q}, 2\sqrt{q}]$. -/
theorem spectrum_adjOpCLM_subset {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (hG : G.IsTree)
    {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) :
    spectrum ℝ (G.adjOpCLM hreg) ⊆ Set.Icc (-2 * Real.sqrt q) (2 * Real.sqrt q) := by
  have _ : Nontrivial (lp (fun _ : V ↦ ℝ) 2) := nontrivial_l2_of_isTree hG
  intro μ hμ
  have hle : |μ| ≤ 2 * Real.sqrt q := by
    simpa only [Real.norm_eq_abs] using
      (spectrum.norm_le_norm_of_mem hμ).trans (G.norm_adjOpCLM_le hG hq hreg)
  rcases abs_le.mp hle with ⟨hl, hu⟩
  exact ⟨by linarith, hu⟩

private noncomputable def radialProfile (q : ℕ) (θ : ℝ) (n : ℕ) : ℝ :=
  (Real.sqrt q)⁻¹ ^ n * Real.sin (((n : ℝ) + 1) * θ)

private noncomputable def radialTruncProfile (q : ℕ) (θ : ℝ) (N n : ℕ) : ℝ :=
  if n ≤ N then radialProfile q θ n else 0

private noncomputable def radialResProfile (q : ℕ) (θ : ℝ) (N n : ℕ) : ℝ :=
  if n = 0 then (Real.sqrt q)⁻¹ * Real.sin (2 * θ)
  else if n < N then 0
  else if n = N then -((Real.sqrt q)⁻¹ ^ (N - 1) * Real.sin (((N : ℝ) + 2) * θ))
  else if n = N + 1 then (Real.sqrt q)⁻¹ ^ N * Real.sin (((N : ℝ) + 1) * θ)
  else 0

private noncomputable def radialApproxVec {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    [DecidableEq V] (hG : G.IsTree) (q : ℕ) (o : V) (θ : ℝ) (N : ℕ) : lp (fun _ : V ↦ ℝ) 2 :=
  ∑ x ∈ hG.ballFinset o N, lp.single 2 x (radialProfile q θ (G.vertexLength o x))

private lemma radialApproxVec_apply {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    [DecidableEq V] (hG : G.IsTree) (q : ℕ) (o : V) (θ : ℝ) (N : ℕ) (x : V) :
    (radialApproxVec hG q o θ N : V → ℝ) x = radialTruncProfile q θ N (G.vertexLength o x) := by
  simp only [radialApproxVec, coeFn_sum_single, hG.mem_ballFinset_iff, radialTruncProfile]

private lemma adjOp_radial {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] (hG : G.IsTree)
    {q : ℕ} (hreg : G.IsRegularOfDegree (q + 1)) (o : V) (φ : ℕ → ℝ) :
    G.adjOp (fun y ↦ φ (G.vertexLength o y)) o = ((q : ℝ) + 1) * φ 1 ∧
      ∀ x : V, x ≠ o → G.adjOp (fun y ↦ φ (G.vertexLength o y)) x =
        φ (G.vertexLength o x - 1) + (q : ℝ) * φ (G.vertexLength o x + 1) := by
  classical
  refine ⟨?_, fun x hxo ↦ ?_⟩
  · rw [adjOp_def, neighborFinset_root_eq_childrenFinset hG o,
      Finset.sum_congr rfl fun y hy ↦ by
        rw [((hG.mem_childrenFinset_iff).mp hy).vertexLength_eq, vertexLength_self, zero_add],
      Finset.sum_const, nsmul_eq_mul, hG.card_childrenFinset_root hreg o, Nat.cast_add,
      Nat.cast_one]
  · obtain ⟨hins, hnotmem⟩ := neighborFinset_ne_root_eq_insert hG hxo
    have hplen : G.vertexLength o (hG.treeParent o x) = G.vertexLength o x - 1 := by
      have h := hG.vertexLength_treeParent_add_one hxo; omega
    rw [adjOp_def, hins, Finset.sum_insert hnotmem, hplen]
    congr 1
    rw [Finset.sum_congr rfl fun y hy ↦ by
        rw [((hG.mem_childrenFinset_iff).mp hy).vertexLength_eq],
      Finset.sum_const, nsmul_eq_mul, hG.card_childrenFinset_ne_root hreg o hxo]

private lemma sum_ballFinset_radial {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.IsTree) (o : V) (M : ℕ) (ψ : ℕ → ℝ) :
    ∑ x ∈ hG.ballFinset o M, ψ (G.vertexLength o x) =
      ∑ n ∈ Finset.range (M + 1), ((hG.sphereFinset o n).card : ℝ) * ψ n := by
  classical
  have hmaps : ∀ x ∈ hG.ballFinset o M, G.vertexLength o x ∈ Finset.range (M + 1) := fun x hx ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((hG.mem_ballFinset_iff).mp hx))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_le : n ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have hfib : (hG.ballFinset o M).filter (fun x ↦ G.vertexLength o x = n) =
      hG.sphereFinset o n := by
    ext x
    simp only [Finset.mem_filter, hG.mem_ballFinset_iff, hG.mem_sphereFinset_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hn_le, h⟩⟩
  rw [hfib, Finset.sum_congr rfl fun x hx ↦ by rw [(hG.mem_sphereFinset_iff).mp hx],
    Finset.sum_const, nsmul_eq_mul]

private lemma sin_add_sin_rec (n : ℕ) (θ : ℝ) :
    Real.sin ((n : ℝ) * θ) + Real.sin (((n : ℝ) + 2) * θ) =
      2 * Real.cos θ * Real.sin (((n : ℝ) + 1) * θ) := by
  rw [show (n : ℝ) * θ = ((n : ℝ) + 1) * θ - θ by ring,
    show ((n : ℝ) + 2) * θ = ((n : ℝ) + 1) * θ + θ by ring, Real.sin_sub, Real.sin_add]
  ring

private lemma sin_sq_le_two_mul_consecutive (k : ℕ) (θ : ℝ) :
    Real.sin θ ^ 2 ≤
      2 * (Real.sin ((k : ℝ) * θ) ^ 2 + Real.sin (((k : ℝ) + 1) * θ) ^ 2) := by
  let α : ℝ := (k : ℝ) * θ
  let β : ℝ := ((k : ℝ) + 1) * θ
  have hsub : Real.sin θ = Real.sin β * Real.cos α - Real.cos β * Real.sin α := by
    rw [show θ = β - α by dsimp only [α, β]; ring, Real.sin_sub]
  have hcs : (Real.sin β * Real.cos α - Real.cos β * Real.sin α) ^ 2 ≤
      (Real.sin α ^ 2 + Real.sin β ^ 2) * (Real.cos α ^ 2 + Real.cos β ^ 2) := by
    nlinarith [sq_nonneg (Real.sin β * Real.cos β + Real.sin α * Real.cos α)]
  have hle2 : (Real.sin α ^ 2 + Real.sin β ^ 2) * (Real.cos α ^ 2 + Real.cos β ^ 2) ≤
      2 * (Real.sin α ^ 2 + Real.sin β ^ 2) := by
    nlinarith [Real.cos_sq_le_one α, Real.cos_sq_le_one β,
      show 0 ≤ Real.sin α ^ 2 + Real.sin β ^ 2 by positivity]
  rw [hsub]
  exact hcs.trans hle2

private lemma radialApproxVec_norm_sq_ge {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    [DecidableEq V] (hG : G.IsTree) {q : ℕ} (hq : 1 ≤ q)
    (hreg : G.IsRegularOfDegree (q + 1)) (o : V) (θ : ℝ) (N : ℕ) :
    (N : ℝ) / 4 * Real.sin θ ^ 2 ≤ ‖radialApproxVec hG q o θ N‖ ^ 2 := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hsq : Real.sqrt q ^ 2 = (q : ℝ) := Real.sq_sqrt hq_pos.le
  have hnorm : ‖radialApproxVec hG q o θ N‖ ^ 2 =
      ∑ n ∈ Finset.range (N + 1),
        ((hG.sphereFinset o n).card : ℝ) * (radialProfile q θ n) ^ 2 := by
    have h1 := lp.norm_sum_single_sq
      (fun x ↦ radialProfile q θ (G.vertexLength o x)) (hG.ballFinset o N)
    simp only [Real.norm_eq_abs, sq_abs] at h1
    exact h1.trans (sum_ballFinset_radial hG o N fun n ↦ (radialProfile q θ n) ^ 2)
  have hterm_ge (n : ℕ) :
      Real.sin (((n : ℝ) + 1) * θ) ^ 2 ≤
        ((hG.sphereFinset o n).card : ℝ) * (radialProfile q θ n) ^ 2 := by
    rw [hG.card_sphereFinset hreg o n]
    cases n with
    | zero => simp [radialProfile]
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, radialProfile, mul_pow, inv_pow]
      have hpow_sq : (Real.sqrt q ^ (m + 1)) ^ 2 = (q : ℝ) ^ (m + 1) := by
        rw [← pow_mul, mul_comm, pow_mul, hsq]
      have hcancel : ((q : ℝ) + 1) * (q : ℝ) ^ m * ((Real.sqrt q ^ (m + 1)) ^ 2)⁻¹ =
          ((q : ℝ) + 1) / (q : ℝ) := by
        rw [hpow_sq, pow_succ]; field_simp [hq_pos.ne']
      rw [← mul_assoc, hcancel]
      exact le_mul_of_one_le_left (sq_nonneg _) (by rw [le_div_iff₀ hq_pos]; linarith)
  have hsum_sin : ∑ n ∈ Finset.range (N + 1), Real.sin (((n : ℝ) + 1) * θ) ^ 2 ≤
      ‖radialApproxVec hG q o θ N‖ ^ 2 := by
    rw [hnorm]; exact Finset.sum_le_sum fun n _ ↦ hterm_ge n
  have hstep : ∑ m ∈ Finset.range N, Real.sin θ ^ 2 ≤
      ∑ m ∈ Finset.range N,
        2 * (Real.sin (((m : ℝ) + 1) * θ) ^ 2 + Real.sin (((m : ℝ) + 2) * θ) ^ 2) :=
    Finset.sum_le_sum fun m _ ↦ by
      simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
        sin_sq_le_two_mul_consecutive (m + 1) θ
  have hL : ∑ m ∈ Finset.range N, Real.sin θ ^ 2 = (N : ℝ) * Real.sin θ ^ 2 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsub1 : ∑ m ∈ Finset.range N, Real.sin (((m : ℝ) + 1) * θ) ^ 2 ≤
      ∑ n ∈ Finset.range (N + 1), Real.sin (((n : ℝ) + 1) * θ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ N)) fun _ _ _ ↦
      sq_nonneg _
  have hsub2 : ∑ m ∈ Finset.range N, Real.sin (((m : ℝ) + 2) * θ) ^ 2 ≤
      ∑ n ∈ Finset.range (N + 1), Real.sin (((n : ℝ) + 1) * θ) ^ 2 := by
    have hshift := Finset.sum_range_succ' (fun n ↦ Real.sin (((n : ℝ) + 1) * θ) ^ 2) N
    have h0 : 0 ≤ Real.sin (((0 : ℕ) + 1 : ℝ) * θ) ^ 2 := sq_nonneg _
    have heq : ∑ k ∈ Finset.range N, Real.sin ((((k + 1 : ℕ) : ℝ) + 1) * θ) ^ 2 =
        ∑ m ∈ Finset.range N, Real.sin (((m : ℝ) + 2) * θ) ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by push_cast; ring_nf
    linarith
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hstep
  linarith

private lemma radialResProfile_root {q : ℕ} (hq : 1 ≤ q) (θ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ((q : ℝ) + 1) * radialTruncProfile q θ N 1 -
        2 * Real.sqrt q * Real.cos θ * radialTruncProfile q θ N 0 =
      radialResProfile q θ N 0 := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hsqrt_ne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
  have hsq : Real.sqrt q ^ 2 = (q : ℝ) := Real.sq_sqrt hq_pos.le
  simp only [radialTruncProfile, hN, zero_le, ↓reduceIte, radialProfile, pow_zero, one_mul,
    pow_one, Nat.cast_zero, zero_add, Nat.cast_one, one_add_one_eq_two, radialResProfile,
    Real.sin_two_mul]
  field_simp [hsqrt_ne]
  rw [hsq]; ring

private lemma radialResProfile_succ {q : ℕ} (hq : 1 ≤ q) (θ : ℝ) {N : ℕ} (hN : 1 ≤ N) (m : ℕ) :
    radialTruncProfile q θ N m + (q : ℝ) * radialTruncProfile q θ N (m + 2) -
        2 * Real.sqrt q * Real.cos θ * radialTruncProfile q θ N (m + 1) =
      radialResProfile q θ N (m + 1) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hsqrt_ne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
  have hsq : Real.sqrt q ^ 2 = (q : ℝ) := Real.sq_sqrt hq_pos.le
  have hr1 : Real.sqrt q * (Real.sqrt q)⁻¹ = 1 := mul_inv_cancel₀ hsqrt_ne
  have hr2 : (q : ℝ) * ((Real.sqrt q)⁻¹) ^ 2 = 1 := by
    rw [inv_pow, hsq, mul_inv_cancel₀ hq_pos.ne']
  have hm0 : m + 1 ≠ 0 := Nat.succ_ne_zero m
  by_cases hlt : m + 1 < N
  · have hle0 : m ≤ N := by omega
    have hle1 : m + 1 ≤ N := by omega
    have hle2 : m + 2 ≤ N := by omega
    simp only [radialResProfile, hm0, hlt, ↓reduceIte, radialTruncProfile, hle0, hle1, hle2,
      radialProfile]
    have hrec := sin_add_sin_rec (m + 1) θ
    have hs0 : Real.sin (((m + 1 : ℕ) : ℝ) * θ) = Real.sin (((m : ℝ) + 1) * θ) := by push_cast; rfl
    have hs2 : Real.sin ((((m + 2 : ℕ) : ℝ) + 1) * θ) =
        Real.sin ((((m + 1 : ℕ) : ℝ) + 2) * θ) := by push_cast; ring_nf
    rw [hs0] at hrec
    rw [hs2, pow_add _ m 2, pow_add _ m 1, pow_one]
    linear_combination
      (Real.sqrt q)⁻¹ ^ m * Real.sin ((((m + 1 : ℕ) : ℝ) + 2) * θ) * hr2 -
        2 * Real.cos θ * (Real.sqrt q)⁻¹ ^ m *
          Real.sin ((((m + 1 : ℕ) : ℝ) + 1) * θ) * hr1 +
        (Real.sqrt q)⁻¹ ^ m * hrec
  · by_cases heq : m + 1 = N
    · subst heq
      have hle0 : m ≤ m + 1 := Nat.le_succ m
      have hgt2 : ¬(m + 2 ≤ m + 1) := by omega
      simp only [radialResProfile, hm0, lt_irrefl, ↓reduceIte, radialTruncProfile, hle0, le_rfl,
        hgt2, Nat.add_sub_cancel, mul_zero, add_zero, radialProfile]
      have hrec := sin_add_sin_rec (m + 1) θ
      have hs0 : Real.sin (((m + 1 : ℕ) : ℝ) * θ) = Real.sin (((m : ℝ) + 1) * θ) := by
        push_cast; rfl
      rw [hs0] at hrec
      rw [pow_add _ m 1, pow_one]
      linear_combination
        -2 * Real.cos θ * (Real.sqrt q)⁻¹ ^ m *
            Real.sin ((((m + 1 : ℕ) : ℝ) + 1) * θ) * hr1 +
          (Real.sqrt q)⁻¹ ^ m * hrec
    · by_cases heq1 : m + 1 = N + 1
      · have hmN : m = N := by omega
        subst hmN
        have hgt1 : ¬(m + 1 ≤ m) := by omega
        have hgt2 : ¬(m + 2 ≤ m) := by omega
        have hne_m : m + 1 ≠ m := by omega
        have hnlt_m : ¬(m + 1 < m) := by omega
        simp only [radialResProfile, hm0, hnlt_m, hne_m, ↓reduceIte, radialTruncProfile, le_rfl,
          hgt1, hgt2, radialProfile, mul_zero, add_zero, sub_zero]
      · have hgt0 : ¬(m ≤ N) := by omega
        have hgt1 : ¬(m + 1 ≤ N) := by omega
        have hgt2 : ¬(m + 2 ≤ N) := by omega
        simp only [radialResProfile, hm0, hlt, heq, heq1, ↓reduceIte, radialTruncProfile, hgt0,
          hgt1, hgt2, mul_zero, add_zero, sub_zero]

private lemma radialApproxVec_residual_sq_le {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    [DecidableEq V] (hG : G.IsTree) {q : ℕ} (hq : 1 ≤ q)
    (hreg : G.IsRegularOfDegree (q + 1)) (o : V) (θ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ‖G.adjOpCLM hreg (radialApproxVec hG q o θ N) -
        (2 * Real.sqrt q * Real.cos θ) • radialApproxVec hG q o θ N‖ ^ 2 ≤
      2 * (q : ℝ) + 3 := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hq_ge1 : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq
  have hsq : Real.sqrt q ^ 2 = (q : ℝ) := Real.sq_sqrt hq_pos.le
  let u := radialApproxVec hG q o θ N
  let lam : ℝ := 2 * Real.sqrt q * Real.cos θ
  let r : lp (fun _ : V ↦ ℝ) 2 := G.adjOpCLM hreg u - lam • u
  have hu_eq : (u : V → ℝ) = fun y ↦ radialTruncProfile q θ N (G.vertexLength o y) :=
    funext (radialApproxVec_apply hG q o θ N)
  obtain ⟨hadj_root, hadj_ne⟩ := adjOp_radial hG hreg o (radialTruncProfile q θ N)
  have hr_apply (x : V) : (r : V → ℝ) x = radialResProfile q θ N (G.vertexLength o x) := by
    have hrx : (r : V → ℝ) x = G.adjOp (fun y ↦ radialTruncProfile q θ N (G.vertexLength o y)) x -
        lam * radialTruncProfile q θ N (G.vertexLength o x) := by
      simp only [r, FunLike.coe_sub, Pi.sub_apply, adjOpCLM_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, hu_eq]
    rw [hrx]
    rcases eq_or_ne x o with rfl | hxo
    · rw [hadj_root, vertexLength_self]
      exact radialResProfile_root hq θ hN
    · obtain ⟨m, hm⟩ : ∃ m, G.vertexLength o x = m + 1 :=
        Nat.exists_eq_succ_of_ne_zero (hG.vertexLength_pos_of_ne hxo).ne'
      rw [hadj_ne x hxo, hm, Nat.add_sub_cancel]
      exact radialResProfile_succ hq θ hN m
  have hr_supp (x : V) (hx : x ∉ hG.ballFinset o (N + 1)) : (r : V → ℝ) x = 0 := by
    rw [hG.mem_ballFinset_iff] at hx
    rw [hr_apply]
    have h1 : G.vertexLength o x ≠ 0 := by omega
    have h2 : ¬(G.vertexLength o x < N) := by omega
    have h3 : G.vertexLength o x ≠ N := by omega
    have h4 : G.vertexLength o x ≠ N + 1 := by omega
    simp [radialResProfile, h1, h2, h3, h4]
  have hr_norm : ‖r‖ ^ 2 = ∑ n ∈ Finset.range (N + 2),
      ((hG.sphereFinset o n).card : ℝ) * (radialResProfile q θ N n) ^ 2 := by
    have h1 := lp.norm_sum_single_sq (fun x ↦ (r : V → ℝ) x) (hG.ballFinset o (N + 1))
    rw [← eq_sum_single_of_support_subset r (hG.ballFinset o (N + 1)) hr_supp] at h1
    simp only [Real.norm_eq_abs, sq_abs, hr_apply] at h1
    exact h1.trans (sum_ballFinset_radial hG o (N + 1) fun n ↦ (radialResProfile q θ N n) ^ 2)
  rw [hr_norm, Finset.sum_range_succ, Finset.sum_range_succ]
  have hsum_lt : ∑ n ∈ Finset.range N,
      ((hG.sphereFinset o n).card : ℝ) * (radialResProfile q θ N n) ^ 2 ≤ 1 := by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    rw [Finset.sum_range_succ', hG.sphereFinset_zero, Finset.card_singleton, Nat.cast_one, one_mul]
    have hzero_rest : ∑ k ∈ Finset.range m,
        ((hG.sphereFinset o (k + 1)).card : ℝ) * (radialResProfile q θ (m + 1) (k + 1)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hk0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
        have hk_lt : k + 1 < m + 1 := Nat.succ_lt_succ (Finset.mem_range.mp hk)
        rw [radialResProfile, ite_eq_right hk0, ite_eq_left hk_lt, sq, mul_zero, mul_zero]
    rw [hzero_rest, zero_add]
    simp only [radialResProfile, ↓reduceIte, mul_pow, inv_pow, hsq]
    nlinarith [Real.sin_sq_le_one (2 * θ), inv_le_one_of_one_le₀ hq_ge1,
      sq_nonneg (Real.sin (2 * θ))]
  have htermN : ((hG.sphereFinset o N).card : ℝ) * (radialResProfile q θ N N) ^ 2 ≤
      (q : ℝ) + 1 := by
    have hN0 : N ≠ 0 := by omega
    rw [hG.card_sphereFinset hreg o N, ite_eq_right hN0]
    simp only [radialResProfile, hN0, lt_irrefl, ↓reduceIte, neg_sq, mul_pow, inv_pow,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow]
    have hpow_sq : (Real.sqrt q ^ (N - 1)) ^ 2 = (q : ℝ) ^ (N - 1) := by
      rw [← pow_mul, mul_comm, pow_mul, hsq]
    rw [hpow_sq, ← mul_assoc, mul_inv_cancel_right₀ (pow_ne_zero _ hq_pos.ne')]
    exact mul_le_of_le_one_right (by positivity) (Real.sin_sq_le_one _)
  have htermN1 : ((hG.sphereFinset o (N + 1)).card : ℝ) * (radialResProfile q θ N (N + 1)) ^ 2 ≤
      (q : ℝ) + 1 := by
    have hN1 : N + 1 ≠ 0 := by omega
    have hnotlt : ¬(N + 1 < N) := by omega
    have hnoteq : N + 1 ≠ N := by omega
    rw [hG.card_sphereFinset hreg o (N + 1), ite_eq_right hN1, Nat.add_sub_cancel]
    simp only [radialResProfile, hN1, hnotlt, hnoteq, ↓reduceIte, mul_pow, inv_pow, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, Nat.cast_pow]
    have hpow_sq : (Real.sqrt q ^ N) ^ 2 = (q : ℝ) ^ N := by
      rw [← pow_mul, mul_comm, pow_mul, hsq]
    rw [hpow_sq, ← mul_assoc, mul_inv_cancel_right₀ (pow_ne_zero _ hq_pos.ne')]
    exact mul_le_of_le_one_right (by positivity) (Real.sin_sq_le_one _)
  linarith

private lemma two_mul_sqrt_mul_cos_mem_approximatePointSpectrum {V : Type*}
    (G : SimpleGraph V) [G.LocallyFinite] (hG : G.IsTree) {q : ℕ} (hq : 1 ≤ q)
    (hreg : G.IsRegularOfDegree (q + 1)) {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    2 * Real.sqrt q * Real.cos θ ∈ (G.adjOpCLM hreg).approximatePointSpectrum := by
  classical
  rw [ContinuousLinearMap.mem_approximatePointSpectrum_iff]
  obtain ⟨o⟩ := hG.connected.nonempty
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  let u : ℕ → lp (fun _ : V ↦ ℝ) 2 := fun n ↦ radialApproxVec hG q o θ (n + 1)
  have hu_norm_pos (n : ℕ) : 0 < ‖u n‖ := by
    have hge := radialApproxVec_norm_sq_ge hG hq hreg o θ (n + 1)
    have hpos : 0 < ((n + 1 : ℕ) : ℝ) / 4 * Real.sin θ ^ 2 := by positivity
    exact norm_pos_iff.mpr fun h0 ↦ by
      have hge0 : ((n + 1 : ℕ) : ℝ) / 4 * Real.sin θ ^ 2 ≤ 0 := by simpa [u, h0] using hge
      linarith
  let v : ℕ → lp (fun _ : V ↦ ℝ) 2 := fun n ↦ ‖u n‖⁻¹ • u n
  refine ⟨v, fun n ↦ by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (hu_norm_pos n).ne'], ?_⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsq_tendsto : Tendsto
      (fun n : ℕ ↦ ‖G.adjOpCLM hreg (v n) - (2 * Real.sqrt q * Real.cos θ) • v n‖ ^ 2)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
      (g := fun n : ℕ ↦ (4 * (2 * (q : ℝ) + 3) / Real.sin θ ^ 2) * (1 / ((n : ℝ) + 1))) ?_
    · have h1 : G.adjOpCLM hreg (v n) - (2 * Real.sqrt q * Real.cos θ) • v n =
          ‖u n‖⁻¹ • (G.adjOpCLM hreg (u n) - (2 * Real.sqrt q * Real.cos θ) • u n) := by
        simp only [v, map_smul, smul_comm (‖u n‖⁻¹), smul_sub]
      rw [h1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), mul_pow, inv_pow,
        inv_mul_eq_div]
      have hnum := radialApproxVec_residual_sq_le hG hq hreg o θ (Nat.le_add_left 1 n)
      have hden := radialApproxVec_norm_sq_ge hG hq hreg o θ (n + 1)
      have hden_pos : 0 < ((n + 1 : ℕ) : ℝ) / 4 * Real.sin θ ^ 2 := by positivity
      calc ‖G.adjOpCLM hreg (u n) - (2 * Real.sqrt q * Real.cos θ) • u n‖ ^ 2 / ‖u n‖ ^ 2
          ≤ (2 * (q : ℝ) + 3) / (((n + 1 : ℕ) : ℝ) / 4 * Real.sin θ ^ 2) :=
            div_le_div₀ (by positivity) hnum hden_pos hden
        _ = (4 * (2 * (q : ℝ) + 3) / Real.sin θ ^ 2) * (1 / ((n : ℝ) + 1)) := by
            push_cast; field_simp [hsin_pos.ne']
    · simpa only [mul_zero] using
        tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsq_tendsto.sqrt

/-- **Kesten's spectral theorem**: on any $(q + 1)$-regular tree with $q \ge 1$, the real spectrum
of the bounded adjacency operator `G.adjOpCLM hreg` on $\ell^2(V, \mathbb{R})$ is the interval
$[-2\sqrt{q}, 2\sqrt{q}]$. -/
theorem spectrum_adjOpCLM {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (hG : G.IsTree)
    {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) :
    spectrum ℝ (G.adjOpCLM hreg) = Set.Icc (-2 * Real.sqrt q) (2 * Real.sqrt q) := by
  refine Set.Subset.antisymm (G.spectrum_adjOpCLM_subset hG hq hreg) ?_
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  have hIoo : Set.Ioo (-2 * Real.sqrt q) (2 * Real.sqrt q) ⊆ spectrum ℝ (G.adjOpCLM hreg) := by
    intro lam ⟨hl, hu⟩
    let t : ℝ := lam / (2 * Real.sqrt q)
    have ht_gt : -1 < t := by rw [lt_div_iff₀ (by positivity)]; linarith
    have ht_lt : t < 1 := by rw [div_lt_iff₀ (by positivity)]; linarith
    let θ : ℝ := Real.arccos t
    have hcos : 2 * Real.sqrt q * Real.cos θ = lam := by
      rw [show Real.cos θ = t from Real.cos_arccos ht_gt.le ht_lt.le]
      dsimp only [t]; field_simp [hsqrt_pos.ne']
    rw [← hcos]
    exact (G.adjOpCLM hreg).approximatePointSpectrum_subset_spectrum
      (two_mul_sqrt_mul_cos_mem_approximatePointSpectrum G hG hq hreg
        (Real.arccos_pos.mpr ht_lt) (Real.arccos_lt_pi.mpr ht_gt))
  rw [← closure_Ioo (by linarith : (-2 * Real.sqrt q) ≠ 2 * Real.sqrt q)]
  exact (spectrum.isClosed ℝ (G.adjOpCLM hreg)).closure_subset_iff.mpr hIoo

/-- On any $(q + 1)$-regular tree with $q \ge 1$, the $\ell^2 \to \ell^2$ operator norm of
`SimpleGraph.adjOpCLM` equals $2\sqrt{q}$. -/
theorem norm_adjOpCLM_eq {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (hG : G.IsTree)
    {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) :
    ‖G.adjOpCLM hreg‖ = 2 * Real.sqrt q := by
  have _ : Nontrivial (lp (fun _ : V ↦ ℝ) 2) := nontrivial_l2_of_isTree hG
  refine le_antisymm (G.norm_adjOpCLM_le hG hq hreg) ?_
  have hmem : 2 * Real.sqrt q ∈ spectrum ℝ (G.adjOpCLM hreg) := by
    rw [G.spectrum_adjOpCLM hG hq hreg]
    exact ⟨by linarith [Real.sqrt_nonneg q], le_rfl⟩
  have hle := spectrum.norm_le_norm_of_mem hmem
  rwa [Real.norm_of_nonneg (by positivity)] at hle

/-- Exact real spectrum of the two-parameter generalized Laplacian
$\Delta_G^{a,b} = b \Delta_G - a I$ on any $(q + 1)$-regular tree with $q \ge 1$. -/
theorem spectrum_genCombLaplacianCLM {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.IsTree) {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) (a b : ℝ) :
    spectrum ℝ (G.genCombLaplacianCLM hreg a b) =
      Set.Icc (b * ((q : ℝ) + 1) - a - 2 * |b| * Real.sqrt q)
        (b * ((q : ℝ) + 1) - a + 2 * |b| * Real.sqrt q) := by
  have _ : Nontrivial (lp (fun _ : V ↦ ℝ) 2) := nontrivial_l2_of_isTree hG
  set c : ℝ := b * ((q : ℝ) + 1) - a
  have hform : G.genCombLaplacianCLM hreg a b =
      algebraMap ℝ (lp (fun _ : V ↦ ℝ) 2 →L[ℝ] lp (fun _ : V ↦ ℝ) 2) c - b • G.adjOpCLM hreg := by
    simpa only [Nat.cast_add, Nat.cast_one, c] using
      G.genCombLaplacianCLM_eq_algebraMap_sub_smul_adjOpCLM hreg a b
  rw [hform]
  ext μ
  have hshift : μ ∈ spectrum ℝ (algebraMap ℝ _ c - b • G.adjOpCLM hreg) ↔
      c - μ ∈ spectrum ℝ (b • G.adjOpCLM hreg) := by
    simp only [spectrum.mem_iff]
    refine not_congr ?_
    have halg : ∀ c₀ : ℝ, algebraMap ℝ (lp (fun _ : V ↦ ℝ) 2 →L[ℝ] lp (fun _ : V ↦ ℝ) 2) μ -
        (algebraMap ℝ _ c₀ - b • G.adjOpCLM hreg) =
        -(algebraMap ℝ _ (c₀ - μ) - b • G.adjOpCLM hreg) := fun c₀ ↦ by rw [map_sub]; abel
    rw [halg c, IsUnit.neg_iff]
  rw [hshift]
  rcases eq_or_ne b 0 with rfl | hb
  · rw [zero_smul]
    have hspec0 : spectrum ℝ (0 : lp (fun _ : V ↦ ℝ) 2 →L[ℝ] lp (fun _ : V ↦ ℝ) 2) = {0} := by
      simp
    rw [hspec0]
    simp only [abs_zero, mul_zero, zero_mul, sub_zero, add_zero, Set.Icc_self,
      Set.mem_singleton_iff]
    constructor <;> intro h <;> linarith
  · let bu : ℝˣ := Units.mk0 b hb
    have hsmul : c - μ ∈ spectrum ℝ (b • G.adjOpCLM hreg) ↔
        b⁻¹ * (c - μ) ∈ spectrum ℝ (G.adjOpCLM hreg) := by
      have heq : c - μ = bu • (b⁻¹ * (c - μ)) := by
        simp [bu, Units.smul_def, mul_inv_cancel_left₀ hb]
      conv_lhs => rw [heq, show b • G.adjOpCLM hreg = bu • G.adjOpCLM hreg from rfl]
      exact spectrum.smul_mem_smul_iff
    rw [hsmul, G.spectrum_adjOpCLM hG hq hreg, Set.mem_Icc, Set.mem_Icc]
    rcases lt_or_gt_of_ne hb with hb_neg | hb_pos
    · rw [abs_of_neg hb_neg]
      have hbinv : b⁻¹ < 0 := inv_lt_zero.mpr hb_neg
      constructor <;> intro ⟨h1, h2⟩
      · have m1 := mul_le_mul_of_nonpos_left h1 hb_neg.le
        have m2 := mul_le_mul_of_nonpos_left h2 hb_neg.le
        rw [mul_inv_cancel_left₀ hb] at m1 m2
        exact ⟨by linarith, by linarith⟩
      · have n1 : c - μ ≤ (-2 * Real.sqrt q) * b := by linarith
        have n2 : (2 * Real.sqrt q) * b ≤ c - μ := by linarith
        have p1 := mul_le_mul_of_nonpos_left n1 hbinv.le
        have p2 := mul_le_mul_of_nonpos_left n2 hbinv.le
        have e1 : b⁻¹ * ((-2 * Real.sqrt q) * b) = -2 * Real.sqrt q := by field_simp [hb]
        have e2 : b⁻¹ * ((2 * Real.sqrt q) * b) = 2 * Real.sqrt q := by field_simp [hb]
        rw [e1] at p1; rw [e2] at p2
        exact ⟨p1, p2⟩
    · rw [abs_of_pos hb_pos]
      constructor <;> intro ⟨h1, h2⟩
      · have m1 := mul_le_mul_of_nonneg_left h1 hb_pos.le
        have m2 := mul_le_mul_of_nonneg_left h2 hb_pos.le
        rw [mul_inv_cancel_left₀ hb] at m1 m2
        exact ⟨by linarith, by linarith⟩
      · refine ⟨(le_inv_mul_iff₀ hb_pos).mpr (by linarith),
          (inv_mul_le_iff₀ hb_pos).mpr (by linarith)⟩

/-- Exact real spectrum of the unnormalized combinatorial Laplacian $\Delta_G$ on any
$(q + 1)$-regular tree with $q \ge 1$. -/
theorem spectrum_combLaplacianCLM {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.IsTree) {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) :
    spectrum ℝ (G.combLaplacianCLM hreg) =
      Set.Icc ((q : ℝ) + 1 - 2 * Real.sqrt q) ((q : ℝ) + 1 + 2 * Real.sqrt q) := by
  rw [← G.genCombLaplacianCLM_zero_one hreg, G.spectrum_genCombLaplacianCLM hG hq hreg 0 1]
  simp

/-- Exact $\ell^2 \to \ell^2$ operator norm of `SimpleGraph.genCombLaplacianCLM` on any
$(q + 1)$-regular tree with $q \ge 1$. -/
theorem norm_genCombLaplacianCLM {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.IsTree) {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) (a b : ℝ) :
    ‖G.genCombLaplacianCLM hreg a b‖ =
      |b * ((q : ℝ) + 1) - a| + 2 * |b| * Real.sqrt q := by
  have _ : Nontrivial (lp (fun _ : V ↦ ℝ) 2) := nontrivial_l2_of_isTree hG
  set c : ℝ := b * ((q : ℝ) + 1) - a
  set R : ℝ := 2 * |b| * Real.sqrt q
  have hR : 0 ≤ R := by positivity
  refine le_antisymm ?_ ?_
  · have hform : G.genCombLaplacianCLM hreg a b =
        algebraMap ℝ (lp (fun _ : V ↦ ℝ) 2 →L[ℝ] lp (fun _ : V ↦ ℝ) 2) c - b • G.adjOpCLM hreg := by
      simpa only [Nat.cast_add, Nat.cast_one, c] using
        G.genCombLaplacianCLM_eq_algebraMap_sub_smul_adjOpCLM hreg a b
    rw [hform]
    calc ‖algebraMap ℝ (lp (fun _ : V ↦ ℝ) 2 →L[ℝ] lp (fun _ : V ↦ ℝ) 2) c - b • G.adjOpCLM hreg‖
        ≤ ‖algebraMap ℝ (lp (fun _ : V ↦ ℝ) 2 →L[ℝ] lp (fun _ : V ↦ ℝ) 2) c‖ +
            ‖b • G.adjOpCLM hreg‖ := norm_sub_le _ _
      _ = |c| + |b| * ‖G.adjOpCLM hreg‖ := by
          rw [norm_algebraMap', Real.norm_eq_abs, norm_smul, Real.norm_eq_abs]
      _ = |c| + R := by rw [G.norm_adjOpCLM_eq hG hq hreg]; dsimp only [R]; ring
  · have hspec := G.spectrum_genCombLaplacianCLM hG hq hreg a b
    have hmem_hi : c + R ∈ spectrum ℝ (G.genCombLaplacianCLM hreg a b) := by
      rw [hspec]; exact ⟨by linarith, le_rfl⟩
    have hmem_lo : c - R ∈ spectrum ℝ (G.genCombLaplacianCLM hreg a b) := by
      rw [hspec]; exact ⟨le_rfl, by linarith⟩
    have hhi : |c + R| ≤ ‖G.genCombLaplacianCLM hreg a b‖ := by
      simpa only [Real.norm_eq_abs] using spectrum.norm_le_norm_of_mem hmem_hi
    have hlo : |c - R| ≤ ‖G.genCombLaplacianCLM hreg a b‖ := by
      simpa only [Real.norm_eq_abs] using spectrum.norm_le_norm_of_mem hmem_lo
    rcases le_or_gt 0 c with hc | hc
    · rw [abs_of_nonneg hc]; exact (le_abs_self (c + R)).trans hhi
    · rw [abs_of_neg hc]; exact (show -c + R ≤ |c - R| by linarith [neg_le_abs (c - R)]).trans hlo

/-- Exact $\ell^2 \to \ell^2$ operator norm of `SimpleGraph.combLaplacianCLM` on any
$(q + 1)$-regular tree with $q \ge 1$. -/
theorem norm_combLaplacianCLM_eq {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.IsTree) {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) :
    ‖G.combLaplacianCLM hreg‖ = (q : ℝ) + 1 + 2 * Real.sqrt q := by
  rw [← G.genCombLaplacianCLM_zero_one hreg, G.norm_genCombLaplacianCLM hG hq hreg 0 1]
  have hpos : 0 ≤ (q : ℝ) + 1 := by positivity
  simp [abs_of_nonneg hpos]

/-- Necessary and sufficient condition for positive semidefiniteness of the generalized Laplacian
$\Delta_G^{a,b}$ on $\ell^2(V, \mathbb{R})$ on any $(q + 1)$-regular tree with $q \ge 1$. -/
theorem inner_genCombLaplacianCLM_nonneg_iff {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.IsTree) {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) (a b : ℝ) :
    (∀ f : lp (fun _ : V ↦ ℝ) 2, 0 ≤ ⟪G.genCombLaplacianCLM hreg a b f, f⟫_ℝ) ↔
      2 * |b| * Real.sqrt q ≤ b * ((q : ℝ) + 1) - a := by
  let S := G.genCombLaplacianCLM hreg a b
  set c : ℝ := b * ((q : ℝ) + 1) - a
  set R : ℝ := 2 * |b| * Real.sqrt q
  have hR : 0 ≤ R := by positivity
  constructor
  · intro hpsd
    have hfront : c - R ∈ frontier (spectrum ℝ S) := by
      rw [G.spectrum_genCombLaplacianCLM hG hq hreg a b]
      refine ⟨subset_closure ⟨le_rfl, by linarith⟩, fun hint ↦ ?_⟩
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
      have hmem : c - R - ε / 2 ∈ Metric.ball (c - R) ε := by
        rw [Metric.mem_ball, Real.dist_eq, show c - R - ε / 2 - (c - R) = -(ε / 2) by ring,
          abs_neg, abs_of_pos (half_pos hε)]
        linarith
      have hle := (hball hmem).1
      linarith
    have hap := S.frontier_spectrum_subset_approximatePointSpectrum hfront
    obtain ⟨v, hv_unit, hv_res⟩ := (S.mem_approximatePointSpectrum_iff (c - R)).mp hap
    have hdiff : Tendsto (fun n ↦ ⟪S (v n) - (c - R) • v n, v n⟫_ℝ) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ by
          calc ‖⟪S (v n) - (c - R) • v n, v n⟫_ℝ‖
              ≤ ‖S (v n) - (c - R) • v n‖ * ‖v n‖ := norm_inner_le_norm _ _
            _ = ‖S (v n) - (c - R) • v n‖ := by rw [hv_unit n, mul_one])
        (by simpa only [norm_zero] using hv_res.norm)
    have hinn_lim : Tendsto (fun n ↦ ⟪S (v n), v n⟫_ℝ) atTop (𝓝 (c - R)) := by
      have heq (n : ℕ) : ⟪S (v n), v n⟫_ℝ = ⟪S (v n) - (c - R) • v n, v n⟫_ℝ + (c - R) := by
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv_unit n]; ring
      simpa only [zero_add, ← heq] using hdiff.add_const (c - R)
    have hge0 : 0 ≤ c - R := ge_of_tendsto hinn_lim (Eventually.of_forall fun n ↦ hpsd (v n))
    linarith
  · intro hc f
    have hform := congrArg (fun L ↦ ⟪L f, f⟫_ℝ)
      (G.genCombLaplacianCLM_eq_algebraMap_sub_smul_adjOpCLM hreg a b)
    rw [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, smul_apply, one_apply_eq_self,
      inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      Nat.cast_add, Nat.cast_one] at hform
    have h1 : b * ⟪G.adjOpCLM hreg f, f⟫_ℝ ≤ |b| * |⟪G.adjOpCLM hreg f, f⟫_ℝ| := by
      rw [← abs_mul]; exact le_abs_self _
    have h2 : |b| * |⟪G.adjOpCLM hreg f, f⟫_ℝ| ≤ R * ‖f‖ ^ 2 := by
      calc |b| * |⟪G.adjOpCLM hreg f, f⟫_ℝ|
          ≤ |b| * (2 * Real.sqrt q * ‖f‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (G.abs_inner_adjOpCLM_le hG hq hreg f) (abs_nonneg b)
        _ = R * ‖f‖ ^ 2 := by dsimp only [R]; ring
    have h3 : R * ‖f‖ ^ 2 ≤ c * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg ‖f‖)
    change 0 ≤ ⟪G.genCombLaplacianCLM hreg a b f, f⟫_ℝ
    linarith

/-- Coercivity / spectral-gap lower bound for the combinatorial Laplacian on a $(q + 1)$-regular
tree ($q \ge 1$): $\langle \Delta_G f, f \rangle_{\ell^2} \ge (\sqrt{q} - 1)^2 \|f\|_{\ell^2}^2$. -/
theorem inner_combLaplacianCLM_ge {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hG : G.IsTree) {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1))
    (f : lp (fun _ : V ↦ ℝ) 2) :
    (Real.sqrt q - 1) ^ 2 * ‖f‖ ^ 2 ≤ ⟪G.combLaplacianCLM hreg f, f⟫_ℝ := by
  have hsq : Real.sqrt q ^ 2 = (q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg q)
  have hadj := (le_abs_self _).trans (G.abs_inner_adjOpCLM_le hG hq hreg f)
  simp only [combLaplacianCLM_def, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, Nat.cast_add, Nat.cast_one]
  nlinarith

end RegularTreeSpectrum

/-! ### 4. Concrete Witnesses on Canonical Regular Trees $\mathbb{T}^d$ -/

section ConcreteWitnesses

/-- Specialization of Kesten's theorem to the canonical $(q + 1)$-regular tree
`SimpleGraph.regularTreeGraph (q + 1)` for every $q \ge 1$. -/
theorem spectrum_adjOpCLM_regularTreeGraph {q : ℕ} (hq : 1 ≤ q) :
    spectrum ℝ ((regularTreeGraph (q + 1)).adjOpCLM (isRegularOfDegree_regularTreeGraph (q + 1))) =
      Set.Icc (-2 * Real.sqrt q) (2 * Real.sqrt q) :=
  (regularTreeGraph (q + 1)).spectrum_adjOpCLM (isTree_regularTreeGraph (q + 1)) hq
    (isRegularOfDegree_regularTreeGraph (q + 1))

/-- On the canonical $2$-regular tree $\mathbb{T}^2$ (`q = 1`, isomorphic to the integer line),
the real adjacency spectrum is $[-2, 2]$. -/
theorem spectrum_adjOpCLM_regularTreeGraph_two :
    spectrum ℝ ((regularTreeGraph 2).adjOpCLM (isRegularOfDegree_regularTreeGraph 2)) =
      Set.Icc (-2) 2 := by
  simpa using spectrum_adjOpCLM_regularTreeGraph (q := 1) le_rfl

/-- On the canonical $2$-regular tree $\mathbb{T}^2$ (`q = 1`), the adjacency operator norm is
$2$. -/
theorem norm_adjOpCLM_regularTreeGraph_two :
    ‖(regularTreeGraph 2).adjOpCLM (isRegularOfDegree_regularTreeGraph 2)‖ = 2 := by
  simpa using (regularTreeGraph 2).norm_adjOpCLM_eq (isTree_regularTreeGraph 2) (q := 1) le_rfl
    (isRegularOfDegree_regularTreeGraph 2)

/-- On the canonical $2$-regular tree $\mathbb{T}^2$ (`q = 1`), the real combinatorial Laplacian
spectrum is $[0, 4]$ (zero spectral gap). -/
theorem spectrum_combLaplacianCLM_regularTreeGraph_two :
    spectrum ℝ ((regularTreeGraph 2).combLaplacianCLM (isRegularOfDegree_regularTreeGraph 2)) =
      Set.Icc 0 4 := by
  have h := (regularTreeGraph 2).spectrum_combLaplacianCLM (isTree_regularTreeGraph 2) (q := 1)
    le_rfl (isRegularOfDegree_regularTreeGraph 2)
  norm_num at h; exact h

/-- On the canonical $3$-regular cubic tree $\mathbb{T}^3$ (`q = 2`), the real adjacency spectrum
is $[-2\sqrt{2}, 2\sqrt{2}]$. -/
theorem spectrum_adjOpCLM_regularTreeGraph_three :
    spectrum ℝ ((regularTreeGraph 3).adjOpCLM (isRegularOfDegree_regularTreeGraph 3)) =
      Set.Icc (-2 * Real.sqrt 2) (2 * Real.sqrt 2) := by
  simpa using spectrum_adjOpCLM_regularTreeGraph (q := 2) (by omega)

/-- On the canonical $3$-regular cubic tree $\mathbb{T}^3$ (`q = 2`), the adjacency operator norm
is $2\sqrt{2}$. -/
theorem norm_adjOpCLM_regularTreeGraph_three :
    ‖(regularTreeGraph 3).adjOpCLM (isRegularOfDegree_regularTreeGraph 3)‖ =
      2 * Real.sqrt 2 := by
  simpa using (regularTreeGraph 3).norm_adjOpCLM_eq (isTree_regularTreeGraph 3) (q := 2) (by omega)
    (isRegularOfDegree_regularTreeGraph 3)

/-- On the canonical $3$-regular cubic tree $\mathbb{T}^3$ (`q = 2`), the real combinatorial
Laplacian spectrum is $[3 - 2\sqrt{2}, 3 + 2\sqrt{2}]$ with strictly positive spectral gap
$3 - 2\sqrt{2} > 0$. -/
theorem spectrum_combLaplacianCLM_regularTreeGraph_three :
    spectrum ℝ ((regularTreeGraph 3).combLaplacianCLM (isRegularOfDegree_regularTreeGraph 3)) =
      Set.Icc (3 - 2 * Real.sqrt 2) (3 + 2 * Real.sqrt 2) ∧
      0 < 3 - 2 * Real.sqrt 2 := by
  refine ⟨?_, ?_⟩
  · have h := (regularTreeGraph 3).spectrum_combLaplacianCLM (isTree_regularTreeGraph 3) (q := 2)
      (by omega) (isRegularOfDegree_regularTreeGraph 3)
    norm_num at h; exact h
  · have hlt : 2 * Real.sqrt 2 < 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3),
        ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2)]
      refine Real.sqrt_lt_sqrt (by positivity) ?_
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    linarith

private lemma exists_pair_of_isTree_isRegularOfDegree_one {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : G.IsTree) (hreg : G.IsRegularOfDegree 1) :
    ∃ v₀ v₁ : V, v₀ ≠ v₁ ∧ G.neighborFinset v₀ = {v₁} ∧ G.neighborFinset v₁ = {v₀} ∧
      ∀ w : V, w = v₀ ∨ w = v₁ := by
  obtain ⟨v₀⟩ := hG.connected.nonempty
  have hcard0 : (G.neighborFinset v₀).card = 1 :=
    (G.card_neighborFinset_eq_degree v₀).trans (hreg v₀)
  obtain ⟨v₁, hnb0⟩ := Finset.card_eq_one.mp hcard0
  have hadj : G.Adj v₀ v₁ := (G.mem_neighborFinset v₀ v₁).mp (hnb0 ▸ Finset.mem_singleton_self v₁)
  have hv_ne : v₀ ≠ v₁ := hadj.ne
  have hnb1 : G.neighborFinset v₁ = {v₀} := by
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp ((G.card_neighborFinset_eq_degree v₁).trans (hreg v₁))
    have hv₀_mem : v₀ ∈ G.neighborFinset v₁ := (G.mem_neighborFinset v₁ v₀).mpr hadj.symm
    rw [hu, Finset.mem_singleton] at hv₀_mem
    exact hv₀_mem ▸ hu
  refine ⟨v₀, v₁, hv_ne, hnb0, hnb1, fun w ↦ ?_⟩
  cases hlen : G.vertexLength v₀ w with
  | zero => exact Or.inl ((hG.vertexLength_eq_zero_iff).mp hlen)
  | succ m =>
    cases m with
    | zero =>
      have hw_child : w ∈ hG.childrenFinset v₀ v₀ := by
        have hw_sph : w ∈ hG.sphereFinset v₀ 1 := (hG.mem_sphereFinset_iff).mpr hlen
        have hne : w ≠ v₀ := by rintro rfl; rw [vertexLength_self] at hlen; omega
        have hp : hG.treeParent v₀ w = v₀ := by
          have hp_len := hG.vertexLength_treeParent_add_one hne
          exact (hG.vertexLength_eq_zero_iff).mp (by omega)
        have hc := hG.isChild_treeParent hne
        rw [hp] at hc
        exact (hG.mem_childrenFinset_iff).mpr hc
      rw [← neighborFinset_root_eq_childrenFinset hG v₀, hnb0, Finset.mem_singleton] at hw_child
      exact Or.inr hw_child
    | succ k =>
      have hreg0 : G.IsRegularOfDegree (0 + 1) := hreg
      have hemp : hG.sphereFinset v₀ (k + 2) = ∅ := by
        simpa using hG.card_sphereFinset hreg0 v₀ (k + 2)
      have hw_mem : w ∈ hG.sphereFinset v₀ (k + 2) := (hG.mem_sphereFinset_iff).mpr hlen
      exact absurd hw_mem (hemp ▸ Finset.notMem_empty w)

/-- On the $1$-regular tree $\mathbb{T}^1 \cong K_2$ (`q = 0`), the real adjacency spectrum is the
disconnected two-point set `{-1, 1}`. -/
theorem spectrum_adjOpCLM_regularTreeGraph_one :
    spectrum ℝ ((regularTreeGraph 1).adjOpCLM (isRegularOfDegree_regularTreeGraph 1)) =
      {-1, 1} := by
  classical
  let G₁ := regularTreeGraph 1
  let T := G₁.adjOpCLM (isRegularOfDegree_regularTreeGraph 1)
  obtain ⟨v₀, v₁, hv_ne, hnb0, hnb1, hcases⟩ :=
    exists_pair_of_isTree_isRegularOfDegree_one (isTree_regularTreeGraph 1)
      (isRegularOfDegree_regularTreeGraph 1)
  have hT_v0 (f : lp (fun _ : RegularTreeVertex 1 ↦ ℝ) 2) : (T f : _ → ℝ) v₀ = f v₁ := by
    rw [G₁.adjOpCLM_apply, G₁.adjOp_def, hnb0, Finset.sum_singleton]
  have hT_v1 (f : lp (fun _ : RegularTreeVertex 1 ↦ ℝ) 2) : (T f : _ → ℝ) v₁ = f v₀ := by
    rw [G₁.adjOpCLM_apply, G₁.adjOp_def, hnb1, Finset.sum_singleton]
  ext μ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hμ
    by_contra hnot
    push Not at hnot
    have hμ2 : μ ^ 2 - 1 ≠ 0 := fun h0 ↦ by
      rcases sq_eq_one_iff.mp (sub_eq_zero.mp h0) with rfl | rfl
      · exact hnot.2 rfl
      · exact hnot.1 rfl
    let invOp := (μ ^ 2 - 1)⁻¹ •
      (algebraMap ℝ (lp (fun _ : RegularTreeVertex 1 ↦ ℝ) 2 →L[ℝ]
        lp (fun _ : RegularTreeVertex 1 ↦ ℝ) 2) μ + T)
    have heval_alg (f : lp (fun _ : RegularTreeVertex 1 ↦ ℝ) 2) (w : RegularTreeVertex 1) :
        ((algebraMap ℝ (lp (fun _ : RegularTreeVertex 1 ↦ ℝ) 2 →L[ℝ]
          lp (fun _ : RegularTreeVertex 1 ↦ ℝ) 2) μ - T) f : _ → ℝ) w =
          μ * f w - (T f : _ → ℝ) w := by
      rw [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, FunLike.coe_sub,
        Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have heval_inv (f : lp (fun _ : RegularTreeVertex 1 ↦ ℝ) 2) (w : RegularTreeVertex 1) :
        (invOp f : _ → ℝ) w = (μ ^ 2 - 1)⁻¹ * (μ * f w + (T f : _ → ℝ) w) := by
      rw [show invOp = (μ ^ 2 - 1)⁻¹ • (algebraMap ℝ _ μ + T) from rfl, smul_apply, add_apply,
        Algebra.algebraMap_eq_smul_one, smul_apply, smul_apply, one_apply_eq_self, smul_eq_mul,
        FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hmul1 : (algebraMap ℝ _ μ - T) * invOp = 1 := by
      ext f w
      rw [mul_apply_eq_comp, one_apply_eq_self, heval_alg, heval_inv]
      rcases hcases w with hw | hw
      · rw [hw, hT_v0, hT_v0, heval_inv, hT_v1]; field_simp [hμ2]; ring
      · rw [hw, hT_v1, hT_v1, heval_inv, hT_v0]; field_simp [hμ2]; ring
    have hmul2 : invOp * (algebraMap ℝ _ μ - T) = 1 := by
      ext f w
      rw [mul_apply_eq_comp, one_apply_eq_self, heval_inv, heval_alg]
      rcases hcases w with hw | hw
      · rw [hw, hT_v0, hT_v0, heval_alg, hT_v1]; field_simp [hμ2]; ring
      · rw [hw, hT_v1, hT_v1, heval_alg, hT_v0]; field_simp [hμ2]; ring
    exact hμ (spectrum.mem_resolventSet_of_left_right_inverse hmul1 hmul2)
  · rintro (rfl | rfl)
    · let f_neg : lp (fun _ : RegularTreeVertex 1 ↦ ℝ) 2 :=
        lp.single 2 v₀ 1 - lp.single 2 v₁ 1
      have hf_ne : f_neg ≠ 0 := fun h0 ↦ by
        have hev := congrArg (fun g : lp (fun _ : RegularTreeVertex 1 ↦ ℝ) 2 ↦ (g : _ → ℝ) v₀) h0
        simp [f_neg, lp.single_apply, hv_ne] at hev
      have heig : Module.End.HasEigenvalue T.toLinearMap (-1 : ℝ) := by
        refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hf_ne⟩
        rw [Module.End.mem_eigenspace_iff]
        ext w
        change (T f_neg : _ → ℝ) w = -1 * (f_neg : _ → ℝ) w
        rcases hcases w with rfl | rfl
        · rw [hT_v0]; simp [f_neg, lp.single_apply, hv_ne, hv_ne.symm]
        · rw [hT_v1]; simp [f_neg, lp.single_apply, hv_ne, hv_ne.symm]
      exact T.approximatePointSpectrum_subset_spectrum
        (T.mem_approximatePointSpectrum_of_hasEigenvalue heig)
    · let f_pos : lp (fun _ : RegularTreeVertex 1 ↦ ℝ) 2 :=
        lp.single 2 v₀ 1 + lp.single 2 v₁ 1
      have hf_ne : f_pos ≠ 0 := fun h0 ↦ by
        have hev := congrArg (fun g : lp (fun _ : RegularTreeVertex 1 ↦ ℝ) 2 ↦ (g : _ → ℝ) v₀) h0
        simp [f_pos, lp.single_apply, hv_ne] at hev
      have heig : Module.End.HasEigenvalue T.toLinearMap (1 : ℝ) := by
        refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hf_ne⟩
        rw [Module.End.mem_eigenspace_iff]
        ext w
        change (T f_pos : _ → ℝ) w = 1 * (f_pos : _ → ℝ) w
        rcases hcases w with rfl | rfl
        · rw [hT_v0]; simp [f_pos, lp.single_apply, hv_ne, hv_ne.symm]
        · rw [hT_v1]; simp [f_pos, lp.single_apply, hv_ne, hv_ne.symm]
      exact T.approximatePointSpectrum_subset_spectrum
        (T.mem_approximatePointSpectrum_of_hasEigenvalue heig)

/-- On the $1$-regular tree $\mathbb{T}^1 \cong K_2$ (`q = 0`), the adjacency operator norm is
$1$. -/
theorem norm_adjOpCLM_regularTreeGraph_one :
    ‖(regularTreeGraph 1).adjOpCLM (isRegularOfDegree_regularTreeGraph 1)‖ = 1 := by
  have _ : Nontrivial (lp (fun _ : RegularTreeVertex 1 ↦ ℝ) 2) :=
    nontrivial_l2_of_isTree (isTree_regularTreeGraph 1)
  refine le_antisymm ?_ ?_
  · simpa using (regularTreeGraph 1).norm_adjOpCLM_le_degree (isRegularOfDegree_regularTreeGraph 1)
  · have h1 : (1 : ℝ) ∈
        spectrum ℝ ((regularTreeGraph 1).adjOpCLM (isRegularOfDegree_regularTreeGraph 1)) := by
      rw [spectrum_adjOpCLM_regularTreeGraph_one]; simp
    simpa using spectrum.norm_le_norm_of_mem h1

/-- **Sharpness of `1 ≤ q` in Kesten's theorem**: on the $1$-regular tree `regularTreeGraph 1`
(`q = 0`, isomorphic to $K_2$), the real adjacency spectrum does not equal
`Set.Icc (-2 * Real.sqrt (0 : ℕ)) (2 * Real.sqrt (0 : ℕ))` (`= {0}`). -/
theorem spectrum_adjOpCLM_regularTreeGraph_one_ne_Icc :
    spectrum ℝ ((regularTreeGraph 1).adjOpCLM (isRegularOfDegree_regularTreeGraph 1)) ≠
      Set.Icc (-2 * Real.sqrt (0 : ℕ)) (2 * Real.sqrt (0 : ℕ)) := by
  rw [spectrum_adjOpCLM_regularTreeGraph_one]
  intro h
  have hmem : (1 : ℝ) ∈ ({-1, 1} : Set ℝ) := by simp
  rw [h] at hmem
  simp at hmem

end ConcreteWitnesses

end SimpleGraph
