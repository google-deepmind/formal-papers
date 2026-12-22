module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Combinatorial Averaging Operator, Graph Laplacian, Heat Semigroup, and Pointwise Heat Kernel

This module develops the functional-analytic and kernel-level foundations of continuous-time simple
random walk heat diffusion on locally finite graphs `G : SimpleGraph V` and regular trees:

1. **Combinatorial averaging and Laplacian operators**:
   `SimpleGraph.graphMeanOp` ($\mathcal{M}$) and `SimpleGraph.graphLaplacian`
   ($\mathcal{L} = I - \mathcal{M}$) on functions $V \to \mathbb{R}$, with linearity, constant-mode
   annihilation on non-isolated vertices, positivity, and maximum-modulus bounds.
2. **Boundedness on $\ell^p(V)$ and continuous-time heat semigroup $e^{-t\mathcal{L}}$**:
   for $d$-regular graphs `hG : G.IsRegularOfDegree d` and $1 \le p \le \infty$, the continuous
   linear contraction `SimpleGraph.graphMeanOpCLM` ($\|\mathcal{M}\|_{\ell^p \to \ell^p} \le 1$),
   bounded Laplacian `SimpleGraph.graphLaplacianCLM` ($\|\mathcal{L}\|_{\ell^p \to \ell^p} \le 2$),
   and uniformly continuous heat semigroup
   `SimpleGraph.graphHeatSemigroup` ($e^{-t\mathcal{L}} = e^{-t} e^{t\mathcal{M}}$), together with
   its identity at $t = 0$, semigroup law, contractive norm bound for $t \ge 0$, and norm-analytic
   heat equation $\partial_t (e^{-t\mathcal{L}} f) = -\mathcal{L}(e^{-t\mathcal{L}} f)$.
3. **Pointwise heat kernel $h_t(x, y)$**:
   `SimpleGraph.graphHeatKernel`, defined for arbitrary locally finite simple graphs via the
   Poissonized random-walk series
   $e^{-t} \sum_{n=0}^\infty \frac{t^n}{n!} (\mathcal{M}^n \delta_y)(x)$
   and identified on $d$-regular graphs with $(e^{-t\mathcal{L}} \delta_y)(x)$ on every $\ell^p(V)$
   ($1 \le p \le \infty$). We establish nonnegativity, strict positivity on connected graphs for
   $t > 0$, symmetry on regular graphs, pointwise heat equation, mass conservation
   $\sum_{y \in V} h_t(x, y) = 1$, kernel convolution representation
   $(e^{-t\mathcal{L}} f)(x) = \sum_{y \in V} h_t(x, y) f(y)$ for all $f \in \ell^p(V)$
   ($1 \le p \le \infty$), Chapman--Kolmogorov identity, graph-isomorphism invariance, and
   radiality $h_t(x_1, y_1) = h_t(x_2, y_2)$ whenever $d(x_1, y_1) = d(x_2, y_2)$ on any regular
   tree.

## Main declarations

* `SimpleGraph.graphMeanOp`, `SimpleGraph.graphMeanOp_def`, `SimpleGraph.graphLaplacian`,
  `SimpleGraph.graphLaplacian_def`: combinatorial neighbor-averaging operator $\mathcal{M}$ and
  Laplacian $\mathcal{L} = I - \mathcal{M}$.
* `SimpleGraph.graphMeanOpCLM`, `SimpleGraph.graphMeanOpCLM_def`,
  `SimpleGraph.norm_graphMeanOpCLM_le`, `SimpleGraph.graphLaplacianCLM`,
  `SimpleGraph.graphLaplacianCLM_def`, `SimpleGraph.norm_graphLaplacianCLM_le`: bounded $\ell^p(V)$
  realizations of $\mathcal{M}$ and $\mathcal{L}$ on $d$-regular graphs.
* `SimpleGraph.graphHeatSemigroup`, `SimpleGraph.graphHeatSemigroup_def`,
  `SimpleGraph.graphHeatSemigroup_eq_exp_neg_laplacian`, `SimpleGraph.graphHeatSemigroup_zero`,
  `SimpleGraph.graphHeatSemigroup_add`, `SimpleGraph.hasDerivAt_graphHeatSemigroup`,
  `SimpleGraph.hasDerivAt_graphHeatSemigroup_apply`: the continuous-time $\ell^p(V)$ heat semigroup
  $e^{-t\mathcal{L}} = e^{-t} e^{t\mathcal{M}}$ and its operator and vector heat equations.
* `SimpleGraph.walkKernel`, `SimpleGraph.walkKernel_def`, `SimpleGraph.graphHeatKernel`,
  `SimpleGraph.graphHeatKernel_def`, `SimpleGraph.graphHeatSemigroup_single_apply`,
  `SimpleGraph.graphHeatKernel_nonneg`, `SimpleGraph.graphHeatKernel_pos_of_reachable`,
  `SimpleGraph.graphHeatKernel_symm`, `SimpleGraph.hasDerivAt_graphHeatKernel`,
  `SimpleGraph.hasSum_graphHeatKernel`, `SimpleGraph.tsum_graphHeatKernel`,
  `SimpleGraph.hasSum_graphHeatSemigroup`, `SimpleGraph.tsum_graphHeatSemigroup`,
  `SimpleGraph.graphHeatKernel_add`, `SimpleGraph.graphHeatKernel_iso_invariant`,
  `SimpleGraph.exists_iso_of_isTree_isRegularOfDegree_dist_eq`,
  `SimpleGraph.graphHeatKernel_eq_of_dist_eq`,
  `SimpleGraph.isTree_and_graphHeatKernel_completeGraph_fin_two`: the $n$-step random-walk kernel,
  pointwise heat kernel $h_t(x, y)$, and their fundamental analytic, probabilistic, and geometric
  properties, together with a concrete witness on $K_2$.

## References

* Edagardo Álvarez, Marina Murillo-Arcila, Rodrigo Ponce, Juan C. Pozo, *Logarithmic Bramson
  correction for Fisher--KPP equations on homogeneous trees*, arXiv:2609.33805 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset NormedSpace
open scoped ENNReal NNReal Topology

namespace SimpleGraph

/-! ### 1. Combinatorial Averaging and Laplacian Operators -/

section PointwiseOperators

variable {V : Type*} (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]

/-- The combinatorial neighbor-averaging (Markov mean) operator $\mathcal{M}$ of a locally finite
simple graph `G`, defined by $(\mathcal{M} f)(x) = (\deg x)^{-1} \sum_{y \sim x} f(y)$ (taking the
value $0$ at isolated vertices). -/
noncomputable def graphMeanOp (f : V → ℝ) (x : V) : ℝ :=
  ((G.neighborFinset x).card : ℝ)⁻¹ * ∑ y ∈ G.neighborFinset x, f y

/-- Definitional unfolding of `SimpleGraph.graphMeanOp`. -/
theorem graphMeanOp_def (f : V → ℝ) (x : V) :
    G.graphMeanOp f x = ((G.neighborFinset x).card : ℝ)⁻¹ * ∑ y ∈ G.neighborFinset x, f y :=
  rfl

/-- The combinatorial random-walk Laplacian $\mathcal{L} = I - \mathcal{M}$ of a locally finite
simple graph `G`, defined by $(\mathcal{L} f)(x) = f(x) - (\mathcal{M} f)(x)$. -/
noncomputable def graphLaplacian (f : V → ℝ) (x : V) : ℝ :=
  f x - G.graphMeanOp f x

/-- Definitional unfolding of `SimpleGraph.graphLaplacian`. -/
theorem graphLaplacian_def (f : V → ℝ) (x : V) :
    G.graphLaplacian f x = f x - G.graphMeanOp f x :=
  rfl

@[simp, grind =]
theorem graphMeanOp_zero : G.graphMeanOp 0 = 0 := by ext x; simp [graphMeanOp_def]

@[simp]
theorem graphMeanOp_zero_apply (x : V) : G.graphMeanOp (fun _ ↦ 0) x = 0 := by
  simp [graphMeanOp_def]

@[simp, grind =]
theorem graphLaplacian_zero : G.graphLaplacian 0 = 0 := by ext x; simp [graphLaplacian_def]

@[simp]
theorem graphLaplacian_zero_apply (x : V) : G.graphLaplacian (fun _ ↦ 0) x = 0 := by
  simp [graphLaplacian_def]

/-- Additivity of `SimpleGraph.graphMeanOp`. -/
theorem graphMeanOp_add (f g : V → ℝ) :
    G.graphMeanOp (f + g) = G.graphMeanOp f + G.graphMeanOp g := by
  ext x; simp [graphMeanOp_def, Finset.sum_add_distrib, mul_add]

theorem graphMeanOp_add_apply (f g : V → ℝ) (x : V) :
    G.graphMeanOp (f + g) x = G.graphMeanOp f x + G.graphMeanOp g x :=
  congrFun (G.graphMeanOp_add f g) x

/-- Negation equivariance of `SimpleGraph.graphMeanOp`. -/
theorem graphMeanOp_neg (f : V → ℝ) : G.graphMeanOp (-f) = -G.graphMeanOp f := by
  ext x; simp [graphMeanOp_def]

/-- Subtraction equivariance of `SimpleGraph.graphMeanOp`. -/
theorem graphMeanOp_sub (f g : V → ℝ) :
    G.graphMeanOp (f - g) = G.graphMeanOp f - G.graphMeanOp g := by
  ext x; simp [graphMeanOp_def, Finset.sum_sub_distrib, mul_sub]

/-- Scalar-multiplication equivariance of `SimpleGraph.graphMeanOp`. -/
theorem graphMeanOp_smul (c : ℝ) (f : V → ℝ) :
    G.graphMeanOp (c • f) = c • G.graphMeanOp f := by
  ext x; simp [graphMeanOp_def, ← Finset.mul_sum, mul_left_comm]

/-- Additivity of `SimpleGraph.graphLaplacian`. -/
theorem graphLaplacian_add (f g : V → ℝ) :
    G.graphLaplacian (f + g) = G.graphLaplacian f + G.graphLaplacian g := by
  ext x; simp only [Pi.add_apply, graphLaplacian_def, graphMeanOp_add_apply]; ring

/-- Negation equivariance of `SimpleGraph.graphLaplacian`. -/
theorem graphLaplacian_neg (f : V → ℝ) : G.graphLaplacian (-f) = -G.graphLaplacian f := by
  ext x; simp only [Pi.neg_apply, graphLaplacian_def, congrFun (G.graphMeanOp_neg f) x]; ring

/-- Subtraction equivariance of `SimpleGraph.graphLaplacian`. -/
theorem graphLaplacian_sub (f g : V → ℝ) :
    G.graphLaplacian (f - g) = G.graphLaplacian f - G.graphLaplacian g := by
  ext x; simp only [Pi.sub_apply, graphLaplacian_def, congrFun (G.graphMeanOp_sub f g) x]; ring

/-- Scalar-multiplication equivariance of `SimpleGraph.graphLaplacian`. -/
theorem graphLaplacian_smul (c : ℝ) (f : V → ℝ) :
    G.graphLaplacian (c • f) = c • G.graphLaplacian f := by
  ext x; simp only [Pi.smul_apply, smul_eq_mul, graphLaplacian_def,
    congrFun (G.graphMeanOp_smul c f) x]; ring

/-- At any vertex `x` of positive degree, `graphMeanOp` preserves constant functions. -/
@[simp]
theorem graphMeanOp_const {x : V} (hx : 0 < G.degree x) (c : ℝ) :
    G.graphMeanOp (fun _ ↦ c) x = c := by
  have hcard : ((G.neighborFinset x).card : ℝ) ≠ 0 :=
    G.card_neighborFinset_eq_degree x ▸ Nat.cast_ne_zero.mpr hx.ne'
  rw [graphMeanOp_def, Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hcard]

/-- At any vertex `x` of positive degree, `graphLaplacian` annihilates constant functions. -/
@[simp]
theorem graphLaplacian_const {x : V} (hx : 0 < G.degree x) (c : ℝ) :
    G.graphLaplacian (fun _ ↦ c) x = 0 := by
  rw [graphLaplacian_def, G.graphMeanOp_const hx, sub_self]

/-- On a `d`-regular graph with `1 ≤ d`, `graphMeanOp` fixes every constant function. -/
theorem graphMeanOp_const_of_isRegularOfDegree {G : SimpleGraph V}
    [∀ v, Fintype (G.neighborSet v)] {d : ℕ} (hG : G.IsRegularOfDegree d) (hd : 1 ≤ d) (c : ℝ) :
    G.graphMeanOp (fun _ ↦ c) = fun _ ↦ c := by
  ext x; exact G.graphMeanOp_const (by rw [hG x]; omega) c

/-- On a `d`-regular graph with `1 ≤ d`, `graphLaplacian` annihilates every constant function. -/
theorem graphLaplacian_const_of_isRegularOfDegree {G : SimpleGraph V}
    [∀ v, Fintype (G.neighborSet v)] {d : ℕ} (hG : G.IsRegularOfDegree d) (hd : 1 ≤ d) (c : ℝ) :
    G.graphLaplacian (fun _ ↦ c) = 0 := by
  ext x; exact G.graphLaplacian_const (by rw [hG x]; omega) c

/-- Pointwise nonnegativity preservation of `SimpleGraph.graphMeanOp`. -/
theorem graphMeanOp_nonneg {f : V → ℝ} (hf : ∀ x, 0 ≤ f x) (x : V) : 0 ≤ G.graphMeanOp f x :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun y _ ↦ hf y)

/-- Pointwise monotonicity of `SimpleGraph.graphMeanOp`. -/
theorem graphMeanOp_mono {f g : V → ℝ} (hfg : ∀ x, f x ≤ g x) (x : V) :
    G.graphMeanOp f x ≤ G.graphMeanOp g x :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ hfg y) (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Pointwise triangle inequality $|\mathcal{M} f(x)| \le \mathcal{M}(|f|)(x)$. -/
theorem abs_graphMeanOp_le (f : V → ℝ) (x : V) :
    |G.graphMeanOp f x| ≤ G.graphMeanOp (fun y ↦ |f y|) x := by
  rw [graphMeanOp_def, graphMeanOp_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Pointwise upper bound $\mathcal{M} f(x) \le C$ for $C \ge 0$ when $f \le C$ everywhere. -/
theorem graphMeanOp_le_of_forall_le {f : V → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ y, f y ≤ C)
    (x : V) : G.graphMeanOp f x ≤ C := by
  by_cases hcard : (G.neighborFinset x).card = 0
  · simpa [graphMeanOp_def, hcard] using hC
  · exact (G.graphMeanOp_mono hf x).trans_eq
      (G.graphMeanOp_const (G.card_neighborFinset_eq_degree x ▸ Nat.pos_of_ne_zero hcard) C)

/-- Pointwise sup-norm contraction bound $\|\mathcal{M} f(x)\| \le C$ when $\|f(y)\| \le C$. -/
theorem norm_graphMeanOp_le_of_forall_le {f : V → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ y, ‖f y‖ ≤ C)
    (x : V) : ‖G.graphMeanOp f x‖ ≤ C := by
  rw [Real.norm_eq_abs]
  exact (G.abs_graphMeanOp_le f x).trans
    (G.graphMeanOp_le_of_forall_le hC (fun y ↦ by simpa only [Real.norm_eq_abs] using hf y) x)

/-- Graph isomorphisms intertwine `graphMeanOp`. -/
theorem graphMeanOp_comp_iso {W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    [∀ v, Fintype (G.neighborSet v)] [∀ w, Fintype (G'.neighborSet w)]
    (φ : G ≃g G') (f : W → ℝ) (x : V) :
    G.graphMeanOp (f ∘ φ) x = G'.graphMeanOp f (φ x) := by
  have hmem (y : V) : y ∈ G.neighborFinset x ↔ φ y ∈ G'.neighborFinset (φ x) := by
    simpa only [mem_neighborFinset, RelIso.coe_fn_toEquiv] using φ.map_adj_iff.symm
  simp only [graphMeanOp_def, Function.comp_apply, Finset.card_equiv φ.toEquiv hmem]
  exact congrArg _ (Finset.sum_equiv φ.toEquiv hmem fun _ _ ↦ rfl)

/-- Graph isomorphisms intertwine iterates of `graphMeanOp`. -/
theorem iterate_graphMeanOp_comp_iso {W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    [∀ v, Fintype (G.neighborSet v)] [∀ w, Fintype (G'.neighborSet w)]
    (φ : G ≃g G') (n : ℕ) (f : W → ℝ) (x : V) :
    (G.graphMeanOp^[n] (f ∘ φ)) x = (G'.graphMeanOp^[n] f) (φ x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← G.graphMeanOp_comp_iso φ]
    exact congrArg (fun g ↦ G.graphMeanOp g x) (funext ih)

end PointwiseOperators

/-! ### 2. Boundedness on $\ell^p(V)$ and Continuous-Time Heat Semigroup -/

section LpSemigroup

variable {V : Type*}

private lemma rpow_norm_graphMeanOp_le {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]
    (f : V → ℝ) {r : ℝ} (hr : 1 ≤ r) (x : V) :
    ‖G.graphMeanOp f x‖ ^ r ≤
      ((G.neighborFinset x).card : ℝ)⁻¹ * ∑ y ∈ G.neighborFinset x, ‖f y‖ ^ r := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  by_cases hcard : (G.neighborFinset x).card = 0
  · simp [graphMeanOp_def, hcard, Real.zero_rpow hr_pos.ne']
  · have hpos : (0 : ℝ) < (G.neighborFinset x).card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    have hle : ‖G.graphMeanOp f x‖ ≤
        ∑ y ∈ G.neighborFinset x, ((G.neighborFinset x).card : ℝ)⁻¹ * ‖f y‖ := by
      rw [Real.norm_eq_abs]
      exact (G.abs_graphMeanOp_le f x).trans_eq
        (by simp only [graphMeanOp_def, Real.norm_eq_abs, Finset.mul_sum])
    exact (Real.rpow_le_rpow (norm_nonneg _) hle hr_pos.le).trans
      ((Real.rpow_arith_mean_le_arith_mean_rpow (G.neighborFinset x)
        (fun _ ↦ ((G.neighborFinset x).card : ℝ)⁻¹) (fun y ↦ ‖f y‖)
        (fun _ _ ↦ inv_nonneg.mpr hpos.le)
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne'])
        (fun y _ ↦ norm_nonneg (f y)) hr).trans_eq (Finset.mul_sum _ _ _).symm)

private lemma sum_neighborFinset_le_of_degree_le {G : SimpleGraph V}
    [∀ v, Fintype (G.neighborSet v)] {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d)
    {g : V → ℝ} (hg : ∀ y, 0 ≤ g y) (s : Finset V) :
    ∃ t : Finset V, ∑ x ∈ s, ∑ y ∈ G.neighborFinset x, g y ≤ (d : ℝ) * ∑ y ∈ t, g y := by
  classical
  let t := s.biUnion fun v ↦ G.neighborFinset v
  have hswap : ∑ x ∈ s, ∑ y ∈ G.neighborFinset x, g y =
      ∑ y ∈ t, ((s.filter fun x ↦ y ∈ G.neighborFinset x).card : ℝ) * g y := by
    rw [Finset.sum_congr rfl fun x hx ↦ by
        rw [← Finset.inter_eq_right.mpr
          (Finset.subset_biUnion_of_mem (fun v ↦ G.neighborFinset v) hx), ← Finset.sum_ite_mem],
      Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine ⟨t, ?_⟩
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right ?_ (hg y)
  exact_mod_cast (Finset.card_le_card (fun x hx ↦ (G.mem_neighborFinset y x).mpr
    ((G.mem_neighborFinset x y).mp (Finset.mem_filter.mp hx).2).symm)).trans
      (G.card_neighborFinset_eq_degree y ▸ hdeg y)

/-- On any graph of uniformly bounded degree `∀ v, G.degree v ≤ d`, `graphMeanOp` preserves
$\ell^p(V)$ for every $1 \le p \le \infty$. -/
theorem memℓp_graphMeanOp_of_degree_le {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]
    {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : V → ℝ} (hf : Memℓp f p) :
    Memℓp (G.graphMeanOp f) p := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · obtain ⟨C, hC⟩ := hf.bddAbove
    refine memℓp_infty ⟨max C 0, fun _ ⟨x, hx⟩ ↦ hx ▸ ?_⟩
    exact G.norm_graphMeanOp_le_of_forall_le (le_max_right C 0)
      (fun y ↦ (hC ⟨y, rfl⟩).trans (le_max_left C 0)) x
  · have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)
    let g : lp (fun _ : V ↦ ℝ) p := ⟨f, hf⟩
    refine memℓp_gen' (C := (d : ℝ) * ‖g‖ ^ p.toReal) fun s ↦ ?_
    obtain ⟨t, ht⟩ := sum_neighborFinset_le_of_degree_le hdeg
      (fun y ↦ Real.rpow_nonneg (norm_nonneg (f y)) p.toReal) s
    refine (Finset.sum_le_sum fun x _ ↦ (rpow_norm_graphMeanOp_le f hp1 x).trans ?_).trans
      (ht.trans (mul_le_mul_of_nonneg_left
        (lp.sum_rpow_le_norm_rpow (zero_lt_one.trans_le hp1) g t) (Nat.cast_nonneg d)))
    have hnn : 0 ≤ ∑ y ∈ G.neighborFinset x, ‖f y‖ ^ p.toReal :=
      Finset.sum_nonneg fun y _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    by_cases hc : (G.neighborFinset x).card = 0
    · simpa [hc] using hnn
    · exact mul_le_of_le_one_left hnn
        (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hc)))

private lemma sum_rpow_graphMeanOp_le_of_isRegularOfDegree {G : SimpleGraph V}
    [∀ v, Fintype (G.neighborSet v)] {d : ℕ} (hG : G.IsRegularOfDegree d)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 ≤ p.toReal) (f : lp (fun _ : V ↦ ℝ) p) (s : Finset V) :
    ∑ x ∈ s, ‖G.graphMeanOp f x‖ ^ p.toReal ≤ ‖f‖ ^ p.toReal := by
  have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp1
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have hemp (x : V) : G.neighborFinset x = ∅ :=
      Finset.card_eq_zero.mp ((G.card_neighborFinset_eq_degree x).trans (hG x))
    simp only [graphMeanOp_def, hemp, Finset.card_empty, Nat.cast_zero, inv_zero,
      Finset.sum_empty, mul_zero, norm_zero, Real.zero_rpow hp_pos.ne', Finset.sum_const_zero]
    exact Real.rpow_nonneg (norm_nonneg f) _
  · obtain ⟨t, ht⟩ := sum_neighborFinset_le_of_degree_le (fun v ↦ (hG v).le)
      (fun y ↦ Real.rpow_nonneg (norm_nonneg (f y)) p.toReal) s
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    refine (Finset.sum_le_sum fun x _ ↦ rpow_norm_graphMeanOp_le f hp1 x).trans ?_
    rw [show (∑ x ∈ s, ((G.neighborFinset x).card : ℝ)⁻¹ *
          ∑ y ∈ G.neighborFinset x, ‖f y‖ ^ p.toReal) =
        (d : ℝ)⁻¹ * ∑ x ∈ s, ∑ y ∈ G.neighborFinset x, ‖f y‖ ^ p.toReal by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [G.card_neighborFinset_eq_degree, hG x]]
    exact (mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr (Nat.cast_nonneg d))).trans
      ((inv_mul_cancel_left₀ hd_ne _).trans_le (lp.sum_rpow_le_norm_rpow hp_pos f t))

/-- On a `d`-regular graph `G`, `graphMeanOp` acts as a continuous linear contraction on
$\ell^p(V)$ for every $1 \le p \le \infty$. -/
noncomputable def graphMeanOpCLM (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    {d : ℕ} (hG : G.IsRegularOfDegree d) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    lp (fun _ : V ↦ ℝ) p →L[ℝ] lp (fun _ : V ↦ ℝ) p :=
  LinearMap.mkContinuous
    { toFun f := ⟨G.graphMeanOp f, memℓp_graphMeanOp_of_degree_le (fun v ↦ (hG v).le) f.memℓp⟩
      map_add' f g := lp.ext (G.graphMeanOp_add f g)
      map_smul' c f := lp.ext (G.graphMeanOp_smul c f) }
    1 fun f ↦ by
      rw [one_mul]
      rcases eq_or_ne p ∞ with rfl | hp_top
      · exact lp.norm_le_of_forall_le (norm_nonneg f) fun x ↦
          G.norm_graphMeanOp_le_of_forall_le (norm_nonneg f)
            (fun y ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero f y) x
      · have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)
        exact lp.norm_le_of_forall_sum_le (zero_lt_one.trans_le hp1) (norm_nonneg f) fun s ↦
          sum_rpow_graphMeanOp_le_of_isRegularOfDegree hG hp1 f s

/-- Definitional characterization of `SimpleGraph.graphMeanOpCLM` by coordinatewise action. -/
theorem graphMeanOpCLM_def (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    {d : ℕ} (hG : G.IsRegularOfDegree d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : lp (fun _ : V ↦ ℝ) p) (x : V) :
    G.graphMeanOpCLM hG p f x = G.graphMeanOp f x := rfl

@[simp, grind =]
theorem graphMeanOpCLM_apply (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    {d : ℕ} (hG : G.IsRegularOfDegree d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : lp (fun _ : V ↦ ℝ) p) (x : V) :
    G.graphMeanOpCLM hG p f x = G.graphMeanOp f x := rfl

/-- Iterates of `graphMeanOpCLM` evaluate coordinatewise as iterates of `graphMeanOp`. -/
theorem pow_graphMeanOpCLM_apply (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    {d : ℕ} (hG : G.IsRegularOfDegree d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (n : ℕ) (f : lp (fun _ : V ↦ ℝ) p) (x : V) :
    ((G.graphMeanOpCLM hG p ^ n) f) x = (G.graphMeanOp^[n] f) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, graphMeanOpCLM_apply, Function.iterate_succ_apply']
    exact congrArg (fun g ↦ G.graphMeanOp g x) (funext ih)

/-- The averaging operator on a `d`-regular graph has $\ell^p \to \ell^p$ operator norm at most
$1$. -/
theorem norm_graphMeanOpCLM_le (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    {d : ℕ} (hG : G.IsRegularOfDegree d) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖G.graphMeanOpCLM hG p‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The bounded random-walk Laplacian $\mathcal{L} = I - \mathcal{M}$ on $\ell^p(V)$ for a
`d`-regular graph `G` and $1 \le p \le \infty$. -/
noncomputable def graphLaplacianCLM (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    {d : ℕ} (hG : G.IsRegularOfDegree d) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    lp (fun _ : V ↦ ℝ) p →L[ℝ] lp (fun _ : V ↦ ℝ) p :=
  ContinuousLinearMap.id ℝ (lp (fun _ : V ↦ ℝ) p) - G.graphMeanOpCLM hG p

/-- Definitional unfolding of `SimpleGraph.graphLaplacianCLM`. -/
theorem graphLaplacianCLM_def (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    {d : ℕ} (hG : G.IsRegularOfDegree d) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    G.graphLaplacianCLM hG p =
      ContinuousLinearMap.id ℝ (lp (fun _ : V ↦ ℝ) p) - G.graphMeanOpCLM hG p := rfl

@[simp, grind =]
theorem graphLaplacianCLM_apply (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    {d : ℕ} (hG : G.IsRegularOfDegree d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : lp (fun _ : V ↦ ℝ) p) (x : V) :
    G.graphLaplacianCLM hG p f x = G.graphLaplacian f x := rfl

/-- The Laplacian on a `d`-regular graph has $\ell^p \to \ell^p$ operator norm at most $2$. -/
theorem norm_graphLaplacianCLM_le (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    {d : ℕ} (hG : G.IsRegularOfDegree d) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖G.graphLaplacianCLM hG p‖ ≤ 2 := by
  rw [graphLaplacianCLM_def]
  exact (norm_sub_le _ _).trans
    ((add_le_add ContinuousLinearMap.norm_id_le (G.norm_graphMeanOpCLM_le hG p)).trans_eq
      (by norm_num))

/-- The continuous-time heat semigroup $e^{-t\mathcal{L}} = e^{-t} e^{t\mathcal{M}}$ on
$\ell^p(V)$ for a `d`-regular graph `G` and $1 \le p \le \infty$. -/
noncomputable def graphHeatSemigroup (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    {d : ℕ} (hG : G.IsRegularOfDegree d) (p : ℝ≥0∞) [Fact (1 ≤ p)] (t : ℝ) :
    lp (fun _ : V ↦ ℝ) p →L[ℝ] lp (fun _ : V ↦ ℝ) p :=
  Real.exp (-t) • NormedSpace.exp (t • G.graphMeanOpCLM hG p)

/-- Definitional unfolding of `SimpleGraph.graphHeatSemigroup`. -/
theorem graphHeatSemigroup_def (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    {d : ℕ} (hG : G.IsRegularOfDegree d) (p : ℝ≥0∞) [Fact (1 ≤ p)] (t : ℝ) :
    G.graphHeatSemigroup hG p t = Real.exp (-t) • NormedSpace.exp (t • G.graphMeanOpCLM hG p) :=
  rfl

/-- Equivalence of the Poissonized mean-operator definition $e^{-t} e^{t\mathcal{M}}$ and the
operator exponential $e^{-t\mathcal{L}}$ of $-\mathcal{L} = \mathcal{M} - I$. -/
theorem graphHeatSemigroup_eq_exp_neg_laplacian (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] {d : ℕ} (hG : G.IsRegularOfDegree d)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (t : ℝ) :
    G.graphHeatSemigroup hG p t = NormedSpace.exp ((-t) • G.graphLaplacianCLM hG p) := by
  let A := lp (fun _ : V ↦ ℝ) p →L[ℝ] lp (fun _ : V ↦ ℝ) p
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  have hsplit : (-t) • G.graphLaplacianCLM hG p = (-t) • (1 : A) + t • G.graphMeanOpCLM hG p := by
    rw [graphLaplacianCLM_def, ← ContinuousLinearMap.one_def, smul_sub, neg_smul, neg_smul,
      sub_neg_eq_add]
  have hcomm : Commute ((-t) • (1 : A)) (t • G.graphMeanOpCLM hG p) :=
    ((Commute.one_left _).smul_left (-t)).smul_right t
  rw [hsplit, NormedSpace.exp_add_of_commute hcomm, NormedSpace.exp_real_smul_one, smul_mul_assoc,
    one_mul, graphHeatSemigroup_def]

/-- At $t = 0$, the heat semigroup is the identity operator on $\ell^p(V)$. -/
@[simp]
theorem graphHeatSemigroup_zero (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    {d : ℕ} (hG : G.IsRegularOfDegree d) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    G.graphHeatSemigroup hG p 0 = ContinuousLinearMap.id ℝ (lp (fun _ : V ↦ ℝ) p) := by
  simp [graphHeatSemigroup_def, ContinuousLinearMap.one_def]

theorem graphHeatSemigroup_zero_apply (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    {d : ℕ} (hG : G.IsRegularOfDegree d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : lp (fun _ : V ↦ ℝ) p) :
    G.graphHeatSemigroup hG p 0 f = f := by simp [graphHeatSemigroup_zero]

/-- Semigroup law $e^{-(s+t)\mathcal{L}} = e^{-s\mathcal{L}} \circ e^{-t\mathcal{L}}$ on
$\ell^p(V)$ for all $s, t \in \mathbb{R}$. -/
theorem graphHeatSemigroup_add (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    {d : ℕ} (hG : G.IsRegularOfDegree d) (p : ℝ≥0∞) [Fact (1 ≤ p)] (s t : ℝ) :
    G.graphHeatSemigroup hG p (s + t) =
      (G.graphHeatSemigroup hG p s).comp (G.graphHeatSemigroup hG p t) := by
  rw [graphHeatSemigroup_def, graphHeatSemigroup_def, graphHeatSemigroup_def, neg_add, Real.exp_add,
    ContinuousLinearMap.exp_add_smul, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
    smul_smul, mul_comm]

theorem graphHeatSemigroup_add_apply (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    {d : ℕ} (hG : G.IsRegularOfDegree d) (p : ℝ≥0∞) [Fact (1 ≤ p)] (s t : ℝ)
    (f : lp (fun _ : V ↦ ℝ) p) :
    G.graphHeatSemigroup hG p (s + t) f =
      G.graphHeatSemigroup hG p s (G.graphHeatSemigroup hG p t f) := by
  rw [G.graphHeatSemigroup_add hG p s t, ContinuousLinearMap.comp_apply]

/-- For $t \ge 0$, `graphHeatSemigroup` is a contraction on $\ell^p(V)$. -/
theorem norm_graphHeatSemigroup_le_one (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    {d : ℕ} (hG : G.IsRegularOfDegree d) (p : ℝ≥0∞) [Fact (1 ≤ p)] {t : ℝ} (ht : 0 ≤ t) :
    ‖G.graphHeatSemigroup hG p t‖ ≤ 1 := by
  rw [graphHeatSemigroup_def, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have h1 : ‖(1 : lp (fun _ : V ↦ ℝ) p →L[ℝ] lp (fun _ : V ↦ ℝ) p)‖ ≤ 1 :=
    ContinuousLinearMap.norm_id_le
  have hexp : ‖NormedSpace.exp (t • G.graphMeanOpCLM hG p)‖ ≤ Real.exp t := by
    refine (TauCeti.norm_exp_smul_le h1 (G.graphMeanOpCLM hG p) t).trans ?_
    rw [Real.norm_of_nonneg ht, Real.exp_le_exp]
    exact mul_le_of_le_one_left ht (G.norm_graphMeanOpCLM_le hG p)
  exact (mul_le_mul_of_nonneg_left hexp (Real.exp_nonneg _)).trans_eq
    (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])

/-- Operator-norm heat equation $\frac{d}{dt} e^{-t\mathcal{L}} = -\mathcal{L} e^{-t\mathcal{L}}$
on $\ell^p(V)$. -/
theorem hasDerivAt_graphHeatSemigroup (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    {d : ℕ} (hG : G.IsRegularOfDegree d) (p : ℝ≥0∞) [Fact (1 ≤ p)] (t : ℝ) :
    HasDerivAt (G.graphHeatSemigroup hG p)
      (-(G.graphLaplacianCLM hG p).comp (G.graphHeatSemigroup hG p t)) t := by
  have hfun : G.graphHeatSemigroup hG p =
      fun u : ℝ ↦ NormedSpace.exp (u • (-G.graphLaplacianCLM hG p)) := by
    ext u f x
    rw [G.graphHeatSemigroup_eq_exp_neg_laplacian hG p u, smul_neg, neg_smul]
  rw [hfun]
  refine (hasDerivAt_exp_smul_const' (-G.graphLaplacianCLM hG p) t).congr_deriv ?_
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.neg_comp]

/-- Strong $\ell^p(V)$ heat equation $(\partial_t + \mathcal{L})(e^{-t\mathcal{L}} f) = 0$ for any
initial datum $f \in \ell^p(V)$. -/
theorem hasDerivAt_graphHeatSemigroup_apply (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    {d : ℕ} (hG : G.IsRegularOfDegree d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : lp (fun _ : V ↦ ℝ) p) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ G.graphHeatSemigroup hG p u f)
      (-G.graphLaplacianCLM hG p (G.graphHeatSemigroup hG p t f)) t := by
  simpa using (G.hasDerivAt_graphHeatSemigroup hG p t).clm_apply (hasDerivAt_const t f)

end LpSemigroup

/-! ### 3. Pointwise Heat Kernel $h_t(x, y)$ -/

section HeatKernel

variable {V : Type*}

/-- The $n$-step simple random walk transition kernel $p_n(x, y) = (\mathcal{M}^n \delta_y)(x)$ on
a locally finite simple graph `G`. -/
noncomputable def walkKernel (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    (n : ℕ) (x y : V) : ℝ :=
  (G.graphMeanOp^[n] (@Pi.single V (fun _ ↦ ℝ) _ (Classical.decEq V) y 1)) x

/-- Definitional characterization of `SimpleGraph.walkKernel`. -/
theorem walkKernel_def (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    [DecidableEq V] (n : ℕ) (x y : V) :
    G.walkKernel n x y = (G.graphMeanOp^[n] (Pi.single (M := fun _ : V ↦ ℝ) y 1)) x := by
  have hsingle : @Pi.single V (fun _ ↦ ℝ) _ (Classical.decEq V) y 1 =
      Pi.single (M := fun _ : V ↦ ℝ) y 1 := by ext z; simp [Pi.single_apply]
  rw [walkKernel, hsingle]

private noncomputable def walkBall (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)] :
    ℕ → V → Finset V
  | 0, x => {x}
  | n + 1, x => by classical exact (G.neighborFinset x).biUnion (walkBall G n)

/-- At $n = 0$, the walk kernel is the Kronecker delta $\delta_{x, y}$. -/
@[simp]
theorem walkKernel_zero (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    [DecidableEq V] (x y : V) :
    G.walkKernel 0 x y = if x = y then 1 else 0 := by
  rw [G.walkKernel_def, Function.iterate_zero_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [Pi.single_eq_of_ne hxy, ite_eq_right hxy]

/-- One-step Chapman--Kolmogorov recursion for `walkKernel`. -/
theorem walkKernel_succ (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    (n : ℕ) (x y : V) :
    G.walkKernel (n + 1) x y =
      ((G.neighborFinset x).card : ℝ)⁻¹ * ∑ z ∈ G.neighborFinset x, G.walkKernel n z y := by
  simp only [walkKernel, Function.iterate_succ_apply', graphMeanOp_def]

/-- Nonnegativity of the $n$-step random walk transition kernel. -/
theorem walkKernel_nonneg (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    (n : ℕ) (x y : V) : 0 ≤ G.walkKernel n x y := by
  classical
  induction n generalizing x with
  | zero => rw [G.walkKernel_zero]; split_ifs <;> norm_num
  | succ n ih =>
    rw [G.walkKernel_succ]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun z _ ↦ ih z)

/-- Every $n$-step random walk transition probability is at most $1$. -/
theorem walkKernel_le_one (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    (n : ℕ) (x y : V) : G.walkKernel n x y ≤ 1 := by
  classical
  induction n generalizing x with
  | zero => rw [G.walkKernel_zero]; split_ifs <;> norm_num
  | succ n ih =>
    rw [G.walkKernel_succ, ← graphMeanOp_def]
    exact G.graphMeanOp_le_of_forall_le zero_le_one ih x

private lemma walkKernel_eq_zero_of_notMem (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    (n : ℕ) (x y : V) (hy : y ∉ walkBall G n x) : G.walkKernel n x y = 0 := by
  classical
  induction n generalizing x with
  | zero =>
    rw [G.walkKernel_zero, ite_eq_right (fun h ↦ hy (by simp [walkBall, h]))]
  | succ n ih =>
    rw [G.walkKernel_succ, Finset.sum_eq_zero fun z hz ↦ ih z fun hyz ↦ hy
      (Finset.mem_biUnion.mpr ⟨z, hz, hyz⟩), mul_zero]

private lemma iterate_graphMeanOp_eq_sum_walkBall (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (n : ℕ) (g : V → ℝ) (x : V) :
    (G.graphMeanOp^[n] g) x = ∑ y ∈ walkBall G n x, G.walkKernel n x y * g y := by
  classical
  induction n generalizing x with
  | zero => simp [walkBall, walkKernel_zero]
  | succ n ih =>
    let S := (G.neighborFinset x).biUnion (walkBall G n)
    have hS : walkBall G (n + 1) x = S := by simp [walkBall, S]
    rw [Function.iterate_succ_apply', graphMeanOp_def, hS]
    have hexpand : ∀ z ∈ G.neighborFinset x,
        (G.graphMeanOp^[n] g) z = ∑ y ∈ S, G.walkKernel n z y * g y := fun z hz ↦ by
      rw [ih z]
      refine Finset.sum_subset (Finset.subset_biUnion_of_mem (walkBall G n) hz) fun y _ hyz ↦ ?_
      rw [walkKernel_eq_zero_of_notMem G n z y hyz, zero_mul]
    rw [Finset.sum_congr rfl hexpand, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.sum_mul, ← mul_assoc, G.walkKernel_succ]

private lemma hasSum_walkKernel_mul (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    (n : ℕ) (g : V → ℝ) (x : V) :
    HasSum (fun y ↦ G.walkKernel n x y * g y) ((G.graphMeanOp^[n] g) x) := by
  rw [iterate_graphMeanOp_eq_sum_walkBall]
  exact hasSum_sum_of_ne_finset_zero fun y hy ↦ by
    rw [walkKernel_eq_zero_of_notMem G n x y hy, zero_mul]

private lemma hasSum_walkKernel (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    (n : ℕ) (x : V) :
    HasSum (fun y ↦ G.walkKernel n x y) ((G.graphMeanOp^[n] (fun _ ↦ 1)) x) := by
  simpa using hasSum_walkKernel_mul G n (fun _ ↦ 1) x

private lemma tsum_walkKernel_le_one (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    (n : ℕ) (x : V) : ∑' y, G.walkKernel n x y ≤ 1 := by
  rw [(hasSum_walkKernel G n x).tsum_eq]
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact G.graphMeanOp_le_of_forall_le zero_le_one ih x

private lemma iterate_graphMeanOp_const_one {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]
    (hpos : ∀ v, 0 < G.degree v) (n : ℕ) :
    G.graphMeanOp^[n] (fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ', Function.comp_apply, ih]
    ext x; exact G.graphMeanOp_const (hpos x) 1

/-- Symmetry of the $n$-step random walk kernel on a `d`-regular graph. -/
theorem walkKernel_symm (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    {d : ℕ} (hG : G.IsRegularOfDegree d) (n : ℕ) (x y : V) :
    G.walkKernel n x y = G.walkKernel n y x := by
  classical
  induction n generalizing x y with
  | zero =>
    rw [G.walkKernel_zero, G.walkKernel_zero]
    by_cases hxy : x = y <;> [subst hxy; skip] <;> simp [*, Ne.symm]
  | succ n ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · have hemp (v : V) : G.neighborFinset v = ∅ :=
        Finset.card_eq_zero.mp ((G.card_neighborFinset_eq_degree v).trans (hG v))
      simp [walkKernel_succ, hemp]
    · have hcard (v : V) : ((G.neighborFinset v).card : ℝ) = d := by
        exact_mod_cast (G.card_neighborFinset_eq_degree v).trans (hG v)
      have h1 : G.walkKernel (n + 1) x y =
          (d : ℝ)⁻¹ * ∑ z ∈ G.neighborFinset x, G.walkKernel n y z := by
        rw [G.walkKernel_succ, hcard x]; exact congrArg _ (Finset.sum_congr rfl fun z _ ↦ ih z y)
      have hsingle (z : V) : G.graphMeanOp (Pi.single (M := fun _ : V ↦ ℝ) x 1) z =
          (d : ℝ)⁻¹ * (if z ∈ G.neighborFinset x then 1 else 0) := by
        rw [graphMeanOp_def, hcard z]; congr 1
        by_cases hzx : x ∈ G.neighborFinset z
        · have hxz : z ∈ G.neighborFinset x :=
            (G.mem_neighborFinset x z).mpr ((G.mem_neighborFinset z x).mp hzx).symm
          rw [ite_eq_left hxz, Finset.sum_eq_single x (fun w _ hwx ↦ Pi.single_eq_of_ne hwx 1)
            fun hnot ↦ absurd hzx hnot, Pi.single_eq_same]
        · have hxz : z ∉ G.neighborFinset x := fun h ↦
            hzx ((G.mem_neighborFinset z x).mpr ((G.mem_neighborFinset x z).mp h).symm)
          rw [ite_eq_right hxz]
          exact Finset.sum_eq_zero fun w hw ↦
            Pi.single_eq_of_ne (fun hwx ↦ by subst hwx; exact hzx hw) 1
      have h2 : G.walkKernel (n + 1) y x = (d : ℝ)⁻¹ * ∑ z ∈ walkBall G n y,
          if z ∈ G.neighborFinset x then G.walkKernel n y z else 0 := by
        rw [G.walkKernel_def, Function.iterate_succ_apply, iterate_graphMeanOp_eq_sum_walkBall,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [hsingle z]; split_ifs <;> ring
      rw [h1, h2]; congr 1; rw [← Finset.sum_filter]
      exact (Finset.sum_subset (fun z hz ↦ (Finset.mem_filter.mp hz).2) fun z hz hnot ↦
        walkKernel_eq_zero_of_notMem G n y z
          fun hmem ↦ hnot (Finset.mem_filter.mpr ⟨hmem, hz⟩)).symm

/-- Discrete Chapman--Kolmogorov identity for `walkKernel`. -/
theorem walkKernel_add (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    (m n : ℕ) (x y : V) :
    G.walkKernel (m + n) x y = ∑' z, G.walkKernel m x z * G.walkKernel n z y := by
  have hadd : G.walkKernel (m + n) x y = (G.graphMeanOp^[m] (fun z ↦ G.walkKernel n z y)) x := by
    simp only [walkKernel, Function.iterate_add_apply]
  rw [hadd, ← (hasSum_walkKernel_mul G m (fun z ↦ G.walkKernel n z y) x).tsum_eq]

private lemma hasSum_exp_abs_div_factorial (r : ℝ) :
    HasSum (fun n : ℕ ↦ r ^ n / (n.factorial : ℝ)) (Real.exp r) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) r).congr_fun fun n ↦ by
    rw [smul_eq_mul, div_eq_inv_mul]

private lemma summable_pow_div_factorial (r : ℝ) :
    Summable fun n : ℕ ↦ r ^ n / (n.factorial : ℝ) :=
  (hasSum_exp_abs_div_factorial r).summable

private lemma norm_pow_div_factorial_mul_walkKernel_le (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (t : ℝ) (n : ℕ) (x y : V) :
    ‖(t ^ n / (n.factorial : ℝ)) * G.walkKernel n x y‖ ≤ |t| ^ n / (n.factorial : ℝ) := by
  have hfac : 0 ≤ (n.factorial : ℝ) := Nat.cast_nonneg n.factorial
  have hwk : 0 ≤ G.walkKernel n x y := G.walkKernel_nonneg n x y
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_nonneg hfac, abs_of_nonneg hwk]
  exact mul_le_of_le_one_right (div_nonneg (pow_nonneg (abs_nonneg t) n) hfac)
    (G.walkKernel_le_one n x y)

private lemma summable_pow_div_factorial_mul_walkKernel (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (t : ℝ) (x y : V) :
    Summable fun n : ℕ ↦ (t ^ n / (n.factorial : ℝ)) * G.walkKernel n x y :=
  Summable.of_norm_bounded (summable_pow_div_factorial |t|) fun n ↦
    norm_pow_div_factorial_mul_walkKernel_le G t n x y

/-- The continuous-time pointwise heat kernel $h_t(x, y)$ of a locally finite simple graph `G`,
given by the Poissonized random-walk expansion
$h_t(x, y) = e^{-t} \sum_{n=0}^\infty \frac{t^n}{n!} (\mathcal{M}^n \delta_y)(x)$. -/
noncomputable def graphHeatKernel (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    (t : ℝ) (x y : V) : ℝ :=
  Real.exp (-t) * ∑' n : ℕ, (t ^ n / (n.factorial : ℝ)) * G.walkKernel n x y

/-- Definitional unfolding of `SimpleGraph.graphHeatKernel` in terms of `SimpleGraph.walkKernel`. -/
theorem graphHeatKernel_def (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    (t : ℝ) (x y : V) :
    G.graphHeatKernel t x y =
      Real.exp (-t) * ∑' n : ℕ, (t ^ n / (n.factorial : ℝ)) * G.walkKernel n x y :=
  rfl

/-- Explicit Poisson series formula for `SimpleGraph.graphHeatKernel` using `Pi.single`. -/
theorem graphHeatKernel_eq_tsum_single (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    [DecidableEq V] (t : ℝ) (x y : V) :
    G.graphHeatKernel t x y = Real.exp (-t) *
      ∑' n : ℕ, (t ^ n / (n.factorial : ℝ)) *
        (G.graphMeanOp^[n] (Pi.single (M := fun _ : V ↦ ℝ) y 1) x) := by
  simp only [graphHeatKernel_def, walkKernel_def]

/-- At $t = 0$, the heat kernel reduces to the Kronecker delta $\delta_{x, y}$. -/
@[simp]
theorem graphHeatKernel_zero (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    [DecidableEq V] (x y : V) :
    G.graphHeatKernel 0 x y = if x = y then 1 else 0 := by
  rw [graphHeatKernel_def, neg_zero, Real.exp_zero, one_mul,
    tsum_eq_single 0 fun n hn ↦ by simp [zero_pow hn]]
  simp [walkKernel_zero]

/-- Coordinatewise Poisson series expansion of `graphHeatSemigroup` on $\ell^p(V)$:
$(e^{-t\mathcal{L}} f)(x) = e^{-t} \sum_{n=0}^\infty \frac{t^n}{n!} (\mathcal{M}^n f)(x)$. -/
theorem graphHeatSemigroup_apply_eq_tsum (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    {d : ℕ} (hG : G.IsRegularOfDegree d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (t : ℝ) (f : lp (fun _ : V ↦ ℝ) p) (x : V) :
    G.graphHeatSemigroup hG p t f x =
      Real.exp (-t) * ∑' n : ℕ, (t ^ n / (n.factorial : ℝ)) * (G.graphMeanOp^[n] f x) := by
  have hop := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • G.graphMeanOpCLM hG p)
  let ev : (lp (fun _ : V ↦ ℝ) p →L[ℝ] lp (fun _ : V ↦ ℝ) p) →L[ℝ] ℝ :=
    (lp.evalCLM ℝ (fun _ : V ↦ ℝ) p x).comp
      (ContinuousLinearMap.apply ℝ (lp (fun _ : V ↦ ℝ) p) f)
  have hev : HasSum (fun n : ℕ ↦ (t ^ n / (n.factorial : ℝ)) * (G.graphMeanOp^[n] f x))
      (NormedSpace.exp (t • G.graphMeanOpCLM hG p) f x) :=
    (hop.mapL ev).congr_fun fun n ↦ by
      simp only [ev, ContinuousLinearMap.comp_apply, lp.evalCLM_apply,
        ContinuousLinearMap.apply_apply, smul_apply, smul_pow, smul_eq_mul,
        G.pow_graphMeanOpCLM_apply hG p n f x]; ring
  rw [graphHeatSemigroup_def, smul_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    ← hev.tsum_eq]

/-- On a `d`-regular graph, the pointwise heat kernel $h_t(x, y)$ coincides with
$(e^{-t\mathcal{L}} \delta_y)(x)$ on $\ell^p(V)$ for every $1 \le p \le \infty$. -/
@[simp]
theorem graphHeatSemigroup_single_apply (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    [DecidableEq V] {d : ℕ} (hG : G.IsRegularOfDegree d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (t : ℝ) (x y : V) :
    G.graphHeatSemigroup hG p t (lp.single p y 1) x = G.graphHeatKernel t x y := by
  rw [G.graphHeatSemigroup_apply_eq_tsum hG p t (lp.single p y 1) x,
    G.graphHeatKernel_eq_tsum_single, lp.coeFn_single]

/-- Nonnegativity of the pointwise heat kernel $h_t(x, y) \ge 0$ for all $t \ge 0$. -/
theorem graphHeatKernel_nonneg (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    {t : ℝ} (ht : 0 ≤ t) (x y : V) :
    0 ≤ G.graphHeatKernel t x y := by
  rw [graphHeatKernel_def]
  exact mul_nonneg (Real.exp_nonneg _) (tsum_nonneg fun n ↦
    mul_nonneg (div_nonneg (pow_nonneg ht n) (Nat.cast_nonneg _)) (G.walkKernel_nonneg n x y))

/-- On a `d`-regular graph, the heat kernel is symmetric: $h_t(x, y) = h_t(y, x)$ for all
$t \in \mathbb{R}$. -/
theorem graphHeatKernel_symm (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    {d : ℕ} (hG : G.IsRegularOfDegree d) (t : ℝ) (x y : V) :
    G.graphHeatKernel t x y = G.graphHeatKernel t y x := by
  simp only [graphHeatKernel_def, G.walkKernel_symm hG]

/-- Pointwise heat equation $\frac{d}{dt} h_t(x, y) = -(\mathcal{L}_x h_t(\cdot, y))(x)$ on any
locally finite simple graph. -/
theorem hasDerivAt_graphHeatKernel (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    (t : ℝ) (x y : V) :
    HasDerivAt (fun u : ℝ ↦ G.graphHeatKernel u x y)
      (-G.graphLaplacian (fun z ↦ G.graphHeatKernel t z y) x) t := by
  let R : ℝ := |t| + 1
  let g (n : ℕ) (u : ℝ) : ℝ := (u ^ n / (n.factorial : ℝ)) * G.walkKernel n x y
  let g' (n : ℕ) (u : ℝ) : ℝ :=
    if n = 0 then 0 else (u ^ (n - 1) / ((n - 1).factorial : ℝ)) * G.walkKernel n x y
  let bound (n : ℕ) : ℝ := if n = 0 then 0 else R ^ (n - 1) / ((n - 1).factorial : ℝ)
  have hbound_sum : Summable bound :=
    (summable_nat_add_iff 1).mp ((summable_pow_div_factorial R).congr fun _ ↦ rfl)
  have hg_deriv (n : ℕ) (u : ℝ) : HasDerivAt (g n) (g' n u) u := by
    rcases n with _ | m
    · simpa [g, g'] using hasDerivAt_const u (G.walkKernel 0 x y)
    · refine (((hasDerivAt_pow (m + 1) u).div_const ((m + 1).factorial : ℝ)).mul_const
        (G.walkKernel (m + 1) x y)).congr_deriv ?_
      have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ m
      have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      simp only [g', Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, hfac]; field_simp [hm_ne]
  let U : Set ℝ := Metric.ball (0 : ℝ) R
  have htU : t ∈ U := by
    simp only [U, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, R]; linarith
  have hg'_le (n : ℕ) (u : ℝ) (hu : u ∈ U) : ‖g' n u‖ ≤ bound n := by
    rcases n with _ | m
    · simp [g', bound]
    · have hu_le : |u| ≤ R := (by simpa [U, Metric.mem_ball, dist_zero_right] using hu : |u| < R).le
      have hfac : 0 ≤ (m.factorial : ℝ) := Nat.cast_nonneg m.factorial
      have hwk : 0 ≤ G.walkKernel (m + 1) x y := G.walkKernel_nonneg (m + 1) x y
      simp only [g', bound, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
        abs_of_nonneg hfac, abs_of_nonneg hwk]
      exact (mul_le_of_le_one_right (div_nonneg (pow_nonneg (abs_nonneg u) m) hfac)
        (G.walkKernel_le_one (m + 1) x y)).trans
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg u) hu_le m) hfac)
  have htsum_deriv : HasDerivAt (fun u : ℝ ↦ ∑' n : ℕ, g n u) (∑' n : ℕ, g' n t) t :=
    hasDerivAt_tsum_of_isPreconnected hbound_sum Metric.isOpen_ball (convex_ball 0 R).isPreconnected
      (fun n u _ ↦ hg_deriv n u) hg'_le htU
      (summable_pow_div_factorial_mul_walkKernel G t x y) htU
  have hsum_m : Summable fun m : ℕ ↦ (t ^ m / (m.factorial : ℝ)) * G.walkKernel (m + 1) x y := by
    refine Summable.of_norm_bounded (summable_pow_div_factorial |t|) fun m ↦ ?_
    have hfac : 0 ≤ (m.factorial : ℝ) := Nat.cast_nonneg m.factorial
    have hwk : 0 ≤ G.walkKernel (m + 1) x y := G.walkKernel_nonneg (m + 1) x y
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_nonneg hfac, abs_of_nonneg hwk]
    exact mul_le_of_le_one_right (div_nonneg (pow_nonneg (abs_nonneg t) m) hfac)
      (G.walkKernel_le_one (m + 1) x y)
  have hg'_eval : ∑' n : ℕ, g' n t =
      ∑' m : ℕ, (t ^ m / (m.factorial : ℝ)) * G.walkKernel (m + 1) x y := by
    rw [((summable_nat_add_iff 1).mp (hsum_m.congr fun _ ↦ rfl)).tsum_eq_zero_add]; simp [g']
  have hinner (m : ℕ) : (t ^ m / (m.factorial : ℝ)) * G.walkKernel (m + 1) x y =
      ((G.neighborFinset x).card : ℝ)⁻¹ *
        ∑ z ∈ G.neighborFinset x, (t ^ m / (m.factorial : ℝ)) * G.walkKernel m z y := by
    rw [G.walkKernel_succ, ← mul_left_comm, Finset.mul_sum]
  have hmean_tsum : Real.exp (-t) *
      ∑' m : ℕ, (t ^ m / (m.factorial : ℝ)) * G.walkKernel (m + 1) x y =
      G.graphMeanOp (fun z ↦ G.graphHeatKernel t z y) x := by
    simp_rw [hinner, tsum_mul_left]
    rw [Summable.tsum_finsetSum (fun z _ ↦ summable_pow_div_factorial_mul_walkKernel G t z y),
      ← mul_assoc, mul_comm (Real.exp (-t)), mul_assoc, Finset.mul_sum, graphMeanOp_def]; rfl
  have hexp_deriv : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
    simpa only [mul_neg, mul_one] using (hasDerivAt_neg t).exp
  refine ((hexp_deriv.mul htsum_deriv).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  rw [hg'_eval, graphLaplacian_def, ← hmean_tsum, graphHeatKernel_def]; dsimp only [g]; ring

private lemma summable_prod_real_of_nonneg {α β : Type*} {F : α × β → ℝ} (hnn : ∀ p, 0 ≤ F p)
    (hrow : ∀ a, Summable fun b ↦ F (a, b)) (hcol : Summable fun a ↦ ∑' b, F (a, b)) :
    Summable F := by
  classical
  refine summable_of_sum_le hnn (c := ∑' a, ∑' b, F (a, b)) fun u ↦ ?_
  have hsub : u ⊆ u.image Prod.fst ×ˢ u.image Prod.snd := fun p hp ↦
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ hnn p).trans
    ((Finset.sum_product _ _ _).trans_le
      ((Finset.sum_le_sum fun a _ ↦ (hrow a).sum_le_tsum _ fun b _ ↦ hnn (a, b)).trans
        (hcol.sum_le_tsum _ fun a _ ↦ tsum_nonneg fun b ↦ hnn (a, b))))

private lemma summable_uncurry_heatKernel_mul {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]
    (t : ℝ) (x : V) {g : V → ℝ} {C : ℝ} (hC : 0 ≤ C) (hg : ∀ y, |g y| ≤ C) :
    Summable (Function.uncurry fun (n : ℕ) (y : V) ↦
      Real.exp (-t) * ((t ^ n / (n.factorial : ℝ)) * (G.walkKernel n x y * g y))) := by
  let F : ℕ × V → ℝ := fun p ↦
    Real.exp (-t) * ((|t| ^ p.1 / (p.1.factorial : ℝ)) * (G.walkKernel p.1 x p.2 * C))
  have hF_nn (p : ℕ × V) : 0 ≤ F p :=
    mul_nonneg (Real.exp_nonneg _)
      (mul_nonneg (div_nonneg (pow_nonneg (abs_nonneg t) _) (Nat.cast_nonneg _))
        (mul_nonneg (G.walkKernel_nonneg p.1 x p.2) hC))
  have hF_row (n : ℕ) : Summable fun y : V ↦ F (n, y) :=
    (hasSum_sum_of_ne_finset_zero (s := walkBall G n x) fun y hy ↦ by
      dsimp only [F]; rw [walkKernel_eq_zero_of_notMem G n x y hy, zero_mul, mul_zero, mul_zero]
      ).summable
  have hF_col : Summable fun n : ℕ ↦ ∑' y : V, F (n, y) := by
    refine Summable.of_norm_bounded
      (((summable_pow_div_factorial |t|).mul_right C).mul_left (Real.exp (-t))) fun n ↦ ?_
    have hrow_eq : (∑' y : V, F (n, y)) =
        Real.exp (-t) * ((|t| ^ n / (n.factorial : ℝ)) * ((∑' y : V, G.walkKernel n x y) * C)) := by
      dsimp only [F]; rw [tsum_mul_left, tsum_mul_left, tsum_mul_right]
    rw [Real.norm_of_nonneg (tsum_nonneg fun y ↦ hF_nn (n, y)), hrow_eq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hC (tsum_walkKernel_le_one G n x))
        (div_nonneg (pow_nonneg (abs_nonneg t) n) (Nat.cast_nonneg _))) (Real.exp_nonneg _)
  refine Summable.of_norm_bounded (summable_prod_real_of_nonneg hF_nn hF_row hF_col) fun p ↦ ?_
  have hfac : 0 ≤ (p.1.factorial : ℝ) := Nat.cast_nonneg p.1.factorial
  have hwk : 0 ≤ G.walkKernel p.1 x p.2 := G.walkKernel_nonneg p.1 x p.2
  dsimp only [Function.uncurry, F]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_div, abs_pow,
    abs_of_nonneg (Real.exp_nonneg _), abs_of_nonneg hfac, abs_of_nonneg hwk]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hg p.2) hwk)
      (div_nonneg (pow_nonneg (abs_nonneg t) _) hfac)) (Real.exp_nonneg _)

/-- Mass conservation `HasSum` for the heat kernel on any graph with positive vertex degrees:
$\sum_{y \in V} h_t(x, y) = 1$ for every $t \in \mathbb{R}$ and $x \in V$. -/
theorem hasSum_graphHeatKernel_of_degree_pos {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]
    (hpos : ∀ v, 0 < G.degree v) (t : ℝ) (x : V) :
    HasSum (fun y ↦ G.graphHeatKernel t x y) 1 := by
  let H (n : ℕ) (y : V) : ℝ :=
    Real.exp (-t) * ((t ^ n / (n.factorial : ℝ)) * (G.walkKernel n x y * 1))
  have hH : Summable (Function.uncurry H) :=
    summable_uncurry_heatKernel_mul t x zero_le_one fun _ ↦ by norm_num
  have hcol (y : V) : HasSum (fun n : ℕ ↦ H n y) (G.graphHeatKernel t x y) := by
    rw [graphHeatKernel_def]
    exact ((summable_pow_div_factorial_mul_walkKernel G t x y).hasSum.mul_left
      (Real.exp (-t))).congr_fun fun n ↦ by simp [H]
  rw [(hH.prod_symm.prod.congr fun y ↦ (hcol y).tsum_eq).hasSum_iff,
    tsum_congr fun y ↦ (hcol y).tsum_eq.symm, hH.tsum_comm]
  have hrow (n : ℕ) : (∑' y : V, H n y) = Real.exp (-t) * (t ^ n / (n.factorial : ℝ)) := by
    simp only [H, mul_one, tsum_mul_left, (hasSum_walkKernel G n x).tsum_eq,
      iterate_graphMeanOp_const_one hpos n]
  simp_rw [hrow, tsum_mul_left, (hasSum_exp_abs_div_factorial t).tsum_eq]
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- On a `d`-regular graph with `1 ≤ d`, the heat kernel is a unit-mass kernel at every vertex:
`HasSum (fun y ↦ G.graphHeatKernel t x y) 1`. -/
theorem hasSum_graphHeatKernel (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    {d : ℕ} (hG : G.IsRegularOfDegree d) (hd : 1 ≤ d) (t : ℝ) (x : V) :
    HasSum (fun y ↦ G.graphHeatKernel t x y) 1 :=
  hasSum_graphHeatKernel_of_degree_pos (fun v ↦ by rw [hG v]; omega) t x

/-- On a `d`-regular graph with `1 ≤ d`, $\sum_{y \in V} h_t(x, y) = 1$ for all $t \in \mathbb{R}$
and $x \in V$. -/
theorem tsum_graphHeatKernel (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    {d : ℕ} (hG : G.IsRegularOfDegree d) (hd : 1 ≤ d) (t : ℝ) (x : V) :
    (∑' y, G.graphHeatKernel t x y) = 1 :=
  (G.hasSum_graphHeatKernel hG hd t x).tsum_eq

/-- Kernel convolution `HasSum` representation of the heat semigroup on $\ell^p(V)$ for every
$1 \le p \le \infty$:
`HasSum (fun y ↦ G.graphHeatKernel t x y * f y) (G.graphHeatSemigroup hG p t f x)`. -/
theorem hasSum_graphHeatSemigroup (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    {d : ℕ} (hG : G.IsRegularOfDegree d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (t : ℝ) (f : lp (fun _ : V ↦ ℝ) p) (x : V) :
    HasSum (fun y ↦ G.graphHeatKernel t x y * f y) (G.graphHeatSemigroup hG p t f x) := by
  have hp_ne : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hf_le (y : V) : |f y| ≤ ‖f‖ := by
    simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm hp_ne f y
  let H (n : ℕ) (y : V) : ℝ :=
    Real.exp (-t) * ((t ^ n / (n.factorial : ℝ)) * (G.walkKernel n x y * f y))
  have hH : Summable (Function.uncurry H) :=
    summable_uncurry_heatKernel_mul t x (norm_nonneg f) hf_le
  have hcol (y : V) : HasSum (fun n : ℕ ↦ H n y) (G.graphHeatKernel t x y * f y) := by
    rw [graphHeatKernel_def]
    exact (((summable_pow_div_factorial_mul_walkKernel G t x y).hasSum.mul_left
      (Real.exp (-t))).mul_right (f y)).congr_fun fun n ↦ by dsimp only [H]; ring
  rw [(hH.prod_symm.prod.congr fun y ↦ (hcol y).tsum_eq).hasSum_iff,
    tsum_congr fun y ↦ (hcol y).tsum_eq.symm, hH.tsum_comm,
    G.graphHeatSemigroup_apply_eq_tsum hG p t f x, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  dsimp only [H]; rw [tsum_mul_left, tsum_mul_left, (hasSum_walkKernel_mul G n f x).tsum_eq]

/-- Kernel convolution `tsum` formula $(e^{-t\mathcal{L}} f)(x) = \sum_{y \in V} h_t(x, y) f(y)$
for all $f \in \ell^p(V)$, $1 \le p \le \infty$, and $t \in \mathbb{R}$
. -/
theorem tsum_graphHeatSemigroup (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    {d : ℕ} (hG : G.IsRegularOfDegree d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (t : ℝ) (f : lp (fun _ : V ↦ ℝ) p) (x : V) :
    (∑' y, G.graphHeatKernel t x y * f y) = G.graphHeatSemigroup hG p t f x :=
  (G.hasSum_graphHeatSemigroup hG p t f x).tsum_eq

private lemma summable_uncurry_cauchy_walkKernel (G : SimpleGraph V)
    [∀ v, Fintype (G.neighborSet v)] (s t : ℝ) (x y : V) :
    Summable (Function.uncurry fun m n : ℕ ↦
      (s ^ m / (m.factorial : ℝ)) * (t ^ n / (n.factorial : ℝ)) * G.walkKernel (m + n) x y) := by
  let P (p : ℕ × ℕ) : ℝ := (|s| ^ p.1 / (p.1.factorial : ℝ)) * (|t| ^ p.2 / (p.2.factorial : ℝ))
  have hP_nn (p : ℕ × ℕ) : 0 ≤ P p :=
    mul_nonneg (div_nonneg (pow_nonneg (abs_nonneg s) _) (Nat.cast_nonneg _))
      (div_nonneg (pow_nonneg (abs_nonneg t) _) (Nat.cast_nonneg _))
  have hP_row (m : ℕ) : Summable fun n : ℕ ↦ P (m, n) :=
    (summable_pow_div_factorial |t|).mul_left (|s| ^ m / (m.factorial : ℝ))
  have hP_col : Summable fun m : ℕ ↦ ∑' n : ℕ, P (m, n) :=
    ((summable_pow_div_factorial |s|).mul_right
      (∑' n : ℕ, |t| ^ n / (n.factorial : ℝ))).congr fun m ↦ tsum_mul_left.symm
  refine Summable.of_norm_bounded (summable_prod_real_of_nonneg hP_nn hP_row hP_col) fun p ↦ ?_
  have hf1 : 0 ≤ (p.1.factorial : ℝ) := Nat.cast_nonneg p.1.factorial
  have hf2 : 0 ≤ (p.2.factorial : ℝ) := Nat.cast_nonneg p.2.factorial
  have hwk : 0 ≤ G.walkKernel (p.1 + p.2) x y := G.walkKernel_nonneg (p.1 + p.2) x y
  dsimp only [Function.uncurry, P]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_div, abs_pow, abs_pow,
    abs_of_nonneg hf1, abs_of_nonneg hf2, abs_of_nonneg hwk]
  exact mul_le_of_le_one_right (hP_nn p) (G.walkKernel_le_one (p.1 + p.2) x y)

/-- Chapman--Kolmogorov semigroup identity for the pointwise heat kernel on any locally finite
simple graph: $h_{s + t}(x, y) = \sum_{z \in V} h_s(x, z) h_t(z, y)$ for all $s, t \in \mathbb{R}$.
-/
theorem graphHeatKernel_add (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    (s t : ℝ) (x y : V) :
    G.graphHeatKernel (s + t) x y = ∑' z, G.graphHeatKernel s x z * G.graphHeatKernel t z y := by
  let g (z : V) : ℝ := G.graphHeatKernel t z y
  let C : ℝ := Real.exp (-t) * Real.exp |t|
  have hC : 0 ≤ C := mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  have hg_le (z : V) : |g z| ≤ C := by
    dsimp only [g, C]
    rw [graphHeatKernel_def, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    have hexp_abs := hasSum_exp_abs_div_factorial |t|
    have hsum_zy := summable_pow_div_factorial_mul_walkKernel G t z y
    exact (Real.norm_eq_abs _).symm.trans_le ((norm_tsum_le_tsum_norm hsum_zy.norm).trans
      ((Summable.tsum_le_tsum (fun n ↦ norm_pow_div_factorial_mul_walkKernel_le G t n z y)
        hsum_zy.norm hexp_abs.summable).trans_eq hexp_abs.tsum_eq))
  let H (m : ℕ) (z : V) : ℝ :=
    Real.exp (-s) * ((s ^ m / (m.factorial : ℝ)) * (G.walkKernel m x z * g z))
  have hH_uncurry : Summable (Function.uncurry H) := summable_uncurry_heatKernel_mul s x hC hg_le
  have hcol (z : V) : HasSum (fun m : ℕ ↦ H m z) (G.graphHeatKernel s x z * g z) := by
    rw [graphHeatKernel_def]
    exact (((summable_pow_div_factorial_mul_walkKernel G s x z).hasSum.mul_left
      (Real.exp (-s))).mul_right (g z)).congr_fun fun m ↦ by dsimp only [H]; ring
  have hrhs_swap : (∑' z : V, G.graphHeatKernel s x z * g z) = ∑' m : ℕ, ∑' z : V, H m z := by
    rw [tsum_congr fun z ↦ (hcol z).tsum_eq.symm, hH_uncurry.tsum_comm]
  have hrow_m (m : ℕ) : (∑' z : V, H m z) = Real.exp (-(s + t)) * ∑' n : ℕ,
      (s ^ m / (m.factorial : ℝ)) * (t ^ n / (n.factorial : ℝ)) * G.walkKernel (m + n) x y := by
    rw [tsum_eq_sum (s := walkBall G m x) fun z hz ↦ by
      dsimp only [H]; rw [walkKernel_eq_zero_of_notMem G m x z hz, zero_mul, mul_zero, mul_zero]]
    have hterm_z : ∀ z ∈ walkBall G m x, H m z = Real.exp (-(s + t)) * ∑' n : ℕ,
        (s ^ m / (m.factorial : ℝ)) * (t ^ n / (n.factorial : ℝ)) *
          (G.walkKernel m x z * G.walkKernel n z y) := fun z _ ↦ by
      dsimp only [H, g]
      rw [graphHeatKernel_def, neg_add, Real.exp_add, show (∑' n : ℕ, (s ^ m / (m.factorial : ℝ)) *
          (t ^ n / (n.factorial : ℝ)) * (G.walkKernel m x z * G.walkKernel n z y)) =
        ((s ^ m / (m.factorial : ℝ)) * G.walkKernel m x z) *
          ∑' n : ℕ, (t ^ n / (n.factorial : ℝ)) * G.walkKernel n z y by
        rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by ring]; ring
    rw [Finset.sum_congr rfl hterm_z, ← Finset.mul_sum, ← Summable.tsum_finsetSum fun z _ ↦
      (((summable_pow_div_factorial_mul_walkKernel G t z y).mul_left
        (G.walkKernel m x z)).mul_left (s ^ m / (m.factorial : ℝ))).congr fun n ↦ by ring]
    refine congrArg _ (tsum_congr fun n ↦ ?_)
    rw [← Finset.mul_sum, G.walkKernel_add, tsum_eq_sum fun z hz ↦ by
      rw [walkKernel_eq_zero_of_notMem G m x z hz, zero_mul]]
  let Q (m n : ℕ) : ℝ :=
    (s ^ m / (m.factorial : ℝ)) * (t ^ n / (n.factorial : ℝ)) * G.walkKernel (m + n) x y
  have hQ_sum : Summable (Function.uncurry Q) := summable_uncurry_cauchy_walkKernel G s t x y
  have hanti : (∑' m : ℕ, ∑' n : ℕ, Q m n) =
      ∑' k : ℕ, ((s + t) ^ k / (k.factorial : ℝ)) * G.walkKernel k x y := by
    rw [← hQ_sum.tsum_prod_uncurry hQ_sum.prod_factor,
      ← (hQ_sum.hasSum.tsum_fiberwise fun p : ℕ × ℕ ↦ p.1 + p.2).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    have hfin_k : (∑' b : (fun p : ℕ × ℕ ↦ p.1 + p.2) ⁻¹' {k}, Function.uncurry Q ↑b) =
        ∑ p ∈ Finset.antidiagonal k, Q p.1 p.2 := by
      let e : ↥(Finset.antidiagonal k) ≃ ↥((fun p : ℕ × ℕ ↦ p.1 + p.2) ⁻¹' {k}) :=
        Equiv.subtypeEquivRight fun p ↦ by simp [Finset.mem_antidiagonal]
      rw [← e.tsum_eq (fun b ↦ Function.uncurry Q ↑b)]
      exact Finset.tsum_subtype' (Finset.antidiagonal k) (Function.uncurry Q)
    rw [hfin_k]
    have hwk : ∀ p ∈ Finset.antidiagonal k, Q p.1 p.2 =
        ((k.factorial : ℝ)⁻¹ * ((k.choose p.1 : ℝ) * s ^ p.1 * t ^ p.2)) *
          G.walkKernel k x y := fun p hp ↦ by
      have hpk : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
      have hchoose : (k.choose p.1 : ℝ) * (p.1.factorial : ℝ) * (p.2.factorial : ℝ) =
          (k.factorial : ℝ) := by
        exact_mod_cast (show p.2 = k - p.1 by omega) ▸
          Nat.choose_mul_factorial_mul_factorial (by omega)
      have hf1 : (p.1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p.1)
      have hf2 : (p.2.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p.2)
      have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hinv : (p.1.factorial : ℝ)⁻¹ * (p.2.factorial : ℝ)⁻¹ =
          (k.factorial : ℝ)⁻¹ * (k.choose p.1 : ℝ) := by field_simp [hf1, hf2, hfk]; linarith
      dsimp only [Q]; rw [hpk, div_eq_mul_inv, div_eq_mul_inv]
      linear_combination (s ^ p.1 * t ^ p.2 * G.walkKernel k x y) * hinv
    rw [Finset.sum_congr rfl hwk, ← Finset.sum_mul, ← Finset.mul_sum]
    congr 1
    rw [add_pow, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ (k.choose i : ℝ) * s ^ i * t ^ j), div_eq_inv_mul]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by ring)
  rw [hrhs_swap, show (∑' m : ℕ, ∑' z : V, H m z) = Real.exp (-(s + t)) * ∑' m : ℕ, ∑' n : ℕ, Q m n
    by simp_rw [hrow_m]; exact tsum_mul_left, hanti, graphHeatKernel_def]

/-- Graph isomorphisms preserve the $n$-step random walk kernel. -/
theorem walkKernel_iso_invariant {W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    [∀ v, Fintype (G.neighborSet v)] [∀ w, Fintype (G'.neighborSet w)]
    (φ : G ≃g G') (n : ℕ) (x y : V) :
    G'.walkKernel n (φ x) (φ y) = G.walkKernel n x y := by
  classical
  rw [G'.walkKernel_def, G.walkKernel_def,
    ← G.iterate_graphMeanOp_comp_iso φ n (Pi.single (M := fun _ : W ↦ ℝ) (φ y) 1) x]
  refine congrFun (congrArg (G.graphMeanOp^[n]) (funext fun z ↦ ?_)) x
  by_cases hzy : z = y
  · subst hzy; simp
  · simp [Pi.single_eq_of_ne (φ.injective.ne hzy), Pi.single_eq_of_ne hzy]

/-- Graph isomorphisms preserve the pointwise heat kernel:
$h_t^{G'}(\varphi(x), \varphi(y)) = h_t^G(x, y)$. -/
theorem graphHeatKernel_iso_invariant {W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    [∀ v, Fintype (G.neighborSet v)] [∀ w, Fintype (G'.neighborSet w)]
    (φ : G ≃g G') (t : ℝ) (x y : V) :
    G'.graphHeatKernel t (φ x) (φ y) = G.graphHeatKernel t x y := by
  simp only [graphHeatKernel_def, walkKernel_iso_invariant φ]

/-- Along any walk `w : G.Walk x y`, the `w.length`-step walk kernel is strictly positive. -/
theorem walkKernel_pos_of_walk {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]
    {x y : V} (w : G.Walk x y) : 0 < G.walkKernel w.length x y := by
  classical
  induction w with
  | nil => simp
  | @cons u v z hadj w ih =>
    have hmem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr hadj
    have hcard : (0 : ℝ) < (G.neighborFinset u).card :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨v, hmem⟩)
    rw [Walk.length_cons, G.walkKernel_succ]
    exact mul_pos (inv_pos.mpr hcard) (lt_of_lt_of_le ih
      (Finset.single_le_sum (fun a _ ↦ G.walkKernel_nonneg w.length a z) hmem))

/-- Strict positivity of the heat kernel $h_t(x, y) > 0$ for $t > 0$ between reachable vertices. -/
theorem graphHeatKernel_pos_of_reachable {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]
    {x y : V} (hreach : G.Reachable x y) {t : ℝ} (ht : 0 < t) :
    0 < G.graphHeatKernel t x y := by
  obtain ⟨w⟩ := hreach
  have hfac : (0 : ℝ) < (w.length.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos w.length)
  have hterm : 0 < (t ^ w.length / (w.length.factorial : ℝ)) * G.walkKernel w.length x y :=
    mul_pos (div_pos (pow_pos ht _) hfac) (walkKernel_pos_of_walk w)
  rw [graphHeatKernel_def]
  exact mul_pos (Real.exp_pos _) (lt_of_lt_of_le hterm
    ((summable_pow_div_factorial_mul_walkKernel G t x y).le_tsum w.length fun n _ ↦
      mul_nonneg (div_nonneg (pow_nonneg ht.le n) (Nat.cast_nonneg _))
        (G.walkKernel_nonneg n x y)))

end HeatKernel

/-! ### 4. Distance-Transitivity and Radial Heat Kernel on Regular Trees -/

section RegularTree

private lemma tree_parent_existsUnique {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (o u : V) (hu : u ≠ o) : ∃! p : V, T.Adj u p ∧ T.dist o u = T.dist o p + 1 := by
  obtain ⟨w, hw_path, hw_len⟩ := hT.connected.exists_path_of_dist o u
  have hwnil : ¬w.Nil := Walk.not_nil_of_ne hu.symm
  let p₀ := w.penultimate
  have hadj₀ : T.Adj u p₀ := (w.adj_penultimate hwnil).symm
  have hlen₀ : T.dist o u = T.dist o p₀ + 1 := by
    have hdl : w.dropLast.length = T.dist o p₀ :=
      length_eq_dist_of_subwalk hw_len (w.isSubwalk_take (w.length - 1))
    have hcat : (w.dropLast.concat (w.adj_penultimate hwnil)).length = w.length := by
      rw [Walk.concat_dropLast]
    rw [Walk.length_concat] at hcat; omega
  refine ⟨p₀, ⟨hadj₀, hlen₀⟩, fun p ⟨hadj, hlen⟩ ↦ ?_⟩
  have hp_mem : p ∈ w.support := by
    by_contra hp_not
    obtain ⟨qw, hqw_path, hqw_len⟩ := hT.connected.exists_path_of_dist o p
    have hu_mem :=
      hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hqw_path hw_path hadj.symm hp_not
    have hl := congrArg Walk.length (hT.isAcyclic.path_concat hw_path hqw_path hadj hu_mem)
    rw [Walk.length_concat, hw_len, hqw_len] at hl; omega
  exact hT.isAcyclic.eq_penultimate_of_adj_end hw_path hadj hp_mem

private noncomputable def treeParent {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    (o u : V) : V := by
  classical exact if hu : u = o then o else (tree_parent_existsUnique hT o u hu).choose

private lemma treeParent_spec {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {o u : V}
    (hu : u ≠ o) :
    T.Adj u (treeParent T hT o u) ∧ T.dist o u = T.dist o (treeParent T hT o u) + 1 := by
  classical simpa [treeParent, hu] using (tree_parent_existsUnique hT o u hu).choose_spec.1

private lemma treeParent_eq_of_adj {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {o u p : V}
    (hu : u ≠ o) (hadj : T.Adj u p) (hdist : T.dist o u = T.dist o p + 1) :
    treeParent T hT o u = p := by
  classical simpa [treeParent, hu] using
    ((tree_parent_existsUnique hT o u hu).choose_spec.2 p ⟨hadj, hdist⟩).symm

private lemma treeParent_mem_sphere {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (o : V)
    {k : ℕ} (v : {v : V // T.dist o v = k + 1}) : T.dist o (treeParent T hT o v.val) = k := by
  have hv_ne : v.val ≠ o := fun h ↦ by have hv := v.property; rw [h, dist_self] at hv; omega
  have hp := treeParent_spec hT hv_ne; omega

private noncomputable def treeChildSet {V : Type*} (T : SimpleGraph V) (o u : V) : Set V :=
  {w : V | T.Adj u w ∧ T.dist o w = T.dist o u + 1}

private noncomputable def treeSphereSigmaEquiv {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (o : V) (k : ℕ) :
    {v : V // T.dist o v = k + 1} ≃ Σ u : {v : V // T.dist o v = k}, treeChildSet T o u.val where
  toFun v :=
    have hv_ne : v.val ≠ o := fun h ↦ by have hv := v.property; rw [h, dist_self] at hv; omega
    have hp := treeParent_spec hT hv_ne
    ⟨⟨treeParent T hT o v.val, treeParent_mem_sphere hT o v⟩, ⟨v.val, hp.1.symm, hp.2⟩⟩
  invFun uw := ⟨uw.2.val, by rw [uw.2.property.2, uw.1.property]⟩
  left_inv _ := Subtype.ext rfl
  right_inv := fun ⟨⟨u, hu⟩, ⟨w, hw1, hw2⟩⟩ ↦ by
    have hw_ne : w ≠ o := fun h ↦ by rw [h, dist_self] at hw2; omega
    have hpar : treeParent T hT o w = u := treeParent_eq_of_adj hT hw_ne hw1.symm hw2
    subst hpar; rfl

private noncomputable def treeChildEquiv {V : Type*} {T : SimpleGraph V}
    [∀ v, Fintype (T.neighborSet v)] (hT : T.IsTree) {q : ℕ} (hReg : T.IsRegularOfDegree (q + 1))
    (o₁ u₁ o₂ u₂ : V) (h_zero : u₁ = o₁ ↔ u₂ = o₂) :
    treeChildSet T o₁ u₁ ≃ treeChildSet T o₂ u₂ := by
  classical
  let s (o u : V) := (T.neighborFinset u).filter fun w ↦ T.dist o w = T.dist o u + 1
  have hs (o u : V) (w : V) : w ∈ treeChildSet T o u ↔ w ∈ s o u := by simp [s, treeChildSet]
  have hcard_ne (o u : V) (hu : u ≠ o) : (s o u).card = q := by
    have hp := treeParent_spec hT hu
    have hp_mem : treeParent T hT o u ∈ T.neighborFinset u := (T.mem_neighborFinset u _).mpr hp.1
    have heq : s o u = (T.neighborFinset u).erase (treeParent T hT o u) := by
      ext w; simp only [s, Finset.mem_filter, Finset.mem_erase, T.mem_neighborFinset]
      exact ⟨fun ⟨hadj, hdist⟩ ↦ ⟨fun hwp ↦ by rw [hwp] at hdist; omega, hadj⟩,
        fun ⟨hwp, hadj⟩ ↦ ⟨hadj, (hT.dist_eq_dist_add_one_of_adj o hadj).resolve_left
          fun hpar ↦ hwp (treeParent_eq_of_adj hT hu hadj hpar).symm⟩⟩
    rw [heq, Finset.card_erase_of_mem hp_mem, T.card_neighborFinset_eq_degree, hReg u]; simp
  have hcard : (s o₁ u₁).card = (s o₂ u₂).card := by
    by_cases hu₁ : u₁ = o₁
    · have hu₂ : u₂ = o₂ := h_zero.mp hu₁; subst hu₁ hu₂
      have hc (o : V) : s o o = T.neighborFinset o := Finset.filter_true_of_mem fun w hw ↦ by
        rw [dist_self, zero_add, dist_eq_one_iff_adj]; exact (T.mem_neighborFinset o w).mp hw
      rw [hc, hc, T.card_neighborFinset_eq_degree, T.card_neighborFinset_eq_degree,
        hReg u₁, hReg u₂]
    · rw [hcard_ne o₁ u₁ hu₁, hcard_ne o₂ u₂ (mt h_zero.mpr hu₁)]
  exact (Equiv.subtypeEquivRight (hs o₁ u₁)).trans
    (((s o₁ u₁).equivFin.trans (Fin.castOrderIso hcard).toEquiv).trans
      ((s o₂ u₂).equivFin.symm.trans (Equiv.subtypeEquivRight (hs o₂ u₂)).symm))

private noncomputable def extendSphereEquiv {V : Type*} {T : SimpleGraph V}
    [∀ v, Fintype (T.neighborSet v)] (hT : T.IsTree) {q : ℕ} (hReg : T.IsRegularOfDegree (q + 1))
    (o₁ o₂ : V) (k : ℕ) (ek : {v : V // T.dist o₁ v = k} ≃ {w : V // T.dist o₂ w = k}) :
    {v : V // T.dist o₁ v = k + 1} ≃ {w : V // T.dist o₂ w = k + 1} :=
  have hzero (u : {v : V // T.dist o₁ v = k}) : u.val = o₁ ↔ (ek u).val = o₂ := by
    rw [eq_comm (a := u.val), ← hT.connected.dist_eq_zero_iff, u.property,
      eq_comm (a := (ek u).val), ← hT.connected.dist_eq_zero_iff, (ek u).property]
  (treeSphereSigmaEquiv hT o₁ k).trans
    ((Equiv.sigmaCongr ek fun u ↦ treeChildEquiv hT hReg o₁ u.val o₂ (ek u).val (hzero u)).trans
      (treeSphereSigmaEquiv hT o₂ k).symm)

private lemma treeParent_extendSphereEquiv {V : Type*} {T : SimpleGraph V}
    [∀ v, Fintype (T.neighborSet v)] (hT : T.IsTree) {q : ℕ} (hReg : T.IsRegularOfDegree (q + 1))
    (o₁ o₂ : V) (k : ℕ) (ek : {v : V // T.dist o₁ v = k} ≃ {w : V // T.dist o₂ w = k})
    (v : {v : V // T.dist o₁ v = k + 1}) :
    treeParent T hT o₂ (extendSphereEquiv hT hReg o₁ o₂ k ek v).val =
      (ek ⟨treeParent T hT o₁ v.val, treeParent_mem_sphere hT o₁ v⟩).val := by
  have hzero (u : {v : V // T.dist o₁ v = k}) : u.val = o₁ ↔ (ek u).val = o₂ := by
    rw [eq_comm (a := u.val), ← hT.connected.dist_eq_zero_iff, u.property,
      eq_comm (a := (ek u).val), ← hT.connected.dist_eq_zero_iff, (ek u).property]
  have heq : treeSphereSigmaEquiv hT o₂ k (extendSphereEquiv hT hReg o₁ o₂ k ek v) =
      Equiv.sigmaCongr (β₁ := fun u ↦ treeChildSet T o₁ u.val)
        (β₂ := fun w ↦ treeChildSet T o₂ w.val) ek
        (fun u ↦ treeChildEquiv hT hReg o₁ u.val o₂ (ek u).val (hzero u))
        (treeSphereSigmaEquiv hT o₁ k v) := by
    simp [extendSphereEquiv]
  exact congrArg Subtype.val (congrArg Sigma.fst heq)

private noncomputable def modifyChildEquiv {V : Type*} {T : SimpleGraph V}
    [∀ v, Fintype (T.neighborSet v)] (hT : T.IsTree) {q : ℕ} (hReg : T.IsRegularOfDegree (q + 1))
    (o₁ o₂ : V) (k : ℕ) (ek : {v : V // T.dist o₁ v = k} ≃ {w : V // T.dist o₂ w = k})
    (y₁ : {v : V // T.dist o₁ v = k + 1}) (y₂ : {w : V // T.dist o₂ w = k + 1})
    (hpar_y : ek ⟨treeParent T hT o₁ y₁.val, treeParent_mem_sphere hT o₁ y₁⟩ =
      ⟨treeParent T hT o₂ y₂.val, treeParent_mem_sphere hT o₂ y₂⟩) :
    {e' : {v : V // T.dist o₁ v = k + 1} ≃ {w : V // T.dist o₂ w = k + 1} //
      e' y₁ = y₂ ∧ ∀ v, treeParent T hT o₂ (e' v).val =
        (ek ⟨treeParent T hT o₁ v.val, treeParent_mem_sphere hT o₁ v⟩).val} := by
  classical
  let e0 := extendSphereEquiv hT hReg o₁ o₂ k ek
  let τ := Equiv.swap (e0 y₁) y₂
  refine ⟨e0.trans τ, by simp [τ], fun v ↦ ?_⟩
  have he0_v := treeParent_extendSphereEquiv hT hReg o₁ o₂ k ek v
  by_cases hv1 : e0 v = e0 y₁
  · cases e0.injective hv1
    simpa [τ] using (congrArg Subtype.val hpar_y).symm
  · by_cases hv2 : e0 v = y₂
    · have hp_y₂ : treeParent T hT o₂ y₂.val = treeParent T hT o₂ (e0 y₁).val := by
        rw [treeParent_extendSphereEquiv hT hReg o₁ o₂ k ek y₁, hpar_y]
      have hτ : (e0.trans τ) v = e0 y₁ := by simp [τ, hv2]
      rw [hτ, ← hp_y₂, ← hv2, he0_v]
    · have hτ : (e0.trans τ) v = e0 v := by simp [τ, Equiv.swap_apply_of_ne_of_ne hv1 hv2]
      rw [hτ, he0_v]

private lemma exists_marked_sphere_chain {V : Type*} {T : SimpleGraph V}
    [∀ v, Fintype (T.neighborSet v)] (hT : T.IsTree) {q : ℕ} (hReg : T.IsRegularOfDegree (q + 1))
    (o₁ o₂ : V) :
    ∀ (n : ℕ) (y₁ : {v : V // T.dist o₁ v = n}) (y₂ : {w : V // T.dist o₂ w = n}),
      ∃ e : ∀ k ≤ n, {v : V // T.dist o₁ v = k} ≃ {w : V // T.dist o₂ w = k},
        e n le_rfl y₁ = y₂ ∧
        ∀ (k : ℕ) (hk : k + 1 ≤ n) (v : {v : V // T.dist o₁ v = k + 1}),
          treeParent T hT o₂ (e (k + 1) hk v).val =
            (e k (Nat.le_of_succ_le hk)
              ⟨treeParent T hT o₁ v.val, treeParent_mem_sphere hT o₁ v⟩).val :=
  fun n ↦ by
  induction n with
  | zero =>
    intro y₁ y₂
    have huniq (o : V) (v : {v : V // T.dist o v = 0}) : v = ⟨o, dist_self⟩ :=
      Subtype.ext (hT.connected.dist_eq_zero_iff.mp v.property).symm
    let e0 : {v : V // T.dist o₁ v = 0} ≃ {w : V // T.dist o₂ w = 0} :=
      ⟨fun _ ↦ ⟨o₂, dist_self⟩, fun _ ↦ ⟨o₁, dist_self⟩,
        fun v ↦ (huniq o₁ v).symm, fun w ↦ (huniq o₂ w).symm⟩
    exact ⟨fun k hk ↦ Nat.eq_zero_of_le_zero hk ▸ e0, (huniq o₂ y₂).symm, fun _ hk ↦ by omega⟩
  | succ n ih =>
    intro y₁ y₂
    obtain ⟨e_prev, he_p, he_par⟩ := ih ⟨_, treeParent_mem_sphere hT o₁ y₁⟩
      ⟨_, treeParent_mem_sphere hT o₂ y₂⟩
    let top := modifyChildEquiv hT hReg o₁ o₂ n (e_prev n le_rfl) y₁ y₂ he_p
    let e_full (k : ℕ) (hk : k ≤ n + 1) :
        {v : V // T.dist o₁ v = k} ≃ {w : V // T.dist o₂ w = k} :=
      if hkn : k ≤ n then e_prev k hkn else (show k = n + 1 by omega) ▸ top.val
    refine ⟨e_full, ?_, fun k hk v ↦ ?_⟩
    · dsimp only [e_full]; rw [dite_eq_right (by omega)]; exact top.property.1
    · by_cases hkn : k + 1 ≤ n
      · dsimp only [e_full]; rw [dite_eq_left hkn, dite_eq_left (by omega)]; exact he_par k hkn v
      · obtain rfl : k = n := by omega
        dsimp only [e_full]; rw [dite_eq_right (by omega),
          dite_eq_left le_rfl]; exact top.property.2 v

private noncomputable def extendSphereChain {V : Type*} {T : SimpleGraph V}
    [∀ v, Fintype (T.neighborSet v)] (hT : T.IsTree) {q : ℕ} (hReg : T.IsRegularOfDegree (q + 1))
    (o₁ o₂ : V) {n : ℕ}
    (e_init : ∀ k ≤ n, {v : V // T.dist o₁ v = k} ≃ {w : V // T.dist o₂ w = k}) :
    ∀ k : ℕ, {v : V // T.dist o₁ v = k} ≃ {w : V // T.dist o₂ w = k}
  | 0 => e_init 0 (Nat.zero_le n)
  | m + 1 =>
    if hm : m + 1 ≤ n then e_init (m + 1) hm
    else extendSphereEquiv hT hReg o₁ o₂ m (extendSphereChain hT hReg o₁ o₂ e_init m)

private lemma extendSphereChain_eq_of_le {V : Type*} {T : SimpleGraph V}
    [∀ v, Fintype (T.neighborSet v)] (hT : T.IsTree) {q : ℕ} (hReg : T.IsRegularOfDegree (q + 1))
    (o₁ o₂ : V) {n : ℕ}
    (e_init : ∀ k ≤ n, {v : V // T.dist o₁ v = k} ≃ {w : V // T.dist o₂ w = k})
    (k : ℕ) (hk : k ≤ n) :
    extendSphereChain hT hReg o₁ o₂ e_init k = e_init k hk := by
  rcases k with _ | m
  · rfl
  · simp only [extendSphereChain, dite_eq_left hk]

/-- Any `d`-regular tree is distance-transitive: for any pairs $(x_1, y_1)$ and $(x_2, y_2)$ with
equal graph distance $d(x_1, y_1) = d(x_2, y_2)$, there exists a graph automorphism $\varphi$ of
`T` sending $x_1 \mapsto x_2$ and $y_1 \mapsto y_2$. -/
theorem exists_iso_of_isTree_isRegularOfDegree_dist_eq {V : Type*} {T : SimpleGraph V}
    [∀ v, Fintype (T.neighborSet v)] (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d)
    {x₁ y₁ x₂ y₂ : V} (hdist : T.dist x₁ y₁ = T.dist x₂ y₂) :
    ∃ φ : T ≃g T, φ x₁ = x₂ ∧ φ y₁ = y₂ := by
  rcases d with _ | q
  · have hsub (u v : V) : u = v := by
      classical
      by_contra hne
      obtain ⟨w⟩ := hTree.connected u v
      cases w with
      | nil => exact hne rfl
      | @cons _ z _ hadj _ =>
        have hpos : 0 < T.degree u := T.card_neighborFinset_eq_degree u ▸
          Finset.card_pos.mpr ⟨z, (T.mem_neighborFinset u z).mpr hadj⟩
        rw [hReg u] at hpos; omega
    exact ⟨Iso.refl, hsub x₁ x₂, hsub y₁ y₂⟩
  · let n := T.dist x₁ y₁
    obtain ⟨e_init, he_y, he_init_par⟩ :=
      exists_marked_sphere_chain hTree hReg x₁ x₂ n ⟨y₁, rfl⟩ ⟨y₂, hdist.symm⟩
    let eAll := extendSphereChain hTree hReg x₁ x₂ e_init
    have heAll_par (k : ℕ) (v : {v : V // T.dist x₁ v = k + 1}) :
        treeParent T hTree x₂ (eAll (k + 1) v).val =
          (eAll k ⟨treeParent T hTree x₁ v.val, treeParent_mem_sphere hTree x₁ v⟩).val := by
      by_cases hkn : k + 1 ≤ n
      · dsimp only [eAll]
        rw [extendSphereChain_eq_of_le hTree hReg x₁ x₂ e_init (k + 1) hkn,
          extendSphereChain_eq_of_le hTree hReg x₁ x₂ e_init k (by omega)]
        exact he_init_par k hkn v
      · have h1 : eAll (k + 1) = extendSphereEquiv hTree hReg x₁ x₂ k (eAll k) := by
          simp only [eAll, extendSphereChain, dite_eq_right hkn]
        rw [h1]; exact treeParent_extendSphereEquiv hTree hReg x₁ x₂ k (eAll k) v
    let tot (o : V) : V ≃ Σ k : ℕ, {v : V // T.dist o v = k} :=
      ⟨fun v ↦ ⟨T.dist o v, ⟨v, rfl⟩⟩, fun ⟨_, v⟩ ↦ v.val, fun _ ↦ rfl,
        fun ⟨_, _, h⟩ ↦ by subst h; rfl⟩
    let E : V ≃ V := (tot x₁).trans ((Equiv.sigmaCongrRight eAll).trans (tot x₂).symm)
    have hE_apply (v : V) (k : ℕ) (hk : T.dist x₁ v = k) : E v = (eAll k ⟨v, hk⟩).val := by
      have hsig : (⟨T.dist x₁ v, ⟨v, rfl⟩⟩ : Σ m : ℕ, {u : V // T.dist x₁ u = m}) =
          ⟨k, ⟨v, hk⟩⟩ := Sigma.subtype_ext hk rfl
      exact congrArg (fun p : Σ m : ℕ, {u : V // T.dist x₁ u = m} ↦
        ((tot x₂).symm (Equiv.sigmaCongrRight eAll p))) hsig
    have hE_dist (v : V) : T.dist x₂ (E v) = T.dist x₁ v := (eAll (T.dist x₁ v) ⟨v, rfl⟩).property
    have hE_par (v : V) (hv : v ≠ x₁) :
        treeParent T hTree x₂ (E v) = E (treeParent T hTree x₁ v) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (hTree.connected.pos_dist_of_ne hv.symm).ne'
      rw [hE_apply v (k + 1) hk,
        hE_apply (treeParent T hTree x₁ v) k (treeParent_mem_sphere hTree x₁ ⟨v, hk⟩)]
      exact heAll_par k ⟨v, hk⟩
    have hadj_fwd (a b : V) (hadj : T.Adj a b) : T.Adj (E a) (E b) := by
      suffices hstep : ∀ u w : V, T.Adj u w → T.dist x₁ u = T.dist x₁ w + 1 → T.Adj (E u) (E w) by
        rcases hTree.dist_eq_dist_add_one_of_adj x₁ hadj with h | h
        · exact hstep a b hadj h
        · exact (hstep b a hadj.symm h).symm
      intro u w huw hdu
      have hu_ne : u ≠ x₁ := fun h ↦ by rw [h, dist_self] at hdu; omega
      have hEu_ne : E u ≠ x₂ := fun h ↦ by have hd := hE_dist u; rw [h, dist_self] at hd; omega
      rw [← treeParent_eq_of_adj hTree hu_ne huw hdu, ← hE_par u hu_ne]
      exact (treeParent_spec hTree hEu_ne).1
    have hadj_bwd (a b : V) (hadj : T.Adj (E a) (E b)) : T.Adj a b := by
      suffices hstep : ∀ u w : V, T.Adj (E u) (E w) → T.dist x₂ (E u) = T.dist x₂ (E w) + 1 →
          T.Adj u w by
        rcases hTree.dist_eq_dist_add_one_of_adj x₂ hadj with h | h
        · exact hstep a b hadj h
        · exact (hstep b a hadj.symm h).symm
      intro u w huw hdu
      have hEu_ne : E u ≠ x₂ := fun h ↦ by rw [h, dist_self] at hdu; omega
      have hu_ne : u ≠ x₁ := fun h ↦ by
        have hd := hE_dist u; rw [h, dist_self] at hd
        exact hEu_ne ((hTree.connected.dist_eq_zero_iff.mp (h ▸ hd)).symm)
      have hpar := treeParent_eq_of_adj hTree hEu_ne huw hdu
      rw [hE_par u hu_ne] at hpar
      rw [← E.injective hpar]
      exact (treeParent_spec hTree hu_ne).1
    refine ⟨⟨E, fun {a b} ↦ ⟨hadj_bwd a b, hadj_fwd a b⟩⟩, ?_, ?_⟩
    · change E x₁ = x₂
      exact (hTree.connected.dist_eq_zero_iff.mp (by rw [hE_dist, dist_self])).symm
    · change E y₁ = y₂
      rw [hE_apply y₁ n rfl]
      dsimp only [eAll]
      rw [extendSphereChain_eq_of_le hTree hReg x₁ x₂ e_init n le_rfl, he_y]

/-- On any `d`-regular tree (in particular any $(q + 1)$-regular homogeneous tree
$\mathcal{T}_{q+1}$), the pointwise heat kernel $h_t(x, y)$ depends only on the time parameter `t`
and the graph distance `T.dist x y`. -/
theorem graphHeatKernel_eq_of_dist_eq {V : Type*} (T : SimpleGraph V)
    [∀ v, Fintype (T.neighborSet v)] (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d)
    (t : ℝ) {x₁ y₁ x₂ y₂ : V} (hdist : T.dist x₁ y₁ = T.dist x₂ y₂) :
    T.graphHeatKernel t x₁ y₁ = T.graphHeatKernel t x₂ y₂ := by
  obtain ⟨φ, rfl, rfl⟩ := exists_iso_of_isTree_isRegularOfDegree_dist_eq hTree hReg hdist
  exact (T.graphHeatKernel_iso_invariant φ t x₁ y₁).symm

end RegularTree

/-! ### 5. Concrete Non-Vacuity Witness on the $1$-Regular Tree $K_2$ -/

section ConcreteWitness

/-- The complete graph `completeGraph (Fin 2)` is a $1$-regular tree ($q = 0$) whose heat kernel
satisfies $h_t(0, 1) > 0$ for all $t > 0$ and whose Laplacian is nonzero on non-constant
functions. -/
theorem isTree_and_graphHeatKernel_completeGraph_fin_two {t : ℝ} (ht : 0 < t) :
    (completeGraph (Fin 2)).IsTree ∧
      (completeGraph (Fin 2)).IsRegularOfDegree 1 ∧
      0 < (completeGraph (Fin 2)).graphHeatKernel t 0 1 ∧
      (completeGraph (Fin 2)).graphLaplacian (Pi.single 0 1) 0 = 1 := by
  have hnb0 : (completeGraph (Fin 2)).neighborFinset 0 = {1} := by ext x; fin_cases x <;> simp
  have hnb1 : (completeGraph (Fin 2)).neighborFinset 1 = {0} := by ext x; fin_cases x <;> simp
  have hreg : (completeGraph (Fin 2)).IsRegularOfDegree 1 := fun v ↦ by
    rw [← (completeGraph (Fin 2)).card_neighborFinset_eq_degree]
    fin_cases v <;> simp [hnb0, hnb1]
  have hconn : (completeGraph (Fin 2)).Connected :=
    ⟨fun u v ↦ if huv : u = v then huv ▸ Reachable.refl _ else Adj.reachable huv⟩
  have htree : (completeGraph (Fin 2)).IsTree :=
    ⟨hconn, SimpleGraph.IsAcyclic.of_card_le_two (by simp)⟩
  exact ⟨htree, hreg, graphHeatKernel_pos_of_reachable (hconn 0 1) ht,
    by simp [graphLaplacian_def, graphMeanOp_def, hnb0]⟩

end ConcreteWitness

end SimpleGraph
