/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.WeightedGraph.WeightedLp
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Weighted Graph Laplacians and Combinatorial Schrödinger Operators

This module develops the Hilbert-space and formal operator theory of weighted graph Laplacians
$\Delta_{\omega, c}$ and combinatorial Schrödinger operators $\Delta_{1, a} + W$ on locally finite
simple graphs $G = (V, E)$, parameterized directly by a strictly positive vertex weight
$\omega : V \to \mathbb{R}$ and edge conductance $c : V \to V \to \mathbb{R}$ without global
typeclass assumptions.

The vertex-weighted Hilbert space `SimpleGraph.WeightedL2 ω hω` is realized directly as an
abbreviation for the canonical `WeightedGraph.WeightedLp` space at $p = 2$ with measure
$x \mapsto \omega(x)^2$.

## Main declarations

- **Vertex-weighted Hilbert space**: `SimpleGraph.WeightedL2`, `SimpleGraph.weightedL2Equiv`,
  `SimpleGraph.weightedL2_ext`, `SimpleGraph.weightedL2_summable_sq_mul_sq`,
  `SimpleGraph.weightedL2_inner_eq_tsum`, `SimpleGraph.weightedL2_norm_sq_eq_tsum`,
  `SimpleGraph.weightedL2OfFun`, `SimpleGraph.finsuppMulWeight`, `SimpleGraph.finsuppToRealL2`,
  `SimpleGraph.dense_finsuppToRealL2_range`, `SimpleGraph.finsuppToWeightedL2`,
  `SimpleGraph.dense_finsuppToWeightedL2_range`,
  `SimpleGraph.weightedL2Equiv_finsuppToWeightedL2`.
- **Bridges to `WeightedGraph`**: `SimpleGraph.weightedL2_eq_weightedLp`,
  `SimpleGraph.weightedL2EquivWeightedLp`, `SimpleGraph.conductanceWeight`,
  `SimpleGraph.isGraphWeight_conductanceWeight`, `SimpleGraph.supportGraph_conductanceWeight_le`,
  `SimpleGraph.weightedDegree_conductanceWeight`, `SimpleGraph.formalLaplacian_conductanceWeight`,
  `SimpleGraph.formalWeightedLaplacian_eq_weightedLaplacian`,
  `SimpleGraph.schrodingerForm_conductanceWeight`.
- **Formal operators and discrete Green identities**: `SimpleGraph.formalWeightedLaplacian`,
  `SimpleGraph.formalSchrodinger`, `SimpleGraph.rescaledConductance`,
  `SimpleGraph.unitaryPotential`, `SimpleGraph.formalWeightedLaplacian_conjugate`,
  `SimpleGraph.edgeDirichletTerm`, `SimpleGraph.formalWeightedLaplacianFinsupp`,
  `SimpleGraph.formalSchrodingerFinsupp`,
  `SimpleGraph.tsum_weighted_mul_formalWeightedLaplacian_eq_symm`,
  `SimpleGraph.tsum_weighted_mul_formalWeightedLaplacian_eq_half_sum`,
  `SimpleGraph.tsum_edgeSet_sym2Lift_eq_half_sum`,
  `SimpleGraph.tsum_edgeSet_edgeDirichletTerm_eq_half_sum`,
  `SimpleGraph.tsum_weighted_mul_formalWeightedLaplacian_eq_tsum_edgeSet`,
  `SimpleGraph.tsum_mul_formalSchrodinger_eq_symm`,
  `SimpleGraph.tsum_mul_formalSchrodinger_eq_half_sum`,
  `SimpleGraph.tsum_mul_formalSchrodinger_self`.
- **Unbounded `LinearPMap` operators and maximal adjoints**: `SimpleGraph.weightedLaplacianPMap`,
  `SimpleGraph.schrodingerPMap`, `SimpleGraph.dense_weightedLaplacianPMap_domain`,
  `SimpleGraph.dense_schrodingerPMap_domain`, `SimpleGraph.isFormalAdjoint_weightedLaplacianPMap`,
  `SimpleGraph.isFormalAdjoint_schrodingerPMap`,
  `SimpleGraph.inner_weightedLaplacianPMap_self_nonneg`,
  `SimpleGraph.inner_schrodingerPMap_self_ge`,
  `SimpleGraph.mem_adjoint_weightedLaplacianPMap_domain_iff`,
  `SimpleGraph.adjoint_weightedLaplacianPMap_apply`,
  `SimpleGraph.mem_adjoint_schrodingerPMap_domain_iff`,
  `SimpleGraph.adjoint_schrodingerPMap_apply`.
- **Keller–Lenz ray-divergence criterion and $K_2$ witness**:
  `SimpleGraph.exists_adj_lt_of_formalWeightedLaplacian_lt_zero`,
  `SimpleGraph.eq_zero_of_formalWeightedLaplacian_add_eq_zero_of_ray`,
  `SimpleGraph.formalWeightedLaplacian_completeGraph_fin2_alt`,
  `SimpleGraph.formalWeightedLaplacian_completeGraph_fin2_const`.

## References

- M. Keller and D. Lenz, *Dirichlet forms and stochastic completeness of graphs and subgraphs*,
  J. Reine Angew. Math. 666 (2012), 189–223.
- N. Torki-Hamza, *Essential self-adjointness for combinatorial Schrödinger operators I —
  Metrically complete graphs*, arXiv:1201.4644.
- R. K. Wojciechowski, *Stochastic completeness of graphs*, Ph.D. thesis, CUNY (2008).
-/

public section

open scoped InnerProductSpace LinearPMap

namespace SimpleGraph

/-! ### Vertex-Weighted Hilbert Space $\ell^2_\omega(V; \mathbb{R})$ -/

section WeightedL2Space

variable {V : Type*} {ω : V → ℝ} {hω : ∀ x : V, 0 < ω x}

/-- The real vertex-weighted Hilbert space $\ell^2_\omega(V; \mathbb{R})$ of functions
$f : V \to \mathbb{R}$ with $\sum_{x \in V} \omega(x)^2 f(x)^2 < \infty$, unified with
`WeightedGraph.WeightedLp (fun x ↦ (ω x) ^ 2) _ 2`. -/
abbrev WeightedL2 {V : Type*} (ω : V → ℝ) (hω : ∀ x : V, 0 < ω x) : Type _ :=
  WeightedGraph.WeightedLp (fun x ↦ (ω x) ^ 2) (fun x ↦ sq_pos_of_pos (hω x)) 2

lemma weightedL2_toLp_apply (f : WeightedL2 ω hω) (x : V) : f.toLp x = ω x * f x := by
  rw [WeightedGraph.WeightedLp.toLp_apply_two, Real.sqrt_sq (hω x).le]

/-- Two elements of `WeightedL2 ω hω` are equal if they agree pointwise on all vertices. -/
@[ext]
theorem weightedL2_ext {f g : WeightedL2 ω hω} (h : ∀ x : V, f x = g x) : f = g :=
  WeightedGraph.WeightedLp.ext h

lemma weightedL2_apply_zero (x : V) : (0 : WeightedL2 ω hω) x = 0 :=
  WeightedGraph.WeightedLp.zero_apply x

@[grind =] lemma weightedL2_apply_add (f g : WeightedL2 ω hω) (x : V) :
    (f + g) x = f x + g x :=
  WeightedGraph.WeightedLp.add_apply f g x

@[grind =] lemma weightedL2_apply_neg (f : WeightedL2 ω hω) (x : V) : (-f) x = -f x :=
  WeightedGraph.WeightedLp.neg_apply f x

@[grind =] lemma weightedL2_apply_sub (f g : WeightedL2 ω hω) (x : V) :
    (f - g) x = f x - g x :=
  WeightedGraph.WeightedLp.sub_apply f g x

@[grind =] lemma weightedL2_apply_smul (c : ℝ) (f : WeightedL2 ω hω) (x : V) :
    (c • f) x = c * f x :=
  WeightedGraph.WeightedLp.smul_apply c f x

/-- The canonical unitary equivalence $U_\omega : \ell^2_\omega(V; \mathbb{R}) \simeq_{\mathrm{li}}
\ell^2(V; \mathbb{R})$ given by $(U_\omega f)(x) = \omega(x) f(x)$ and
$(U_\omega^{-1} u)(x) = u(x) / \omega(x)$. -/
@[expose] noncomputable def weightedL2Equiv (ω : V → ℝ) (hω : ∀ x : V, 0 < ω x) :
    WeightedL2 ω hω ≃ₗᵢ[ℝ] lp (fun _ : V ↦ ℝ) 2 :=
  WeightedGraph.WeightedLp.toLpLinearIsometryEquiv (fun x ↦ (ω x) ^ 2)
    (fun x ↦ sq_pos_of_pos (hω x)) 2

lemma weightedL2Equiv_def (ω : V → ℝ) (hω : ∀ x : V, 0 < ω x) (f : WeightedL2 ω hω) :
    weightedL2Equiv ω hω f = f.toLp := rfl

@[simp, grind =] lemma weightedL2Equiv_apply (ω : V → ℝ) (hω : ∀ x : V, 0 < ω x)
    (f : WeightedL2 ω hω) (x : V) : weightedL2Equiv ω hω f x = ω x * f x :=
  weightedL2_toLp_apply f x

@[simp, grind =] lemma weightedL2Equiv_symm_apply (ω : V → ℝ) (hω : ∀ x : V, 0 < ω x)
    (u : lp (fun _ : V ↦ ℝ) 2) (x : V) : (weightedL2Equiv ω hω).symm u x = u x / ω x := by
  rw [weightedL2Equiv, WeightedGraph.WeightedLp.toLpLinearIsometryEquiv_symm_apply,
    WeightedGraph.WeightedLp.coe_mk, ENNReal.toReal_ofNat, inv_eq_one_div, ← Real.sqrt_eq_rpow,
    Real.sqrt_sq (hω x).le]

/-- For every $f \in \ell^2_\omega(V; \mathbb{R})$, $\sum_x \omega(x)^2 f(x)^2$ is summable. -/
theorem weightedL2_summable_sq_mul_sq (f : WeightedL2 ω hω) :
    Summable (fun x : V ↦ (ω x) ^ 2 * (f x) ^ 2) :=
  (WeightedGraph.WeightedLp.summable_mul_mul_two f f).congr fun _ ↦ by ring

/-- The inner product on `WeightedL2 ω hω` equals $\sum_{x \in V} \omega(x)^2 f(x) g(x)$. -/
theorem weightedL2_inner_eq_tsum (f g : WeightedL2 ω hω) :
    ⟪f, g⟫_ℝ = ∑' x : V, (ω x) ^ 2 * f x * g x := by
  rw [WeightedGraph.WeightedLp.inner_two_eq_tsum]
  exact tsum_congr fun _ ↦ by ring

/-- The squared norm on `WeightedL2 ω hω` equals $\sum_{x \in V} \omega(x)^2 f(x)^2$. -/
theorem weightedL2_norm_sq_eq_tsum (f : WeightedL2 ω hω) :
    ‖f‖ ^ 2 = ∑' x : V, (ω x) ^ 2 * (f x) ^ 2 :=
  (WeightedGraph.WeightedLp.norm_two_sq_eq_tsum f).trans (tsum_congr fun _ ↦ by ring)

/-- Construct an element of `WeightedL2 ω hω` from $f : V \to \mathbb{R}$ with
$\sum_{x \in V} \omega(x)^2 f(x)^2 < \infty$. -/
@[expose] noncomputable def weightedL2OfFun (ω : V → ℝ) (hω : ∀ x : V, 0 < ω x) (f : V → ℝ)
    (hf : Summable (fun x : V ↦ (ω x) ^ 2 * (f x) ^ 2)) : WeightedL2 ω hω :=
  WeightedGraph.WeightedLp.ofMem (fun x ↦ sq_pos_of_pos (hω x)) f
    ((WeightedGraph.memWeightedLp_gen_iff (p := 2) (fun x ↦ sq_pos_of_pos (hω x))
      (by norm_num) f).mpr (hf.congr fun x ↦ by norm_num; ring))

@[simp, grind =] lemma weightedL2OfFun_apply (ω : V → ℝ) (hω : ∀ x : V, 0 < ω x) (f : V → ℝ)
    (hf : Summable (fun x : V ↦ (ω x) ^ 2 * (f x) ^ 2)) (x : V) :
    weightedL2OfFun ω hω f hf x = f x :=
  WeightedGraph.WeightedLp.coe_ofMem _ f _ x

/-- Pointwise multiplication by $\omega : V \to \mathbb{R}$ on $C_0(V) = V \to_0 \mathbb{R}$. -/
@[expose] noncomputable def finsuppMulWeight (ω : V → ℝ) : (V →₀ ℝ) →ₗ[ℝ] (V →₀ ℝ) where
  toFun φ := Finsupp.onFinset φ.support (fun x ↦ ω x * φ x) fun x hx ↦
    Finsupp.mem_support_iff.mpr fun h0 ↦ hx (by rw [h0, mul_zero])
  map_add' φ ψ := by ext x; simp [mul_add]
  map_smul' c φ := by ext x; simp [mul_left_comm]

@[simp, grind =] lemma finsuppMulWeight_apply (ω : V → ℝ) (φ : V →₀ ℝ) (x : V) :
    finsuppMulWeight ω φ x = ω x * φ x := rfl

/-- Canonical embedding of finitely supported functions $C_0(V)$ into $\ell^2(V; \mathbb{R})$. -/
@[expose] noncomputable def finsuppToRealL2 : (V →₀ ℝ) →ₗ[ℝ] lp (fun _ : V ↦ ℝ) 2 where
  toFun φ := ⟨(φ : V → ℝ), by
    change Memℓp (φ : V → ℝ) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    refine summable_of_ne_finset_zero (s := φ.support) fun x hx ↦ ?_
    have h2 : (2 : ENNReal).toReal = (2 : ℕ) := by norm_num
    rw [h2, Real.rpow_natCast, Real.norm_eq_abs, sq_abs,
      Finsupp.notMem_support_iff.mp hx, zero_pow two_ne_zero]⟩
  map_add' _ _ := lp.ext rfl; map_smul' _ _ := lp.ext rfl

@[simp, grind =] lemma finsuppToRealL2_apply (φ : V →₀ ℝ) (x : V) :
    finsuppToRealL2 φ x = φ x := rfl

/-- The embedding `finsuppToRealL2` is injective. -/
theorem finsuppToRealL2_injective : Function.Injective (finsuppToRealL2 (V := V)) := fun _ _ h ↦
  Finsupp.ext fun x ↦ congrArg (fun u : lp (fun _ : V ↦ ℝ) 2 ↦ u x) h

/-- Inner product of `finsuppToRealL2 φ` with $u \in \ell^2(V; \mathbb{R})$ as a finite sum. -/
theorem inner_finsuppToRealL2_eq_sum (φ : V →₀ ℝ) (u : lp (fun _ : V ↦ ℝ) 2) :
    ⟪finsuppToRealL2 φ, u⟫_ℝ = ∑ x ∈ φ.support, φ x * u x := by
  rw [lp.inner_eq_tsum, tsum_eq_sum (s := φ.support)]
  · exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [RCLike.inner_apply, conj_trivial, finsuppToRealL2_apply, mul_comm]
  · intro x hx
    rw [RCLike.inner_apply, conj_trivial, finsuppToRealL2_apply,
      Finsupp.notMem_support_iff.mp hx, mul_zero]

/-- Inner product of $u \in \ell^2(V; \mathbb{R})$ with `finsuppToRealL2 φ` as a finite sum. -/
theorem inner_realL2_finsupp_eq_sum (u : lp (fun _ : V ↦ ℝ) 2) (φ : V →₀ ℝ) :
    ⟪u, finsuppToRealL2 φ⟫_ℝ = ∑ x ∈ φ.support, u x * φ x := by
  rw [real_inner_comm, inner_finsuppToRealL2_eq_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- The range of `finsuppToRealL2` is dense in $\ell^2(V; \mathbb{R})$. -/
theorem dense_finsuppToRealL2_range :
    Dense (LinearMap.range (finsuppToRealL2 (V := V)) : Set (lp (fun _ : V ↦ ℝ) 2)) := by
  classical
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, ← Submodule.top_coe (R := ℝ),
    SetLike.coe_set_eq, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro u hu; ext x
  have hx := hu (finsuppToRealL2 (Finsupp.single x 1)) ⟨Finsupp.single x 1, rfl⟩
  rw [inner_finsuppToRealL2_eq_sum, Finsupp.support_single x one_ne_zero,
    Finset.sum_singleton, Finsupp.single_eq_same, one_mul] at hx
  exact hx

/-- Canonical embedding of finitely supported functions $C_0(V)$ into `WeightedL2 ω hω`. -/
@[expose] noncomputable def finsuppToWeightedL2 (ω : V → ℝ) (hω : ∀ x : V, 0 < ω x) :
    (V →₀ ℝ) →ₗ[ℝ] WeightedL2 ω hω :=
  WeightedGraph.WeightedLp.ofFinsupp (fun x ↦ (ω x) ^ 2) (fun x ↦ sq_pos_of_pos (hω x)) 2

@[simp, grind =]
lemma finsuppToWeightedL2_apply (ω : V → ℝ) (hω : ∀ x : V, 0 < ω x) (φ : V →₀ ℝ) (x : V) :
    finsuppToWeightedL2 ω hω φ x = φ x :=
  WeightedGraph.WeightedLp.coe_ofFinsupp φ x

/-- The embedding `finsuppToWeightedL2 ω hω` is injective. -/
theorem finsuppToWeightedL2_injective (ω : V → ℝ) (hω : ∀ x : V, 0 < ω x) :
    Function.Injective (finsuppToWeightedL2 ω hω) :=
  WeightedGraph.WeightedLp.ofFinsupp_injective

/-- Inner product of `finsuppToWeightedL2 ω hω φ` with $f \in \ell^2_\omega(V; \mathbb{R})$. -/
theorem inner_finsuppToWeightedL2_eq_sum (φ : V →₀ ℝ) (f : WeightedL2 ω hω) :
    ⟪finsuppToWeightedL2 ω hω φ, f⟫_ℝ = ∑ x ∈ φ.support, (ω x) ^ 2 * φ x * f x :=
  (WeightedGraph.WeightedLp.inner_two_ofFinsupp_left φ f).trans
    (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Inner product of $f \in \ell^2_\omega(V; \mathbb{R})$ with `finsuppToWeightedL2 ω hω φ`. -/
theorem inner_weightedL2_finsupp_eq_sum (f : WeightedL2 ω hω) (φ : V →₀ ℝ) :
    ⟪f, finsuppToWeightedL2 ω hω φ⟫_ℝ = ∑ x ∈ φ.support, (ω x) ^ 2 * f x * φ x :=
  (WeightedGraph.WeightedLp.inner_two_ofFinsupp_right f φ).trans
    (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- `weightedL2Equiv` intertwines `finsuppToWeightedL2` and `finsuppToRealL2` via $\omega$. -/
theorem weightedL2Equiv_finsuppToWeightedL2 (ω : V → ℝ) (hω : ∀ x : V, 0 < ω x) (φ : V →₀ ℝ) :
    weightedL2Equiv ω hω (finsuppToWeightedL2 ω hω φ) =
      finsuppToRealL2 (finsuppMulWeight ω φ) := by
  ext x; simp

/-- The range of `finsuppToWeightedL2 ω hω` is dense in `WeightedL2 ω hω`. -/
theorem dense_finsuppToWeightedL2_range (ω : V → ℝ) (hω : ∀ x : V, 0 < ω x) :
    Dense (LinearMap.range (finsuppToWeightedL2 ω hω) : Set (WeightedL2 ω hω)) :=
  WeightedGraph.WeightedLp.denseRange_ofFinsupp
    (μ := fun x ↦ (ω x) ^ 2) (hμ := fun x ↦ sq_pos_of_pos (hω x)) (p := 2) (by norm_num)

end WeightedL2Space

/-! ### Formal Weighted Laplacian, Combinatorial Schrödinger Operator, and Green's Identities -/

section FormalOperators

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

/-- The formal weighted graph Laplacian
$(\Delta_{\omega, c} f)(x) = \frac{1}{\omega(x)^2} \sum_{y \sim x} c(x, y) (f(x) - f(y))$. -/
@[expose] noncomputable def formalWeightedLaplacian (ω : V → ℝ) (c : V → V → ℝ) (f : V → ℝ)
    (x : V) : ℝ :=
  (1 / (ω x) ^ 2) * ∑ y ∈ G.neighborFinset x, c x y * (f x - f y)

lemma formalWeightedLaplacian_def (ω : V → ℝ) (c : V → V → ℝ) (f : V → ℝ) (x : V) :
    G.formalWeightedLaplacian ω c f x =
      (1 / (ω x) ^ 2) * ∑ y ∈ G.neighborFinset x, c x y * (f x - f y) := rfl

@[simp, grind =] lemma formalWeightedLaplacian_zero (ω : V → ℝ) (c : V → V → ℝ) (x : V) :
    G.formalWeightedLaplacian ω c 0 x = 0 := by simp [formalWeightedLaplacian_def]

lemma formalWeightedLaplacian_add (ω : V → ℝ) (c : V → V → ℝ) (f g : V → ℝ) (x : V) :
    G.formalWeightedLaplacian ω c (f + g) x =
      G.formalWeightedLaplacian ω c f x + G.formalWeightedLaplacian ω c g x := by
  simp only [formalWeightedLaplacian_def, Pi.add_apply, ← mul_add, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma formalWeightedLaplacian_smul (ω : V → ℝ) (c : V → V → ℝ) (r : ℝ) (f : V → ℝ) (x : V) :
    G.formalWeightedLaplacian ω c (r • f) x = r * G.formalWeightedLaplacian ω c f x := by
  simp only [formalWeightedLaplacian_def, Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm]; congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma formalWeightedLaplacian_neg (ω : V → ℝ) (c : V → V → ℝ) (f : V → ℝ) (x : V) :
    G.formalWeightedLaplacian ω c (-f) x = -G.formalWeightedLaplacian ω c f x := by
  have h := G.formalWeightedLaplacian_smul ω c (-1) f x; simpa using h

lemma formalWeightedLaplacian_const (ω : V → ℝ) (c : V → V → ℝ) (r : ℝ) (x : V) :
    G.formalWeightedLaplacian ω c (fun _ ↦ r) x = 0 := by simp [formalWeightedLaplacian_def]

/-- The formal combinatorial Schrödinger operator
$((\Delta_{1, a} + W) f)(x) = \sum_{y \sim x} a(x, y) (f(x) - f(y)) + W(x) f(x)$. -/
@[expose] def formalSchrodinger (a : V → V → ℝ) (W : V → ℝ) (f : V → ℝ) (x : V) : ℝ :=
  (∑ y ∈ G.neighborFinset x, a x y * (f x - f y)) + W x * f x

lemma formalSchrodinger_def (a : V → V → ℝ) (W : V → ℝ) (f : V → ℝ) (x : V) :
    G.formalSchrodinger a W f x =
      (∑ y ∈ G.neighborFinset x, a x y * (f x - f y)) + W x * f x := rfl

@[simp, grind =] lemma formalSchrodinger_zero (a : V → V → ℝ) (W : V → ℝ) (x : V) :
    G.formalSchrodinger a W 0 x = 0 := by simp [formalSchrodinger_def]

lemma formalSchrodinger_add (a : V → V → ℝ) (W : V → ℝ) (f g : V → ℝ) (x : V) :
    G.formalSchrodinger a W (f + g) x =
      G.formalSchrodinger a W f x + G.formalSchrodinger a W g x := by
  simp only [formalSchrodinger_def, Pi.add_apply]
  have hsum : ∑ y ∈ G.neighborFinset x, a x y * (f x + g x - (f y + g y)) =
      (∑ y ∈ G.neighborFinset x, a x y * (f x - f y)) +
        ∑ y ∈ G.neighborFinset x, a x y * (g x - g y) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; ring

lemma formalSchrodinger_smul (a : V → V → ℝ) (W : V → ℝ) (r : ℝ) (f : V → ℝ) (x : V) :
    G.formalSchrodinger a W (r • f) x = r * G.formalSchrodinger a W f x := by
  simp only [formalSchrodinger_def, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · ring

/-- Rescaled edge conductance $a(x, y) = c(x, y) / (\omega(x) \omega(y))$. -/
@[expose] noncomputable def rescaledConductance (ω : V → ℝ) (c : V → V → ℝ) (x y : V) : ℝ :=
  c x y / (ω x * ω y)

lemma rescaledConductance_def (ω : V → ℝ) (c : V → V → ℝ) (x y : V) :
    rescaledConductance ω c x y = c x y / (ω x * ω y) := rfl

/-- The induced potential
$W(x) = \frac{1}{\omega(x)} \sum_{y \sim x} c(x, y) (\omega(x)^{-1} - \omega(y)^{-1})$. -/
@[expose] noncomputable def unitaryPotential (ω : V → ℝ) (c : V → V → ℝ) (x : V) : ℝ :=
  (1 / ω x) * ∑ y ∈ G.neighborFinset x, c x y * (1 / ω x - 1 / ω y)

lemma unitaryPotential_def (ω : V → ℝ) (c : V → V → ℝ) (x : V) :
    G.unitaryPotential ω c x =
      (1 / ω x) * ∑ y ∈ G.neighborFinset x, c x y * (1 / ω x - 1 / ω y) := rfl

/-- Pointwise unitary conjugation identity: for $\omega > 0$,
$\omega(x) (\Delta_{\omega, c} f)(x) = ((\Delta_{1, a} + W)(\omega f))(x)$. -/
theorem formalWeightedLaplacian_conjugate {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    (c : V → V → ℝ) (f : V → ℝ) (x : V) :
    ω x * G.formalWeightedLaplacian ω c f x =
      G.formalSchrodinger (rescaledConductance ω c) (G.unitaryPotential ω c)
        (fun y ↦ ω y * f y) x := by
  simp only [formalWeightedLaplacian_def, formalSchrodinger_def, rescaledConductance_def,
    unitaryPotential_def]
  rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hx := (hω x).ne'; have hy := (hω y).ne'; field_simp [hx, hy]; ring

/-- Symmetric unoriented bilinear edge Dirichlet summand on `Sym2 V`. -/
@[expose] def edgeDirichletTerm (c : V → V → ℝ) (hc : ∀ x y : V, c x y = c y x)
    (f g : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun x y ↦ c x y * (f x - f y) * (g x - g y),
    fun x y ↦ by dsimp only; rw [hc x y]; ring⟩

lemma edgeDirichletTerm_def (c : V → V → ℝ) (hc : ∀ x y : V, c x y = c y x) (f g : V → ℝ) :
    edgeDirichletTerm c hc f g =
      Sym2.lift ⟨fun x y ↦ c x y * (f x - f y) * (g x - g y),
        fun x y ↦ by dsimp only; rw [hc x y]; ring⟩ := rfl

@[simp, grind =] lemma edgeDirichletTerm_mk (c : V → V → ℝ) (hc : ∀ x y : V, c x y = c y x)
    (f g : V → ℝ) (x y : V) :
    edgeDirichletTerm c hc f g s(x, y) = c x y * (f x - f y) * (g x - g y) := rfl

/-- The formal weighted Laplacian restricted to finitely supported functions. -/
@[expose] noncomputable def formalWeightedLaplacianFinsupp (ω : V → ℝ) (c : V → V → ℝ) :
    (V →₀ ℝ) →ₗ[ℝ] (V →₀ ℝ) where
  toFun φ := by
    classical
    refine Finsupp.onFinset (φ.support ∪ φ.support.biUnion (fun y ↦ G.neighborFinset y))
      (G.formalWeightedLaplacian ω c φ) fun x hx ↦ ?_
    by_contra hnot
    have hx0 : φ x = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hnot (Finset.mem_union_left _ h)
    apply hx; rw [formalWeightedLaplacian_def, Finset.sum_eq_zero, mul_zero]; intro y hy
    have hy0 : φ y = 0 := Finsupp.notMem_support_iff.mp fun hys ↦ hnot (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr
        ⟨y, hys, (mem_neighborFinset G y x).mpr ((mem_neighborFinset G x y).mp hy).symm⟩))
    rw [hx0, hy0, sub_self, mul_zero]
  map_add' φ ψ := by ext x; exact G.formalWeightedLaplacian_add ω c φ ψ x
  map_smul' r φ := by ext x; exact G.formalWeightedLaplacian_smul ω c r φ x

@[simp, grind =] lemma formalWeightedLaplacianFinsupp_apply (ω : V → ℝ) (c : V → V → ℝ)
    (φ : V →₀ ℝ) (x : V) :
    G.formalWeightedLaplacianFinsupp ω c φ x = G.formalWeightedLaplacian ω c φ x := rfl

/-- The formal combinatorial Schrödinger operator restricted to finitely supported functions. -/
@[expose] noncomputable def formalSchrodingerFinsupp (a : V → V → ℝ) (W : V → ℝ) :
    (V →₀ ℝ) →ₗ[ℝ] (V →₀ ℝ) where
  toFun φ := by
    classical
    refine Finsupp.onFinset (φ.support ∪ φ.support.biUnion (fun y ↦ G.neighborFinset y))
      (G.formalSchrodinger a W φ) fun x hx ↦ ?_
    by_contra hnot
    have hx0 : φ x = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hnot (Finset.mem_union_left _ h)
    apply hx; rw [formalSchrodinger_def, hx0, mul_zero, add_zero, Finset.sum_eq_zero]; intro y hy
    have hy0 : φ y = 0 := Finsupp.notMem_support_iff.mp fun hys ↦ hnot (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr
        ⟨y, hys, (mem_neighborFinset G y x).mpr ((mem_neighborFinset G x y).mp hy).symm⟩))
    rw [hy0, sub_self, mul_zero]
  map_add' φ ψ := by ext x; exact G.formalSchrodinger_add a W φ ψ x
  map_smul' r φ := by ext x; exact G.formalSchrodinger_smul a W r φ x

@[simp, grind =] lemma formalSchrodingerFinsupp_apply (a : V → V → ℝ) (W : V → ℝ)
    (φ : V →₀ ℝ) (x : V) :
    G.formalSchrodingerFinsupp a W φ x = G.formalSchrodinger a W φ x := rfl

private lemma formal_vanish_outside_closedSupport [DecidableEq V] (φ : V →₀ ℝ) {x : V}
    (hx : x ∉ φ.support ∪ φ.support.biUnion (fun y ↦ G.neighborFinset y)) :
    φ x = 0 ∧ ∀ y ∈ G.neighborFinset x, φ y = 0 := by
  have hx0 : φ x = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hx (Finset.mem_union_left _ h)
  refine ⟨hx0, fun y hy ↦ Finsupp.notMem_support_iff.mp fun hy_supp ↦ ?_⟩
  exact hx (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨y, hy_supp, (mem_neighborFinset G y x).mpr ((mem_neighborFinset G x y).mp hy).symm⟩))

private lemma tsum_neighbor_eq_sum_square [DecidableEq V] [DecidableRel G.Adj]
    (φ : V →₀ ℝ) (F : V → V → ℝ) (hF : ∀ x y : V, φ x = 0 → φ y = 0 → F x y = 0) :
    let S := φ.support ∪ φ.support.biUnion (fun y ↦ G.neighborFinset y)
    ∑' x : V, ∑ y ∈ G.neighborFinset x, F x y =
      ∑ x ∈ S, ∑ y ∈ S, if G.Adj x y then F x y else 0 := by
  intro S; rw [tsum_eq_sum (s := S)]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_filter]
    refine (Finset.sum_subset_zero_on_sdiff (fun y hy ↦ ?_) (fun y hy ↦ ?_)
      (fun _ _ ↦ rfl)).symm
    · exact (mem_neighborFinset G x y).mpr (Finset.mem_filter.mp hy).2
    · obtain ⟨hyN, hyNot⟩ := Finset.mem_sdiff.mp hy
      have hadj : G.Adj x y := (mem_neighborFinset G x y).mp hyN
      have hyNotS : y ∉ S := fun hyS ↦ hyNot (Finset.mem_filter.mpr ⟨hyS, hadj⟩)
      obtain ⟨hy0, hx0⟩ := G.formal_vanish_outside_closedSupport φ hyNotS
      exact hF x y (hx0 x ((mem_neighborFinset G y x).mpr hadj.symm)) hy0
  · intro x hx
    obtain ⟨hx0, hy0⟩ := G.formal_vanish_outside_closedSupport φ hx
    exact Finset.sum_eq_zero fun y hy ↦ hF x y hx0 (hy0 y hy)

private lemma tsum_divergence_mul_eq_sum_square [DecidableEq V] [DecidableRel G.Adj]
    (c : V → V → ℝ) (φ : V →₀ ℝ) (g : V → ℝ) :
    let S := φ.support ∪ φ.support.biUnion (fun y ↦ G.neighborFinset y)
    ∑' x : V, (∑ y ∈ G.neighborFinset x, c x y * (φ x - φ y)) * g x =
      ∑ x ∈ S, ∑ y ∈ S, if G.Adj x y then c x y * (φ x - φ y) * g x else 0 := by
  simp_rw [Finset.sum_mul]
  exact G.tsum_neighbor_eq_sum_square φ (fun x y ↦ c x y * (φ x - φ y) * g x)
    fun x y hx hy ↦ by rw [hx, hy, sub_self, mul_zero, zero_mul]

omit [G.LocallyFinite] in
private lemma sum_square_swap [DecidableRel G.Adj] (S : Finset V) (F : V → V → ℝ) :
    (∑ x ∈ S, ∑ y ∈ S, if G.Adj x y then F x y else 0) =
      ∑ x ∈ S, ∑ y ∈ S, if G.Adj x y then F y x else 0 := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp only [G.adj_comm]

private lemma tsum_divergence_mul_eq_half_sum {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (φ : V →₀ ℝ) (g : V → ℝ) :
    ∑' x : V, (∑ y ∈ G.neighborFinset x, c x y * (φ x - φ y)) * g x =
      (1 / 2) * ∑' x : V, ∑ y ∈ G.neighborFinset x, c x y * (φ x - φ y) * (g x - g y) := by
  classical
  set S : Finset V := φ.support ∪ φ.support.biUnion (fun y ↦ G.neighborFinset y)
  have hL := G.tsum_divergence_mul_eq_sum_square c φ g
  have hR := G.tsum_neighbor_eq_sum_square φ (fun x y ↦ c x y * (φ x - φ y) * (g x - g y))
    fun x y hx hy ↦ by rw [hx, hy, sub_self, mul_zero, zero_mul]
  have hswap : (∑ x ∈ S, ∑ y ∈ S, if G.Adj x y then c x y * (φ x - φ y) * g x else 0) =
      ∑ x ∈ S, ∑ y ∈ S, if G.Adj x y then -(c x y * (φ x - φ y) * g y) else 0 := by
    rw [G.sum_square_swap S]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
      split_ifs
      · rw [hc y x]; ring
      · rfl
  have h2 : 2 * (∑ x ∈ S, ∑ y ∈ S, if G.Adj x y then c x y * (φ x - φ y) * g x else 0) =
      ∑ x ∈ S, ∑ y ∈ S, if G.Adj x y then c x y * (φ x - φ y) * (g x - g y) else 0 := by
    rw [two_mul]; nth_rw 2 [hswap]; simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> ring
  rw [hL, hR, ← h2]; ring

private lemma tsum_divergence_mul_eq_symm {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (φ : V →₀ ℝ) (g : V → ℝ) :
    ∑' x : V, (∑ y ∈ G.neighborFinset x, c x y * (φ x - φ y)) * g x =
      ∑' x : V, φ x * (∑ y ∈ G.neighborFinset x, c x y * (g x - g y)) := by
  classical
  set S : Finset V := φ.support ∪ φ.support.biUnion (fun y ↦ G.neighborFinset y)
  have hL := G.tsum_divergence_mul_eq_sum_square c φ g
  have hR : ∑' x : V, φ x * (∑ y ∈ G.neighborFinset x, c x y * (g x - g y)) =
      ∑ x ∈ S, ∑ y ∈ S, if G.Adj x y then φ x * (c x y * (g x - g y)) else 0 := by
    simp_rw [Finset.mul_sum]
    exact G.tsum_neighbor_eq_sum_square φ (fun x y ↦ φ x * (c x y * (g x - g y)))
      fun x _ hx _ ↦ by rw [hx, zero_mul]
  rw [hL, hR]
  have hsplit : (∑ x ∈ S, ∑ y ∈ S, if G.Adj x y then c x y * (φ x - φ y) * g x else 0) =
      (∑ x ∈ S, ∑ y ∈ S, if G.Adj x y then c x y * φ x * g x else 0) -
        ∑ x ∈ S, ∑ y ∈ S, if G.Adj x y then c x y * φ y * g x else 0 := by
    simp_rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> ring
  have hswap : (∑ x ∈ S, ∑ y ∈ S, if G.Adj x y then c x y * φ y * g x else 0) =
      ∑ x ∈ S, ∑ y ∈ S, if G.Adj x y then c x y * φ x * g y else 0 := by
    rw [G.sum_square_swap S]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
      split_ifs
      · rw [hc y x]
      · rfl
  rw [hsplit, hswap]; simp_rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> ring

private lemma sq_mul_formalWeightedLaplacian_mul {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    (c : V → V → ℝ) (f g : V → ℝ) :
    (fun x : V ↦ (ω x) ^ 2 * G.formalWeightedLaplacian ω c f x * g x) =
      fun x : V ↦ (∑ y ∈ G.neighborFinset x, c x y * (f x - f y)) * g x := funext fun x ↦ by
  rw [formalWeightedLaplacian_def, ← mul_assoc, mul_one_div_cancel (pow_ne_zero 2 (hω x).ne'),
    one_mul]

/-- **Discrete Green's symmetry identity** for `formalWeightedLaplacian`:
$\sum_x \omega(x)^2 (\Delta_{\omega, c} \varphi)(x) g(x) =
\sum_x \omega(x)^2 \varphi(x) (\Delta_{\omega, c} g)(x)$. -/
theorem tsum_weighted_mul_formalWeightedLaplacian_eq_symm
    {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (φ : V →₀ ℝ) (g : V → ℝ) :
    ∑' x : V, (ω x) ^ 2 * G.formalWeightedLaplacian ω c φ x * g x =
      ∑' x : V, (ω x) ^ 2 * φ x * G.formalWeightedLaplacian ω c g x := by
  have h2 : (fun x : V ↦ (ω x) ^ 2 * φ x * G.formalWeightedLaplacian ω c g x) =
      fun x : V ↦ φ x * (∑ y ∈ G.neighborFinset x, c x y * (g x - g y)) := funext fun x ↦ by
    rw [formalWeightedLaplacian_def]; have hne := (hω x).ne'; field_simp [hne]
  rw [G.sq_mul_formalWeightedLaplacian_mul hω c φ g, h2]
  exact G.tsum_divergence_mul_eq_symm hc φ g

/-- **Discrete Green's Dirichlet-form identity** for `formalWeightedLaplacian`:
$\sum_x \omega(x)^2 (\Delta_{\omega, c} \varphi)(x) g(x) =
\frac{1}{2} \sum_x \sum_{y \sim x} c(x, y) (\varphi(x) - \varphi(y)) (g(x) - g(y))$. -/
theorem tsum_weighted_mul_formalWeightedLaplacian_eq_half_sum
    {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (φ : V →₀ ℝ) (g : V → ℝ) :
    ∑' x : V, (ω x) ^ 2 * G.formalWeightedLaplacian ω c φ x * g x =
      (1 / 2) * ∑' x : V, ∑ y ∈ G.neighborFinset x, c x y * (φ x - φ y) * (g x - g y) := by
  rw [G.sq_mul_formalWeightedLaplacian_mul hω c φ g]
  exact G.tsum_divergence_mul_eq_half_sum hc φ g

/-- **Unoriented edge-sum bridge**: for a symmetric function $F : V \times V \to \mathbb{R}$
whose active edges have endpoints touching a finite vertex set $S$, the sum over unoriented edges
$e \in E(G)$ equals half the ordered sum over vertices and neighbors. -/
theorem tsum_edgeSet_sym2Lift_eq_half_sum {F : V → V → ℝ}
    (hF : ∀ x y : V, F x y = F y x)
    (hsupp : ∃ S : Finset V, ∀ x y : V, G.Adj x y → F x y ≠ 0 → x ∈ S ∨ y ∈ S) :
    ∑' e : G.edgeSet, Sym2.lift ⟨F, hF⟩ (e : Sym2 V) =
      (1 / 2 : ℝ) * ∑' x : V, ∑ y ∈ G.neighborFinset x, F x y := by
  classical
  obtain ⟨S, hS⟩ := hsupp
  let f : Sym2 V → ℝ := Sym2.lift ⟨F, hF⟩
  let T : Finset V := S ∪ S.biUnion (fun x ↦ G.neighborFinset x)
  have hT (x y : V) (hadj : G.Adj x y) (hne : F x y ≠ 0) : x ∈ T ∧ y ∈ T := by
    rcases hS x y hadj hne with hx | hy
    · exact ⟨Finset.mem_union_left _ hx, Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨x, hx, (mem_neighborFinset G x y).mpr hadj⟩)⟩
    · exact ⟨Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨y, hy, (mem_neighborFinset G y x).mpr hadj.symm⟩),
        Finset.mem_union_left _ hy⟩
  let D : Finset (V × V) := (T ×ˢ T).filter (fun p ↦ G.Adj p.1 p.2)
  let E : Finset (Sym2 V) := D.image (fun p ↦ s(p.1, p.2))
  have hL : ∑' e : G.edgeSet, f (e : Sym2 V) = ∑ e ∈ E, f e := by
    rw [tsum_eq_sum (s := E.subtype (· ∈ G.edgeSet))]
    · refine Finset.sum_bij (fun e _ ↦ (e : Sym2 V)) (fun _ he ↦ Finset.mem_subtype.mp he)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun e he ↦ ?_) (fun _ _ ↦ rfl)
      obtain ⟨_, hp, rfl⟩ := Finset.mem_image.mp he
      exact ⟨⟨_, (Finset.mem_filter.mp hp).2⟩, Finset.mem_subtype.mpr he, rfl⟩
    · rintro ⟨e, he⟩ hnot
      induction e using Sym2.ind with | _ x y =>
        change F x y = 0; by_contra hne
        exact hnot (Finset.mem_subtype.mpr (Finset.mem_image_of_mem _
          (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr (hT x y he hne), he⟩)))
  have hR : ∑' x : V, ∑ y ∈ G.neighborFinset x, F x y = ∑ p ∈ D, F p.1 p.2 := by
    rw [tsum_eq_sum (s := T)]
    · rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_filter]
      refine (Finset.sum_subset_zero_on_sdiff
        (fun y hy ↦ (mem_neighborFinset G x y).mpr (Finset.mem_filter.mp hy).2) (fun y hy ↦ ?_)
        (fun _ _ ↦ rfl)).symm
      obtain ⟨hyN, hyNot⟩ := Finset.mem_sdiff.mp hy
      have hadj : G.Adj x y := (mem_neighborFinset G x y).mp hyN
      by_contra hne; exact hyNot (Finset.mem_filter.mpr ⟨(hT x y hadj hne).2, hadj⟩)
    · exact fun x hx ↦ Finset.sum_eq_zero fun y hy ↦ by_contra fun hne ↦
        hx (hT x y ((mem_neighborFinset G x y).mp hy) hne).1
  have hdouble : ∑ p ∈ D, F p.1 p.2 = 2 * ∑ e ∈ E, f e := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : V × V ↦ s(p.1, p.2))
      (fun _ hp ↦ Finset.mem_image_of_mem _ hp), Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hxyT, hadj⟩ := Finset.mem_filter.mp hxy
    have hfib : D.filter (fun p ↦ s(p.1, p.2) = s(x, y)) = {(x, y), (y, x)} := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
        Sym2.eq, Sym2.rel_iff', Prod.swap_prod_mk]
      refine ⟨fun h ↦ h.2, ?_⟩
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨hxy, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr (Finset.mem_product.mp hxyT).symm,
          hadj.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
    rw [hfib, Finset.sum_pair fun h ↦ G.ne_of_adj hadj (Prod.mk.inj h).1]
    change F x y + F y x = 2 * F x y; rw [← hF x y, two_mul]
  change ∑' e : G.edgeSet, f (e : Sym2 V) = _; rw [hL, hR, hdouble]; ring

/-- Unoriented edge-sum representation of the discrete bilinear Dirichlet form for a finitely
supported test function $\varphi \in C_0(V)$ and arbitrary $g : V \to \mathbb{R}$. -/
theorem tsum_edgeSet_edgeDirichletTerm_eq_half_sum {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (φ : V →₀ ℝ) (g : V → ℝ) :
    ∑' e : G.edgeSet, edgeDirichletTerm c hc φ g (e : Sym2 V) =
      (1 / 2 : ℝ) * ∑' x : V, ∑ y ∈ G.neighborFinset x,
        c x y * (φ x - φ y) * (g x - g y) := by
  refine G.tsum_edgeSet_sym2Lift_eq_half_sum (F := fun x y ↦ c x y * (φ x - φ y) * (g x - g y))
    (fun x y ↦ by rw [hc x y]; ring) ⟨φ.support, fun x y _ hne ↦ by_contra fun hnot ↦ ?_⟩
  rw [not_or, Finsupp.notMem_support_iff, Finsupp.notMem_support_iff] at hnot
  exact hne (by rw [hnot.1, hnot.2, sub_self, mul_zero, zero_mul])

/-- **Unoriented edge-sum Green's identity** for `formalWeightedLaplacian`:
$\sum_x \omega(x)^2 (\Delta_{\omega, c} \varphi)(x) g(x) =
\sum_{e \in E(G)} \mathrm{edgeDirichletTerm}(c, \varphi, g)(e)$. -/
theorem tsum_weighted_mul_formalWeightedLaplacian_eq_tsum_edgeSet {ω : V → ℝ}
    (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (φ : V →₀ ℝ) (g : V → ℝ) :
    ∑' x : V, (ω x) ^ 2 * G.formalWeightedLaplacian ω c φ x * g x =
      ∑' e : G.edgeSet, edgeDirichletTerm c hc φ g (e : Sym2 V) := by
  rw [G.tsum_weighted_mul_formalWeightedLaplacian_eq_half_sum hω hc φ g,
    G.tsum_edgeSet_edgeDirichletTerm_eq_half_sum hc φ g]

private lemma summable_finsupp_mul (φ : V →₀ ℝ) (h : V → ℝ) :
    Summable (fun x : V ↦ φ x * h x) :=
  summable_of_ne_finset_zero (s := φ.support) fun x hx ↦ by
    rw [Finsupp.notMem_support_iff.mp hx, zero_mul]

private lemma tsum_mul_formalSchrodinger_split (a : V → V → ℝ) (W : V → ℝ)
    (φ : V →₀ ℝ) (g : V → ℝ) :
    ∑' x : V, G.formalSchrodinger a W φ x * g x =
      (∑' x : V, (∑ y ∈ G.neighborFinset x, a x y * (φ x - φ y)) * g x) +
        ∑' x : V, W x * φ x * g x := by
  classical
  have h1 : Summable (fun x : V ↦ (∑ y ∈ G.neighborFinset x, a x y * (φ x - φ y)) * g x) :=
    summable_of_ne_finset_zero (s := φ.support ∪ φ.support.biUnion (fun y ↦ G.neighborFinset y))
      fun x hx ↦ by
        obtain ⟨hx0, hy0⟩ := G.formal_vanish_outside_closedSupport φ hx
        rw [Finset.sum_eq_zero (fun y hy ↦ by rw [hx0, hy0 y hy, sub_self, mul_zero]), zero_mul]
  have h2 : Summable (fun x : V ↦ W x * φ x * g x) :=
    (summable_finsupp_mul φ (fun x ↦ W x * g x)).congr fun x ↦ by ring
  rw [← h1.tsum_add h2]
  exact tsum_congr fun x ↦ by rw [formalSchrodinger_def, add_mul]

/-- **Discrete Green's symmetry identity** for `formalSchrodinger`:
$\sum_x ((\Delta_{1, a} + W) \varphi)(x) g(x) = \sum_x \varphi(x) ((\Delta_{1, a} + W) g)(x)$. -/
theorem tsum_mul_formalSchrodinger_eq_symm {a : V → V → ℝ} (ha : ∀ x y : V, a x y = a y x)
    (W : V → ℝ) (φ : V →₀ ℝ) (g : V → ℝ) :
    ∑' x : V, G.formalSchrodinger a W φ x * g x =
      ∑' x : V, φ x * G.formalSchrodinger a W g x := by
  rw [G.tsum_mul_formalSchrodinger_split a W φ g, G.tsum_divergence_mul_eq_symm ha φ g]
  have hW : (∑' x : V, W x * φ x * g x) = ∑' x : V, φ x * (W x * g x) :=
    tsum_congr fun x ↦ by ring
  rw [hW, ← (summable_finsupp_mul φ _).tsum_add (summable_finsupp_mul φ _)]
  exact tsum_congr fun x ↦ by rw [formalSchrodinger_def, mul_add]

/-- **Bilinear Green's identity** for `formalSchrodinger`. -/
theorem tsum_mul_formalSchrodinger_eq_half_sum {a : V → V → ℝ} (ha : ∀ x y : V, a x y = a y x)
    (W : V → ℝ) (φ : V →₀ ℝ) (g : V → ℝ) :
    ∑' x : V, G.formalSchrodinger a W φ x * g x =
      (1 / 2) * (∑' x : V, ∑ y ∈ G.neighborFinset x, a x y * (φ x - φ y) * (g x - g y)) +
        ∑' x : V, W x * φ x * g x := by
  rw [G.tsum_mul_formalSchrodinger_split a W φ g, G.tsum_divergence_mul_eq_half_sum ha φ g]

/-- **Quadratic form identity** for `formalSchrodinger`. -/
theorem tsum_mul_formalSchrodinger_self {a : V → V → ℝ} (ha : ∀ x y : V, a x y = a y x)
    (W : V → ℝ) (φ : V →₀ ℝ) :
    ∑' x : V, G.formalSchrodinger a W φ x * φ x =
      (1 / 2) * (∑' x : V, ∑ y ∈ G.neighborFinset x, a x y * (φ x - φ y) ^ 2) +
        ∑' x : V, W x * (φ x) ^ 2 := by
  rw [G.tsum_mul_formalSchrodinger_eq_half_sum ha W φ φ]
  congr 1
  · congr 1; exact tsum_congr fun x ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  · exact tsum_congr fun x ↦ by ring

end FormalOperators

/-! ### Unbounded `LinearPMap` Operators and Maximal Adjoint Characterization -/

section UnboundedOperators

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

/-- The unbounded weighted graph Laplacian $\Delta_{\omega, c}$ on `WeightedL2 ω hω` with core
domain $C_0(V) = \mathrm{range}(\mathrm{finsuppToWeightedL2})$. -/
@[expose] noncomputable def weightedLaplacianPMap (ω : V → ℝ) (hω : ∀ x : V, 0 < ω x)
    (c : V → V → ℝ) :
    WeightedL2 ω hω →ₗ.[ℝ] WeightedL2 ω hω where
  domain := LinearMap.range (finsuppToWeightedL2 ω hω)
  toFun := (finsuppToWeightedL2 ω hω).comp ((G.formalWeightedLaplacianFinsupp ω c).comp
    (LinearEquiv.ofInjective (finsuppToWeightedL2 ω hω)
      (finsuppToWeightedL2_injective ω hω)).symm.toLinearMap)

/-- The unbounded combinatorial Schrödinger operator $\Delta_{1, a} + W$ on $\ell^2(V; \mathbb{R})$
with core domain $C_0(V) = \mathrm{range}(\mathrm{finsuppToRealL2})$. -/
@[expose] noncomputable def schrodingerPMap (a : V → V → ℝ) (W : V → ℝ) :
    lp (fun _ : V ↦ ℝ) 2 →ₗ.[ℝ] lp (fun _ : V ↦ ℝ) 2 where
  domain := LinearMap.range (finsuppToRealL2 (V := V))
  toFun := (finsuppToRealL2 (V := V)).comp ((G.formalSchrodingerFinsupp a W).comp
    (LinearEquiv.ofInjective (finsuppToRealL2 (V := V))
      finsuppToRealL2_injective).symm.toLinearMap)

/-- The domain of `weightedLaplacianPMap` is dense in `WeightedL2 ω hω`. -/
theorem dense_weightedLaplacianPMap_domain (ω : V → ℝ) (hω : ∀ x : V, 0 < ω x) (c : V → V → ℝ) :
    Dense ((G.weightedLaplacianPMap ω hω c).domain : Set (WeightedL2 ω hω)) :=
  dense_finsuppToWeightedL2_range ω hω

/-- The domain of `schrodingerPMap` is dense in $\ell^2(V; \mathbb{R})$. -/
theorem dense_schrodingerPMap_domain (a : V → V → ℝ) (W : V → ℝ) :
    Dense ((G.schrodingerPMap a W).domain : Set (lp (fun _ : V ↦ ℝ) 2)) :=
  dense_finsuppToRealL2_range

@[simp, grind =] theorem weightedLaplacianPMap_apply_finsupp (ω : V → ℝ) (hω : ∀ x : V, 0 < ω x)
    (c : V → V → ℝ) (φ : V →₀ ℝ) :
    G.weightedLaplacianPMap ω hω c ⟨finsuppToWeightedL2 ω hω φ, ⟨φ, rfl⟩⟩ =
      finsuppToWeightedL2 ω hω (G.formalWeightedLaplacianFinsupp ω c φ) :=
  congrArg (fun ψ ↦ finsuppToWeightedL2 ω hω (G.formalWeightedLaplacianFinsupp ω c ψ))
    ((LinearEquiv.ofInjective (finsuppToWeightedL2 ω hω)
      (finsuppToWeightedL2_injective ω hω)).symm_apply_apply φ)

@[simp, grind =] theorem schrodingerPMap_apply_finsupp (a : V → V → ℝ) (W : V → ℝ) (φ : V →₀ ℝ) :
    G.schrodingerPMap a W ⟨finsuppToRealL2 φ, ⟨φ, rfl⟩⟩ =
      finsuppToRealL2 (G.formalSchrodingerFinsupp a W φ) :=
  congrArg (fun ψ ↦ finsuppToRealL2 (G.formalSchrodingerFinsupp a W ψ))
    ((LinearEquiv.ofInjective (finsuppToRealL2 (V := V))
      finsuppToRealL2_injective).symm_apply_apply φ)

/-- For symmetric conductance $c$, `weightedLaplacianPMap` is formally self-adjoint. -/
theorem isFormalAdjoint_weightedLaplacianPMap {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x) :
    (G.weightedLaplacianPMap ω hω c).IsFormalAdjoint (G.weightedLaplacianPMap ω hω c) := by
  rintro ⟨_, φ, rfl⟩ ⟨_, ψ, rfl⟩
  rw [G.weightedLaplacianPMap_apply_finsupp, G.weightedLaplacianPMap_apply_finsupp,
    weightedL2_inner_eq_tsum, weightedL2_inner_eq_tsum]
  simp only [finsuppToWeightedL2_apply, formalWeightedLaplacianFinsupp_apply]
  exact G.tsum_weighted_mul_formalWeightedLaplacian_eq_symm hω hc φ ψ

/-- For symmetric conductance $a$ and any potential $W$, `schrodingerPMap` is formally
self-adjoint. -/
theorem isFormalAdjoint_schrodingerPMap {a : V → V → ℝ} (ha : ∀ x y : V, a x y = a y x)
    (W : V → ℝ) :
    (G.schrodingerPMap a W).IsFormalAdjoint (G.schrodingerPMap a W) := by
  rintro ⟨_, φ, rfl⟩ ⟨_, ψ, rfl⟩
  rw [G.schrodingerPMap_apply_finsupp, G.schrodingerPMap_apply_finsupp,
    lp.inner_eq_tsum, lp.inner_eq_tsum]
  simp only [RCLike.inner_apply, conj_trivial, finsuppToRealL2_apply,
    formalSchrodingerFinsupp_apply]
  simpa only [mul_comm] using G.tsum_mul_formalSchrodinger_eq_symm ha W φ ψ

/-- For symmetric conductance $c \ge 0$ on edges, `weightedLaplacianPMap` is nonnegative. -/
theorem inner_weightedLaplacianPMap_self_nonneg {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    (f : (G.weightedLaplacianPMap ω hω c).domain) :
    0 ≤ ⟪G.weightedLaplacianPMap ω hω c f, (f : WeightedL2 ω hω)⟫_ℝ := by
  rcases f with ⟨_, φ, rfl⟩
  rw [G.weightedLaplacianPMap_apply_finsupp, weightedL2_inner_eq_tsum]
  simp only [finsuppToWeightedL2_apply, formalWeightedLaplacianFinsupp_apply]
  rw [G.tsum_weighted_mul_formalWeightedLaplacian_eq_half_sum hω hc φ φ]
  refine mul_nonneg (by norm_num) (tsum_nonneg fun x ↦ Finset.sum_nonneg fun y hy ↦ ?_)
  have hsq : c x y * (φ x - φ y) * (φ x - φ y) = c x y * (φ x - φ y) ^ 2 := by ring
  rw [hsq]; exact mul_nonneg (hc_nonneg x y ((mem_neighborFinset G x y).mp hy)) (sq_nonneg _)

/-- For symmetric $a \ge 0$ on edges and $W \ge \kappa$, `schrodingerPMap` satisfies
$\kappa \|u\|^2 \le \langle (\Delta_{1, a} + W) u, u \rangle$. -/
theorem inner_schrodingerPMap_self_ge {a : V → V → ℝ} (ha : ∀ x y : V, a x y = a y x)
    (ha_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ a x y) {W : V → ℝ} {κ : ℝ}
    (hW : ∀ x : V, κ ≤ W x) (u : (G.schrodingerPMap a W).domain) :
    κ * ‖(u : lp (fun _ : V ↦ ℝ) 2)‖ ^ 2 ≤
      ⟪G.schrodingerPMap a W u, (u : lp (fun _ : V ↦ ℝ) 2)⟫_ℝ := by
  rcases u with ⟨_, φ, rfl⟩
  rw [G.schrodingerPMap_apply_finsupp, lp.inner_eq_tsum]
  simp_rw [RCLike.inner_apply, conj_trivial, finsuppToRealL2_apply, formalSchrodingerFinsupp_apply,
    mul_comm (φ _) (G.formalSchrodinger a W φ _)]
  rw [G.tsum_mul_formalSchrodinger_self ha W φ]
  have hdir : 0 ≤ (1 / 2) * ∑' x : V, ∑ y ∈ G.neighborFinset x, a x y * (φ x - φ y) ^ 2 :=
    mul_nonneg (by norm_num) (tsum_nonneg fun x ↦ Finset.sum_nonneg fun y hy ↦
      mul_nonneg (ha_nonneg x y ((mem_neighborFinset G x y).mp hy)) (sq_nonneg _))
  have hnorm : κ * ‖finsuppToRealL2 φ‖ ^ 2 = ∑' x : V, κ * (φ x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum, ← tsum_mul_left]
    exact tsum_congr fun x ↦ by
      rw [RCLike.inner_apply, conj_trivial, finsuppToRealL2_apply, sq]
  rw [hnorm]
  have hpot : ∑' x : V, κ * (φ x) ^ 2 ≤ ∑' x : V, W x * (φ x) ^ 2 :=
    Summable.tsum_le_tsum (fun x ↦ mul_le_mul_of_nonneg_right (hW x) (sq_nonneg _))
      ((summable_finsupp_mul φ (fun x ↦ κ * φ x)).congr fun x ↦ by ring)
      ((summable_finsupp_mul φ (fun x ↦ W x * φ x)).congr fun x ↦ by ring)
  linarith

/-- Pointwise evaluation of `(G.weightedLaplacianPMap ω hω c)†`: it acts on its domain as the
formal weighted Laplacian $\Delta_{\omega, c}$. -/
theorem adjoint_weightedLaplacianPMap_apply {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (f : (G.weightedLaplacianPMap ω hω c)†.domain) (x : V) :
    ((G.weightedLaplacianPMap ω hω c)† f) x =
      G.formalWeightedLaplacian ω c (f : WeightedL2 ω hω) x := by
  classical
  have hadj := LinearPMap.adjoint_isFormalAdjoint (G.dense_weightedLaplacianPMap_domain ω hω c)
    f ⟨finsuppToWeightedL2 ω hω (Finsupp.single x 1), ⟨Finsupp.single x 1, rfl⟩⟩
  rw [G.weightedLaplacianPMap_apply_finsupp] at hadj
  have hL : ⟪(G.weightedLaplacianPMap ω hω c)† f,
      finsuppToWeightedL2 ω hω (Finsupp.single x 1)⟫_ℝ =
      (ω x) ^ 2 * ((G.weightedLaplacianPMap ω hω c)† f) x := by
    rw [inner_weightedL2_finsupp_eq_sum, Finsupp.support_single x one_ne_zero,
      Finset.sum_singleton, Finsupp.single_eq_same, mul_one]
  have hR : ⟪(f : WeightedL2 ω hω), finsuppToWeightedL2 ω hω
      (G.formalWeightedLaplacianFinsupp ω c (Finsupp.single x 1))⟫_ℝ =
      (ω x) ^ 2 * G.formalWeightedLaplacian ω c (f : WeightedL2 ω hω) x := by
    rw [real_inner_comm, weightedL2_inner_eq_tsum]
    simp only [finsuppToWeightedL2_apply, formalWeightedLaplacianFinsupp_apply]
    rw [G.tsum_weighted_mul_formalWeightedLaplacian_eq_symm hω hc (Finsupp.single x 1)
      (f : WeightedL2 ω hω), tsum_eq_sum (s := {x})]
    · rw [Finset.sum_singleton, Finsupp.single_eq_same, mul_one]
    · intro y hy
      rw [Finsupp.single_eq_of_ne (Finset.notMem_singleton.mp hy), mul_zero, zero_mul]
  rw [hL, hR] at hadj
  exact mul_left_cancel₀ (pow_ne_zero 2 (hω x).ne') hadj

/-- **Maximal adjoint domain characterization** for `weightedLaplacianPMap`:
$f \in \ell^2_\omega(V; \mathbb{R})$ lies in the adjoint domain iff
$\sum_x \omega(x)^2 (\Delta_{\omega, c} f)(x)^2 < \infty$. -/
theorem mem_adjoint_weightedLaplacianPMap_domain_iff {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x) (f : WeightedL2 ω hω) :
    f ∈ (G.weightedLaplacianPMap ω hω c)†.domain ↔
      Summable (fun x : V ↦ (ω x) ^ 2 * (G.formalWeightedLaplacian ω c f x) ^ 2) := by
  constructor
  · intro hf
    exact (weightedL2_summable_sq_mul_sq ((G.weightedLaplacianPMap ω hω c)† ⟨f, hf⟩)).congr
      fun x ↦ by rw [G.adjoint_weightedLaplacianPMap_apply hω hc ⟨f, hf⟩ x]
  · intro hsum
    refine LinearPMap.mem_adjoint_domain_of_exists f
      ⟨weightedL2OfFun ω hω (G.formalWeightedLaplacian ω c f) hsum, ?_⟩
    rintro ⟨_, φ, rfl⟩
    rw [G.weightedLaplacianPMap_apply_finsupp, real_inner_comm _ f,
      weightedL2_inner_eq_tsum, weightedL2_inner_eq_tsum]
    simp only [weightedL2OfFun_apply, finsuppToWeightedL2_apply,
      formalWeightedLaplacianFinsupp_apply]
    rw [G.tsum_weighted_mul_formalWeightedLaplacian_eq_symm hω hc φ f]
    exact tsum_congr fun x ↦ by ring

/-- Pointwise evaluation of `(G.schrodingerPMap a W)†`: it acts on its domain as the formal
combinatorial Schrödinger operator $\Delta_{1, a} + W$. -/
theorem adjoint_schrodingerPMap_apply {a : V → V → ℝ} (ha : ∀ x y : V, a x y = a y x)
    (W : V → ℝ) (u : (G.schrodingerPMap a W)†.domain) (x : V) :
    ((G.schrodingerPMap a W)† u) x =
      G.formalSchrodinger a W (u : lp (fun _ : V ↦ ℝ) 2) x := by
  classical
  have hadj := LinearPMap.adjoint_isFormalAdjoint (G.dense_schrodingerPMap_domain a W)
    u ⟨finsuppToRealL2 (Finsupp.single x 1), ⟨Finsupp.single x 1, rfl⟩⟩
  rw [G.schrodingerPMap_apply_finsupp] at hadj
  have hL : ⟪(G.schrodingerPMap a W)† u, finsuppToRealL2 (Finsupp.single x 1)⟫_ℝ =
      ((G.schrodingerPMap a W)† u) x := by
    rw [inner_realL2_finsupp_eq_sum, Finsupp.support_single x one_ne_zero,
      Finset.sum_singleton, Finsupp.single_eq_same, mul_one]
  have hR : ⟪(u : lp (fun _ : V ↦ ℝ) 2),
      finsuppToRealL2 (G.formalSchrodingerFinsupp a W (Finsupp.single x 1))⟫_ℝ =
      G.formalSchrodinger a W (u : lp (fun _ : V ↦ ℝ) 2) x := by
    rw [real_inner_comm, lp.inner_eq_tsum]
    simp_rw [RCLike.inner_apply, conj_trivial, finsuppToRealL2_apply,
      formalSchrodingerFinsupp_apply,
      mul_comm ((u : lp (fun _ : V ↦ ℝ) 2) _) (G.formalSchrodinger a W (Finsupp.single x 1) _)]
    rw [G.tsum_mul_formalSchrodinger_eq_symm ha W (Finsupp.single x 1)
      (u : lp (fun _ : V ↦ ℝ) 2), tsum_eq_sum (s := {x})]
    · rw [Finset.sum_singleton, Finsupp.single_eq_same, one_mul]
    · intro y hy
      rw [Finsupp.single_eq_of_ne (Finset.notMem_singleton.mp hy), zero_mul]
  rw [hL, hR] at hadj
  exact hadj

/-- **Maximal adjoint domain characterization** for `schrodingerPMap`:
$u \in \ell^2(V; \mathbb{R})$ lies in the adjoint domain iff
$\sum_x ((\Delta_{1, a} + W) u)(x)^2 < \infty$. -/
theorem mem_adjoint_schrodingerPMap_domain_iff {a : V → V → ℝ} (ha : ∀ x y : V, a x y = a y x)
    (W : V → ℝ) (u : lp (fun _ : V ↦ ℝ) 2) :
    u ∈ (G.schrodingerPMap a W)†.domain ↔
      Summable (fun x : V ↦ (G.formalSchrodinger a W u x) ^ 2) := by
  constructor
  · intro hu
    refine (lp.summable_inner (𝕜 := ℝ)
      ((G.schrodingerPMap a W)† ⟨u, hu⟩) ((G.schrodingerPMap a W)† ⟨u, hu⟩)).congr fun x ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, G.adjoint_schrodingerPMap_apply ha W ⟨u, hu⟩ x, sq]
  · intro hsum
    have hmem : Memℓp (G.formalSchrodinger a W u) 2 := by
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
      refine hsum.congr fun x ↦ ?_
      have h2 : (2 : ENNReal).toReal = (2 : ℕ) := by norm_num
      rw [h2, Real.rpow_natCast, Real.norm_eq_abs, sq_abs]
    refine LinearPMap.mem_adjoint_domain_of_exists u
      ⟨⟨G.formalSchrodinger a W u, hmem⟩, ?_⟩
    rintro ⟨_, φ, rfl⟩
    rw [G.schrodingerPMap_apply_finsupp, real_inner_comm _ u, lp.inner_eq_tsum, lp.inner_eq_tsum]
    simp only [RCLike.inner_apply, conj_trivial, finsuppToRealL2_apply,
      formalSchrodingerFinsupp_apply]
    exact (G.tsum_mul_formalSchrodinger_eq_symm ha W φ u).symm.trans
      (tsum_congr fun x ↦ by ring)

end UnboundedOperators

/-! ### Keller–Lenz Ray-Divergence Defect-Kernel Vanishing -/

section KellerLenzRayCriterion

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

/-- Discrete strict-ascent lemma: if $c \ge 0$ on edges and $(\Delta_{\omega, c} f)(x) < 0$, then
$x$ has a neighbor $y$ with $f(x) < f(y)$. -/
theorem exists_adj_lt_of_formalWeightedLaplacian_lt_zero (ω : V → ℝ)
    {c : V → V → ℝ} (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    {f : V → ℝ} {x : V} (hlt : G.formalWeightedLaplacian ω c f x < 0) :
    ∃ y : V, G.Adj x y ∧ f x < f y := by
  rw [formalWeightedLaplacian_def] at hlt
  have hsum_neg : ∑ y ∈ G.neighborFinset x, c x y * (f x - f y) < 0 := by
    by_contra hge; push Not at hge
    exact (not_le_of_gt hlt) (mul_nonneg (by positivity) hge)
  by_contra hno; push Not at hno
  refine (not_le_of_gt hsum_neg) (Finset.sum_nonneg fun y hy ↦ ?_)
  have hadj : G.Adj x y := (mem_neighborFinset G x y).mp hy
  exact mul_nonneg (hc_nonneg x y hadj) (sub_nonneg.mpr (hno y hadj))

/-- **Keller–Lenz ray-divergence defect-kernel vanishing**: if $G$ is locally finite, $\omega > 0$,
$c \ge 0$ on edges, $\lambda > 0$, and every injective infinite ray $\gamma : \mathbb{N} \to V$
satisfies $\sum_{n = 0}^\infty \omega(\gamma(n))^2 = \infty$, then any
$f \in \ell^2_\omega(V; \mathbb{R})$ solving $\Delta_{\omega, c} f + \lambda f = 0$ vanishes. -/
theorem eq_zero_of_formalWeightedLaplacian_add_eq_zero_of_ray
    {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y) {lam : ℝ} (hlam : 0 < lam)
    (hray : ∀ γ : ℕ → V, Function.Injective γ → (∀ n : ℕ, G.Adj (γ n) (γ (n + 1))) →
      ¬ Summable (fun n : ℕ ↦ (ω (γ n)) ^ 2))
    {f : WeightedL2 ω hω}
    (hsol : ∀ x : V, G.formalWeightedLaplacian ω c f x + lam * f x = 0) :
    f = 0 := by
  by_contra hne
  have hex : ∃ g : WeightedL2 ω hω,
      (∀ x : V, G.formalWeightedLaplacian ω c g x + lam * g x = 0) ∧ ∃ x₀ : V, 0 < g x₀ := by
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : V, f x₀ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne (weightedL2_ext fun x ↦ by rw [hall x, weightedL2_apply_zero])
    rcases lt_or_gt_of_ne hx₀ with hlt | hgt
    · refine ⟨-f, fun x ↦ ?_, x₀, by rw [weightedL2_apply_neg]; linarith⟩
      have hfn : (-f : WeightedL2 ω hω) = -(f : V → ℝ) := funext fun y ↦ weightedL2_apply_neg f y
      rw [hfn, G.formalWeightedLaplacian_neg ω c f x, Pi.neg_apply]; linarith [hsol x]
    · exact ⟨f, hsol, x₀, hgt⟩
  obtain ⟨g, hg_sol, x₀, hx₀⟩ := hex
  have hstep : ∀ x : V, 0 < g x → ∃ y : V, G.Adj x y ∧ g x < g y := fun x hgx ↦
    G.exists_adj_lt_of_formalWeightedLaplacian_lt_zero ω hc_nonneg
      (by have := mul_pos hlam hgx; linarith [hg_sol x])
  let step : {x : V // 0 < g x} → {x : V // 0 < g x} := fun p ↦
    ⟨Classical.choose (hstep p.val p.property),
      lt_trans p.property (Classical.choose_spec (hstep p.val p.property)).2⟩
  let seq : ℕ → {x : V // 0 < g x} := fun n ↦ step^[n] ⟨x₀, hx₀⟩
  let γ : ℕ → V := fun n ↦ (seq n).val
  have hγ_succ : ∀ n : ℕ, γ (n + 1) = (step (seq n)).val := fun n ↦
    congrArg Subtype.val (Function.iterate_succ_apply' step n _)
  have hγ_adj : ∀ n : ℕ, G.Adj (γ n) (γ (n + 1)) := fun n ↦ by
    rw [hγ_succ n]; exact (Classical.choose_spec (hstep (seq n).val (seq n).property)).1
  have hγ_mono : StrictMono (fun n ↦ g (γ n)) := strictMono_nat_of_lt_succ fun n ↦ by
    rw [hγ_succ n]; exact (Classical.choose_spec (hstep (seq n).val (seq n).property)).2
  have hγ_inj : Function.Injective γ := fun _ _ hmn ↦ hγ_mono.injective (congrArg g hmn)
  have hsum_scaled : Summable (fun n : ℕ ↦ (g x₀) ^ 2 * (ω (γ n)) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((weightedL2_summable_sq_mul_sq g).comp_injective hγ_inj)
    have hle : g x₀ ≤ g (γ n) := hγ_mono.monotone (Nat.zero_le n)
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
  exact hray γ hγ_inj hγ_adj ((hsum_scaled.mul_left ((g x₀) ^ 2)⁻¹).congr fun n ↦
    inv_mul_cancel_left₀ (pow_ne_zero 2 hx₀.ne') _)

end KellerLenzRayCriterion

/-! ### Bridges to `WeightedGraph` -/

section WeightedGraphBridge

variable {V : Type*}

/-- `SimpleGraph.WeightedL2 ω hω` is definitionally equal to `WeightedGraph.WeightedLp` at
exponent $p = 2$ with vertex measure $x \mapsto \omega(x)^2$. -/
theorem weightedL2_eq_weightedLp (ω : V → ℝ) (hω : ∀ x : V, 0 < ω x) :
    WeightedL2 ω hω =
      WeightedGraph.WeightedLp (fun x ↦ (ω x) ^ 2) (fun x ↦ sq_pos_of_pos (hω x)) 2 :=
  rfl

/-- Canonical linear isometric equivalence between `SimpleGraph.WeightedL2 (Real.sqrt ∘ μ)`
and `WeightedGraph.WeightedLp μ hμ 2` for an arbitrary positive vertex measure
$\mu : V \to (0, \infty)$. -/
@[expose] noncomputable def weightedL2EquivWeightedLp (μ : V → ℝ) (hμ : ∀ x : V, 0 < μ x) :
    WeightedL2 (fun x ↦ Real.sqrt (μ x)) (fun x ↦ Real.sqrt_pos.mpr (hμ x)) ≃ₗᵢ[ℝ]
      WeightedGraph.WeightedLp μ hμ 2 where
  toFun f := ⟨f.toLp⟩
  invFun u := ⟨u.toLp⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[simp, grind =] lemma weightedL2EquivWeightedLp_apply (μ : V → ℝ) (hμ : ∀ x : V, 0 < μ x)
    (f : WeightedL2 (fun x ↦ Real.sqrt (μ x)) (fun x ↦ Real.sqrt_pos.mpr (hμ x))) (x : V) :
    weightedL2EquivWeightedLp μ hμ f x = f x := by
  change f.toLp x / (μ x) ^ (2 : ENNReal).toReal⁻¹ = f x
  rw [weightedL2_toLp_apply, ENNReal.toReal_ofNat, inv_eq_one_div, ← Real.sqrt_eq_rpow,
    mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (hμ x)).ne']

@[simp, grind =] lemma weightedL2EquivWeightedLp_symm_apply (μ : V → ℝ) (hμ : ∀ x : V, 0 < μ x)
    (u : WeightedGraph.WeightedLp μ hμ 2) (x : V) :
    (weightedL2EquivWeightedLp μ hμ).symm u x = u x := by
  change u.toLp x / ((Real.sqrt (μ x)) ^ 2) ^ (2 : ENNReal).toReal⁻¹ = u x
  rw [WeightedGraph.WeightedLp.toLp_apply_two, ENNReal.toReal_ofNat, inv_eq_one_div,
    ← Real.sqrt_eq_rpow, Real.sqrt_sq (Real.sqrt_nonneg (μ x)),
    mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (hμ x)).ne']

/-- The edge-weight kernel associated with a simple graph `G` and conductance function `c`,
equal to `c x y` on adjacent pairs and `0` elsewhere. -/
@[expose] noncomputable def conductanceWeight (G : SimpleGraph V) (c : V → V → ℝ)
    (x y : V) : ℝ := by
  classical exact if G.Adj x y then c x y else 0

lemma conductanceWeight_eq_ite (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → V → ℝ)
    (x y : V) : G.conductanceWeight c x y = if G.Adj x y then c x y else 0 := by
  classical rw [conductanceWeight]; split_ifs <;> rfl

@[simp, grind =] lemma conductanceWeight_of_adj (G : SimpleGraph V) {c : V → V → ℝ} {x y : V}
    (h : G.Adj x y) : G.conductanceWeight c x y = c x y := by
  classical simp [conductanceWeight_eq_ite, h]

@[simp, grind =] lemma conductanceWeight_of_not_adj (G : SimpleGraph V) {c : V → V → ℝ} {x y : V}
    (h : ¬ G.Adj x y) : G.conductanceWeight c x y = 0 := by
  classical simp [conductanceWeight_eq_ite, h]

/-- Every symmetric conductance `c` that is nonnegative on edges of a locally finite simple graph
`G` induces a `WeightedGraph.IsGraphWeight`. -/
theorem isGraphWeight_conductanceWeight (G : SimpleGraph V) [G.LocallyFinite] {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y) :
    WeightedGraph.IsGraphWeight (G.conductanceWeight c) := by
  classical
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [G.conductanceWeight_eq_ite]; split_ifs with h
    · exact hc_nonneg x y h
    · exact le_rfl
  · rw [G.conductanceWeight_eq_ite, G.conductanceWeight_eq_ite, G.adj_comm, hc x y]
  · exact G.conductanceWeight_of_not_adj (G.loopless.irrefl x)
  · refine summable_of_ne_finset_zero (s := G.neighborFinset x) fun y hy ↦ ?_
    exact G.conductanceWeight_of_not_adj fun h ↦ hy ((G.mem_neighborFinset x y).mpr h)

/-- The `WeightedGraph.supportGraph` of `G.conductanceWeight c` is a subgraph of `G`. -/
theorem supportGraph_conductanceWeight_le (G : SimpleGraph V) {c : V → V → ℝ}
    (hb : WeightedGraph.IsGraphWeight (G.conductanceWeight c)) :
    WeightedGraph.supportGraph (G.conductanceWeight c) hb ≤ G := fun x y h ↦ by
  rw [WeightedGraph.supportGraph_adj] at h
  by_contra hn
  rw [G.conductanceWeight_of_not_adj hn] at h
  exact lt_irrefl 0 h

/-- The `WeightedGraph.weightedDegree` of `G.conductanceWeight c` equals the neighbor sum of `c`.
-/
theorem weightedDegree_conductanceWeight (G : SimpleGraph V) [G.LocallyFinite] (c : V → V → ℝ)
    (x : V) :
    WeightedGraph.weightedDegree (G.conductanceWeight c) x = ∑ y ∈ G.neighborFinset x, c x y := by
  rw [WeightedGraph.weightedDegree_def, tsum_eq_sum (s := G.neighborFinset x)]
  · exact Finset.sum_congr rfl fun y hy ↦
      G.conductanceWeight_of_adj ((G.mem_neighborFinset x y).mp hy)
  · intro y hy
    exact G.conductanceWeight_of_not_adj fun h ↦ hy ((G.mem_neighborFinset x y).mpr h)

/-- `WeightedGraph.formalLaplacian` for `G.conductanceWeight c` agrees pointwise with the
unnormalized neighbor difference sum on `G`. -/
theorem formalLaplacian_conductanceWeight (G : SimpleGraph V) [G.LocallyFinite] (c : V → V → ℝ)
    (f : V → ℝ) (x : V) :
    WeightedGraph.formalLaplacian (G.conductanceWeight c) f x =
      ∑ y ∈ G.neighborFinset x, c x y * (f x - f y) := by
  rw [WeightedGraph.formalLaplacian_def, tsum_eq_sum (s := G.neighborFinset x)]
  · exact Finset.sum_congr rfl fun y hy ↦ by
      rw [G.conductanceWeight_of_adj ((G.mem_neighborFinset x y).mp hy)]
  · intro y hy
    rw [G.conductanceWeight_of_not_adj fun h ↦ hy ((G.mem_neighborFinset x y).mpr h), zero_mul]

/-- `SimpleGraph.formalWeightedLaplacian` coincides pointwise with
`WeightedGraph.weightedLaplacian` for `G.conductanceWeight c` and vertex measure
$x \mapsto \omega(x)^2$. -/
theorem formalWeightedLaplacian_eq_weightedLaplacian (G : SimpleGraph V) [G.LocallyFinite]
    (ω : V → ℝ) (c : V → V → ℝ) (f : V → ℝ) (x : V) :
    G.formalWeightedLaplacian ω c f x =
      WeightedGraph.weightedLaplacian (G.conductanceWeight c) (fun y ↦ (ω y) ^ 2) f x := by
  rw [G.formalWeightedLaplacian_def, WeightedGraph.weightedLaplacian_def,
    G.formalLaplacian_conductanceWeight, one_div_mul_eq_div]

/-- `WeightedGraph.schrodingerForm` with zero potential for `G.conductanceWeight c` agrees
with the discrete Dirichlet energy on `G`. -/
theorem schrodingerForm_conductanceWeight (G : SimpleGraph V) [G.LocallyFinite] (c : V → V → ℝ)
    (φ : V →₀ ℝ) :
    WeightedGraph.schrodingerForm (G.conductanceWeight c) 0 φ =
      (1 / 2 : ℝ) * ∑' x : V, ∑ y ∈ G.neighborFinset x, c x y * (φ x - φ y) ^ 2 := by
  classical
  rw [WeightedGraph.schrodingerForm_eq]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  congr 1
  let S : Finset V := φ.support ∪ φ.support.biUnion (fun y ↦ G.neighborFinset y)
  have hvan : ∀ x y : V, (x ∉ S ∨ y ∉ S) → G.Adj x y →
      G.conductanceWeight c x y * (φ x - φ y) ^ 2 = 0 := by
    intro x y hxy hadj
    rcases hxy with hx | hy
    · obtain ⟨hx0, hy0⟩ := G.formal_vanish_outside_closedSupport φ hx
      rw [hx0, hy0 y ((G.mem_neighborFinset x y).mpr hadj), sub_self, zero_pow two_ne_zero,
        mul_zero]
    · obtain ⟨hy0, hx0⟩ := G.formal_vanish_outside_closedSupport φ hy
      rw [hy0, hx0 x ((G.mem_neighborFinset y x).mpr hadj.symm), sub_self, zero_pow two_ne_zero,
        mul_zero]
  have hp : ∀ p : V × V, p ∉ S ×ˢ S → G.conductanceWeight c p.1 p.2 * (φ p.1 - φ p.2) ^ 2 = 0 := by
    rintro ⟨x, y⟩ hp
    by_cases hadj : G.Adj x y
    · exact hvan x y (not_and_or.mp fun h ↦ hp (Finset.mem_product.mpr h)) hadj
    · rw [G.conductanceWeight_of_not_adj hadj, zero_mul]
  rw [tsum_eq_sum hp, Finset.sum_product, tsum_eq_sum (s := S)]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp_rw [G.conductanceWeight_eq_ite, ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_subset_zero_on_sdiff (fun y hy ↦ ?_) (fun y hy ↦ ?_) fun _ _ ↦ rfl
    · exact (G.mem_neighborFinset x y).mpr (Finset.mem_filter.mp hy).2
    · obtain ⟨hyN, hyNot⟩ := Finset.mem_sdiff.mp hy
      have hadj : G.Adj x y := (G.mem_neighborFinset x y).mp hyN
      have hyNotS : y ∉ S := fun hyS ↦ hyNot (Finset.mem_filter.mpr ⟨hyS, hadj⟩)
      have h0 := hvan x y (Or.inr hyNotS) hadj
      rwa [G.conductanceWeight_of_adj hadj] at h0
  · intro x hx
    obtain ⟨hx0, hy0⟩ := G.formal_vanish_outside_closedSupport φ hx
    exact Finset.sum_eq_zero fun y hy ↦ by
      rw [hx0, hy0 y hy, sub_self, zero_pow two_ne_zero, mul_zero]

end WeightedGraphBridge

/-! ### Concrete Nontrivial Witness on $K_2$ -/

section ConcreteWitness

/-- On $K_2 = \mathrm{completeGraph}(\mathrm{Fin}\ 2)$ with $\omega \equiv 1$ and $c \equiv 1$,
the formal weighted Laplacian maps `![1, -1]` to `![2, -2]`. -/
theorem formalWeightedLaplacian_completeGraph_fin2_alt :
    (completeGraph (Fin 2)).formalWeightedLaplacian (fun _ ↦ 1) (fun _ _ ↦ 1) ![1, -1] =
      ![2, -2] := by
  have h0 : (completeGraph (Fin 2)).neighborFinset 0 = {1} := by decide
  have h1 : (completeGraph (Fin 2)).neighborFinset 1 = {0} := by decide
  ext i; fin_cases i
  · change (completeGraph (Fin 2)).formalWeightedLaplacian (fun _ ↦ 1) (fun _ _ ↦ 1) ![1, -1] 0 = 2
    rw [formalWeightedLaplacian_def, h0]; norm_num
  · change (completeGraph (Fin 2)).formalWeightedLaplacian (fun _ ↦ 1) (fun _ _ ↦ 1)
      ![1, -1] 1 = -2
    rw [formalWeightedLaplacian_def, h1]; norm_num

/-- On $K_2$ with $\omega \equiv 1$ and $c \equiv 1$, the formal weighted Laplacian annihilates
the constant vector `![1, 1]`. -/
theorem formalWeightedLaplacian_completeGraph_fin2_const :
    (completeGraph (Fin 2)).formalWeightedLaplacian (fun _ ↦ 1) (fun _ _ ↦ 1) ![1, 1] =
      ![0, 0] := by
  have h0 : (completeGraph (Fin 2)).neighborFinset 0 = {1} := by decide
  have h1 : (completeGraph (Fin 2)).neighborFinset 1 = {0} := by decide
  ext i; fin_cases i
  · change (completeGraph (Fin 2)).formalWeightedLaplacian (fun _ ↦ 1) (fun _ _ ↦ 1) ![1, 1] 0 = 0
    rw [formalWeightedLaplacian_def, h0]; norm_num
  · change (completeGraph (Fin 2)).formalWeightedLaplacian (fun _ ↦ 1) (fun _ _ ↦ 1) ![1, 1] 1 = 0
    rw [formalWeightedLaplacian_def, h1]; norm_num

end ConcreteWitness

end SimpleGraph
