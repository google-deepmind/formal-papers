module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Finite-Order Submanifold Charts, Curve-Velocity Tangent Spaces, and Graph Invariance

This module develops local-germ $C^k$ curve-velocity tangent sets and geometric tangent subspaces,
$d$-dimensional $C^k$ submanifold charts ($1 \le k \le \infty$), $C^k$ submanifolds and
$C^k$-invariant submanifolds under vector fields, linear-subspace charts on finite-dimensional real
normed spaces, and global graph charts together with the graph invariance partial differential
equation:

1. **Curve-velocity tangent sets and geometric tangent subspaces (`Dynamics.curveVelocitySet`,
   `Dynamics.geomTangentSubspace`)**: velocities $\gamma'(0) \in V$ of $C^k$ curves
   $\gamma \colon \mathbb{R} \to V$ with $\gamma(0) = x$ and $\gamma(t) \in N$ near $0$, their
   $\mathbb{R}$-linear span $T_x^{(k)} N \le V$, order antitonicity, subset monotonicity, and
   local neighborhood invariance.
2. **Finite-order submanifold charts and chart tangency (`Dynamics.SubmanifoldChart`,
   `Dynamics.IsCkSubmanifold`, `Dynamics.IsCkInvariantSubmanifold`)**: $d$-dimensional $C^k$
   submanifold charts $(U, W, \varphi, \psi)$ centered at $x_0$, order lowering
   `Dynamics.SubmanifoldChart.ofLe`, differential injectivity $\mathrm{d}\varphi_0$, exact
   identification of the $C^1$ curve-velocity set and $T_{x_0}^{(1)} N$ with
   $\mathrm{im}(\mathrm{d}\varphi_0)$ of real dimension $d$, and global affine-linear charts for
   subspaces of finite-dimensional real normed spaces (`Dynamics.submoduleSubmanifoldChart`,
   `Dynamics.isCkSubmanifold_submodule`, `Dynamics.geomTangentSubspace_submodule`).
3. **Graph submanifolds and the invariance PDE (`Dynamics.graphSet`,
   `Dynamics.graphSubmanifoldChart`, `Dynamics.isCkSubmanifold_graphSet`,
   `Dynamics.geomTangentSubspace_graphSet`, `Dynamics.isCkInvariantSubmanifold_graphSet_iff`)**:
   global $C^k$ charts for graphs $\Gamma(h) \subseteq E_1 \times E_2$ over finite-dimensional
   $E_1$, tangent-graph formula $T_{(x, h(x))}^{(1)} \Gamma(h) = \{(u, \mathrm{d}h_x(u))\}$, and
   equivalence of $C^k$-invariance under $v = (v_1, v_2)$ with the partial differential equation
   $v_2(x, h(x)) = \mathrm{d}h_x(v_1(x, h(x)))$, together with concrete `[Nontrivial]` positive
   and negative invariance witnesses on $\mathbb{R}^2$.

## Main declarations

* `Dynamics.curveVelocitySet`, `Dynamics.geomTangentSubspace`: local-germ $C^k$ curve-velocity
  tangent set and $C^k$ geometric tangent subspace $T_x^{(k)} N$.
* `Dynamics.SubmanifoldChart`, `Dynamics.IsCkSubmanifold`, `Dynamics.IsCkInvariantSubmanifold`:
  bundled $d$-dimensional $C^k$ submanifold charts, $C^k$ submanifolds, and $C^k$-invariant
  submanifolds.
* `Dynamics.SubmanifoldChart.ofLe`, `Dynamics.SubmanifoldChart.fderiv_ψ_comp_fderiv_φ`,
  `Dynamics.SubmanifoldChart.injective_fderiv_φ`,
  `Dynamics.SubmanifoldChart.curveVelocitySet_eq_range_fderiv_φ`,
  `Dynamics.SubmanifoldChart.geomTangentSubspace_eq_range_fderiv_φ`,
  `Dynamics.SubmanifoldChart.finiteDimensional_geomTangentSubspace`,
  `Dynamics.SubmanifoldChart.finrank_geomTangentSubspace`: chart order monotonicity, differential
  injectivity, tangent-space identification, and real dimension $d$.
* `Dynamics.submoduleSubmanifoldChart`, `Dynamics.isCkSubmanifold_submodule`,
  `Dynamics.curveVelocitySet_of_isClosed_submodule`, `Dynamics.geomTangentSubspace_submodule`:
  global affine-linear submanifold charts and tangent spaces of linear subspaces.
* `Dynamics.graphSet`, `Dynamics.graphSubmanifoldChart`, `Dynamics.isCkSubmanifold_graphSet`,
  `Dynamics.geomTangentSubspace_graphSet`, `Dynamics.mem_geomTangentSubspace_graphSet_iff`,
  `Dynamics.isCkInvariantSubmanifold_graphSet_iff`: graph submanifolds and the graph invariance
  partial differential equation.
* `Dynamics.isCkInvariantSubmanifold_zero_fst`,
  `Dynamics.not_isCkInvariantSubmanifold_zero_constVertical`: positive and negative `[Nontrivial]`
  planar graph-invariance witnesses.
* `Dynamics.SubspaceCkDiffeomorph`, `Dynamics.SubspaceCkDiffeomorph.refl`,
  `Dynamics.SubspaceCkDiffeomorph.symm`, `Dynamics.SubspaceCkDiffeomorph.trans`,
  `Dynamics.SubspaceCkDiffeomorph.ofLe`, `Dynamics.SubspaceCkDiffeomorph.ofContDiffOn`,
  `Dynamics.SubspaceCkDiffeomorph.isCompact_right`,
  `Dynamics.SubspaceCkDiffeomorph.isConnected_right`: bundled subspace $C^k$-diffeomorphisms
  between subsets of real normed vector spaces.
-/

public section

namespace Dynamics

open Set Filter Topology Metric

/-! ### Curve-velocity tangent sets, geometric tangent spaces, and $C^k$ submanifold charts -/

section CurveVelocityAndCharts

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The local-germ $C^k$ curve-velocity tangent set of $N \subseteq V$ at $x \in V$, consisting
of all velocities $\gamma'(0) \in V$ of $C^k$ curves $\gamma \colon \mathbb{R} \to V$ with
$\gamma(0) = x$ and $\gamma(t) \in N$ for all $t$ near $0$. -/
@[expose] def curveVelocitySet (k : WithTop ℕ∞) (N : Set V) (x : V) : Set V :=
  {w : V | ∃ γ : ℝ → V, ContDiff ℝ k γ ∧ γ 0 = x ∧ (∀ᶠ t in 𝓝 0, γ t ∈ N) ∧ HasDerivAt γ w 0}

/-- Definitional equality for `Dynamics.curveVelocitySet`. -/
lemma curveVelocitySet_def (k : WithTop ℕ∞) (N : Set V) (x : V) :
    curveVelocitySet k N x =
      {w : V | ∃ γ : ℝ → V, ContDiff ℝ k γ ∧ γ 0 = x ∧
        (∀ᶠ t in 𝓝 0, γ t ∈ N) ∧ HasDerivAt γ w 0} :=
  rfl

/-- Membership characterization for `Dynamics.curveVelocitySet`. -/
@[simp, grind =]
lemma mem_curveVelocitySet_iff {k : WithTop ℕ∞} {N : Set V} {x w : V} :
    w ∈ curveVelocitySet k N x ↔
      ∃ γ : ℝ → V, ContDiff ℝ k γ ∧ γ 0 = x ∧ (∀ᶠ t in 𝓝 0, γ t ∈ N) ∧ HasDerivAt γ w 0 :=
  Iff.rfl

/-- Zero belongs to the $C^k$ curve-velocity set at any point $x \in N$, witnessed by the
constant curve $\gamma(t) = x$. -/
theorem zero_mem_curveVelocitySet (k : WithTop ℕ∞) {N : Set V} {x : V} (hx : x ∈ N) :
    (0 : V) ∈ curveVelocitySet k N x :=
  ⟨fun _ ↦ x, contDiff_const, rfl, Eventually.of_forall fun _ ↦ hx, hasDerivAt_const 0 x⟩

/-- Increasing smoothness order $k_1 \le k_2$ shrinks the curve-velocity set. -/
theorem curveVelocitySet_anti_order {k₁ k₂ : WithTop ℕ∞} (hk : k₁ ≤ k₂) (N : Set V) (x : V) :
    curveVelocitySet k₂ N x ⊆ curveVelocitySet k₁ N x :=
  fun _ ⟨γ, hγ, h0, hN, hd⟩ ↦ ⟨γ, hγ.of_le hk, h0, hN, hd⟩

/-- Enlarging $N_1 \subseteq N_2$ enlarges the curve-velocity set at $x$. -/
theorem curveVelocitySet_mono_set (k : WithTop ℕ∞) {N₁ N₂ : Set V} (hN : N₁ ⊆ N₂) (x : V) :
    curveVelocitySet k N₁ x ⊆ curveVelocitySet k N₂ x :=
  fun _ ⟨γ, hγ, h0, hmem, hd⟩ ↦ ⟨γ, hγ, h0, hmem.mono fun _ ht ↦ hN ht, hd⟩

/-- Local neighborhood equality around $x$ preserves the $C^k$ curve-velocity set at $x$. -/
theorem curveVelocitySet_inter_mem_nhds (k : WithTop ℕ∞) (N : Set V) {M : Set V} {x : V}
    (hM : M ∈ 𝓝 x) :
    curveVelocitySet k (N ∩ M) x = curveVelocitySet k N x := by
  refine Subset.antisymm (curveVelocitySet_mono_set k inter_subset_left x) ?_
  rintro w ⟨γ, hγ, h0, hN, hd⟩
  have hγM : ∀ᶠ t in 𝓝 0, γ t ∈ M :=
    hγ.continuous.continuousAt.eventually (h0.symm ▸ hM)
  exact ⟨γ, hγ, h0, hN.and hγM, hd⟩

/-- The $C^k$ geometric tangent subspace $T_x^{(k)} N \le V$, defined as the $\mathbb{R}$-linear
span of the local-germ $C^k$ curve-velocity set of $N$ at $x$. -/
@[expose] def geomTangentSubspace (k : WithTop ℕ∞) (N : Set V) (x : V) : Submodule ℝ V :=
  Submodule.span ℝ (curveVelocitySet k N x)

/-- Definitional equality for `Dynamics.geomTangentSubspace`. -/
lemma geomTangentSubspace_def (k : WithTop ℕ∞) (N : Set V) (x : V) :
    geomTangentSubspace k N x = Submodule.span ℝ (curveVelocitySet k N x) :=
  rfl

/-- Every $C^k$ curve velocity at $x$ lies in the $C^k$ geometric tangent subspace $T_x^{(k)} N$. -/
theorem subset_geomTangentSubspace (k : WithTop ℕ∞) (N : Set V) (x : V) :
    curveVelocitySet k N x ⊆ (geomTangentSubspace k N x : Set V) :=
  Submodule.subset_span

/-- Increasing smoothness order $k_1 \le k_2$ shrinks the geometric tangent subspace. -/
theorem geomTangentSubspace_anti_order {k₁ k₂ : WithTop ℕ∞} (hk : k₁ ≤ k₂) (N : Set V) (x : V) :
    geomTangentSubspace k₂ N x ≤ geomTangentSubspace k₁ N x :=
  Submodule.span_mono (curveVelocitySet_anti_order hk N x)

/-- Enlarging $N_1 \subseteq N_2$ enlarges the geometric tangent subspace at $x$. -/
theorem geomTangentSubspace_mono_set (k : WithTop ℕ∞) {N₁ N₂ : Set V} (hN : N₁ ⊆ N₂) (x : V) :
    geomTangentSubspace k N₁ x ≤ geomTangentSubspace k N₂ x :=
  Submodule.span_mono (curveVelocitySet_mono_set k hN x)

/-- Intersecting $N$ with an ambient neighborhood of $x$ leaves $T_x^{(k)} N$ unchanged. -/
theorem geomTangentSubspace_inter_mem_nhds (k : WithTop ℕ∞) (N : Set V) {M : Set V} {x : V}
    (hM : M ∈ 𝓝 x) :
    geomTangentSubspace k (N ∩ M) x = geomTangentSubspace k N x := by
  rw [geomTangentSubspace_def, geomTangentSubspace_def, curveVelocitySet_inter_mem_nhds k N hM]

/-- A $d$-dimensional $C^k$ submanifold chart ($k \in \mathbb{N} \cup \{\infty\}$) for
$N \subseteq V$ in $M \subseteq V$ centered at $x_0 \in V$. -/
@[ext]
structure SubmanifoldChart (k : ℕ∞) (M N : Set V) (d : ℕ) (x₀ : V) where
  /-- Open parameter neighborhood $U \subseteq \mathbb{R}^d$ of $0$. -/
  U : Set (Fin d → ℝ)
  /-- Open ambient neighborhood $W \subseteq V$ of $x_0$ inside $M$. -/
  W : Set V
  /-- Local $C^k$ parametrization $\varphi \colon \mathbb{R}^d \to V$. -/
  φ : (Fin d → ℝ) → V
  /-- Local $C^k$ coordinate retraction $\psi \colon V \to \mathbb{R}^d$. -/
  ψ : V → (Fin d → ℝ)
  /-- Openness of the parameter domain $U$. -/
  isOpen_U : IsOpen U
  /-- Center condition $0 \in U$. -/
  zero_mem_U : 0 ∈ U
  /-- Openness of the ambient neighborhood $W$. -/
  isOpen_W : IsOpen W
  /-- Center condition $x_0 \in W$. -/
  center_mem_W : x₀ ∈ W
  /-- Ambient containment $W \subseteq M$. -/
  W_subset : W ⊆ M
  /-- $C^k$ regularity of $\varphi$ on $U$. -/
  contDiffOn_φ : ContDiffOn ℝ k φ U
  /-- Basepoint normalization $\varphi(0) = x_0$. -/
  φ_zero : φ 0 = x₀
  /-- $C^k$ regularity of $\psi$ on $W$. -/
  contDiffOn_ψ : ContDiffOn ℝ k ψ W
  /-- Basepoint normalization $\psi(x_0) = 0$. -/
  ψ_center : ψ x₀ = 0
  /-- Local slice identity $\varphi(U) = N \cap W$. -/
  image_φ : φ '' U = N ∩ W
  /-- Left-inverse law $\psi(\varphi(u)) = u$ on $U$. -/
  left_inv : ∀ u ∈ U, ψ (φ u) = u
  /-- Right-inverse law $\varphi(\psi(y)) = y$ on $N \cap W$. -/
  right_inv : ∀ y ∈ N ∩ W, φ (ψ y) = y

/-- Predicate that $N \subseteq V$ is a $d$-dimensional $C^k$ submanifold of $M \subseteq V$:
$1 \le k$, $N \subseteq M$, and every $x \in N$ admits a $d$-dimensional $C^k$ submanifold chart
centered at $x$. -/
@[expose] def IsCkSubmanifold (k : ℕ∞) (M N : Set V) (d : ℕ) : Prop :=
  1 ≤ k ∧ N ⊆ M ∧ ∀ x ∈ N, Nonempty (SubmanifoldChart k M N d x)

/-- Definitional equality for `Dynamics.IsCkSubmanifold`. -/
lemma isCkSubmanifold_def (k : ℕ∞) (M N : Set V) (d : ℕ) :
    IsCkSubmanifold k M N d = (1 ≤ k ∧ N ⊆ M ∧ ∀ x ∈ N, Nonempty (SubmanifoldChart k M N d x)) :=
  rfl

/-- Characterization of `Dynamics.IsCkSubmanifold`. -/
@[simp, grind =]
lemma isCkSubmanifold_iff {k : ℕ∞} {M N : Set V} {d : ℕ} :
    IsCkSubmanifold k M N d ↔ 1 ≤ k ∧ N ⊆ M ∧ ∀ x ∈ N, Nonempty (SubmanifoldChart k M N d x) :=
  Iff.rfl

/-- Predicate that $N \subseteq V$ is a $d$-dimensional $C^k$-invariant submanifold in $M$ under
a vector field $v \colon V \to V$: $N$ is a $d$-dimensional $C^k$ submanifold of $M$ and
$v(y) \in T_y^{(1)} N$ for every $y \in N$. -/
@[expose] def IsCkInvariantSubmanifold (k : ℕ∞) (M N : Set V) (d : ℕ) (v : V → V) : Prop :=
  IsCkSubmanifold k M N d ∧ ∀ y ∈ N, v y ∈ geomTangentSubspace (1 : WithTop ℕ∞) N y

/-- Definitional equality for `Dynamics.IsCkInvariantSubmanifold`. -/
lemma isCkInvariantSubmanifold_def (k : ℕ∞) (M N : Set V) (d : ℕ) (v : V → V) :
    IsCkInvariantSubmanifold k M N d v =
      (IsCkSubmanifold k M N d ∧ ∀ y ∈ N, v y ∈ geomTangentSubspace (1 : WithTop ℕ∞) N y) :=
  rfl

/-- Characterization of `Dynamics.IsCkInvariantSubmanifold`. -/
@[simp, grind =]
lemma isCkInvariantSubmanifold_iff {k : ℕ∞} {M N : Set V} {d : ℕ} {v : V → V} :
    IsCkInvariantSubmanifold k M N d v ↔
      IsCkSubmanifold k M N d ∧ ∀ y ∈ N, v y ∈ geomTangentSubspace (1 : WithTop ℕ∞) N y :=
  Iff.rfl

namespace SubmanifoldChart

/-- The center $x_0$ of any submanifold chart lies in $N$. -/
theorem center_mem {k : ℕ∞} {M N : Set V} {d : ℕ} {x₀ : V}
    (c : SubmanifoldChart k M N d x₀) : x₀ ∈ N := by
  have hmem : x₀ ∈ c.φ '' c.U := ⟨0, c.zero_mem_U, c.φ_zero⟩
  rw [c.image_φ] at hmem
  exact hmem.1

/-- Lowering the smoothness order from $k$ to any $k' \le k$ preserves submanifold charts. -/
@[expose] def ofLe {k' k : ℕ∞} {M N : Set V} {d : ℕ} {x₀ : V}
    (c : SubmanifoldChart k M N d x₀) (hk : k' ≤ k) :
    SubmanifoldChart k' M N d x₀ :=
  { c with
    contDiffOn_φ := c.contDiffOn_φ.of_le (by exact_mod_cast hk)
    contDiffOn_ψ := c.contDiffOn_ψ.of_le (by exact_mod_cast hk) }

/-- Parameter domain `U` of `Dynamics.SubmanifoldChart.ofLe`. -/
@[simp, grind =]
lemma ofLe_U {k' k : ℕ∞} {M N : Set V} {d : ℕ} {x₀ : V}
    (c : SubmanifoldChart k M N d x₀) (hk : k' ≤ k) : (c.ofLe hk).U = c.U := rfl

/-- Ambient neighborhood `W` of `Dynamics.SubmanifoldChart.ofLe`. -/
@[simp, grind =]
lemma ofLe_W {k' k : ℕ∞} {M N : Set V} {d : ℕ} {x₀ : V}
    (c : SubmanifoldChart k M N d x₀) (hk : k' ≤ k) : (c.ofLe hk).W = c.W := rfl

/-- Local parametrization `φ` of `Dynamics.SubmanifoldChart.ofLe`. -/
@[simp, grind =]
lemma ofLe_φ {k' k : ℕ∞} {M N : Set V} {d : ℕ} {x₀ : V}
    (c : SubmanifoldChart k M N d x₀) (hk : k' ≤ k) : (c.ofLe hk).φ = c.φ := rfl

/-- Coordinate retraction `ψ` of `Dynamics.SubmanifoldChart.ofLe`. -/
@[simp, grind =]
lemma ofLe_ψ {k' k : ℕ∞} {M N : Set V} {d : ℕ} {x₀ : V}
    (c : SubmanifoldChart k M N d x₀) (hk : k' ≤ k) : (c.ofLe hk).ψ = c.ψ := rfl

private lemma cast_ne_zero_of_one_le {k : ℕ∞} (hk : 1 ≤ k) : (k : WithTop ℕ∞) ≠ 0 := by
  have hk' : (1 : WithTop ℕ∞) ≤ k := by exact_mod_cast hk
  exact ne_of_gt (lt_of_lt_of_le (by decide) hk')

/-- Differentiating $\psi(\varphi(u)) = u$ at $0 \in U$ yields
$\mathrm{d}\psi_{x_0} \circ \mathrm{d}\varphi_0 = \mathrm{id}_{\mathbb{R}^d}$. -/
theorem fderiv_ψ_comp_fderiv_φ {k : ℕ∞} {M N : Set V} {d : ℕ} {x₀ : V}
    (c : SubmanifoldChart k M N d x₀) (hk : 1 ≤ k) :
    (fderiv ℝ c.ψ x₀).comp (fderiv ℝ c.φ 0) = ContinuousLinearMap.id ℝ (Fin d → ℝ) := by
  have hk0 := cast_ne_zero_of_one_le hk
  have hφ : DifferentiableAt ℝ c.φ 0 :=
    (c.contDiffOn_φ.contDiffAt (c.isOpen_U.mem_nhds c.zero_mem_U)).differentiableAt hk0
  have hψ : HasFDerivAt c.ψ (fderiv ℝ c.ψ x₀) (c.φ 0) :=
    c.φ_zero.symm ▸
      ((c.contDiffOn_ψ.contDiffAt (c.isOpen_W.mem_nhds c.center_mem_W)).differentiableAt
        hk0).hasFDerivAt
  have hcomp : HasFDerivAt (c.ψ ∘ c.φ) ((fderiv ℝ c.ψ x₀).comp (fderiv ℝ c.φ 0)) 0 :=
    hψ.comp 0 hφ.hasFDerivAt
  have heq : c.ψ ∘ c.φ =ᶠ[𝓝 0] id := by
    filter_upwards [c.isOpen_U.mem_nhds c.zero_mem_U] with u hu
    exact c.left_inv u hu
  exact hcomp.unique ((hasFDerivAt_id 0).congr_of_eventuallyEq heq)

/-- For $1 \le k$, the chart differential $\mathrm{d}\varphi_0 \colon \mathbb{R}^d \to V$ is
injective. -/
theorem injective_fderiv_φ {k : ℕ∞} {M N : Set V} {d : ℕ} {x₀ : V}
    (c : SubmanifoldChart k M N d x₀) (hk : 1 ≤ k) :
    Function.Injective (fderiv ℝ c.φ 0) :=
  Function.LeftInverse.injective fun u ↦ by
    simpa using DFunLike.congr_fun (c.fderiv_ψ_comp_fderiv_φ hk) u

private lemma hasDerivAt_bounded_ray (R : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t / (1 + R ^ 2 * t ^ 2)) 1 0 := by
  have hd2 : HasDerivAt (fun t : ℝ ↦ 1 + R ^ 2 * (t * t)) 0 0 := by
    have hmul : HasDerivAt (fun t : ℝ ↦ t * t) (1 * 0 + 0 * 1) 0 :=
      (hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))
    convert (hmul.const_mul (R ^ 2)).const_add (1 : ℝ) using 1
    ring
  convert (hasDerivAt_id (0 : ℝ)).div hd2 (by norm_num) using 1
  · ext t; simp [sq]
  · norm_num

/-- In any $C^k$ submanifold chart ($1 \le k$) centered at $x_0$, the local-germ $C^1$
curve-velocity tangent set of $N$ at $x_0$ coincides with $\mathrm{im}(\mathrm{d}\varphi_0)$
(and hence is already a linear subspace). -/
theorem curveVelocitySet_eq_range_fderiv_φ {k : ℕ∞} {M N : Set V} {d : ℕ} {x₀ : V}
    (c : SubmanifoldChart k M N d x₀) (hk : 1 ≤ k) :
    curveVelocitySet (1 : WithTop ℕ∞) N x₀ = LinearMap.range (fderiv ℝ c.φ 0).toLinearMap := by
  have hk' : (1 : WithTop ℕ∞) ≤ k := by exact_mod_cast hk
  have hk0 := cast_ne_zero_of_one_le hk
  have hφ_diff : DifferentiableAt ℝ c.φ 0 :=
    (c.contDiffOn_φ.contDiffAt (c.isOpen_U.mem_nhds c.zero_mem_U)).differentiableAt hk0
  have hψ_diff : DifferentiableAt ℝ c.ψ x₀ :=
    (c.contDiffOn_ψ.contDiffAt (c.isOpen_W.mem_nhds c.center_mem_W)).differentiableAt hk0
  ext w
  simp only [mem_curveVelocitySet_iff, SetLike.mem_coe, LinearMap.mem_range,
    ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨γ, hγ_cd, hγ0, hγN, hγ_deriv⟩
    have hγW : ∀ᶠ t in 𝓝 0, γ t ∈ c.W :=
      hγ_cd.continuous.continuousAt.eventually (hγ0.symm ▸ c.isOpen_W.mem_nhds c.center_mem_W)
    have hγ_eq : c.φ ∘ c.ψ ∘ γ =ᶠ[𝓝 0] γ := by
      filter_upwards [hγN, hγW] with t htN htW
      exact c.right_inv (γ t) ⟨htN, htW⟩
    have hψ_at : HasFDerivAt c.ψ (fderiv ℝ c.ψ x₀) (γ 0) := hγ0.symm ▸ hψ_diff.hasFDerivAt
    have hψγ : HasDerivAt (c.ψ ∘ γ) (fderiv ℝ c.ψ x₀ w) 0 := hψ_at.comp_hasDerivAt 0 hγ_deriv
    have hψγ0 : (c.ψ ∘ γ) 0 = 0 := by simp [hγ0, c.ψ_center]
    have hφ_at : HasFDerivAt c.φ (fderiv ℝ c.φ 0) ((c.ψ ∘ γ) 0) :=
      hψγ0.symm ▸ hφ_diff.hasFDerivAt
    have hφψγ : HasDerivAt (c.φ ∘ c.ψ ∘ γ) (fderiv ℝ c.φ 0 (fderiv ℝ c.ψ x₀ w)) 0 :=
      hφ_at.comp_hasDerivAt 0 hψγ
    exact ⟨fderiv ℝ c.ψ x₀ w, (hφψγ.congr_of_eventuallyEq hγ_eq.symm).unique hγ_deriv⟩
  · rintro ⟨u, rfl⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp c.isOpen_U 0 c.zero_mem_U
    let R : ℝ := (‖u‖ + 1) / δ
    have hR : 0 < R := div_pos (by positivity) hδ
    let s : ℝ → ℝ := fun t ↦ t / (1 + R ^ 2 * t ^ 2)
    have hden_pos : ∀ t : ℝ, 0 < 1 + R ^ 2 * t ^ 2 := fun t ↦ by positivity
    have hs_cd : ContDiff ℝ (1 : WithTop ℕ∞) s :=
      ContDiff.div contDiff_id (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2)))
        fun t ↦ (hden_pos t).ne'
    have hs_bound : ∀ t : ℝ, |s t| * ‖u‖ < δ := by
      intro t
      have h2Rt : 2 * R * |t| ≤ 1 + R ^ 2 * t ^ 2 := by
        have hsq : 0 ≤ (1 - R * |t|) ^ 2 := sq_nonneg _
        have hsq2 : (R * |t|) ^ 2 = R ^ 2 * t ^ 2 := by rw [mul_pow, sq_abs]
        linarith
      have hst_le : |s t| ≤ 1 / (2 * R) := by
        dsimp [s]
        rw [abs_div, abs_of_pos (hden_pos t), div_le_div_iff₀ (hden_pos t) (by positivity)]
        linarith
      have h1 : |s t| * ‖u‖ ≤ ‖u‖ / (2 * R) := by
        calc |s t| * ‖u‖ ≤ (1 / (2 * R)) * ‖u‖ :=
              mul_le_mul_of_nonneg_right hst_le (norm_nonneg u)
          _ = ‖u‖ / (2 * R) := by ring
      have h2 : ‖u‖ / (2 * R) < δ := by
        rw [div_lt_iff₀ (by positivity)]
        have hRδ : R * δ = ‖u‖ + 1 := div_mul_cancel₀ _ hδ.ne'
        have hu0 : 0 ≤ ‖u‖ := norm_nonneg u
        linarith
      exact lt_of_le_of_lt h1 h2
    have hsu_mem : ∀ t : ℝ, s t • u ∈ c.U := fun t ↦ hball <| by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
      exact hs_bound t
    let γ : ℝ → V := fun t ↦ c.φ (s t • u)
    have hγ_cd : ContDiff ℝ (1 : WithTop ℕ∞) γ :=
      (c.contDiffOn_φ.of_le hk').comp_contDiff (hs_cd.smul contDiff_const) hsu_mem
    have hs0 : s 0 = 0 := by simp [s]
    have hγ0 : γ 0 = x₀ := by simp [γ, hs0, c.φ_zero]
    have hγN : ∀ᶠ t in 𝓝 0, γ t ∈ N := Eventually.of_forall fun t ↦ by
      have hmem : γ t ∈ c.φ '' c.U := ⟨s t • u, hsu_mem t, rfl⟩
      rw [c.image_φ] at hmem
      exact hmem.1
    have hsu_deriv : HasDerivAt (fun t : ℝ ↦ s t • u) u 0 := by
      simpa using (hasDerivAt_bounded_ray R).smul_const u
    have hsu0 : s 0 • u = 0 := by simp [hs0]
    have hφ_at : HasFDerivAt c.φ (fderiv ℝ c.φ 0) (s 0 • u) := hsu0.symm ▸ hφ_diff.hasFDerivAt
    exact ⟨γ, hγ_cd, hγ0, hγN, hφ_at.comp_hasDerivAt 0 hsu_deriv⟩

/-- In any $C^k$ submanifold chart ($1 \le k$) centered at $x_0$, the $C^1$ geometric tangent
subspace $T_{x_0}^{(1)} N$ equals $\mathrm{im}(\mathrm{d}\varphi_0)$. -/
theorem geomTangentSubspace_eq_range_fderiv_φ {k : ℕ∞} {M N : Set V} {d : ℕ} {x₀ : V}
    (c : SubmanifoldChart k M N d x₀) (hk : 1 ≤ k) :
    geomTangentSubspace (1 : WithTop ℕ∞) N x₀ = LinearMap.range (fderiv ℝ c.φ 0).toLinearMap := by
  rw [geomTangentSubspace_def, c.curveVelocitySet_eq_range_fderiv_φ hk, Submodule.span_eq]

/-- In any $d$-dimensional $C^k$ submanifold chart ($1 \le k$) centered at $x_0$, the geometric
tangent subspace $T_{x_0}^{(1)} N$ is finite-dimensional over $\mathbb{R}$. -/
theorem finiteDimensional_geomTangentSubspace {k : ℕ∞} {M N : Set V} {d : ℕ} {x₀ : V}
    (c : SubmanifoldChart k M N d x₀) (hk : 1 ≤ k) :
    FiniteDimensional ℝ (geomTangentSubspace (1 : WithTop ℕ∞) N x₀) := by
  rw [c.geomTangentSubspace_eq_range_fderiv_φ hk]
  exact LinearMap.finiteDimensional_range (fderiv ℝ c.φ 0).toLinearMap

/-- In any $d$-dimensional $C^k$ submanifold chart ($1 \le k$) centered at $x_0$, the real
dimension of $T_{x_0}^{(1)} N$ equals $d$. -/
theorem finrank_geomTangentSubspace {k : ℕ∞} {M N : Set V} {d : ℕ} {x₀ : V}
    (c : SubmanifoldChart k M N d x₀) (hk : 1 ≤ k) :
    Module.finrank ℝ (geomTangentSubspace (1 : WithTop ℕ∞) N x₀) = d := by
  rw [c.geomTangentSubspace_eq_range_fderiv_φ hk,
    LinearMap.finrank_range_of_inj (c.injective_fderiv_φ hk), Module.finrank_pi_fintype ℝ]
  simp

end SubmanifoldChart

/-- Lowering the smoothness order from $k$ to $1 \le k' \le k$ preserves $C^k$ submanifolds. -/
theorem IsCkSubmanifold.of_le {k' k : ℕ∞} {M N : Set V} {d : ℕ}
    (h : IsCkSubmanifold k M N d) (hk1 : 1 ≤ k') (hk : k' ≤ k) :
    IsCkSubmanifold k' M N d :=
  ⟨hk1, h.2.1, fun x hx ↦ let ⟨c⟩ := h.2.2 x hx; ⟨c.ofLe hk⟩⟩

/-- Lowering the smoothness order from $k$ to $1 \le k' \le k$ preserves $C^k$-invariant
submanifolds. -/
theorem IsCkInvariantSubmanifold.of_le {k' k : ℕ∞} {M N : Set V} {d : ℕ} {v : V → V}
    (h : IsCkInvariantSubmanifold k M N d v) (hk1 : 1 ≤ k') (hk : k' ≤ k) :
    IsCkInvariantSubmanifold k' M N d v :=
  ⟨h.1.of_le hk1 hk, h.2⟩

/-- At any point $x \in N$ of a $d$-dimensional $C^k$ submanifold, $T_x^{(1)} N$ is
finite-dimensional over $\mathbb{R}$. -/
theorem IsCkSubmanifold.finiteDimensional_geomTangentSubspace {k : ℕ∞} {M N : Set V} {d : ℕ}
    (h : IsCkSubmanifold k M N d) {x : V} (hx : x ∈ N) :
    FiniteDimensional ℝ (geomTangentSubspace (1 : WithTop ℕ∞) N x) :=
  let ⟨c⟩ := h.2.2 x hx
  c.finiteDimensional_geomTangentSubspace h.1

/-- At any point $x \in N$ of a $d$-dimensional $C^k$ submanifold,
$\dim_{\mathbb{R}} T_x^{(1)} N = d$. -/
theorem IsCkSubmanifold.finrank_geomTangentSubspace {k : ℕ∞} {M N : Set V} {d : ℕ}
    (h : IsCkSubmanifold k M N d) {x : V} (hx : x ∈ N) :
    Module.finrank ℝ (geomTangentSubspace (1 : WithTop ℕ∞) N x) = d :=
  let ⟨c⟩ := h.2.2 x hx
  c.finrank_geomTangentSubspace h.1

/-- Global affine-linear $C^k$ submanifold chart for a linear subspace $S \le V$ of a
finite-dimensional real normed space $V$, centered at $x_0 \in S$. -/
@[expose] noncomputable def submoduleSubmanifoldChart [FiniteDimensional ℝ V]
    (k : ℕ∞) (S : Submodule ℝ V) {x₀ : V} (hx₀ : x₀ ∈ S) :
    SubmanifoldChart k Set.univ (S : Set V) (Module.finrank ℝ S) x₀ :=
  let e : S ≃ₗ[ℝ] (Fin (Module.finrank ℝ S) → ℝ) := (Module.finBasis ℝ S).equivFun
  let π : Submodule ℝ V := Classical.choose S.exists_isCompl
  have hπ : IsCompl S π := Classical.choose_spec S.exists_isCompl
  let proj : V →ₗ[ℝ] S := S.projectionOnto π hπ
  let ψ_lin : V →L[ℝ] (Fin (Module.finrank ℝ S) → ℝ) :=
    (e.toLinearMap.comp proj).toContinuousLinearMap
  let φ_lin : (Fin (Module.finrank ℝ S) → ℝ) →L[ℝ] V :=
    (S.subtype.comp e.symm.toLinearMap).toContinuousLinearMap
  { U := Set.univ
    W := Set.univ
    φ := fun u ↦ x₀ + φ_lin u
    ψ := fun y ↦ ψ_lin (y - x₀)
    isOpen_U := isOpen_univ
    zero_mem_U := mem_univ 0
    isOpen_W := isOpen_univ
    center_mem_W := mem_univ x₀
    W_subset := Subset.rfl
    contDiffOn_φ := by exact (contDiff_const.add φ_lin.contDiff).contDiffOn
    φ_zero := by simp
    contDiffOn_ψ := by exact (ψ_lin.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn
    ψ_center := by simp
    image_φ := by
      ext y
      simp only [mem_image, mem_univ, true_and, inter_univ, SetLike.mem_coe]
      constructor
      · rintro ⟨u, rfl⟩
        exact S.add_mem hx₀ (e.symm u).property
      · intro hy
        refine ⟨e ⟨y - x₀, S.sub_mem hy hx₀⟩, ?_⟩
        simp [φ_lin]
    left_inv := fun u _ ↦ by
      have hproj : proj (e.symm u : V) = e.symm u :=
        Submodule.projectionOnto_apply_left hπ (e.symm u)
      change e (proj (x₀ + (e.symm u : V) - x₀)) = u
      rw [add_sub_cancel_left, hproj, e.apply_symm_apply]
    right_inv := fun y hy ↦ by
      have hyS : y - x₀ ∈ S := S.sub_mem hy.1 hx₀
      have hproj : proj (y - x₀) = ⟨y - x₀, hyS⟩ :=
        Submodule.projectionOnto_apply_left hπ ⟨y - x₀, hyS⟩
      change x₀ + (e.symm (e (proj (y - x₀))) : V) = y
      rw [hproj, e.symm_apply_apply]
      exact add_sub_cancel x₀ y }

/-- Parameter domain `U` of `Dynamics.submoduleSubmanifoldChart`. -/
@[simp, grind =]
lemma submoduleSubmanifoldChart_U [FiniteDimensional ℝ V]
    (k : ℕ∞) (S : Submodule ℝ V) {x₀ : V} (hx₀ : x₀ ∈ S) :
    (submoduleSubmanifoldChart k S hx₀).U = Set.univ := rfl

/-- Ambient neighborhood `W` of `Dynamics.submoduleSubmanifoldChart`. -/
@[simp, grind =]
lemma submoduleSubmanifoldChart_W [FiniteDimensional ℝ V]
    (k : ℕ∞) (S : Submodule ℝ V) {x₀ : V} (hx₀ : x₀ ∈ S) :
    (submoduleSubmanifoldChart k S hx₀).W = Set.univ := rfl

/-- Every linear subspace $S \le V$ of a finite-dimensional real normed space $V$ is a $C^k$
submanifold ($1 \le k$) of dimension $\dim_{\mathbb{R}} S$. -/
theorem isCkSubmanifold_submodule [FiniteDimensional ℝ V] {k : ℕ∞} (hk : 1 ≤ k)
    (S : Submodule ℝ V) :
    IsCkSubmanifold k Set.univ (S : Set V) (Module.finrank ℝ S) :=
  ⟨hk, subset_univ _, fun _ hx ↦ ⟨submoduleSubmanifoldChart k S hx⟩⟩

/-- For any closed linear subspace $S \le V$ and any $x \in S$, the $C^k$ curve-velocity set at
$x$ coincides with $S$. -/
theorem curveVelocitySet_of_isClosed_submodule {S : Submodule ℝ V} (hS : IsClosed (S : Set V))
    (k : WithTop ℕ∞) {x : V} (hx : x ∈ S) :
    curveVelocitySet k (S : Set V) x = (S : Set V) := by
  ext w
  simp only [mem_curveVelocitySet_iff, SetLike.mem_coe]
  constructor
  · rintro ⟨γ, -, hγ0, hγS, hd⟩
    have hsl : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t⁻¹ • (γ (0 + t) - γ 0) ∈ (S : Set V) := by
      filter_upwards [hγS.filter_mono nhdsWithin_le_nhds] with t ht
      exact S.smul_mem t⁻¹ (S.sub_mem (by simpa using ht) (hγ0 ▸ hx))
    exact hS.mem_of_tendsto (hasDerivAt_iff_tendsto_slope_zero.mp hd) hsl
  · intro hw
    refine ⟨fun t ↦ x + t • w, contDiff_const.add (contDiff_id.smul contDiff_const),
      by simp, Eventually.of_forall fun t ↦ S.add_mem hx (S.smul_mem t hw), ?_⟩
    have htw : HasDerivAt (fun t : ℝ ↦ t • w) w 0 := by
      simpa using HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) w
    simpa using htw.const_add x

/-- On a finite-dimensional real normed space $V$, every linear subspace $S \le V$ satisfies
$T_x^{(1)} S = S$ at every point $x \in S$. -/
theorem geomTangentSubspace_submodule [FiniteDimensional ℝ V]
    (S : Submodule ℝ V) {x : V} (hx : x ∈ S) :
    geomTangentSubspace (1 : WithTop ℕ∞) (S : Set V) x = S := by
  rw [geomTangentSubspace_def,
    curveVelocitySet_of_isClosed_submodule S.isClosed_of_finiteDimensional _ hx,
    Submodule.span_coe_eq_restrictScalars, Submodule.restrictScalars_self]

end CurveVelocityAndCharts

/-! ### Graph submanifolds and the graph invariance partial differential equation -/

section GraphSubmanifolds

/-- The graph $\Gamma(h) = \{(x, y) \in E_1 \times E_2 \mid y = h(x)\}$ of a map
$h \colon E_1 \to E_2$. -/
@[expose] def graphSet {E₁ E₂ : Type*} (h : E₁ → E₂) : Set (E₁ × E₂) :=
  {p : E₁ × E₂ | p.2 = h p.1}

/-- Definitional equality for `Dynamics.graphSet`. -/
lemma graphSet_def {E₁ E₂ : Type*} (h : E₁ → E₂) :
    graphSet h = {p : E₁ × E₂ | p.2 = h p.1} :=
  rfl

/-- Membership characterization for `Dynamics.graphSet`. -/
@[simp, grind =]
lemma mem_graphSet_iff {E₁ E₂ : Type*} {h : E₁ → E₂} {p : E₁ × E₂} :
    p ∈ graphSet h ↔ p.2 = h p.1 :=
  Iff.rfl

/-- Parameterized range characterization $\Gamma(h) = \{(x, h(x)) \mid x \in E_1\}$. -/
theorem graphSet_eq_range {E₁ E₂ : Type*} (h : E₁ → E₂) :
    graphSet h = range fun x ↦ (x, h x) := by
  ext ⟨x, y⟩
  simp [eq_comm]

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- Global $C^k$ submanifold chart for the graph $\Gamma(h) \subseteq E_1 \times E_2$ of a $C^k$
map $h \colon E_1 \to E_2$ over finite-dimensional $E_1$, centered at $(x, h(x))$. -/
@[expose] noncomputable def graphSubmanifoldChart {k : ℕ∞} {h : E₁ → E₂} (hh : ContDiff ℝ k h)
    (x : E₁) :
    SubmanifoldChart k Set.univ (graphSet h) (Module.finrank ℝ E₁) (x, h x) :=
  let e : E₁ ≃L[ℝ] (Fin (Module.finrank ℝ E₁) → ℝ) :=
    (Module.finBasis ℝ E₁).equivFun.toContinuousLinearEquiv
  { U := Set.univ
    W := Set.univ
    φ := fun u ↦ (x + e.symm u, h (x + e.symm u))
    ψ := fun p ↦ e (p.1 - x)
    isOpen_U := isOpen_univ
    zero_mem_U := mem_univ 0
    isOpen_W := isOpen_univ
    center_mem_W := mem_univ (x, h x)
    W_subset := Subset.rfl
    contDiffOn_φ := by
      have he : ContDiff ℝ k (fun u : Fin (Module.finrank ℝ E₁) → ℝ ↦ x + e.symm u) :=
        contDiff_const.add e.symm.contDiff
      exact (he.prodMk (hh.comp he)).contDiffOn
    φ_zero := by simp
    contDiffOn_ψ := by exact (e.contDiff.comp (contDiff_fst.sub contDiff_const)).contDiffOn
    ψ_center := by simp
    image_φ := by
      ext ⟨x', y'⟩
      simp only [mem_image, mem_univ, true_and, inter_univ, mem_graphSet_iff]
      constructor
      · rintro ⟨u, hxy⟩
        injection hxy with hx' hy'
        rw [← hy', hx']
      · intro hy'
        refine ⟨e (x' - x), ?_⟩
        ext <;> simp [hy']
    left_inv := fun u _ ↦ by simp
    right_inv := fun ⟨x', y'⟩ hy ↦ by
      have hy' : y' = h x' := hy.1
      ext <;> simp [hy'] }

/-- When $E_1$ is finite-dimensional, $1 \le k$, and $h \colon E_1 \to E_2$ is $C^k$, the graph
$\Gamma(h) \subseteq E_1 \times E_2$ is a $C^k$ submanifold of dimension $\dim_{\mathbb{R}} E_1$. -/
theorem isCkSubmanifold_graphSet {k : ℕ∞} (hk : 1 ≤ k) {h : E₁ → E₂} (hh : ContDiff ℝ k h) :
    IsCkSubmanifold k Set.univ (graphSet h) (Module.finrank ℝ E₁) := by
  refine ⟨hk, subset_univ _, ?_⟩
  rintro ⟨x, y⟩ hy
  have hy' : y = h x := hy
  rw [hy']
  exact ⟨graphSubmanifoldChart hh x⟩

omit [FiniteDimensional ℝ E₁] in
private lemma range_fderiv_graph_param {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (e : E₁ ≃L[ℝ] D) {h : E₁ → E₂} (x : E₁) (hh : DifferentiableAt ℝ h x) :
    LinearMap.range (fderiv ℝ (fun u : D ↦ (x + e.symm u, h (x + e.symm u))) 0).toLinearMap =
      LinearMap.range ((ContinuousLinearMap.id ℝ E₁).prod (fderiv ℝ h x)).toLinearMap := by
  have he_fderiv : HasFDerivAt (fun u : D ↦ x + e.symm u) (e.symm : D →L[ℝ] E₁) 0 :=
    ((hasFDerivAt_const x (0 : D)).add e.symm.hasFDerivAt).congr_fderiv (zero_add _)
  have hh_at : HasFDerivAt h (fderiv ℝ h x) (x + e.symm 0) := by
    have h0 : x + e.symm 0 = x := by simp
    rw [h0]
    exact hh.hasFDerivAt
  have hcomp : HasFDerivAt (fun u : D ↦ h (x + e.symm u))
      ((fderiv ℝ h x).comp (e.symm : D →L[ℝ] E₁)) 0 :=
    HasFDerivAt.comp (f := fun u : D ↦ x + e.symm u) 0 hh_at he_fderiv
  have hφ_fderiv := he_fderiv.prodMk hcomp
  rw [hφ_fderiv.fderiv]
  ext ⟨w₁, w₂⟩
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨u, rfl, rfl⟩
    exact ⟨e.symm u, rfl, rfl⟩
  · rintro ⟨v, rfl, rfl⟩
    exact ⟨e v, e.symm_apply_apply v, congr_arg (fderiv ℝ h x) (e.symm_apply_apply v)⟩

/-- For a $C^k$ map $h \colon E_1 \to E_2$ ($1 \le k$) over finite-dimensional $E_1$, the $C^1$
geometric tangent subspace of $\Gamma(h)$ at $(x, h(x))$ is the linear graph
$\{(u, \mathrm{d}h_x(u)) \mid u \in E_1\}$. -/
theorem geomTangentSubspace_graphSet {k : ℕ∞} (hk : 1 ≤ k) {h : E₁ → E₂} (hh : ContDiff ℝ k h)
    (x : E₁) :
    geomTangentSubspace (1 : WithTop ℕ∞) (graphSet h) (x, h x) =
      LinearMap.range ((ContinuousLinearMap.id ℝ E₁).prod (fderiv ℝ h x)).toLinearMap := by
  have hk0 : (k : WithTop ℕ∞) ≠ 0 := by
    have hk' : (1 : WithTop ℕ∞) ≤ k := by exact_mod_cast hk
    exact ne_of_gt (lt_of_lt_of_le (by decide) hk')
  rw [(graphSubmanifoldChart hh x).geomTangentSubspace_eq_range_fderiv_φ hk]
  exact range_fderiv_graph_param (Module.finBasis ℝ E₁).equivFun.toContinuousLinearEquiv x
    (hh.contDiffAt.differentiableAt hk0)

/-- Membership in the $C^1$ geometric tangent subspace of $\Gamma(h)$ at $(x, h(x))$ is
equivalent to the linear tangency relation $w_2 = \mathrm{d}h_x(w_1)$. -/
theorem mem_geomTangentSubspace_graphSet_iff {k : ℕ∞} (hk : 1 ≤ k) {h : E₁ → E₂}
    (hh : ContDiff ℝ k h) {x : E₁} {w : E₁ × E₂} :
    w ∈ geomTangentSubspace (1 : WithTop ℕ∞) (graphSet h) (x, h x) ↔
      w.2 = fderiv ℝ h x w.1 := by
  rw [geomTangentSubspace_graphSet hk hh x, LinearMap.mem_range]
  rcases w with ⟨w₁, w₂⟩
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, Prod.mk.injEq]
  exact ⟨fun ⟨u, hu1, hu2⟩ ↦ by rw [← hu2, hu1], fun hw ↦ ⟨w₁, rfl, hw.symm⟩⟩

/-- **Graph Invariance Partial Differential Equation.** For $1 \le k$ and a $C^k$ map
$h \colon E_1 \to E_2$ over finite-dimensional $E_1$, the graph $\Gamma(h)$ is $C^k$-invariant
under $v = (v_1, v_2) \colon E_1 \times E_2 \to E_1 \times E_2$ if and only if
$v_2(x, h(x)) = \mathrm{d}h_x(v_1(x, h(x)))$ for every $x \in E_1$. -/
theorem isCkInvariantSubmanifold_graphSet_iff {k : ℕ∞} (hk : 1 ≤ k) {h : E₁ → E₂}
    (hh : ContDiff ℝ k h) (v : E₁ × E₂ → E₁ × E₂) :
    IsCkInvariantSubmanifold k Set.univ (graphSet h) (Module.finrank ℝ E₁) v ↔
      ∀ x : E₁, (v (x, h x)).2 = fderiv ℝ h x (v (x, h x)).1 := by
  rw [isCkInvariantSubmanifold_iff]
  refine ⟨fun ⟨_, hinv⟩ x ↦ ?_, fun hpde ↦ ⟨isCkSubmanifold_graphSet hk hh, ?_⟩⟩
  · exact (mem_geomTangentSubspace_graphSet_iff hk hh).mp (hinv (x, h x) rfl)
  · rintro ⟨x, y⟩ hy
    have hy' : y = h x := hy
    rw [hy']
    exact (mem_geomTangentSubspace_graphSet_iff hk hh).mpr (hpde x)

/-- Positive `[Nontrivial]` witness for `Dynamics.IsCkSubmanifold`: the horizontal axis
$\Gamma(0) \subseteq \mathbb{R}^2$ is a $1$-dimensional $C^1$ submanifold of $\mathbb{R}^2$. -/
theorem isCkSubmanifold_zero_axis :
    IsCkSubmanifold 1 Set.univ (graphSet (fun _ : ℝ ↦ (0 : ℝ))) 1 := by
  have hfin : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  rw [← hfin]
  exact isCkSubmanifold_graphSet le_rfl contDiff_const

/-- Negative `[Nontrivial]` witness for `Dynamics.IsCkSubmanifold`: the union of the two
coordinate axes $(\mathbb{R} \times \{0\}) \cup (\{0\} \times \mathbb{R}) \subseteq \mathbb{R}^2$
is not a $1$-dimensional $C^1$ submanifold of $\mathbb{R}^2$ because its geometric tangent
subspace at $(0, 0)$ is all of $\mathbb{R}^2$. -/
theorem not_isCkSubmanifold_axes_cross :
    ¬ IsCkSubmanifold 1 Set.univ
        ((LinearMap.range (LinearMap.inl ℝ ℝ ℝ) : Set (ℝ × ℝ)) ∪
          (LinearMap.range (LinearMap.inr ℝ ℝ ℝ) : Set (ℝ × ℝ))) 1 := by
  intro h
  set N : Set (ℝ × ℝ) :=
    (LinearMap.range (LinearMap.inl ℝ ℝ ℝ) : Set (ℝ × ℝ)) ∪
      (LinearMap.range (LinearMap.inr ℝ ℝ ℝ) : Set (ℝ × ℝ))
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ N := Or.inl ⟨0, rfl⟩
  have he1 : ((1 : ℝ), (0 : ℝ)) ∈ curveVelocitySet (1 : WithTop ℕ∞) N (0, 0) :=
    ⟨fun t : ℝ ↦ (t, 0), contDiff_id.prodMk contDiff_const, rfl,
      Eventually.of_forall fun t ↦ Or.inl ⟨t, rfl⟩,
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))⟩
  have he2 : ((0 : ℝ), (1 : ℝ)) ∈ curveVelocitySet (1 : WithTop ℕ∞) N (0, 0) :=
    ⟨fun t : ℝ ↦ (0, t), contDiff_const.prodMk contDiff_id, rfl,
      Eventually.of_forall fun t ↦ Or.inr ⟨t, rfl⟩,
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ))⟩
  have htop : geomTangentSubspace (1 : WithTop ℕ∞) N (0, 0) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨a, b⟩ _
    have hcomb : (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hcomb]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ a (subset_geomTangentSubspace _ N (0, 0) he1))
      (Submodule.smul_mem _ b (subset_geomTangentSubspace _ N (0, 0) he2))
  have hfin := h.finrank_geomTangentSubspace h0
  rw [htop, finrank_top, Module.finrank_prod, Module.finrank_self] at hfin
  norm_num at hfin

/-- The horizontal axis $\Gamma(0) \subseteq \mathbb{R}^2$ is $C^1$-invariant under the
horizontal flow field $v(x, y) = (x, 0)$. -/
theorem isCkInvariantSubmanifold_zero_fst :
    IsCkInvariantSubmanifold 1 Set.univ (graphSet (fun _ : ℝ ↦ (0 : ℝ))) 1
      (fun p : ℝ × ℝ ↦ (p.1, 0)) := by
  have hfin : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  rw [← hfin, isCkInvariantSubmanifold_graphSet_iff le_rfl contDiff_const]
  intro x
  simp

/-- The horizontal axis $\Gamma(0) \subseteq \mathbb{R}^2$ is not $C^1$-invariant under the
constant vertical vector field $v(x, y) = (0, 1)$. -/
theorem not_isCkInvariantSubmanifold_zero_constVertical :
    ¬ IsCkInvariantSubmanifold 1 Set.univ (graphSet (fun _ : ℝ ↦ (0 : ℝ))) 1
      (fun _ : ℝ × ℝ ↦ ((0 : ℝ), (1 : ℝ))) := by
  have hfin : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  rw [← hfin, isCkInvariantSubmanifold_graphSet_iff le_rfl contDiff_const]
  intro h
  have h0 := h 0
  simp at h0

end GraphSubmanifolds

/-! ### Subspace $C^k$-diffeomorphisms -/

section SubspaceCkDiffeomorph

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A subspace $C^k$-diffeomorphism ($k \in \mathbb{N} \cup \{\infty\}$) between subsets
$A \subseteq E$ and $B \subseteq F$ of real normed vector spaces: a homeomorphism $A \simeq_t B$
admitting local ambient $C^k$ extensions in both directions. -/
@[ext]
structure SubspaceCkDiffeomorph (k : ℕ∞) (A : Set E) (B : Set F) where
  /-- The underlying homeomorphism between the subspace topologies on $A$ and $B$. -/
  toHomeomorph : A ≃ₜ B
  /-- Local ambient $C^k$ extension in the forward direction around every point of $A$. -/
  fwd_ext : ∀ x ∈ A, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
    ∃ f : E → F, ContDiffOn ℝ k f U ∧
      ∀ y (hy : y ∈ A), y ∈ U → f y = (toHomeomorph ⟨y, hy⟩ : F)
  /-- Local ambient $C^k$ extension in the inverse direction around every point of $B$. -/
  inv_ext : ∀ y ∈ B, ∃ V : Set F, IsOpen V ∧ y ∈ V ∧
    ∃ g : F → E, ContDiffOn ℝ k g V ∧
      ∀ z (hz : z ∈ B), z ∈ V → g z = (toHomeomorph.symm ⟨z, hz⟩ : E)

namespace SubspaceCkDiffeomorph

instance instCoeFunSubspaceCkDiffeomorph {k : ℕ∞} {A : Set E} {B : Set F} :
    CoeFun (SubspaceCkDiffeomorph k A B) (fun _ ↦ A → B) :=
  ⟨fun e ↦ e.toHomeomorph⟩

/-- The identity subspace $C^k$-diffeomorphism on $A \subseteq E$. -/
@[expose] def refl (k : ℕ∞) (A : Set E) : SubspaceCkDiffeomorph k A A where
  toHomeomorph := Homeomorph.refl A
  fwd_ext x _ := by exact ⟨univ, isOpen_univ, mem_univ x, id, contDiffOn_id, fun _ _ _ ↦ rfl⟩
  inv_ext y _ := by exact ⟨univ, isOpen_univ, mem_univ y, id, contDiffOn_id, fun _ _ _ ↦ rfl⟩

/-- The inverse of a subspace $C^k$-diffeomorphism. -/
@[expose] def symm {k : ℕ∞} {A : Set E} {B : Set F} (e : SubspaceCkDiffeomorph k A B) :
    SubspaceCkDiffeomorph k B A where
  toHomeomorph := e.toHomeomorph.symm
  fwd_ext := e.inv_ext
  inv_ext := e.fwd_ext

/-- Composition of two subspace $C^k$-diffeomorphisms. -/
@[expose] def trans {k : ℕ∞} {A : Set E} {B : Set F} {C : Set G}
    (e₁ : SubspaceCkDiffeomorph k A B) (e₂ : SubspaceCkDiffeomorph k B C) :
    SubspaceCkDiffeomorph k A C where
  toHomeomorph := e₁.toHomeomorph.trans e₂.toHomeomorph
  fwd_ext x hx := by
    obtain ⟨U₁, hU₁, hxU₁, f₁, hf₁, ha₁⟩ := e₁.fwd_ext x hx
    obtain ⟨U₂, hU₂, hbU₂, f₂, hf₂, ha₂⟩ :=
      e₂.fwd_ext (e₁.toHomeomorph ⟨x, hx⟩).val (e₁.toHomeomorph ⟨x, hx⟩).property
    refine ⟨U₁ ∩ f₁ ⁻¹' U₂, hf₁.continuousOn.isOpen_inter_preimage hU₁ hU₂,
      ⟨hxU₁, by simpa [mem_preimage, ha₁ x hx hxU₁] using hbU₂⟩, f₂ ∘ f₁,
      hf₂.comp (hf₁.mono inter_subset_left) fun _ hz ↦ hz.2, fun y hy hyU ↦ ?_⟩
    have hyb : f₁ y = (e₁.toHomeomorph ⟨y, hy⟩ : F) := ha₁ y hy hyU.1
    change f₂ (f₁ y) = (e₂.toHomeomorph (e₁.toHomeomorph ⟨y, hy⟩) : G)
    rw [hyb]
    exact ha₂ (e₁.toHomeomorph ⟨y, hy⟩).val (e₁.toHomeomorph ⟨y, hy⟩).property
      (by simpa [mem_preimage, hyb] using hyU.2)
  inv_ext z hz := by
    obtain ⟨V₂, hV₂, hzV₂, g₂, hg₂, ha₂⟩ := e₂.inv_ext z hz
    obtain ⟨V₁, hV₁, haV₁, g₁, hg₁, ha₁⟩ :=
      e₁.inv_ext (e₂.toHomeomorph.symm ⟨z, hz⟩).val (e₂.toHomeomorph.symm ⟨z, hz⟩).property
    refine ⟨V₂ ∩ g₂ ⁻¹' V₁, hg₂.continuousOn.isOpen_inter_preimage hV₂ hV₁,
      ⟨hzV₂, by simpa [mem_preimage, ha₂ z hz hzV₂] using haV₁⟩, g₁ ∘ g₂,
      hg₁.comp (hg₂.mono inter_subset_left) fun _ hw ↦ hw.2, fun w hw hwV ↦ ?_⟩
    have hwa : g₂ w = (e₂.toHomeomorph.symm ⟨w, hw⟩ : F) := ha₂ w hw hwV.1
    change g₁ (g₂ w) = (e₁.toHomeomorph.symm (e₂.toHomeomorph.symm ⟨w, hw⟩) : E)
    rw [hwa]
    exact ha₁ (e₂.toHomeomorph.symm ⟨w, hw⟩).val (e₂.toHomeomorph.symm ⟨w, hw⟩).property
      (by simpa [mem_preimage, hwa] using hwV.2)

/-- Lowering smoothness order $k' \le k$ on a subspace $C^k$-diffeomorphism. -/
@[expose] def ofLe {k' k : ℕ∞} {A : Set E} {B : Set F}
    (e : SubspaceCkDiffeomorph k A B) (hk : k' ≤ k) :
    SubspaceCkDiffeomorph k' A B where
  toHomeomorph := e.toHomeomorph
  fwd_ext x hx := by
    obtain ⟨U, hU, hxU, f, hf, hfa⟩ := e.fwd_ext x hx
    exact ⟨U, hU, hxU, f, hf.of_le (by exact_mod_cast hk), hfa⟩
  inv_ext y hy := by
    obtain ⟨V, hV, hyV, g, hg, hga⟩ := e.inv_ext y hy
    exact ⟨V, hV, hyV, g, hg.of_le (by exact_mod_cast hk), hga⟩

/-- Constructor for a subspace $C^k$-diffeomorphism from globally defined $C^k$ maps on open
neighborhoods `U ⊇ A` and `V ⊇ B`. -/
@[expose] def ofContDiffOn {k : ℕ∞} {A : Set E} {B : Set F} (e : A ≃ₜ B)
    {U : Set E} {V : Set F} (hU : IsOpen U) (hAU : A ⊆ U) (hV : IsOpen V) (hBV : B ⊆ V)
    {f : E → F} {g : F → E} (hf : ContDiffOn ℝ k f U) (hg : ContDiffOn ℝ k g V)
    (hfe : ∀ y (hy : y ∈ A), f y = (e ⟨y, hy⟩ : F))
    (hge : ∀ z (hz : z ∈ B), g z = (e.symm ⟨z, hz⟩ : E)) :
    SubspaceCkDiffeomorph k A B where
  toHomeomorph := e
  fwd_ext _ hx := ⟨U, hU, hAU hx, f, hf, fun y hy _ ↦ hfe y hy⟩
  inv_ext _ hy := ⟨V, hV, hBV hy, g, hg, fun z hz _ ↦ hge z hz⟩

@[simp] lemma toHomeomorph_refl (k : ℕ∞) (A : Set E) :
    (refl k A).toHomeomorph = Homeomorph.refl A := rfl

@[simp] lemma toHomeomorph_symm {k : ℕ∞} {A : Set E} {B : Set F}
    (e : SubspaceCkDiffeomorph k A B) :
    e.symm.toHomeomorph = e.toHomeomorph.symm := rfl

@[simp] lemma toHomeomorph_trans {k : ℕ∞} {A : Set E} {B : Set F} {C : Set G}
    (e₁ : SubspaceCkDiffeomorph k A B) (e₂ : SubspaceCkDiffeomorph k B C) :
    (e₁.trans e₂).toHomeomorph = e₁.toHomeomorph.trans e₂.toHomeomorph := rfl

@[simp] lemma toHomeomorph_ofLe {k' k : ℕ∞} {A : Set E} {B : Set F}
    (e : SubspaceCkDiffeomorph k A B) (hk : k' ≤ k) :
    (e.ofLe hk).toHomeomorph = e.toHomeomorph := rfl

lemma refl_apply {k : ℕ∞} {A : Set E} (x : A) : refl k A x = x := rfl

lemma symm_apply {k : ℕ∞} {A : Set E} {B : Set F} (e : SubspaceCkDiffeomorph k A B) (y : B) :
    e.symm y = e.toHomeomorph.symm y := rfl

lemma trans_apply {k : ℕ∞} {A : Set E} {B : Set F} {C : Set G}
    (e₁ : SubspaceCkDiffeomorph k A B) (e₂ : SubspaceCkDiffeomorph k B C) (x : A) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

lemma ofLe_apply {k' k : ℕ∞} {A : Set E} {B : Set F} (e : SubspaceCkDiffeomorph k A B)
    (hk : k' ≤ k) (x : A) : e.ofLe hk x = e x := rfl

@[simp] lemma symm_symm {k : ℕ∞} {A : Set E} {B : Set F} (e : SubspaceCkDiffeomorph k A B) :
    e.symm.symm = e := rfl

lemma symm_apply_apply {k : ℕ∞} {A : Set E} {B : Set F} (e : SubspaceCkDiffeomorph k A B)
    (x : A) : e.symm (e x) = x := e.toHomeomorph.symm_apply_apply x

lemma apply_symm_apply {k : ℕ∞} {A : Set E} {B : Set F} (e : SubspaceCkDiffeomorph k A B)
    (y : B) : e (e.symm y) = y := e.toHomeomorph.apply_symm_apply y

/-- A subspace $C^k$-diffeomorphism preserves compactness of the target set. -/
theorem isCompact_right {k : ℕ∞} {A : Set E} {B : Set F}
    (e : SubspaceCkDiffeomorph k A B) (hA : IsCompact A) : IsCompact B := by
  have himg : (fun x : A ↦ (e x : F)) '' Set.univ = B := by
    ext y
    refine ⟨fun ⟨x, _, hx⟩ ↦ hx ▸ (e x).property, fun hy ↦ ?_⟩
    exact ⟨e.symm ⟨y, hy⟩, mem_univ _, congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)⟩
  have hcompA : CompactSpace A := isCompact_iff_compactSpace.mp hA
  rw [← himg]
  exact isCompact_univ.image (continuous_subtypeVal.comp e.toHomeomorph.continuous)

/-- A subspace $C^k$-diffeomorphism preserves connectedness of the target set. -/
theorem isConnected_right {k : ℕ∞} {A : Set E} {B : Set F}
    (e : SubspaceCkDiffeomorph k A B) (hA : IsConnected A) : IsConnected B := by
  have himg : (fun x : A ↦ (e x : F)) '' Set.univ = B := by
    ext y
    refine ⟨fun ⟨x, _, hx⟩ ↦ hx ▸ (e x).property, fun hy ↦ ?_⟩
    exact ⟨e.symm ⟨y, hy⟩, mem_univ _, congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)⟩
  have hconnA : ConnectedSpace A := isConnected_iff_connectedSpace.mp hA
  rw [← himg]
  exact isConnected_univ.image _
    (continuous_subtypeVal.comp e.toHomeomorph.continuous).continuousOn

end SubspaceCkDiffeomorph

end SubspaceCkDiffeomorph

end Dynamics
