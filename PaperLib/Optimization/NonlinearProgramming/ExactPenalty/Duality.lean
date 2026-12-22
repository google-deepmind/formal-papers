module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Penalty Lagrangian Duality, Exact Penalty Parameters, and Primal–Dual Penalty Step Rules

General duality, envelope differentiability, exact-penalty, and primal–dual step-size theory for
equality-constrained optimization problems $\min_{u \in U} \varphi(u)$ subject to $h(u) = 0$
penalized by a nonnegative residual functional $\sigma : Y \to \mathbb{R}$:

1. **Augmented penalty Lagrangian, pure penalty Lagrangian, and dual function**:
   `PaperLib.Optimization.augPenaltyLagrangian`
   ($\varphi(u) - \langle z, A(h(u)) \rangle + c\,\sigma(h(u))$),
   its $A = 0$ specialization `PaperLib.Optimization.penaltyLagrangian`
   ($\varphi(u) + c\,\sigma(h(u))$),
   and the penalty dual function `PaperLib.Optimization.penaltyDualFun`
   ($q(c) = \inf_{u \in U} L(u, c)$), equipped with `BddBelow`-guarded `sInf` attainment, lower
   bound, and weak-duality APIs.
2. **Monotonicity, concavity, subgradient sandwich, and Danskin envelope differentiability**:
   monotonicity of $q(c)$ for nonnegative $\sigma$, concavity of $q$ on any convex domain where the
   penalty subproblems are bounded below, the two-sided minimizer difference-quotient sandwich
   $(c_2 - c_1)\,\sigma(h(u_2)) \le q(c_2) - q(c_1) \le (c_2 - c_1)\,\sigma(h(u_1))$, residual
   antitonicity $\sigma(h(u_2)) \le \sigma(h(u_1))$ for $c_1 < c_2$ (together with sharpness at
   $c_1 = c_2$), and the envelope derivative theorem $q'(c_0) = \sigma(h(u_{c_0}))$ whenever a
   local minimizer selection has continuous residual penalty at $c_0$.
3. **Exact and least exact penalty parameters ($\ge 0$ and $> 0$) and strong duality**:
   `PaperLib.Optimization.eqConstrainedMinSet`, `PaperLib.Optimization.penaltyMinSet`, nonnegative
   and strictly positive exact and least exact penalty parameter predicates
   (`PaperLib.Optimization.IsExactPenaltyParam`, `PaperLib.Optimization.IsLeastExactPenaltyParam`,
   `PaperLib.Optimization.IsPosExactPenaltyParam`,
   `PaperLib.Optimization.IsPosLeastExactPenaltyParam`), uniqueness of least exact penalty
   parameters when
   positive-parameter subproblems admit minimizers, equivalence between the strictly positive and
   nonnegative least exact definitions when $\bar c > 0$, and zero-gap strong duality together with
   dual maximization for $c \ge \bar c$.
4. **Primal–Dual Penalty (PDP) step rules and Polyak–Newton correspondence**:
   the penalty parameter update `PaperLib.Optimization.pdpUpdate`, strict dual-value ascent at
   infeasible subproblem minimizers, the PDP-1 and PDP-2 step-size intervals
   (`PaperLib.Optimization.pdp1Lower`, `PaperLib.Optimization.pdp1Upper`,
   `PaperLib.Optimization.pdp2Lower`, `PaperLib.Optimization.pdp2Upper`), the PDP-2
   constant-increment formula and non-summable finite-threshold crossing theorem, and the
   equivalence between the pure Polyak penalty step `PaperLib.Optimization.polyakPenaltyStep` and
   Newton's root-finding iteration for $q(c) - \bar q = 0$, including exact error halving along
   a quadratic double root $q(c) = \bar q - \kappa(\bar c - c)^2$.
5. **Concrete positive and sharpness witnesses**:
   closed-form verification on $U = Y = \mathbb{R}$ with $\varphi(u) = \tfrac{1}{2} u^2$ and
   $\sigma(y) = |y|$ that $h(u) = u + 1$ has strictly positive least exact penalty parameter
   $\bar c = 1$, whereas $h(u) = u$ has nonnegative least exact penalty parameter $\bar c = 0$ and
   admits no strictly positive least exact penalty parameter.

## Main declarations

* `PaperLib.Optimization.augPenaltyLagrangian`, `PaperLib.Optimization.penaltyLagrangian`,
  `PaperLib.Optimization.augPenaltyLagrangian_zero_eq_penaltyLagrangian`,
  `PaperLib.Optimization.penaltyDualFun`,
  `PaperLib.Optimization.bddBelow_range_penaltyLagrangian_of_isMinOn`,
  `PaperLib.Optimization.penaltyDualFun_eq_of_isMinOn`,
  `PaperLib.Optimization.penaltyDualFun_le_penaltyLagrangian`,
  `PaperLib.Optimization.penaltyDualFun_le_of_eq_zero`.
* `PaperLib.Optimization.penaltyDualFun_le_penaltyDualFun_of_le`,
  `PaperLib.Optimization.concaveOn_penaltyDualFun`,
  `PaperLib.Optimization.mul_sigma_le_penaltyDualFun_sub_and_le`,
  `PaperLib.Optimization.sigma_le_sigma_of_isMinOn`,
  `PaperLib.Optimization.sigma_comp_le_sigma_comp_of_isMinOn`,
  `PaperLib.Optimization.hasDerivAt_penaltyDualFun_of_isMinOn`,
  `PaperLib.Optimization.deriv_penaltyDualFun_of_isMinOn`.
* `PaperLib.Optimization.eqConstrainedMinSet`, `PaperLib.Optimization.penaltyMinSet`,
  `PaperLib.Optimization.IsExactPenaltyParam`,
  `PaperLib.Optimization.IsLeastExactPenaltyParam`,
  `PaperLib.Optimization.IsPosExactPenaltyParam`,
  `PaperLib.Optimization.IsPosLeastExactPenaltyParam`,
  `PaperLib.Optimization.eq_of_isLeastExactPenaltyParam`,
  `PaperLib.Optimization.eq_of_isPosLeastExactPenaltyParam`,
  `PaperLib.Optimization.isPosLeastExactPenaltyParam_iff_isLeastExactPenaltyParam_of_pos`,
  `PaperLib.Optimization.mem_eqConstrainedMinSet_of_isExactPenaltyParam`,
  `PaperLib.Optimization.penaltyDualFun_eq_of_isExactPenaltyParam`,
  `PaperLib.Optimization.isMaxOn_penaltyDualFun_of_isExactPenaltyParam`,
  `PaperLib.Optimization.mem_penaltyMinSet_of_le_of_isExactPenaltyParam`.
* `PaperLib.Optimization.pdpUpdate`, `PaperLib.Optimization.lt_pdpUpdate`,
  `PaperLib.Optimization.penaltyDualFun_lt_of_infeasible`,
  `PaperLib.Optimization.pdp1Lower`, `PaperLib.Optimization.pdp1Upper`,
  `PaperLib.Optimization.pdp1Lower_lt_pdp1Upper`,
  `PaperLib.Optimization.nonempty_Icc_pdp1Lower_pdp1Upper`,
  `PaperLib.Optimization.pos_of_mem_Icc_pdp1Lower_pdp1Upper`,
  `PaperLib.Optimization.pdp2Lower`, `PaperLib.Optimization.pdp2Upper`,
  `PaperLib.Optimization.pdp2Lower_le_pdp2Upper`,
  `PaperLib.Optimization.nonempty_Icc_pdp2Lower_pdp2Upper`,
  `PaperLib.Optimization.pdpUpdate_div_self`,
  `PaperLib.Optimization.exists_ge_of_not_summable_pdp2`,
  `PaperLib.Optimization.polyakPenaltyStep`, `PaperLib.Optimization.polyakPenaltyStep_eq_newton`,
  `PaperLib.Optimization.tangent_polyakPenaltyStep_eq`,
  `PaperLib.Optimization.sub_polyakPenaltyStep_quadratic_eq_half`.
* `PaperLib.Optimization.isLeastExactPenaltyParam_half_sq_add_one_abs`,
  `PaperLib.Optimization.isPosLeastExactPenaltyParam_half_sq_add_one_abs`,
  `PaperLib.Optimization.isLeastExactPenaltyParam_half_sq_id_abs_zero`,
  `PaperLib.Optimization.not_exists_isPosLeastExactPenaltyParam_half_sq_id_abs`,
  `PaperLib.Optimization.exists_isMinOn_penaltyLagrangian_sigma_lt_sigma_of_eq`.

## References

* Regina S. Burachik, C. Yalçın Kaya, Xuemei Liu, *A Primal--Dual Penalty Algorithm and Optimal
  Control of the Double Integrator*, arXiv:2606.06756 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace

namespace PaperLib.Optimization

/-! ### 1. Augmented penalty Lagrangian, pure penalty Lagrangian, and dual function -/

section PenaltyLagrangian

/-- Generalized augmented penalty Lagrangian
$\widetilde L(u, z, c) = \varphi(u) - \langle z, A(h(u)) \rangle + c\,\sigma(h(u))$ for an
objective $\varphi : U \to \mathbb{R}$, constraint map $h : U \to Y$, multiplier coupling map
$A : Y \to Z$ into a real inner product space $Z$, and penalty functional
$\sigma : Y \to \mathbb{R}$. -/
@[expose] def augPenaltyLagrangian {U Y Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (φ : U → ℝ) (h : U → Y) (A : Y → Z) (σ : Y → ℝ) (u : U) (z : Z) (c : ℝ) : ℝ :=
  φ u - ⟪z, A (h u)⟫_ℝ + c * σ (h u)

/-- Definitional formula for `PaperLib.Optimization.augPenaltyLagrangian`. -/
theorem augPenaltyLagrangian_def {U Y Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (φ : U → ℝ) (h : U → Y) (A : Y → Z) (σ : Y → ℝ) (u : U) (z : Z) (c : ℝ) :
    augPenaltyLagrangian φ h A σ u z c = φ u - ⟪z, A (h u)⟫_ℝ + c * σ (h u) := rfl

/-- Evaluation formula for `PaperLib.Optimization.augPenaltyLagrangian`. -/
@[simp, grind =]
theorem augPenaltyLagrangian_apply {U Y Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (φ : U → ℝ) (h : U → Y) (A : Y → Z) (σ : Y → ℝ) (u : U) (z : Z) (c : ℝ) :
    augPenaltyLagrangian φ h A σ u z c = φ u - ⟪z, A (h u)⟫_ℝ + c * σ (h u) := rfl

/-- Pure penalty Lagrangian $L(u, c) = \varphi(u) + c\,\sigma(h(u))$ with scalar dual penalty
parameter $c \in \mathbb{R}$. -/
@[expose] def penaltyLagrangian {U Y : Type*}
    (φ : U → ℝ) (h : U → Y) (σ : Y → ℝ) (u : U) (c : ℝ) : ℝ :=
  φ u + c * σ (h u)

/-- Definitional formula for `PaperLib.Optimization.penaltyLagrangian`. -/
theorem penaltyLagrangian_def {U Y : Type*}
    (φ : U → ℝ) (h : U → Y) (σ : Y → ℝ) (u : U) (c : ℝ) :
    penaltyLagrangian φ h σ u c = φ u + c * σ (h u) := rfl

/-- Evaluation formula for `PaperLib.Optimization.penaltyLagrangian`. -/
@[simp, grind =]
theorem penaltyLagrangian_apply {U Y : Type*}
    (φ : U → ℝ) (h : U → Y) (σ : Y → ℝ) (u : U) (c : ℝ) :
    penaltyLagrangian φ h σ u c = φ u + c * σ (h u) := rfl

/-- When the multiplier coupling map is $A = 0$, `PaperLib.Optimization.augPenaltyLagrangian`
reduces to `PaperLib.Optimization.penaltyLagrangian` independently of the multiplier $z$. -/
@[simp, grind =]
theorem augPenaltyLagrangian_zero_eq_penaltyLagrangian {U Y Z : Type*}
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (φ : U → ℝ) (h : U → Y) (σ : Y → ℝ) (u : U) (z : Z) :
    augPenaltyLagrangian φ h (0 : Y → Z) σ u z = penaltyLagrangian φ h σ u := by
  ext c; simp

/-- At any primal feasible point $h(u) = 0$ with $\sigma(0) = 0$, `penaltyLagrangian` equals the
primal objective $\varphi(u)$. -/
theorem penaltyLagrangian_of_eq_zero {U Y : Type*} [Zero Y]
    {φ : U → ℝ} {h : U → Y} {σ : Y → ℝ} {u : U}
    (hσ0 : σ 0 = 0) (hu : h u = 0) (c : ℝ) :
    penaltyLagrangian φ h σ u c = φ u := by simp [hu, hσ0]

/-- Penalty dual function $q(c) = \inf_{u \in U} L(u, c)$ associated with
`PaperLib.Optimization.penaltyLagrangian`. -/
@[expose] noncomputable def penaltyDualFun {U Y : Type*}
    (φ : U → ℝ) (h : U → Y) (σ : Y → ℝ) (c : ℝ) : ℝ :=
  sInf (Set.range fun u ↦ penaltyLagrangian φ h σ u c)

/-- Definitional formula for `PaperLib.Optimization.penaltyDualFun`. -/
theorem penaltyDualFun_def {U Y : Type*}
    (φ : U → ℝ) (h : U → Y) (σ : Y → ℝ) (c : ℝ) :
    penaltyDualFun φ h σ c = sInf (Set.range fun u ↦ penaltyLagrangian φ h σ u c) := rfl

/-- Global minimization of $u \mapsto L(u, c)$ at $u_c$ certifies that the range of
`penaltyLagrangian` at $c$ is bounded below. -/
theorem bddBelow_range_penaltyLagrangian_of_isMinOn {U Y : Type*}
    {φ : U → ℝ} {h : U → Y} {σ : Y → ℝ} {c : ℝ} {u_c : U}
    (hmin : IsMinOn (fun u ↦ penaltyLagrangian φ h σ u c) Set.univ u_c) :
    BddBelow (Set.range fun u ↦ penaltyLagrangian φ h σ u c) := by
  refine ⟨penaltyLagrangian φ h σ u_c c, ?_⟩
  rintro _ ⟨u, rfl⟩
  exact hmin (Set.mem_univ u)

/-- When $u_c$ globally minimizes $u \mapsto L(u, c)$, the penalty dual value $q(c)$ equals
$L(u_c, c)$. -/
theorem penaltyDualFun_eq_of_isMinOn {U Y : Type*}
    {φ : U → ℝ} {h : U → Y} {σ : Y → ℝ} {c : ℝ} {u_c : U}
    (hmin : IsMinOn (fun u ↦ penaltyLagrangian φ h σ u c) Set.univ u_c) :
    penaltyDualFun φ h σ c = penaltyLagrangian φ h σ u_c c := by
  rw [penaltyDualFun_def]
  apply le_antisymm
  · exact csInf_le (bddBelow_range_penaltyLagrangian_of_isMinOn hmin) ⟨u_c, rfl⟩
  · refine le_csInf ⟨penaltyLagrangian φ h σ u_c c, u_c, rfl⟩ ?_
    rintro _ ⟨u, rfl⟩
    exact hmin (Set.mem_univ u)

/-- Whenever the range of $v \mapsto L(v, c)$ is bounded below, $q(c) \le L(u, c)$ holds for every
$u \in U$. -/
theorem penaltyDualFun_le_penaltyLagrangian {U Y : Type*}
    {φ : U → ℝ} {h : U → Y} {σ : Y → ℝ} {c : ℝ}
    (hbdd : BddBelow (Set.range fun v ↦ penaltyLagrangian φ h σ v c)) (u : U) :
    penaltyDualFun φ h σ c ≤ penaltyLagrangian φ h σ u c :=
  csInf_le hbdd ⟨u, rfl⟩

/-- Weak duality for the penalty dual function: if $v \mapsto L(v, c)$ is bounded below,
$\sigma(0) = 0$, and $h(u) = 0$, then $q(c) \le \varphi(u)$. -/
theorem penaltyDualFun_le_of_eq_zero {U Y : Type*} [Zero Y]
    {φ : U → ℝ} {h : U → Y} {σ : Y → ℝ} {c : ℝ} {u : U}
    (hbdd : BddBelow (Set.range fun v ↦ penaltyLagrangian φ h σ v c))
    (hσ0 : σ 0 = 0) (hu : h u = 0) :
    penaltyDualFun φ h σ c ≤ φ u :=
  (penaltyDualFun_le_penaltyLagrangian hbdd u).trans_eq
    (penaltyLagrangian_of_eq_zero hσ0 hu c)

end PenaltyLagrangian

/-! ### 2. Monotonicity, concavity, subgradient sandwich, and Danskin envelope derivative -/

section ConcavityAndEnvelope

/-- If $\sigma$ is nonnegative and $v \mapsto L(v, c_1)$ is bounded below, then
$v \mapsto L(v, c_2)$ is also bounded below for every $c_2 \ge c_1$. -/
theorem bddBelow_range_penaltyLagrangian_of_le {U Y : Type*}
    {φ : U → ℝ} {h : U → Y} {σ : Y → ℝ} {c₁ c₂ : ℝ}
    (hσ : ∀ y, 0 ≤ σ y) (hc : c₁ ≤ c₂)
    (hbdd : BddBelow (Set.range fun u ↦ penaltyLagrangian φ h σ u c₁)) :
    BddBelow (Set.range fun u ↦ penaltyLagrangian φ h σ u c₂) := by
  rcases hbdd with ⟨B, hB⟩
  refine ⟨B, ?_⟩
  rintro _ ⟨u, rfl⟩
  have h1 : B ≤ penaltyLagrangian φ h σ u c₁ := hB ⟨u, rfl⟩
  have h2 : c₁ * σ (h u) ≤ c₂ * σ (h u) := mul_le_mul_of_nonneg_right hc (hσ (h u))
  simp only [penaltyLagrangian_apply] at h1 ⊢
  linarith

/-- On a nonempty primal domain $U$ with nonnegative penalty $\sigma \ge 0$, the penalty dual
function $q(c)$ is nondecreasing from any $c_1$ where $u \mapsto L(u, c_1)$ is bounded below to
any $c_2 \ge c_1$. -/
theorem penaltyDualFun_le_penaltyDualFun_of_le {U Y : Type*} [Nonempty U]
    {φ : U → ℝ} {h : U → Y} {σ : Y → ℝ} {c₁ c₂ : ℝ}
    (hσ : ∀ y, 0 ≤ σ y) (hc : c₁ ≤ c₂)
    (hbdd : BddBelow (Set.range fun u ↦ penaltyLagrangian φ h σ u c₁)) :
    penaltyDualFun φ h σ c₁ ≤ penaltyDualFun φ h σ c₂ := by
  rw [penaltyDualFun_def φ h σ c₂]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨u, rfl⟩
  have h1 : penaltyDualFun φ h σ c₁ ≤ penaltyLagrangian φ h σ u c₁ :=
    penaltyDualFun_le_penaltyLagrangian hbdd u
  have h2 : c₁ * σ (h u) ≤ c₂ * σ (h u) := mul_le_mul_of_nonneg_right hc (hσ (h u))
  simp only [penaltyLagrangian_apply] at h1 ⊢
  linarith

/-- On a nonempty primal domain $U$, `penaltyDualFun` is concave on any convex set
$S \subseteq \mathbb{R}$ on which every penalty subproblem is bounded below, as the pointwise
infimum of a family of affine functions of $c$. -/
theorem concaveOn_penaltyDualFun {U Y : Type*} [Nonempty U]
    (φ : U → ℝ) (h : U → Y) (σ : Y → ℝ) {S : Set ℝ} (hS : Convex ℝ S)
    (hbdd : ∀ c ∈ S, BddBelow (Set.range fun u ↦ penaltyLagrangian φ h σ u c)) :
    ConcaveOn ℝ S (penaltyDualFun φ h σ) := by
  refine ⟨hS, fun c₁ hc₁ c₂ hc₂ a b ha hb hab ↦ ?_⟩
  rw [penaltyDualFun_def φ h σ (a • c₁ + b • c₂)]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨u, rfl⟩
  have hle₁ : penaltyDualFun φ h σ c₁ ≤ penaltyLagrangian φ h σ u c₁ :=
    penaltyDualFun_le_penaltyLagrangian (hbdd c₁ hc₁) u
  have hle₂ : penaltyDualFun φ h σ c₂ ≤ penaltyLagrangian φ h σ u c₂ :=
    penaltyDualFun_le_penaltyLagrangian (hbdd c₂ hc₂) u
  have hmul₁ : a * penaltyDualFun φ h σ c₁ ≤ a * penaltyLagrangian φ h σ u c₁ :=
    mul_le_mul_of_nonneg_left hle₁ ha
  have hmul₂ : b * penaltyDualFun φ h σ c₂ ≤ b * penaltyLagrangian φ h σ u c₂ :=
    mul_le_mul_of_nonneg_left hle₂ hb
  have haff : a * penaltyLagrangian φ h σ u c₁ + b * penaltyLagrangian φ h σ u c₂ =
      penaltyLagrangian φ h σ u (a • c₁ + b • c₂) := by
    simp only [penaltyLagrangian_apply, smul_eq_mul]
    calc
      a * (φ u + c₁ * σ (h u)) + b * (φ u + c₂ * σ (h u))
          = (a + b) * φ u + (a * c₁ + b * c₂) * σ (h u) := by ring
      _ = φ u + (a * c₁ + b * c₂) * σ (h u) := by rw [hab, one_mul]
  simp only [smul_eq_mul] at haff ⊢
  linarith

/-- Two-sided envelope difference-quotient sandwich: if $u_1$ minimizes $u \mapsto L(u, c_1)$ and
$u_2$ minimizes $u \mapsto L(u, c_2)$, then
$(c_2 - c_1)\,\sigma(h(u_2)) \le q(c_2) - q(c_1) \le (c_2 - c_1)\,\sigma(h(u_1))$. -/
theorem mul_sigma_le_penaltyDualFun_sub_and_le {U Y : Type*}
    {φ : U → ℝ} {h : U → Y} {σ : Y → ℝ} {c₁ c₂ : ℝ} {u₁ u₂ : U}
    (hu₁ : IsMinOn (fun u ↦ penaltyLagrangian φ h σ u c₁) Set.univ u₁)
    (hu₂ : IsMinOn (fun u ↦ penaltyLagrangian φ h σ u c₂) Set.univ u₂) :
    (c₂ - c₁) * σ (h u₂) ≤ penaltyDualFun φ h σ c₂ - penaltyDualFun φ h σ c₁ ∧
      penaltyDualFun φ h σ c₂ - penaltyDualFun φ h σ c₁ ≤ (c₂ - c₁) * σ (h u₁) := by
  have hq₁ : penaltyDualFun φ h σ c₁ = penaltyLagrangian φ h σ u₁ c₁ :=
    penaltyDualFun_eq_of_isMinOn hu₁
  have hq₂ : penaltyDualFun φ h σ c₂ = penaltyLagrangian φ h σ u₂ c₂ :=
    penaltyDualFun_eq_of_isMinOn hu₂
  have hmin₁ : penaltyLagrangian φ h σ u₁ c₁ ≤ penaltyLagrangian φ h σ u₂ c₁ :=
    hu₁ (Set.mem_univ u₂)
  have hmin₂ : penaltyLagrangian φ h σ u₂ c₂ ≤ penaltyLagrangian φ h σ u₁ c₂ :=
    hu₂ (Set.mem_univ u₁)
  simp only [penaltyLagrangian_apply] at hq₁ hq₂ hmin₁ hmin₂
  constructor <;> linarith

/-- Strict-parameter residual antitonicity: if $c_1 < c_2$ and $u_1$, $u_2$ globally minimize
$u \mapsto L(u, c_1)$ and $u \mapsto L(u, c_2)$ respectively, then
$\sigma(h(u_2)) \le \sigma(h(u_1))$. -/
theorem sigma_le_sigma_of_isMinOn {U Y : Type*}
    {φ : U → ℝ} {h : U → Y} {σ : Y → ℝ} {c₁ c₂ : ℝ} {u₁ u₂ : U}
    (hc : c₁ < c₂)
    (hu₁ : IsMinOn (fun u ↦ penaltyLagrangian φ h σ u c₁) Set.univ u₁)
    (hu₂ : IsMinOn (fun u ↦ penaltyLagrangian φ h σ u c₂) Set.univ u₂) :
    σ (h u₂) ≤ σ (h u₁) := by
  obtain ⟨hl, hr⟩ := mul_sigma_le_penaltyDualFun_sub_and_le hu₁ hu₂
  exact le_of_mul_le_mul_left (hl.trans hr) (sub_pos.mpr hc)

/-- Along any single-valued minimizer selection $c \mapsto u_c$, the residual penalty
$c \mapsto \sigma(h(u_c))$ is antitone across weak inequalities $c_1 \le c_2$. -/
theorem sigma_comp_le_sigma_comp_of_isMinOn {U Y : Type*}
    {φ : U → ℝ} {h : U → Y} {σ : Y → ℝ} {u_c : ℝ → U} {c₁ c₂ : ℝ}
    (hc : c₁ ≤ c₂)
    (hu₁ : IsMinOn (fun u ↦ penaltyLagrangian φ h σ u c₁) Set.univ (u_c c₁))
    (hu₂ : IsMinOn (fun u ↦ penaltyLagrangian φ h σ u c₂) Set.univ (u_c c₂)) :
    σ (h (u_c c₂)) ≤ σ (h (u_c c₁)) := by
  rcases eq_or_lt_of_le hc with rfl | hlt
  · exact le_rfl
  · exact sigma_le_sigma_of_isMinOn hlt hu₁ hu₂

/-- Envelope / Danskin derivative theorem for the penalty dual function: if $c \mapsto u_c$
minimizes $u \mapsto L(u, c)$ for all $c$ in a neighborhood of $c_0$ and $c \mapsto \sigma(h(u_c))$
is continuous at $c_0$, then `penaltyDualFun` is differentiable at $c_0$ with derivative
$\sigma(h(u_{c_0}))$. -/
theorem hasDerivAt_penaltyDualFun_of_isMinOn {U Y : Type*}
    {φ : U → ℝ} {h : U → Y} {σ : Y → ℝ} {u_c : ℝ → U} {c₀ : ℝ}
    (hmin : ∀ᶠ c in 𝓝 c₀, IsMinOn (fun u ↦ penaltyLagrangian φ h σ u c) Set.univ (u_c c))
    (hcont : ContinuousAt (fun c ↦ σ (h (u_c c))) c₀) :
    HasDerivAt (penaltyDualFun φ h σ) (σ (h (u_c c₀))) c₀ := by
  rw [hasDerivAt_iff_isLittleO]
  rw [Asymptotics.isLittleO_iff]
  have hmin₀ : IsMinOn (fun u ↦ penaltyLagrangian φ h σ u c₀) Set.univ (u_c c₀) :=
    hmin.self_of_nhds
  intro ε hε
  have hclose : ∀ᶠ c in 𝓝 c₀, |σ (h (u_c c)) - σ (h (u_c c₀))| < ε := by
    simpa [Real.dist_eq] using hcont.eventually (Metric.ball_mem_nhds _ hε)
  filter_upwards [hmin, hclose] with c hc_min hc_close
  obtain ⟨hl, hr⟩ := mul_sigma_le_penaltyDualFun_sub_and_le hmin₀ hc_min
  simp only [Real.norm_eq_abs, smul_eq_mul]
  have hupper :
      penaltyDualFun φ h σ c - penaltyDualFun φ h σ c₀ - (c - c₀) * σ (h (u_c c₀)) ≤ 0 := by
    linarith
  have hlower :
      (c - c₀) * (σ (h (u_c c)) - σ (h (u_c c₀))) ≤
        penaltyDualFun φ h σ c - penaltyDualFun φ h σ c₀ - (c - c₀) * σ (h (u_c c₀)) := by
    linarith
  have habs :
      |penaltyDualFun φ h σ c - penaltyDualFun φ h σ c₀ - (c - c₀) * σ (h (u_c c₀))| ≤
        |(c - c₀) * (σ (h (u_c c)) - σ (h (u_c c₀)))| := by
    rw [abs_of_nonpos hupper]
    exact (neg_le_neg hlower).trans (neg_le_abs _)
  calc
    |penaltyDualFun φ h σ c - penaltyDualFun φ h σ c₀ - (c - c₀) * σ (h (u_c c₀))|
        ≤ |(c - c₀) * (σ (h (u_c c)) - σ (h (u_c c₀)))| := habs
    _ = |c - c₀| * |σ (h (u_c c)) - σ (h (u_c c₀))| := abs_mul _ _
    _ ≤ |c - c₀| * ε := mul_le_mul_of_nonneg_left hc_close.le (abs_nonneg _)
    _ = ε * |c - c₀| := mul_comm _ _

/-- Value of `deriv (penaltyDualFun φ h σ) c₀` from `hasDerivAt_penaltyDualFun_of_isMinOn`. -/
theorem deriv_penaltyDualFun_of_isMinOn {U Y : Type*}
    {φ : U → ℝ} {h : U → Y} {σ : Y → ℝ} {u_c : ℝ → U} {c₀ : ℝ}
    (hmin : ∀ᶠ c in 𝓝 c₀, IsMinOn (fun u ↦ penaltyLagrangian φ h σ u c) Set.univ (u_c c))
    (hcont : ContinuousAt (fun c ↦ σ (h (u_c c))) c₀) :
    deriv (penaltyDualFun φ h σ) c₀ = σ (h (u_c c₀)) :=
  (hasDerivAt_penaltyDualFun_of_isMinOn hmin hcont).deriv

end ConcavityAndEnvelope

/-! ### 3. Exact and least exact penalty parameters (`≥ 0` and `> 0`) and strong duality -/

section ExactPenaltyParams

/-- Set of global solutions to the equality-constrained problem
$\min \{\varphi(u) \mid h(u) = 0\}$. -/
@[expose] def eqConstrainedMinSet {U Y : Type*} [Zero Y] (φ : U → ℝ) (h : U → Y) : Set U :=
  {u : U | h u = 0 ∧ IsMinOn φ {v : U | h v = 0} u}

/-- Definitional formula for `PaperLib.Optimization.eqConstrainedMinSet`. -/
theorem eqConstrainedMinSet_def {U Y : Type*} [Zero Y] (φ : U → ℝ) (h : U → Y) :
    eqConstrainedMinSet φ h = {u : U | h u = 0 ∧ IsMinOn φ {v : U | h v = 0} u} := rfl

/-- Membership characterization for `PaperLib.Optimization.eqConstrainedMinSet`. -/
@[simp, grind =]
theorem mem_eqConstrainedMinSet_iff {U Y : Type*} [Zero Y] {φ : U → ℝ} {h : U → Y} {u : U} :
    u ∈ eqConstrainedMinSet φ h ↔ h u = 0 ∧ IsMinOn φ {v : U | h v = 0} u := Iff.rfl

/-- Set of unconstrained global minimizers of $v \mapsto L(v, c)$ at penalty parameter $c$. -/
@[expose] def penaltyMinSet {U Y : Type*} (φ : U → ℝ) (h : U → Y) (σ : Y → ℝ) (c : ℝ) : Set U :=
  {u : U | IsMinOn (fun v ↦ penaltyLagrangian φ h σ v c) Set.univ u}

/-- Definitional formula for `PaperLib.Optimization.penaltyMinSet`. -/
theorem penaltyMinSet_def {U Y : Type*} (φ : U → ℝ) (h : U → Y) (σ : Y → ℝ) (c : ℝ) :
    penaltyMinSet φ h σ c =
      {u : U | IsMinOn (fun v ↦ penaltyLagrangian φ h σ v c) Set.univ u} := rfl

/-- Membership characterization for `PaperLib.Optimization.penaltyMinSet`. -/
@[simp, grind =]
theorem mem_penaltyMinSet_iff {U Y : Type*}
    {φ : U → ℝ} {h : U → Y} {σ : Y → ℝ} {c : ℝ} {u : U} :
    u ∈ penaltyMinSet φ h σ c ↔ IsMinOn (fun v ↦ penaltyLagrangian φ h σ v c) Set.univ u := Iff.rfl

/-- Any feasible minimizer $u_c \in \mathrm{argmin}_v L(v, c)$ with $h(u_c) = 0$ and $\sigma(0) = 0$
is an optimal solution of the equality-constrained problem. -/
theorem mem_eqConstrainedMinSet_of_mem_penaltyMinSet {U Y : Type*} [Zero Y]
    {φ : U → ℝ} {h : U → Y} {σ : Y → ℝ} {c : ℝ} {u_c : U}
    (hσ0 : σ 0 = 0) (hmin : u_c ∈ penaltyMinSet φ h σ c) (hfeas : h u_c = 0) :
    u_c ∈ eqConstrainedMinSet φ h := by
  refine ⟨hfeas, fun v hv ↦ ?_⟩
  have hle : penaltyLagrangian φ h σ u_c c ≤ penaltyLagrangian φ h σ v c :=
    hmin (Set.mem_univ v)
  have hv0 : h v = 0 := hv
  simpa [hfeas, hv0, hσ0] using hle

/-- Nonnegative exact penalty parameter predicate: $\bar c \ge 0$ and every minimizer of
$L(\cdot, c)$ for $c \ge \bar c$ solves the equality-constrained problem. -/
@[expose] def IsExactPenaltyParam {U Y : Type*} [Zero Y]
    (φ : U → ℝ) (h : U → Y) (σ : Y → ℝ) (cBar : ℝ) : Prop :=
  0 ≤ cBar ∧ ∀ c ≥ cBar, penaltyMinSet φ h σ c ⊆ eqConstrainedMinSet φ h

/-- Definitional formula for `PaperLib.Optimization.IsExactPenaltyParam`. -/
theorem isExactPenaltyParam_def {U Y : Type*} [Zero Y]
    (φ : U → ℝ) (h : U → Y) (σ : Y → ℝ) (cBar : ℝ) :
    IsExactPenaltyParam φ h σ cBar =
      (0 ≤ cBar ∧ ∀ c ≥ cBar, penaltyMinSet φ h σ c ⊆ eqConstrainedMinSet φ h) := rfl

/-- Logical characterization for `PaperLib.Optimization.IsExactPenaltyParam`. -/
@[grind =]
theorem isExactPenaltyParam_iff {U Y : Type*} [Zero Y]
    {φ : U → ℝ} {h : U → Y} {σ : Y → ℝ} {cBar : ℝ} :
    IsExactPenaltyParam φ h σ cBar ↔
      0 ≤ cBar ∧ ∀ c ≥ cBar, penaltyMinSet φ h σ c ⊆ eqConstrainedMinSet φ h := Iff.rfl

/-- Nonnegative least exact penalty parameter predicate: $\bar c$ is a nonnegative exact penalty
parameter and $\mathrm{argmin}\,L(\cdot, c)$ is disjoint from the constrained solution set for
every $0 \le c < \bar c$. -/
@[expose] def IsLeastExactPenaltyParam {U Y : Type*} [Zero Y]
    (φ : U → ℝ) (h : U → Y) (σ : Y → ℝ) (cBar : ℝ) : Prop :=
  IsExactPenaltyParam φ h σ cBar ∧
    ∀ c, 0 ≤ c → c < cBar → Disjoint (penaltyMinSet φ h σ c) (eqConstrainedMinSet φ h)

/-- Definitional formula for `PaperLib.Optimization.IsLeastExactPenaltyParam`. -/
theorem isLeastExactPenaltyParam_def {U Y : Type*} [Zero Y]
    (φ : U → ℝ) (h : U → Y) (σ : Y → ℝ) (cBar : ℝ) :
    IsLeastExactPenaltyParam φ h σ cBar =
      (IsExactPenaltyParam φ h σ cBar ∧
        ∀ c, 0 ≤ c → c < cBar → Disjoint (penaltyMinSet φ h σ c) (eqConstrainedMinSet φ h)) := rfl

/-- Logical characterization for `PaperLib.Optimization.IsLeastExactPenaltyParam`. -/
@[grind =]
theorem isLeastExactPenaltyParam_iff {U Y : Type*} [Zero Y]
    {φ : U → ℝ} {h : U → Y} {σ : Y → ℝ} {cBar : ℝ} :
    IsLeastExactPenaltyParam φ h σ cBar ↔
      IsExactPenaltyParam φ h σ cBar ∧
        ∀ c, 0 ≤ c → c < cBar → Disjoint (penaltyMinSet φ h σ c) (eqConstrainedMinSet φ h) :=
  Iff.rfl

/-- Strictly positive exact penalty parameter predicate: $\bar c > 0$ and every minimizer of
$L(\cdot, c)$ for $c \ge \bar c$ solves the equality-constrained problem. -/
@[expose] def IsPosExactPenaltyParam {U Y : Type*} [Zero Y]
    (φ : U → ℝ) (h : U → Y) (σ : Y → ℝ) (cBar : ℝ) : Prop :=
  0 < cBar ∧ ∀ c ≥ cBar, penaltyMinSet φ h σ c ⊆ eqConstrainedMinSet φ h

/-- Definitional formula for `PaperLib.Optimization.IsPosExactPenaltyParam`. -/
theorem isPosExactPenaltyParam_def {U Y : Type*} [Zero Y]
    (φ : U → ℝ) (h : U → Y) (σ : Y → ℝ) (cBar : ℝ) :
    IsPosExactPenaltyParam φ h σ cBar =
      (0 < cBar ∧ ∀ c ≥ cBar, penaltyMinSet φ h σ c ⊆ eqConstrainedMinSet φ h) := rfl

/-- Logical characterization for `PaperLib.Optimization.IsPosExactPenaltyParam`. -/
@[grind =]
theorem isPosExactPenaltyParam_iff {U Y : Type*} [Zero Y]
    {φ : U → ℝ} {h : U → Y} {σ : Y → ℝ} {cBar : ℝ} :
    IsPosExactPenaltyParam φ h σ cBar ↔
      0 < cBar ∧ ∀ c ≥ cBar, penaltyMinSet φ h σ c ⊆ eqConstrainedMinSet φ h := Iff.rfl

/-- Strictly positive least exact penalty parameter predicate: $\bar c$ is a strictly positive exact
penalty parameter and $\mathrm{argmin}\,L(\cdot, c)$ is disjoint from the constrained solution set
for every $0 < c < \bar c$. -/
@[expose] def IsPosLeastExactPenaltyParam {U Y : Type*} [Zero Y]
    (φ : U → ℝ) (h : U → Y) (σ : Y → ℝ) (cBar : ℝ) : Prop :=
  IsPosExactPenaltyParam φ h σ cBar ∧
    ∀ c, 0 < c → c < cBar → Disjoint (penaltyMinSet φ h σ c) (eqConstrainedMinSet φ h)

/-- Definitional formula for `PaperLib.Optimization.IsPosLeastExactPenaltyParam`. -/
theorem isPosLeastExactPenaltyParam_def {U Y : Type*} [Zero Y]
    (φ : U → ℝ) (h : U → Y) (σ : Y → ℝ) (cBar : ℝ) :
    IsPosLeastExactPenaltyParam φ h σ cBar =
      (IsPosExactPenaltyParam φ h σ cBar ∧
        ∀ c, 0 < c → c < cBar → Disjoint (penaltyMinSet φ h σ c) (eqConstrainedMinSet φ h)) := rfl

/-- Logical characterization for `PaperLib.Optimization.IsPosLeastExactPenaltyParam`. -/
@[grind =]
theorem isPosLeastExactPenaltyParam_iff {U Y : Type*} [Zero Y]
    {φ : U → ℝ} {h : U → Y} {σ : Y → ℝ} {cBar : ℝ} :
    IsPosLeastExactPenaltyParam φ h σ cBar ↔
      IsPosExactPenaltyParam φ h σ cBar ∧
        ∀ c, 0 < c → c < cBar → Disjoint (penaltyMinSet φ h σ c) (eqConstrainedMinSet φ h) :=
  Iff.rfl

/-- Every strictly positive exact penalty parameter is in particular a nonnegative exact penalty
parameter. -/
theorem IsPosExactPenaltyParam.isExactPenaltyParam {U Y : Type*} [Zero Y]
    {φ : U → ℝ} {h : U → Y} {σ : Y → ℝ} {cBar : ℝ}
    (hpos : IsPosExactPenaltyParam φ h σ cBar) :
    IsExactPenaltyParam φ h σ cBar :=
  ⟨hpos.1.le, hpos.2⟩

/-- When $\sigma(0) = 0$ and $\sigma \ge 0$, any constrained minimizer that already minimizes
$L(\cdot, c_1)$ continues to minimize $L(\cdot, c_2)$ for every $c_2 \ge c_1$. -/
theorem mem_penaltyMinSet_of_le_of_mem_eqConstrainedMinSet {U Y : Type*} [Zero Y]
    {φ : U → ℝ} {h : U → Y} {σ : Y → ℝ} {c₁ c₂ : ℝ} {u : U}
    (hσ0 : σ 0 = 0) (hσ : ∀ y, 0 ≤ σ y) (hc : c₁ ≤ c₂)
    (hmin : u ∈ penaltyMinSet φ h σ c₁) (hopt : u ∈ eqConstrainedMinSet φ h) :
    u ∈ penaltyMinSet φ h σ c₂ := by
  intro v _
  change penaltyLagrangian φ h σ u c₂ ≤ penaltyLagrangian φ h σ v c₂
  have h1 : penaltyLagrangian φ h σ u c₁ ≤ penaltyLagrangian φ h σ v c₁ :=
    hmin (Set.mem_univ v)
  have h2 : c₁ * σ (h v) ≤ c₂ * σ (h v) := mul_le_mul_of_nonneg_right hc (hσ (h v))
  have hu0 : h u = 0 := hopt.1
  simp only [penaltyLagrangian_apply, hu0, hσ0, mul_zero, add_zero] at h1 ⊢
  linarith

/-- Equivalence between `IsPosLeastExactPenaltyParam` and `IsLeastExactPenaltyParam` at any strictly
positive threshold $\bar c > 0$ when $\sigma(0) = 0$ and $\sigma \ge 0$. -/
theorem isPosLeastExactPenaltyParam_iff_isLeastExactPenaltyParam_of_pos {U Y : Type*} [Zero Y]
    {φ : U → ℝ} {h : U → Y} {σ : Y → ℝ} {cBar : ℝ}
    (hσ0 : σ 0 = 0) (hσ : ∀ y, 0 ≤ σ y) (hcBar : 0 < cBar) :
    IsPosLeastExactPenaltyParam φ h σ cBar ↔ IsLeastExactPenaltyParam φ h σ cBar := by
  constructor
  · rintro ⟨⟨_, hexact⟩, hdisj⟩
    refine ⟨⟨hcBar.le, hexact⟩, fun c hc0 hlt ↦ ?_⟩
    rcases eq_or_lt_of_le hc0 with rfl | hcpos
    · rw [Set.disjoint_left]
      intro u hu0 huopt
      have hmid : u ∈ penaltyMinSet φ h σ (cBar / 2) :=
        mem_penaltyMinSet_of_le_of_mem_eqConstrainedMinSet hσ0 hσ (by linarith) hu0 huopt
      exact Set.disjoint_left.mp (hdisj (cBar / 2) (by linarith) (by linarith)) hmid huopt
    · exact hdisj c hcpos hlt
  · rintro ⟨⟨_, hexact⟩, hdisj⟩
    exact ⟨⟨hcBar, hexact⟩, fun c hcpos hlt ↦ hdisj c hcpos.le hlt⟩

/-- Uniqueness of the nonnegative least exact penalty parameter whenever every positive-parameter
penalty subproblem admits at least one global minimizer. -/
theorem eq_of_isLeastExactPenaltyParam {U Y : Type*} [Zero Y]
    {φ : U → ℝ} {h : U → Y} {σ : Y → ℝ} {c₁ c₂ : ℝ}
    (hne : ∀ c, 0 < c → (penaltyMinSet φ h σ c).Nonempty)
    (h₁ : IsLeastExactPenaltyParam φ h σ c₁)
    (h₂ : IsLeastExactPenaltyParam φ h σ c₂) :
    c₁ = c₂ := by
  by_contra hne_c
  rcases lt_or_gt_of_ne hne_c with hlt | hgt
  · have hc₁0 : 0 ≤ c₁ := h₁.1.1
    have hc_pos : 0 < (c₁ + c₂) / 2 := by linarith
    obtain ⟨u, hu⟩ := hne ((c₁ + c₂) / 2) hc_pos
    have hu_opt : u ∈ eqConstrainedMinSet φ h := h₁.1.2 ((c₁ + c₂) / 2) (by linarith) hu
    exact Set.disjoint_left.mp (h₂.2 ((c₁ + c₂) / 2) hc_pos.le (by linarith)) hu hu_opt
  · have hc₂0 : 0 ≤ c₂ := h₂.1.1
    have hc_pos : 0 < (c₁ + c₂) / 2 := by linarith
    obtain ⟨u, hu⟩ := hne ((c₁ + c₂) / 2) hc_pos
    have hu_opt : u ∈ eqConstrainedMinSet φ h := h₂.1.2 ((c₁ + c₂) / 2) (by linarith) hu
    exact Set.disjoint_left.mp (h₁.2 ((c₁ + c₂) / 2) hc_pos.le (by linarith)) hu hu_opt

/-- Uniqueness of the strictly positive least exact penalty parameter whenever every
positive-parameter penalty subproblem admits at least one global minimizer. -/
theorem eq_of_isPosLeastExactPenaltyParam {U Y : Type*} [Zero Y]
    {φ : U → ℝ} {h : U → Y} {σ : Y → ℝ} {c₁ c₂ : ℝ}
    (hne : ∀ c, 0 < c → (penaltyMinSet φ h σ c).Nonempty)
    (h₁ : IsPosLeastExactPenaltyParam φ h σ c₁)
    (h₂ : IsPosLeastExactPenaltyParam φ h σ c₂) :
    c₁ = c₂ := by
  by_contra hne_c
  rcases lt_or_gt_of_ne hne_c with hlt | hgt
  · obtain ⟨u, hu⟩ := hne c₁ h₁.1.1
    have hu_opt : u ∈ eqConstrainedMinSet φ h := h₁.1.2 c₁ le_rfl hu
    exact Set.disjoint_left.mp (h₂.2 c₁ h₁.1.1 hlt) hu hu_opt
  · obtain ⟨u, hu⟩ := hne c₂ h₂.1.1
    have hu_opt : u ∈ eqConstrainedMinSet φ h := h₂.1.2 c₂ le_rfl hu
    exact Set.disjoint_left.mp (h₁.2 c₂ h₂.1.1 hgt) hu hu_opt

/-- Primal optimality above an exact penalty parameter: for any $c \ge \bar c$, every minimizer
$u_c \in \mathrm{argmin}\,L(\cdot, c)$ belongs to `eqConstrainedMinSet φ h`. -/
theorem mem_eqConstrainedMinSet_of_isExactPenaltyParam {U Y : Type*} [Zero Y]
    {φ : U → ℝ} {h : U → Y} {σ : Y → ℝ} {cBar c : ℝ} {u_c : U}
    (hexact : IsExactPenaltyParam φ h σ cBar) (hc : cBar ≤ c)
    (hu : u_c ∈ penaltyMinSet φ h σ c) :
    u_c ∈ eqConstrainedMinSet φ h :=
  hexact.2 c hc hu

/-- Zero duality gap above an exact penalty parameter: if $\sigma(0) = 0$, $\bar c$ is an exact
penalty parameter, $c \ge \bar c$, and $u_c \in \mathrm{argmin}\,L(\cdot, c)$, then
$q(c) = \varphi(u_c)$. -/
theorem penaltyDualFun_eq_of_isExactPenaltyParam {U Y : Type*} [Zero Y]
    {φ : U → ℝ} {h : U → Y} {σ : Y → ℝ} {cBar c : ℝ} {u_c : U}
    (hσ0 : σ 0 = 0) (hexact : IsExactPenaltyParam φ h σ cBar) (hc : cBar ≤ c)
    (hu : u_c ∈ penaltyMinSet φ h σ c) :
    penaltyDualFun φ h σ c = φ u_c := by
  have hopt : u_c ∈ eqConstrainedMinSet φ h :=
    mem_eqConstrainedMinSet_of_isExactPenaltyParam hexact hc hu
  rw [penaltyDualFun_eq_of_isMinOn hu, penaltyLagrangian_of_eq_zero hσ0 hopt.1 c]

/-- Dual optimality above an exact penalty parameter: if $\sigma(0) = 0$, $\bar c$ is an exact
penalty parameter, $c \ge \bar c$, and $\mathrm{argmin}\,L(\cdot, c)$ contains $u_c$, then $c$
maximizes `penaltyDualFun` over all nonnegative parameters where the penalty subproblem is bounded
below. -/
theorem isMaxOn_penaltyDualFun_of_isExactPenaltyParam {U Y : Type*} [Zero Y]
    {φ : U → ℝ} {h : U → Y} {σ : Y → ℝ} {cBar c : ℝ} {u_c : U}
    (hσ0 : σ 0 = 0) (hexact : IsExactPenaltyParam φ h σ cBar) (hc : cBar ≤ c)
    (hu : u_c ∈ penaltyMinSet φ h σ c) :
    IsMaxOn (penaltyDualFun φ h σ)
      {c' : ℝ | 0 ≤ c' ∧ BddBelow (Set.range fun u ↦ penaltyLagrangian φ h σ u c')} c := by
  have hopt : u_c ∈ eqConstrainedMinSet φ h :=
    mem_eqConstrainedMinSet_of_isExactPenaltyParam hexact hc hu
  have hqc : penaltyDualFun φ h σ c = φ u_c :=
    penaltyDualFun_eq_of_isExactPenaltyParam hσ0 hexact hc hu
  intro c' hc'
  rw [hqc]
  exact penaltyDualFun_le_of_eq_zero hc'.2 hσ0 hopt.1

/-- Persistence of exact-penalty minimizers and dual value constancy: if $\sigma(0) = 0$,
$\sigma \ge 0$, $\bar c$ is an exact penalty parameter, and $u_{\bar c}$ minimizes
$L(\cdot, \bar c)$, then for every $c \ge \bar c$, $u_{\bar c}$ minimizes $L(\cdot, c)$ and
$q(c) = \varphi(u_{\bar c})$. -/
theorem mem_penaltyMinSet_of_le_of_isExactPenaltyParam {U Y : Type*} [Zero Y]
    {φ : U → ℝ} {h : U → Y} {σ : Y → ℝ} {cBar c : ℝ} {uBar : U}
    (hσ0 : σ 0 = 0) (hσ : ∀ y, 0 ≤ σ y)
    (hexact : IsExactPenaltyParam φ h σ cBar) (hc : cBar ≤ c)
    (huBar : uBar ∈ penaltyMinSet φ h σ cBar) :
    uBar ∈ penaltyMinSet φ h σ c ∧ penaltyDualFun φ h σ c = φ uBar := by
  have hopt : uBar ∈ eqConstrainedMinSet φ h := hexact.2 cBar le_rfl huBar
  have hmem : uBar ∈ penaltyMinSet φ h σ c :=
    mem_penaltyMinSet_of_le_of_mem_eqConstrainedMinSet hσ0 hσ hc huBar hopt
  exact ⟨hmem, penaltyDualFun_eq_of_isExactPenaltyParam hσ0 hexact hc hmem⟩

end ExactPenaltyParams

/-! ### 4. Primal–Dual Penalty (PDP) step rules and Polyak–Newton correspondence -/

section PDPStepRules

/-- Primal–Dual Penalty (PDP) parameter update $c^+ = c + (\alpha + 1)\,s\,\mathrm{resNorm}$. -/
@[expose] def pdpUpdate (c α s resNorm : ℝ) : ℝ := c + (α + 1) * s * resNorm

/-- Definitional formula for `PaperLib.Optimization.pdpUpdate`. -/
theorem pdpUpdate_def (c α s resNorm : ℝ) :
    pdpUpdate c α s resNorm = c + (α + 1) * s * resNorm := rfl

/-- Evaluation formula for `PaperLib.Optimization.pdpUpdate`. -/
@[simp, grind =]
theorem pdpUpdate_apply (c α s resNorm : ℝ) :
    pdpUpdate c α s resNorm = c + (α + 1) * s * resNorm := rfl

/-- Strict penalty-parameter increase under `pdpUpdate` when $\alpha \ge 0$, $s > 0$, and the
residual norm is strictly positive. -/
theorem lt_pdpUpdate {c α s resNorm : ℝ} (hα : 0 ≤ α) (hs : 0 < s) (hr : 0 < resNorm) :
    c < pdpUpdate c α s resNorm := by
  simp only [pdpUpdate_apply]
  have hpos : 0 < (α + 1) * s * resNorm := mul_pos (mul_pos (by linarith) hs) hr
  linarith

/-- Strict dual-value ascent: if $c_1 < c_2$, $u_1 \in \mathrm{argmin}\,L(\cdot, c_1)$,
$u_2 \in \mathrm{argmin}\,L(\cdot, c_2)$, and $\sigma(h(u_2)) > 0$, then $q(c_1) < q(c_2)$. -/
theorem penaltyDualFun_lt_of_infeasible {U Y : Type*}
    {φ : U → ℝ} {h : U → Y} {σ : Y → ℝ} {c₁ c₂ : ℝ} {u₁ u₂ : U}
    (hc : c₁ < c₂) (hu₁ : u₁ ∈ penaltyMinSet φ h σ c₁) (hu₂ : u₂ ∈ penaltyMinSet φ h σ c₂)
    (hσ_pos : 0 < σ (h u₂)) :
    penaltyDualFun φ h σ c₁ < penaltyDualFun φ h σ c₂ := by
  obtain ⟨hl, _⟩ := mul_sigma_le_penaltyDualFun_sub_and_le hu₁ hu₂
  have hpos : 0 < (c₂ - c₁) * σ (h u₂) := mul_pos (sub_pos.mpr hc) hσ_pos
  linarith

/-- Lower endpoint $\eta_k = \min(\eta, r_2)$ of the PDP-1 step-size interval, where $r_2$ denotes
the Euclidean residual norm $\|h(u_k)\|_2$. -/
@[expose] def pdp1Lower (η r2 : ℝ) : ℝ := min η r2

/-- Definitional formula for `PaperLib.Optimization.pdp1Lower`. -/
theorem pdp1Lower_def (η r2 : ℝ) : pdp1Lower η r2 = min η r2 := rfl

/-- Evaluation formula for `PaperLib.Optimization.pdp1Lower`. -/
@[simp, grind =]
theorem pdp1Lower_apply (η r2 : ℝ) : pdp1Lower η r2 = min η r2 := rfl

/-- Upper endpoint $\beta_k = \max(\beta, r_1 + r_2)$ of the PDP-1 step-size interval, where $r_1$
and $r_2$ denote the $\ell_1$ and $\ell_2$ residual norms. -/
@[expose] def pdp1Upper (β r1 r2 : ℝ) : ℝ := max β (r1 + r2)

/-- Definitional formula for `PaperLib.Optimization.pdp1Upper`. -/
theorem pdp1Upper_def (β r1 r2 : ℝ) : pdp1Upper β r1 r2 = max β (r1 + r2) := rfl

/-- Evaluation formula for `PaperLib.Optimization.pdp1Upper`. -/
@[simp, grind =]
theorem pdp1Upper_apply (β r1 r2 : ℝ) : pdp1Upper β r1 r2 = max β (r1 + r2) := rfl

/-- Whenever $\eta < \beta$, the PDP-1 interval satisfies
`pdp1Lower η r2 < pdp1Upper β r1 r2` for all $r_1, r_2 \in \mathbb{R}$. -/
theorem pdp1Lower_lt_pdp1Upper {η β : ℝ} (hηβ : η < β) (r1 r2 : ℝ) :
    pdp1Lower η r2 < pdp1Upper β r1 r2 :=
  (min_le_left η r2).trans_lt (hηβ.trans_le (le_max_left β (r1 + r2)))

/-- Whenever $\eta < \beta$, the closed PDP-1 step-size interval is nonempty. -/
theorem nonempty_Icc_pdp1Lower_pdp1Upper {η β : ℝ} (hηβ : η < β) (r1 r2 : ℝ) :
    (Set.Icc (pdp1Lower η r2) (pdp1Upper β r1 r2)).Nonempty :=
  Set.nonempty_Icc.mpr (pdp1Lower_lt_pdp1Upper hηβ r1 r2).le

/-- Every step size $s$ in the PDP-1 interval is strictly positive when $\eta > 0$ and $r_2 > 0$. -/
theorem pos_of_mem_Icc_pdp1Lower_pdp1Upper {η β r1 r2 s : ℝ}
    (hη : 0 < η) (hr2 : 0 < r2) (hs : s ∈ Set.Icc (pdp1Lower η r2) (pdp1Upper β r1 r2)) :
    0 < s :=
  (lt_min hη hr2).trans_le hs.1

/-- Lower endpoint $\eta_k = \theta / r_1$ of the PDP-2 step-size interval for positive $\ell_1$
residual norm $r_1$. -/
@[expose] def pdp2Lower (θ r1 : ℝ) : ℝ := θ / r1

/-- Definitional formula for `PaperLib.Optimization.pdp2Lower`. -/
theorem pdp2Lower_def (θ r1 : ℝ) : pdp2Lower θ r1 = θ / r1 := rfl

/-- Evaluation formula for `PaperLib.Optimization.pdp2Lower`. -/
@[simp, grind =]
theorem pdp2Lower_apply (θ r1 : ℝ) : pdp2Lower θ r1 = θ / r1 := rfl

/-- Upper endpoint $\beta_k = \beta / r_1$ of the PDP-2 step-size interval for positive $\ell_1$
residual norm $r_1$. -/
@[expose] def pdp2Upper (β r1 : ℝ) : ℝ := β / r1

/-- Definitional formula for `PaperLib.Optimization.pdp2Upper`. -/
theorem pdp2Upper_def (β r1 : ℝ) : pdp2Upper β r1 = β / r1 := rfl

/-- Evaluation formula for `PaperLib.Optimization.pdp2Upper`. -/
@[simp, grind =]
theorem pdp2Upper_apply (β r1 : ℝ) : pdp2Upper β r1 = β / r1 := rfl

/-- When $\theta \le \beta$ and $r_1 > 0$, `pdp2Lower θ r1 ≤ pdp2Upper β r1`. -/
theorem pdp2Lower_le_pdp2Upper {θ β r1 : ℝ} (hθβ : θ ≤ β) (hr1 : 0 < r1) :
    pdp2Lower θ r1 ≤ pdp2Upper β r1 :=
  div_le_div_of_nonneg_right hθβ hr1.le

/-- When $\theta \le \beta$ and $r_1 > 0$, the closed PDP-2 step-size interval is nonempty. -/
theorem nonempty_Icc_pdp2Lower_pdp2Upper {θ β r1 : ℝ} (hθβ : θ ≤ β) (hr1 : 0 < r1) :
    (Set.Icc (pdp2Lower θ r1) (pdp2Upper β r1)).Nonempty :=
  Set.nonempty_Icc.mpr (pdp2Lower_le_pdp2Upper hθβ hr1)

/-- Constant-increment formula for PDP-2: choosing $s = \beta / r_1$ when $r_1 \ne 0$ cancels the
residual norm and updates $c$ to $c + (\alpha + 1)\,\beta$. -/
theorem pdpUpdate_div_self (c α β : ℝ) {r1 : ℝ} (hr1 : r1 ≠ 0) :
    pdpUpdate c α (β / r1) r1 = c + (α + 1) * β := by
  simp only [pdpUpdate_apply]
  rw [mul_assoc, div_mul_cancel₀ β hr1]

/-- Any step size $s \in [\theta / r_1, \beta / r_1]$ with $\alpha \ge 0$ and $r_1 > 0$ advances
`pdpUpdate c α s r1` by at least $(\alpha + 1)\,\theta$. -/
theorem le_pdpUpdate_of_mem_Icc_pdp2Lower_pdp2Upper {c α θ β r1 s : ℝ}
    (hα : 0 ≤ α) (hr1 : 0 < r1) (hs : s ∈ Set.Icc (pdp2Lower θ r1) (pdp2Upper β r1)) :
    c + (α + 1) * θ ≤ pdpUpdate c α s r1 := by
  have hs_le : θ / r1 ≤ s := hs.1
  have hmul : (θ / r1) * r1 ≤ s * r1 := mul_le_mul_of_nonneg_right hs_le hr1.le
  rw [div_mul_cancel₀ θ hr1.ne'] at hmul
  have hα_mul : (α + 1) * θ ≤ (α + 1) * (s * r1) :=
    mul_le_mul_of_nonneg_left hmul (by linarith)
  simp only [pdpUpdate_apply]
  linarith

/-- Non-summable PDP-2 finite-threshold crossing: if $\theta : \mathbb{N} \to \mathbb{R}$ is
nonnegative and non-summable, $\alpha_k \ge 0$, and $c_{k+1} \ge c_k + (\alpha_k + 1)\,\theta_k$
for every $k$, then the sequence $(c_k)$ eventually exceeds every real threshold $B$ (and in
particular reaches or crosses any finite exact penalty parameter in finitely many steps if the
stopping criterion never triggers). -/
theorem exists_ge_of_not_summable_pdp2 {θ α c : ℕ → ℝ}
    (hnsum : ¬ Summable θ) (hθ : ∀ k, 0 ≤ θ k) (hα : ∀ k, 0 ≤ α k)
    (hc : ∀ k, c (k + 1) ≥ c k + (α k + 1) * θ k) (B : ℝ) :
    ∃ k : ℕ, B ≤ c k := by
  have hsum_le : ∀ n : ℕ, c 0 + ∑ k ∈ Finset.range n, θ k ≤ c n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h1 : θ n ≤ (α n + 1) * θ n := by nlinarith [hα n, hθ n]
      linarith [hc n]
  by_contra! hlt
  apply hnsum
  refine summable_of_sum_range_le hθ (c := B - c 0) fun n ↦ ?_
  linarith [hsum_le n, (hlt n).le]

/-- Pure Polyak penalty-parameter update $c^+ = c + (\bar q - q_c) / \sigma$ targeting optimal dual
value $\bar q$ with subproblem residual penalty $\sigma$. -/
@[expose] def polyakPenaltyStep (c qBar qc sigma : ℝ) : ℝ := c + (qBar - qc) / sigma

/-- Definitional formula for `PaperLib.Optimization.polyakPenaltyStep`. -/
theorem polyakPenaltyStep_def (c qBar qc sigma : ℝ) :
    polyakPenaltyStep c qBar qc sigma = c + (qBar - qc) / sigma := rfl

/-- Evaluation formula for `PaperLib.Optimization.polyakPenaltyStep`. -/
@[simp, grind =]
theorem polyakPenaltyStep_apply (c qBar qc sigma : ℝ) :
    polyakPenaltyStep c qBar qc sigma = c + (qBar - qc) / sigma := rfl

/-- Polyak–Newton step identity: whenever $q$ has derivative $\sigma \ne 0$ at $c$ (for instance by
`hasDerivAt_penaltyDualFun_of_isMinOn`), the pure Polyak penalty update coincides with one step of
Newton's root-finding method on $q(c) - \bar q = 0$. -/
theorem polyakPenaltyStep_eq_newton {q : ℝ → ℝ} {c qBar sigma : ℝ}
    (hq : HasDerivAt q sigma c) (hsigma : sigma ≠ 0) :
    polyakPenaltyStep c qBar (q c) sigma = c - (q c - qBar) / deriv q c := by
  have hd : deriv q c = sigma := hq.deriv
  simp only [polyakPenaltyStep_apply, hd]
  field_simp [hsigma]
  ring

/-- Geometric tangent-line root property of the Polyak–Newton penalty update: when
$q'(c) = \sigma \ne 0$, the affine tangent line $c' \mapsto q(c) + q'(c)(c' - c)$ to $q$ at $c$
attains the target optimal dual value $\bar q$ at `polyakPenaltyStep c qBar (q c) sigma`. -/
theorem tangent_polyakPenaltyStep_eq {q : ℝ → ℝ} {c qBar sigma : ℝ}
    (hq : HasDerivAt q sigma c) (hsigma : sigma ≠ 0) :
    q c + deriv q c * (polyakPenaltyStep c qBar (q c) sigma - c) = qBar := by
  rw [hq.deriv, polyakPenaltyStep_apply]
  have hsub : c + (qBar - q c) / sigma - c = (qBar - q c) / sigma := by ring
  rw [hsub, mul_div_cancel₀ _ hsigma]
  ring

/-- Derivative of a concave quadratic dual branch $x \mapsto \bar q - \kappa (\bar c - x)^2$ at $c$
is $2 \kappa (\bar c - c)$. -/
theorem hasDerivAt_sub_mul_sq (qBar κ cBar c : ℝ) :
    HasDerivAt (fun x ↦ qBar - κ * (cBar - x) ^ 2) (2 * κ * (cBar - c)) c := by
  have hsub : HasDerivAt (fun x ↦ cBar - x) (0 - 1) c :=
    (hasDerivAt_const c cBar).sub (hasDerivAt_id' c)
  have hpow : HasDerivAt (fun x ↦ (cBar - x) ^ 2) (2 * (cBar - c) ^ (2 - 1) * (0 - 1)) c :=
    hsub.pow 2
  have hmul :
      HasDerivAt (fun x ↦ κ * (cBar - x) ^ 2) (κ * (2 * (cBar - c) ^ (2 - 1) * (0 - 1))) c :=
    hpow.const_mul κ
  have htot := (hasDerivAt_const c qBar).sub hmul
  convert htot using 1
  ring

/-- Quadratic double-root error halving of the Polyak–Newton penalty step: along a quadratic dual
branch $q(c) = \bar q - \kappa (\bar c - c)^2$ with $\kappa > 0$ and $c < \bar c$ (where
$q'(\bar c) = 0$ violates Newton's simple-root hypothesis), `polyakPenaltyStep` halves the distance
to $\bar c$ at each step, giving exact linear rate $1 / 2$ rather than quadratic convergence. -/
theorem sub_polyakPenaltyStep_quadratic_eq_half {c cBar qBar κ : ℝ}
    (hκ : 0 < κ) (hc : c < cBar) :
    cBar - polyakPenaltyStep c qBar (qBar - κ * (cBar - c) ^ 2) (2 * κ * (cBar - c)) =
      (cBar - c) / 2 := by
  have hκ_ne : κ ≠ 0 := hκ.ne'
  have hsub_ne : cBar - c ≠ 0 := sub_ne_zero.mpr hc.ne'
  simp only [polyakPenaltyStep_apply]
  field_simp [hκ_ne, hsub_ne]
  ring

end PDPStepRules

/-! ### 5. Concrete nontrivial positive and sharpness witnesses -/

section ConcreteWitnesses

/-- On $U = Y = \mathbb{R}$ with $\varphi(u) = \tfrac{1}{2} u^2$, $h(u) = u + 1$, and
$\sigma(y) = |y|$, the unique constrained solution is $u = -1$ and $\bar c = 1$ is the nonnegative
least exact penalty parameter. -/
theorem isLeastExactPenaltyParam_half_sq_add_one_abs :
    IsLeastExactPenaltyParam (fun u : ℝ ↦ (1 / 2) * u ^ 2) (fun u : ℝ ↦ u + 1)
      (fun y : ℝ ↦ |y|) 1 := by
  refine ⟨⟨by norm_num, fun c hc u hu ↦ ?_⟩, fun c _hc0 hclt ↦ ?_⟩
  · have hle :
        penaltyLagrangian (fun v : ℝ ↦ (1 / 2) * v ^ 2) (fun v : ℝ ↦ v + 1)
          (fun y : ℝ ↦ |y|) u c ≤
        penaltyLagrangian (fun v : ℝ ↦ (1 / 2) * v ^ 2) (fun v : ℝ ↦ v + 1)
          (fun y : ℝ ↦ |y|) (-1) c :=
      hu (Set.mem_univ (-1))
    simp only [penaltyLagrangian_apply] at hle
    have habs_self : u + 1 ≤ |u + 1| := le_abs_self (u + 1)
    have hpen_nonneg : 0 ≤ (c - 1) * |u + 1| := mul_nonneg (by linarith) (abs_nonneg (u + 1))
    have hsq_nonneg : 0 ≤ (u + 1) ^ 2 := sq_nonneg (u + 1)
    have hident :
        (1 / 2) * u ^ 2 + c * |u + 1| - ((1 / 2) * (-1 : ℝ) ^ 2 + c * (-1 + 1)) =
          (1 / 2) * (u + 1) ^ 2 + (|u + 1| - (u + 1)) + (c - 1) * |u + 1| := by
      ring
    have hm1_zero : |(-1 : ℝ) + 1| = 0 := by norm_num
    rw [hm1_zero] at hle
    have hsq_le : (u + 1) ^ 2 ≤ 0 := by linarith
    have hu_eq : u + 1 = 0 := sq_eq_zero_iff.mp (le_antisymm hsq_le hsq_nonneg)
    refine ⟨hu_eq, fun v hv ↦ ?_⟩
    have hv0 : v + 1 = 0 := hv
    have hv_eq : v = u := by linarith [hv0, hu_eq]
    change (1 / 2 : ℝ) * u ^ 2 ≤ (1 / 2) * v ^ 2
    rw [hv_eq]
  · rw [Set.disjoint_right]
    intro u hu_opt hu_min
    have hu_eq : u = -1 := by linarith [hu_opt.1]
    have hle :
        penaltyLagrangian (fun v : ℝ ↦ (1 / 2) * v ^ 2) (fun v : ℝ ↦ v + 1)
          (fun y : ℝ ↦ |y|) (-1) c ≤
        penaltyLagrangian (fun v : ℝ ↦ (1 / 2) * v ^ 2) (fun v : ℝ ↦ v + 1)
          (fun y : ℝ ↦ |y|) (-c) c := by
      simpa [hu_eq] using hu_min (Set.mem_univ (-c))
    simp only [penaltyLagrangian_apply] at hle
    have habs_m1 : |(-1 : ℝ) + 1| = 0 := by norm_num
    have habs_mc : |-c + 1| = 1 - c := by
      rw [show -c + 1 = 1 - c by ring, abs_of_pos (by linarith)]
    rw [habs_m1, habs_mc] at hle
    have hpos : 0 < (1 - c) ^ 2 := sq_pos_of_pos (by linarith)
    nlinarith

/-- On $U = Y = \mathbb{R}$ with $\varphi(u) = \tfrac{1}{2} u^2$, $h(u) = u + 1$, and
$\sigma(y) = |y|$, $\bar c = 1$ is also the strictly positive least exact penalty parameter. -/
theorem isPosLeastExactPenaltyParam_half_sq_add_one_abs :
    IsPosLeastExactPenaltyParam (fun u : ℝ ↦ (1 / 2) * u ^ 2) (fun u : ℝ ↦ u + 1)
      (fun y : ℝ ↦ |y|) 1 :=
  (isPosLeastExactPenaltyParam_iff_isLeastExactPenaltyParam_of_pos
    abs_zero abs_nonneg zero_lt_one).mpr isLeastExactPenaltyParam_half_sq_add_one_abs

/-- On $U = Y = \mathbb{R}$ with $\varphi(u) = \tfrac{1}{2} u^2$, $h(u) = u$, and
$\sigma(y) = |y|$, the unconstrained minimizer $u = 0$ is already feasible, so $\bar c = 0$ is the
nonnegative least exact penalty parameter. -/
theorem isLeastExactPenaltyParam_half_sq_id_abs_zero :
    IsLeastExactPenaltyParam (fun u : ℝ ↦ (1 / 2) * u ^ 2) (fun u : ℝ ↦ u)
      (fun y : ℝ ↦ |y|) 0 := by
  refine ⟨⟨le_rfl, fun c hc u hu ↦ ?_⟩, fun c hc0 hclt ↦ ( absurd hclt (not_lt_of_ge hc0) )⟩
  have hle :
      penaltyLagrangian (fun v : ℝ ↦ (1 / 2) * v ^ 2) (fun v : ℝ ↦ v) (fun y : ℝ ↦ |y|) u c ≤
      penaltyLagrangian (fun v : ℝ ↦ (1 / 2) * v ^ 2) (fun v : ℝ ↦ v) (fun y : ℝ ↦ |y|) 0 c :=
    hu (Set.mem_univ 0)
  simp only [penaltyLagrangian_apply, abs_zero, mul_zero, add_zero] at hle
  have hpen_nonneg : 0 ≤ c * |u| := mul_nonneg hc (abs_nonneg u)
  have hsq_nonneg : 0 ≤ u ^ 2 := sq_nonneg u
  have hsq_le : u ^ 2 ≤ 0 := by linarith
  have hu0 : u = 0 := sq_eq_zero_iff.mp (le_antisymm hsq_le hsq_nonneg)
  refine ⟨hu0, fun v hv ↦ ?_⟩
  have hv0 : v = 0 := hv
  simp [hu0, hv0]

/-- Sharpness separating `IsPosLeastExactPenaltyParam` from `IsLeastExactPenaltyParam`: on
$U = Y = \mathbb{R}$ with $\varphi(u) = \tfrac{1}{2} u^2$, $h(u) = u$, and $\sigma(y) = |y|$, no
strictly positive least exact penalty parameter exists because $u = 0$ already solves both the
constrained problem and every penalty subproblem for $c > 0$. -/
theorem not_exists_isPosLeastExactPenaltyParam_half_sq_id_abs :
    ¬ ∃ cBar : ℝ, IsPosLeastExactPenaltyParam
      (fun u : ℝ ↦ (1 / 2) * u ^ 2) (fun u : ℝ ↦ u) (fun y : ℝ ↦ |y|) cBar := by
  rintro ⟨cBar, hcBar⟩
  have hcBar_pos : 0 < cBar := hcBar.1.1
  have hleast :
      IsLeastExactPenaltyParam (fun u : ℝ ↦ (1 / 2) * u ^ 2) (fun u : ℝ ↦ u)
        (fun y : ℝ ↦ |y|) cBar :=
    (isPosLeastExactPenaltyParam_iff_isLeastExactPenaltyParam_of_pos
      abs_zero abs_nonneg hcBar_pos).mp hcBar
  have hne : ∀ c, 0 < c →
      (penaltyMinSet (fun u : ℝ ↦ (1 / 2) * u ^ 2) (fun u : ℝ ↦ u)
        (fun y : ℝ ↦ |y|) c).Nonempty := by
    intro c hc
    refine ⟨0, fun v _ ↦ ?_⟩
    change penaltyLagrangian (fun u : ℝ ↦ (1 / 2) * u ^ 2) (fun u : ℝ ↦ u)
      (fun y : ℝ ↦ |y|) 0 c ≤
      penaltyLagrangian (fun u : ℝ ↦ (1 / 2) * u ^ 2) (fun u : ℝ ↦ u)
      (fun y : ℝ ↦ |y|) v c
    simp only [penaltyLagrangian_apply, abs_zero, mul_zero, add_zero]
    have h1 : 0 ≤ (1 / 2 : ℝ) * v ^ 2 := mul_nonneg (by norm_num) (sq_nonneg v)
    have h2 : 0 ≤ c * |v| := mul_nonneg hc.le (abs_nonneg v)
    linarith
  have heq : cBar = 0 :=
    eq_of_isLeastExactPenaltyParam hne hleast isLeastExactPenaltyParam_half_sq_id_abs_zero
  linarith

/-- Sharpness of strict inequality $c_1 < c_2$ in `sigma_le_sigma_of_isMinOn`: at equal positive
penalty parameters $c_1 = c_2 = 1$, non-unique minimizers $u_1 \ne u_2$ of $L(\cdot, 1)$ can
satisfy $\sigma(h(u_1)) < \sigma(h(u_2))$. -/
theorem exists_isMinOn_penaltyLagrangian_sigma_lt_sigma_of_eq :
    ∃ (φ : ℝ → ℝ) (h : ℝ → ℝ) (σ : ℝ → ℝ) (u₁ u₂ : ℝ),
      σ 0 = 0 ∧ (∀ y, 0 ≤ σ y) ∧
      IsMinOn (fun u ↦ penaltyLagrangian φ h σ u 1) Set.univ u₁ ∧
      IsMinOn (fun u ↦ penaltyLagrangian φ h σ u 1) Set.univ u₂ ∧
      σ (h u₁) < σ (h u₂) := by
  refine ⟨fun u ↦ -min |u| 1, id, abs, 0, 1, abs_zero, abs_nonneg, ?_, ?_, ?_⟩
  · intro u _
    change penaltyLagrangian (fun v ↦ -min |v| 1) id abs 0 1 ≤
      penaltyLagrangian (fun v ↦ -min |v| 1) id abs u 1
    simp only [penaltyLagrangian_apply, id_eq, abs_zero, min_eq_left (zero_le_one' ℝ),
      neg_zero, mul_zero, add_zero, one_mul]
    linarith [min_le_left |u| 1]
  · intro u _
    change penaltyLagrangian (fun v ↦ -min |v| 1) id abs 1 1 ≤
      penaltyLagrangian (fun v ↦ -min |v| 1) id abs u 1
    simp only [penaltyLagrangian_apply, id_eq, abs_one, min_self, one_mul]
    linarith [min_le_left |u| 1]
  · simp

end ConcreteWitnesses

end PaperLib.Optimization
