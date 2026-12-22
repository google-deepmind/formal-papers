module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Dinkelbach's Parametric Fractional Programming Theory

This module develops **Dinkelbach's parametric fractional programming theory** (Dinkelbach, 1967)
for nonlinear fractional minimization problems of the form
$$\inf_{x \in K} \frac{f(x)}{g(x)}$$
over an arbitrary feasible set $K \subseteq X$ (and, for attainment, regularity, root optimality,
and global convergence, on an arbitrary topological space $X$ with nonempty compact $K$, continuous
$f, g$ on $K$, and strictly positive denominator $g > 0$ on $K$):

1. **Parametric objective and master value function**:
   - `Optimization.dinkelbachObj`: the auxiliary parametric objective
     $F_r(x) = f(x) - r g(x)$, together with affine-combination, parameter-difference, and
     pointwise sign/ratio equivalences under $g(x) > 0$.
   - `Optimization.dinkelbachVal`: the parametric master value function
     $F(r) = \inf_{x \in K} (f(x) - r g(x))$, together with `BddBelow`, `IsMinOn`, and general
     concavity, antitonicity, difference-bound, Lipschitz, and continuity APIs.
2. **Compactness, attainment, concavity, difference bounds, and Lipschitz continuity**:
   - `Optimization.exists_isMinOn_dinkelbachObj`, `Optimization.exists_isLeast_dinkelbachObj`,
     `Optimization.isLeast_dinkelbachVal`, `Optimization.bddBelow_image_dinkelbachObj`,
     `Optimization.exists_isMinOn_div_of_isCompact`, and
     `Optimization.exists_isLeast_div_of_isCompact`.
   - `Optimization.concaveOn_dinkelbachVal`, two-sided difference bounds
     `Optimization.dinkelbachVal_sub_bounds`
     ($(r_2 - r_1) \inf_K g \le F(r_1) - F(r_2) \le (r_2 - r_1) \sup_K g$ for $r_1 \le r_2$),
     `Optimization.strictAnti_dinkelbachVal`, `Optimization.lipschitzWith_dinkelbachVal`,
     `Optimization.lipschitzWith_abs_dinkelbachVal`, and `Optimization.continuous_dinkelbachVal`.
3. **Dinkelbach's Optimality Theorem (Root Characterization)**:
   - Four-way sign characterizations `Optimization.dinkelbachVal_nonneg_iff`,
     `Optimization.dinkelbachVal_nonpos_iff`, `Optimization.dinkelbachVal_neg_iff`, and
     `Optimization.dinkelbachVal_pos_iff`.
   - Main root equivalence `Optimization.dinkelbachVal_eq_zero_iff_isLeast`
     ($F(r) = 0 \iff \mathrm{IsLeast}\; ((x \mapsto f(x)/g(x)) '' K)\; r$), uniqueness of the root
     `Optimization.existsUnique_dinkelbachVal_eq_zero`, and primal minimizer recovery
     `Optimization.isMinOn_div_iff_isMinOn_dinkelbachObj` and
     `Optimization.isMinOn_div_of_dinkelbachVal_eq_zero`.
4. **Dinkelbach's Two-Step Iterative Method and Global Convergence**:
   - `Optimization.IsDinkelbachSeq` and positive-scaling invariance
     `Optimization.isDinkelbachSeq_of_isMinOn_smul`.
   - Exact step identity `Optimization.IsDinkelbachSeq.dinkelbachVal_eq_mul_sub`
     ($F(r_k) = g(x_{k+1})(r_{k+1} - r_k)$), one-step quotient contraction
     `Optimization.IsDinkelbachSeq.iter_sub_le_mul_one_sub_div`, strict decrease characterization
     `Optimization.IsDinkelbachSeq.iter_succ_lt_iff_dinkelbachVal_neg`, monotonicity
     `Optimization.IsDinkelbachSeq.iter_succ_le` and `Optimization.IsDinkelbachSeq.antitone` under
     initial overestimation `∃ y ∈ K, f y / g y ≤ r 0` (including feasible-point and ambient-set
     infimum initializers), and unconditional global convergence
     `Optimization.exists_isLeast_and_tendsto_of_isDinkelbachSeq`.
5. **Non-vacuity and hypothesis-sharpness witnesses**:
   - Concrete two-dimensional fractional program and active `IsDinkelbachSeq` trajectory on
     `Fin 2 → ℝ` (`Optimization.exists_not_isDinkelbachSeq_fin2` and a private witness).
   - Sharpness counterexamples showing failure when $K$ is non-compact
     (`Optimization.exists_noncompact_dinkelbach_counterexample`) or when $g$ is permitted to
     vanish at a point of $K$ (`Optimization.exists_zero_denom_dinkelbach_counterexample`).

## Main declarations

- **Core definitions**: `Optimization.dinkelbachObj`, `Optimization.dinkelbachVal`,
  `Optimization.IsDinkelbachSeq`.
- **Attainment and value-function regularity**:
  `Optimization.dinkelbachVal_le_of_le`, `Optimization.antitone_dinkelbachVal_of_bddBelow`,
  `Optimization.mul_le_dinkelbachVal_sub_of_bddBelow`,
  `Optimization.dinkelbachVal_sub_le_mul_of_bddBelow`,
  `Optimization.dinkelbachVal_sub_bounds_of_bddBelow`,
  `Optimization.lipschitzWith_abs_dinkelbachVal_of_bddBelow`,
  `Optimization.continuous_dinkelbachVal_of_bddBelow`, `Optimization.dinkelbachStep_sub_mul_le`,
  `Optimization.bddBelow_image_dinkelbachObj`, `Optimization.exists_isMinOn_dinkelbachObj`,
  `Optimization.exists_isLeast_dinkelbachObj`, `Optimization.isLeast_dinkelbachVal`,
  `Optimization.exists_isMinOn_div_of_isCompact`, `Optimization.exists_isLeast_div_of_isCompact`,
  `Optimization.concaveOn_dinkelbachVal`, `Optimization.mul_sInf_le_dinkelbachVal_sub`,
  `Optimization.dinkelbachVal_sub_le_mul_sSup`, `Optimization.dinkelbachVal_sub_bounds`,
  `Optimization.strictAnti_dinkelbachVal`, `Optimization.lipschitzWith_dinkelbachVal`,
  `Optimization.lipschitzWith_abs_dinkelbachVal`, `Optimization.continuous_dinkelbachVal`.
- **Dinkelbach root characterization**: `Optimization.dinkelbachVal_nonneg_iff`,
  `Optimization.dinkelbachVal_nonpos_iff`, `Optimization.dinkelbachVal_neg_iff`,
  `Optimization.dinkelbachVal_pos_iff`, `Optimization.dinkelbachVal_eq_zero_iff_isLeast`,
  `Optimization.existsUnique_dinkelbachVal_eq_zero`,
  `Optimization.isMinOn_div_iff_isMinOn_dinkelbachObj`,
  `Optimization.isMinOn_div_of_dinkelbachVal_eq_zero`.
- **Two-step iteration and global convergence**:
  `Optimization.isDinkelbachSeq_of_isMinOn_smul`,
  `Optimization.IsDinkelbachSeq.dinkelbachVal_eq_mul_sub`,
  `Optimization.IsDinkelbachSeq.iter_succ_lt_iff_dinkelbachVal_neg`,
  `Optimization.IsDinkelbachSeq.iter_succ_eq_iff_dinkelbachVal_eq_zero`,
  `Optimization.IsDinkelbachSeq.iter_sub_le_mul_one_sub_div`,
  `Optimization.IsDinkelbachSeq.iter_succ_le`, `Optimization.IsDinkelbachSeq.antitone`,
  `Optimization.IsDinkelbachSeq.le_iter_of_forall_le`,
  `Optimization.IsDinkelbachSeq.le_iter_of_isLeast`,
  `Optimization.exists_div_le_of_sInf_le`, `Optimization.exists_div_le_of_ambient_sInf_eq`,
  `Optimization.exists_isLeast_and_tendsto_of_isDinkelbachSeq`,
  `Optimization.antitone_and_tendsto_of_isDinkelbachSeq`.
- **Witnesses and sharpness counterexamples**: `Optimization.exists_not_isDinkelbachSeq_fin2`,
  `Optimization.exists_noncompact_dinkelbach_counterexample`,
  `Optimization.exists_zero_denom_dinkelbach_counterexample`.

## References

* Sihong Shao, Chuan Yang, Xinyang Ye, *Conductance Estimation in Digraphs: Submodular
  Transformation, Lovász Extension and Dinkelbach Iteration*, arXiv:2506.23131 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace Optimization

/-! ### 1. Parametric Objective and Master Value Function -/

section ParametricDefs

variable {X : Type*}

/-- Dinkelbach's parametric auxiliary objective $F_r(x) = f(x) - r g(x)$ associated with a
numerator $f : X \to \mathbb{R}$, denominator $g : X \to \mathbb{R}$, and trial ratio parameter
$r \in \mathbb{R}$. -/
@[expose] def dinkelbachObj (f g : X → ℝ) (r : ℝ) (x : X) : ℝ := f x - r * g x

theorem dinkelbachObj_def (f g : X → ℝ) (r : ℝ) :
    dinkelbachObj f g r = fun x ↦ f x - r * g x := by rfl

@[simp, grind =] theorem dinkelbachObj_apply (f g : X → ℝ) (r : ℝ) (x : X) :
    dinkelbachObj f g r x = f x - r * g x := by rfl

/-- Parameter-difference identity $F_{r_1}(x) - F_{r_2}(x) = (r_2 - r_1) g(x)$. -/
theorem dinkelbachObj_sub_dinkelbachObj (f g : X → ℝ) (r₁ r₂ : ℝ) (x : X) :
    dinkelbachObj f g r₁ x - dinkelbachObj f g r₂ x = (r₂ - r₁) * g x := by
  simp only [dinkelbachObj_apply]; ring

/-- Affine linearity of `Optimization.dinkelbachObj` in the parameter $r$ whenever $a + b = 1$. -/
theorem dinkelbachObj_affine_comb (f g : X → ℝ) {a b : ℝ} (hab : a + b = 1) (r₁ r₂ : ℝ) (x : X) :
    dinkelbachObj f g (a * r₁ + b * r₂) x =
      a * dinkelbachObj f g r₁ x + b * dinkelbachObj f g r₂ x := by
  simp only [dinkelbachObj_apply]
  calc f x - (a * r₁ + b * r₂) * g x
      = (a + b) * f x - (a * r₁ + b * r₂) * g x := by rw [hab, one_mul]
    _ = a * (f x - r₁ * g x) + b * (f x - r₂ * g x) := by ring

/-- Factoring $F_r(x) = g(x)(f(x)/g(x) - r)$ whenever $g(x) \neq 0$. -/
theorem dinkelbachObj_eq_mul_div_sub (f : X → ℝ) {g : X → ℝ} (r : ℝ) {x : X} (hg : g x ≠ 0) :
    dinkelbachObj f g r x = g x * (f x / g x - r) := by
  rw [dinkelbachObj_apply, mul_sub, mul_div_cancel₀ _ hg, mul_comm]

/-- Evaluating `Optimization.dinkelbachObj` at $r = f(x)/g(x)$ yields $0$ when $g(x) \neq 0$. -/
theorem dinkelbachObj_div_self (f : X → ℝ) {g : X → ℝ} {x : X} (hg : g x ≠ 0) :
    dinkelbachObj f g (f x / g x) x = 0 := by
  rw [dinkelbachObj_eq_mul_div_sub f (f x / g x) hg, sub_self, mul_zero]

/-- Pointwise nonnegativity bridge $0 \le F_r(x) \iff r \le f(x)/g(x)$ under $0 < g(x)$. -/
theorem dinkelbachObj_nonneg_iff {f g : X → ℝ} {r : ℝ} {x : X} (hg : 0 < g x) :
    0 ≤ dinkelbachObj f g r x ↔ r ≤ f x / g x := by
  rw [dinkelbachObj_apply, sub_nonneg, le_div_iff₀ hg]

/-- Pointwise nonpositivity bridge $F_r(x) \le 0 \iff f(x)/g(x) \le r$ under $0 < g(x)$. -/
theorem dinkelbachObj_nonpos_iff {f g : X → ℝ} {r : ℝ} {x : X} (hg : 0 < g x) :
    dinkelbachObj f g r x ≤ 0 ↔ f x / g x ≤ r := by
  rw [dinkelbachObj_apply, sub_nonpos, div_le_iff₀ hg]

/-- Pointwise positivity bridge $0 < F_r(x) \iff r < f(x)/g(x)$ under $0 < g(x)$. -/
theorem dinkelbachObj_pos_iff {f g : X → ℝ} {r : ℝ} {x : X} (hg : 0 < g x) :
    0 < dinkelbachObj f g r x ↔ r < f x / g x := by
  rw [dinkelbachObj_apply, sub_pos, lt_div_iff₀ hg]

/-- Pointwise negativity bridge $F_r(x) < 0 \iff f(x)/g(x) < r$ under $0 < g(x)$. -/
theorem dinkelbachObj_neg_iff {f g : X → ℝ} {r : ℝ} {x : X} (hg : 0 < g x) :
    dinkelbachObj f g r x < 0 ↔ f x / g x < r := by
  rw [dinkelbachObj_apply, sub_neg, div_lt_iff₀ hg]

/-- Pointwise root bridge $F_r(x) = 0 \iff f(x)/g(x) = r$ under $0 < g(x)$. -/
theorem dinkelbachObj_eq_zero_iff {f g : X → ℝ} {r : ℝ} {x : X} (hg : 0 < g x) :
    dinkelbachObj f g r x = 0 ↔ f x / g x = r := by
  rw [dinkelbachObj_apply, sub_eq_zero, div_eq_iff hg.ne']

/-- A point $x^\star \in K$ globally minimizes $x \mapsto f(x)/g(x)$ on $K$ (when $g > 0$ on $K$)
if and only if $x^\star$ globally minimizes `dinkelbachObj f g (f x^\star / g x^\star)` on $K$. -/
theorem isMinOn_div_iff_isMinOn_dinkelbachObj {f g : X → ℝ} {K : Set X}
    (hgpos : ∀ x ∈ K, 0 < g x) {xStar : X} (hxStar : xStar ∈ K) :
    IsMinOn (fun x ↦ f x / g x) K xStar ↔
      IsMinOn (dinkelbachObj f g (f xStar / g xStar)) K xStar := by
  have hzero : dinkelbachObj f g (f xStar / g xStar) xStar = 0 :=
    dinkelbachObj_div_self f (hgpos xStar hxStar).ne'
  rw [isMinOn_iff, isMinOn_iff]
  refine ⟨fun hmin x hx ↦ ?_, fun hmin x hx ↦ ?_⟩
  · rw [hzero, dinkelbachObj_nonneg_iff (hgpos x hx)]; exact hmin x hx
  · rw [← dinkelbachObj_nonneg_iff (hgpos x hx), ← hzero]; exact hmin x hx

/-- Dinkelbach's parametric master value function
$F(r) = \inf_{x \in K} (f(x) - r g(x))$ over a feasible set $K \subseteq X$. -/
@[expose] noncomputable def dinkelbachVal (f g : X → ℝ) (K : Set X) (r : ℝ) : ℝ :=
  sInf (dinkelbachObj f g r '' K)

theorem dinkelbachVal_def (f g : X → ℝ) (K : Set X) (r : ℝ) :
    dinkelbachVal f g K r = sInf (dinkelbachObj f g r '' K) := by rfl

@[simp, grind =] theorem dinkelbachVal_empty (f g : X → ℝ) (r : ℝ) :
    dinkelbachVal f g (∅ : Set X) r = 0 := by simp [dinkelbachVal_def]

@[simp, grind =] theorem dinkelbachVal_singleton (f g : X → ℝ) (x : X) (r : ℝ) :
    dinkelbachVal f g {x} r = f x - r * g x := by simp [dinkelbachVal_def]

/-- Lower-bound evaluation of `Optimization.dinkelbachVal` at a feasible point $x \in K$ when the
parametric image is bounded below. -/
theorem dinkelbachVal_le_of_mem {f g : X → ℝ} {K : Set X} {r : ℝ}
    (hbdd : BddBelow (dinkelbachObj f g r '' K)) {x : X} (hx : x ∈ K) :
    dinkelbachVal f g K r ≤ dinkelbachObj f g r x := csInf_le hbdd ⟨x, hx, rfl⟩

/-- Greatest-lower-bound characterization $c \le F(r) \iff \forall x \in K,\; c \le F_r(x)$ under
nonemptiness and boundedness below. -/
theorem le_dinkelbachVal_iff {f g : X → ℝ} {K : Set X} {r c : ℝ}
    (hKne : K.Nonempty) (hbdd : BddBelow (dinkelbachObj f g r '' K)) :
    c ≤ dinkelbachVal f g K r ↔ ∀ x ∈ K, c ≤ dinkelbachObj f g r x := by
  rw [dinkelbachVal_def, le_csInf_iff hbdd (hKne.image _)]
  simp

/-- Strict-upper-bound characterization $F(r) < c \iff \exists x \in K,\; F_r(x) < c$ under
nonemptiness and boundedness below. -/
theorem dinkelbachVal_lt_iff {f g : X → ℝ} {K : Set X} {r c : ℝ}
    (hKne : K.Nonempty) (hbdd : BddBelow (dinkelbachObj f g r '' K)) :
    dinkelbachVal f g K r < c ↔ ∃ x ∈ K, dinkelbachObj f g r x < c := by
  rw [dinkelbachVal_def, csInf_lt_iff hbdd (hKne.image _)]
  simp

/-- If $x^\star \in K$ globally minimizes `dinkelbachObj f g r` on $K$, then
`dinkelbachVal f g K r = dinkelbachObj f g r xStar`. -/
theorem IsMinOn.dinkelbachVal_eq {f g : X → ℝ} {K : Set X} {r : ℝ} {xStar : X}
    (hxK : xStar ∈ K) (hmin : IsMinOn (dinkelbachObj f g r) K xStar) :
    dinkelbachVal f g K r = dinkelbachObj f g r xStar := by
  rw [dinkelbachVal_def]
  exact le_antisymm (csInf_le hmin.bddBelow ⟨xStar, hxK, rfl⟩)
    (le_csInf ⟨dinkelbachObj f g r xStar, xStar, hxK, rfl⟩
      (by rintro _ ⟨y, hy, rfl⟩; exact hmin hy))

/-- When the parametric image is bounded below, a point $x^\star \in K$ minimizes
`dinkelbachObj f g r` on $K$ if and only if it attains `dinkelbachVal f g K r`. -/
theorem isMinOn_dinkelbachObj_iff_dinkelbachVal_eq {f g : X → ℝ} {K : Set X} {r : ℝ}
    {xStar : X} (hxK : xStar ∈ K) (hbdd : BddBelow (dinkelbachObj f g r '' K)) :
    IsMinOn (dinkelbachObj f g r) K xStar ↔
      dinkelbachObj f g r xStar = dinkelbachVal f g K r := by
  refine ⟨fun hmin ↦ (IsMinOn.dinkelbachVal_eq hxK hmin).symm, fun heq x hx ↦ ?_⟩
  rw [heq]
  exact dinkelbachVal_le_of_mem hbdd hx

/-- Order-theoretic concavity of `Optimization.dinkelbachVal` on $\mathbb{R}$ whenever $K$ is
nonempty and each parametric image is bounded below. -/
theorem concaveOn_dinkelbachVal_of_bddBelow {f g : X → ℝ} {K : Set X}
    (hKne : K.Nonempty) (hbdd : ∀ r, BddBelow (dinkelbachObj f g r '' K)) :
    ConcaveOn ℝ Set.univ (dinkelbachVal f g K) := by
  refine ⟨convex_univ, fun r₁ _ r₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [le_dinkelbachVal_iff hKne (hbdd (a * r₁ + b * r₂))]
  intro x hx
  rw [dinkelbachObj_affine_comb f g hab r₁ r₂ x]
  exact add_le_add (mul_le_mul_of_nonneg_left (dinkelbachVal_le_of_mem (hbdd r₁) hx) ha)
    (mul_le_mul_of_nonneg_left (dinkelbachVal_le_of_mem (hbdd r₂) hx) hb)

/-- Pointwise antitonicity of `Optimization.dinkelbachVal` when $K$ is nonempty, $g \ge 0$ on $K$,
and the parametric image at $r_2$ is bounded below. -/
theorem dinkelbachVal_le_of_le {f g : X → ℝ} {K : Set X} {r₁ r₂ : ℝ}
    (hKne : K.Nonempty) (hg : ∀ x ∈ K, 0 ≤ g x)
    (hbdd₂ : BddBelow (dinkelbachObj f g r₂ '' K)) (hr : r₁ ≤ r₂) :
    dinkelbachVal f g K r₂ ≤ dinkelbachVal f g K r₁ := by
  rw [le_dinkelbachVal_iff hKne]
  · intro x hx
    exact (dinkelbachVal_le_of_mem hbdd₂ hx).trans
      (sub_le_sub_left (mul_le_mul_of_nonneg_right hr (hg x hx)) _)
  · obtain ⟨c, hc⟩ := hbdd₂
    refine ⟨c, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (hc ⟨x, hx, rfl⟩).trans (sub_le_sub_left (mul_le_mul_of_nonneg_right hr (hg x hx)) _)

/-- Antitonicity of `Optimization.dinkelbachVal` on $\mathbb{R}$ when $K$ is nonempty, $g \ge 0$ on
$K$, and every parametric image is bounded below. -/
theorem antitone_dinkelbachVal_of_bddBelow {f g : X → ℝ} {K : Set X}
    (hKne : K.Nonempty) (hg : ∀ x ∈ K, 0 ≤ g x)
    (hbdd : ∀ r, BddBelow (dinkelbachObj f g r '' K)) :
    Antitone (dinkelbachVal f g K) :=
  fun _ r₂ hr ↦ dinkelbachVal_le_of_le hKne hg (hbdd r₂) hr

/-- General lower difference bound $(r_2 - r_1) m \le F(r_1) - F(r_2)$ for $r_1 \le r_2$ when
$m \le g(x)$ on nonempty $K$ and the parametric images are bounded below. -/
theorem mul_le_dinkelbachVal_sub_of_bddBelow {f g : X → ℝ} {K : Set X} {m r₁ r₂ : ℝ}
    (hKne : K.Nonempty) (hm : ∀ x ∈ K, m ≤ g x)
    (hbdd₁ : BddBelow (dinkelbachObj f g r₁ '' K))
    (hbdd₂ : BddBelow (dinkelbachObj f g r₂ '' K)) (hr : r₁ ≤ r₂) :
    (r₂ - r₁) * m ≤ dinkelbachVal f g K r₁ - dinkelbachVal f g K r₂ := by
  have hle : dinkelbachVal f g K r₂ + (r₂ - r₁) * m ≤ dinkelbachVal f g K r₁ := by
    rw [le_dinkelbachVal_iff hKne hbdd₁]
    intro x hx
    have h1 := dinkelbachVal_le_of_mem hbdd₂ hx
    have h2 : (r₂ - r₁) * m ≤ (r₂ - r₁) * g x :=
      mul_le_mul_of_nonneg_left (hm x hx) (sub_nonneg.mpr hr)
    linarith [dinkelbachObj_sub_dinkelbachObj f g r₁ r₂ x]
  linarith

/-- General upper difference bound $F(r_1) - F(r_2) \le (r_2 - r_1) M$ for $r_1 \le r_2$ when
$g(x) \le M$ on nonempty $K$ and the parametric images are bounded below. -/
theorem dinkelbachVal_sub_le_mul_of_bddBelow {f g : X → ℝ} {K : Set X} {M r₁ r₂ : ℝ}
    (hKne : K.Nonempty) (hM : ∀ x ∈ K, g x ≤ M)
    (hbdd₁ : BddBelow (dinkelbachObj f g r₁ '' K))
    (hbdd₂ : BddBelow (dinkelbachObj f g r₂ '' K)) (hr : r₁ ≤ r₂) :
    dinkelbachVal f g K r₁ - dinkelbachVal f g K r₂ ≤ (r₂ - r₁) * M := by
  have hle : dinkelbachVal f g K r₁ - (r₂ - r₁) * M ≤ dinkelbachVal f g K r₂ := by
    rw [le_dinkelbachVal_iff hKne hbdd₂]
    intro x hx
    have h1 := dinkelbachVal_le_of_mem hbdd₁ hx
    have h2 : (r₂ - r₁) * g x ≤ (r₂ - r₁) * M :=
      mul_le_mul_of_nonneg_left (hM x hx) (sub_nonneg.mpr hr)
    linarith [dinkelbachObj_sub_dinkelbachObj f g r₁ r₂ x]
  linarith

/-- General two-sided difference bounds
$(r_2 - r_1) m \le F(r_1) - F(r_2) \le (r_2 - r_1) M$ for $r_1 \le r_2$ when $m \le g(x) \le M$ on
nonempty $K$ and the parametric images are bounded below. -/
theorem dinkelbachVal_sub_bounds_of_bddBelow {f g : X → ℝ} {K : Set X} {m M r₁ r₂ : ℝ}
    (hKne : K.Nonempty) (hm : ∀ x ∈ K, m ≤ g x) (hM : ∀ x ∈ K, g x ≤ M)
    (hbdd₁ : BddBelow (dinkelbachObj f g r₁ '' K))
    (hbdd₂ : BddBelow (dinkelbachObj f g r₂ '' K)) (hr : r₁ ≤ r₂) :
    (r₂ - r₁) * m ≤ dinkelbachVal f g K r₁ - dinkelbachVal f g K r₂ ∧
      dinkelbachVal f g K r₁ - dinkelbachVal f g K r₂ ≤ (r₂ - r₁) * M :=
  ⟨mul_le_dinkelbachVal_sub_of_bddBelow hKne hm hbdd₁ hbdd₂ hr,
    dinkelbachVal_sub_le_mul_of_bddBelow hKne hM hbdd₁ hbdd₂ hr⟩

/-- General global Lipschitz continuity of `Optimization.dinkelbachVal` with constant $M$ when
$|g(x)| \le M$ on nonempty $K$ and every parametric image is bounded below. -/
theorem lipschitzWith_abs_dinkelbachVal_of_bddBelow {f g : X → ℝ} {K : Set X} {M : ℝ}
    (hKne : K.Nonempty) (hM : ∀ x ∈ K, |g x| ≤ M)
    (hbdd : ∀ r, BddBelow (dinkelbachObj f g r '' K)) :
    LipschitzWith (Real.toNNReal M) (dinkelbachVal f g K) := by
  refine LipschitzWith.of_le_add_mul' M fun r₁ r₂ ↦ ?_
  have hle : dinkelbachVal f g K r₁ - M * dist r₁ r₂ ≤ dinkelbachVal f g K r₂ := by
    rw [le_dinkelbachVal_iff hKne (hbdd r₂)]
    intro x hx
    have h1 := dinkelbachVal_le_of_mem (hbdd r₁) hx
    have h2 : (r₂ - r₁) * g x ≤ M * dist r₁ r₂ := by
      calc (r₂ - r₁) * g x ≤ |(r₂ - r₁) * g x| := le_abs_self _
        _ = |g x| * |r₁ - r₂| := by rw [abs_mul, abs_sub_comm, mul_comm]
        _ ≤ M * dist r₁ r₂ := by
            rw [Real.dist_eq]
            exact mul_le_mul_of_nonneg_right (hM x hx) (abs_nonneg _)
    linarith [dinkelbachObj_sub_dinkelbachObj f g r₁ r₂ x]
  linarith

/-- Continuity of `Optimization.dinkelbachVal` on $\mathbb{R}$ whenever $K$ is nonempty and every
parametric image is bounded below (via concavity on $\mathbb{R}$). -/
theorem continuous_dinkelbachVal_of_bddBelow {f g : X → ℝ} {K : Set X}
    (hKne : K.Nonempty) (hbdd : ∀ r, BddBelow (dinkelbachObj f g r '' K)) :
    Continuous (dinkelbachVal f g K) :=
  continuousOn_univ.mp ((concaveOn_dinkelbachVal_of_bddBelow hKne hbdd).continuousOn isOpen_univ)

/-- One-step quotient error bound for any minimizer $x_1 \in K$ of `dinkelbachObj f g r` on $K$:
$(f(x_1)/g(x_1) - f(x^\star)/g(x^\star)) g(x_1) \le
(r - f(x^\star)/g(x^\star)) (g(x_1) - g(x^\star))$. -/
theorem dinkelbachStep_sub_mul_le {f g : X → ℝ} {K : Set X} {r : ℝ} {xStar x₁ : X}
    (hxStar : xStar ∈ K) (hg₁ : g x₁ ≠ 0) (hgStar : g xStar ≠ 0)
    (hmin : IsMinOn (dinkelbachObj f g r) K x₁) :
    (f x₁ / g x₁ - f xStar / g xStar) * g x₁ ≤
      (r - f xStar / g xStar) * (g x₁ - g xStar) := by
  have hle : dinkelbachObj f g r x₁ ≤ dinkelbachObj f g r xStar := hmin hxStar
  rw [dinkelbachObj_eq_mul_div_sub f r hg₁, dinkelbachObj_eq_mul_div_sub f r hgStar] at hle
  linarith

/-- Primal minimizer recovery at a Dinkelbach root: if `dinkelbachVal f g K rStar = 0` and
$x^\star \in K$ minimizes `dinkelbachObj f g rStar` on $K$ (with $g > 0$ on $K$), then
$f(x^\star)/g(x^\star) = r^\star$ and $x^\star$ globally minimizes $x \mapsto f(x)/g(x)$ on $K$. -/
theorem isMinOn_div_of_dinkelbachVal_eq_zero {f g : X → ℝ} {K : Set X}
    (hgpos : ∀ x ∈ K, 0 < g x) {rStar : ℝ} (hroot : dinkelbachVal f g K rStar = 0)
    {xStar : X} (hxStar : xStar ∈ K) (hmin : IsMinOn (dinkelbachObj f g rStar) K xStar) :
    f xStar / g xStar = rStar ∧ IsMinOn (fun x ↦ f x / g x) K xStar := by
  have hobj_zero : dinkelbachObj f g rStar xStar = 0 := by
    rw [← IsMinOn.dinkelbachVal_eq hxStar hmin, hroot]
  have hratio : f xStar / g xStar = rStar :=
    (dinkelbachObj_eq_zero_iff (hgpos xStar hxStar)).mp hobj_zero
  refine ⟨hratio, (isMinOn_div_iff_isMinOn_dinkelbachObj hgpos hxStar).mpr ?_⟩
  rwa [hratio]

end ParametricDefs

/-! ### 2. Compactness, Attainment, Monotonicity, Difference Bounds, and Continuity -/

section CompactRegularity

variable {X : Type*} [TopologicalSpace X]

/-- Continuity of `Optimization.dinkelbachObj` on $K$ when $f$ and $g$ are continuous on $K$. -/
theorem continuousOn_dinkelbachObj {f g : X → ℝ} {K : Set X}
    (hf : ContinuousOn f K) (hg : ContinuousOn g K) (r : ℝ) :
    ContinuousOn (dinkelbachObj f g r) K :=
  hf.sub (continuousOn_const.mul hg)

/-- On a compact set $K$, the image of $K$ under `Optimization.dinkelbachObj` is bounded below
whenever $f$ and $g$ are continuous on $K$. -/
theorem bddBelow_image_dinkelbachObj {f g : X → ℝ} {K : Set X}
    (hKc : IsCompact K) (hf : ContinuousOn f K) (hg : ContinuousOn g K) (r : ℝ) :
    BddBelow (dinkelbachObj f g r '' K) :=
  (hKc.image_of_continuousOn (continuousOn_dinkelbachObj hf hg r)).bddBelow

/-- On a nonempty compact set $K$ with continuous $f, g$, `dinkelbachObj f g r` attains its global
minimum on $K$. -/
theorem exists_isMinOn_dinkelbachObj {f g : X → ℝ} {K : Set X}
    (hKne : K.Nonempty) (hKc : IsCompact K) (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (r : ℝ) :
    ∃ xStar ∈ K, IsMinOn (dinkelbachObj f g r) K xStar :=
  hKc.exists_isMinOn hKne (continuousOn_dinkelbachObj hf hg r)

/-- On a nonempty compact set $K$ with continuous $f, g$, `dinkelbachVal f g K r` is the least
element of `dinkelbachObj f g r '' K`. -/
theorem isLeast_dinkelbachVal {f g : X → ℝ} {K : Set X}
    (hKne : K.Nonempty) (hKc : IsCompact K) (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (r : ℝ) :
    IsLeast (dinkelbachObj f g r '' K) (dinkelbachVal f g K r) := by
  obtain ⟨xStar, hxK, hmin⟩ := exists_isMinOn_dinkelbachObj hKne hKc hf hg r
  rw [IsMinOn.dinkelbachVal_eq hxK hmin]
  exact ⟨⟨xStar, hxK, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩

/-- On a nonempty compact set $K$ with continuous $f, g$, the parametric objective image
`dinkelbachObj f g r '' K` admits a least element. -/
theorem exists_isLeast_dinkelbachObj {f g : X → ℝ} {K : Set X}
    (hKne : K.Nonempty) (hKc : IsCompact K) (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (r : ℝ) :
    ∃ v, IsLeast (dinkelbachObj f g r '' K) v :=
  ⟨dinkelbachVal f g K r, isLeast_dinkelbachVal hKne hKc hf hg r⟩

/-- Attainment of the fractional objective $x \mapsto f(x)/g(x)$ on a nonempty compact set $K$ when
$f, g$ are continuous on $K$ and $g > 0$ on $K$. -/
theorem exists_isMinOn_div_of_isCompact {f g : X → ℝ} {K : Set X}
    (hKne : K.Nonempty) (hKc : IsCompact K) (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (hgpos : ∀ x ∈ K, 0 < g x) :
    ∃ xStar ∈ K, IsMinOn (fun x ↦ f x / g x) K xStar :=
  hKc.exists_isMinOn hKne (hf.div hg fun x hx ↦ (hgpos x hx).ne')

/-- Existence of a least element for the fractional objective image
`(fun x ↦ f x / g x) '' K` on a nonempty compact set $K$ when $f, g$ are continuous on $K$ and
$g > 0$ on $K$. -/
theorem exists_isLeast_div_of_isCompact {f g : X → ℝ} {K : Set X}
    (hKne : K.Nonempty) (hKc : IsCompact K) (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (hgpos : ∀ x ∈ K, 0 < g x) :
    ∃ rStar, IsLeast ((fun x ↦ f x / g x) '' K) rStar :=
  (hKc.image_of_continuousOn (hf.div hg fun x hx ↦ (hgpos x hx).ne')).exists_isLeast
    (hKne.image _)

/-- Concavity of `Optimization.dinkelbachVal` on $\mathbb{R}$ when $K$ is nonempty and compact and
$f, g$ are continuous on $K$. -/
theorem concaveOn_dinkelbachVal {f g : X → ℝ} {K : Set X}
    (hKne : K.Nonempty) (hKc : IsCompact K) (hf : ContinuousOn f K) (hg : ContinuousOn g K) :
    ConcaveOn ℝ Set.univ (dinkelbachVal f g K) :=
  concaveOn_dinkelbachVal_of_bddBelow hKne (bddBelow_image_dinkelbachObj hKc hf hg)

/-- Lower difference bound $(r_2 - r_1) \inf_{x \in K} g(x) \le F(r_1) - F(r_2)$ for $r_1 \le r_2$
on a nonempty compact set $K$ with continuous $f, g$. -/
theorem mul_sInf_le_dinkelbachVal_sub {f g : X → ℝ} {K : Set X}
    (hKne : K.Nonempty) (hKc : IsCompact K) (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    (r₂ - r₁) * sInf (g '' K) ≤ dinkelbachVal f g K r₁ - dinkelbachVal f g K r₂ :=
  mul_le_dinkelbachVal_sub_of_bddBelow hKne
    (fun _ hx ↦ csInf_le (hKc.image_of_continuousOn hg).bddBelow ⟨_, hx, rfl⟩)
    (bddBelow_image_dinkelbachObj hKc hf hg r₁)
    (bddBelow_image_dinkelbachObj hKc hf hg r₂) hr

/-- Upper difference bound $F(r_1) - F(r_2) \le (r_2 - r_1) \sup_{x \in K} g(x)$ for $r_1 \le r_2$
on a nonempty compact set $K$ with continuous $f, g$. -/
theorem dinkelbachVal_sub_le_mul_sSup {f g : X → ℝ} {K : Set X}
    (hKne : K.Nonempty) (hKc : IsCompact K) (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    dinkelbachVal f g K r₁ - dinkelbachVal f g K r₂ ≤ (r₂ - r₁) * sSup (g '' K) :=
  dinkelbachVal_sub_le_mul_of_bddBelow hKne
    (fun _ hx ↦ le_csSup (hKc.image_of_continuousOn hg).bddAbove ⟨_, hx, rfl⟩)
    (bddBelow_image_dinkelbachObj hKc hf hg r₁)
    (bddBelow_image_dinkelbachObj hKc hf hg r₂) hr

/-- Two-sided difference bounds
$(r_2 - r_1) \inf_{x \in K} g(x) \le F(r_1) - F(r_2) \le (r_2 - r_1) \sup_{x \in K} g(x)$ for
$r_1 \le r_2$ on a nonempty compact set $K$ with continuous $f, g$. -/
theorem dinkelbachVal_sub_bounds {f g : X → ℝ} {K : Set X}
    (hKne : K.Nonempty) (hKc : IsCompact K) (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    (r₂ - r₁) * sInf (g '' K) ≤ dinkelbachVal f g K r₁ - dinkelbachVal f g K r₂ ∧
      dinkelbachVal f g K r₁ - dinkelbachVal f g K r₂ ≤ (r₂ - r₁) * sSup (g '' K) :=
  ⟨mul_sInf_le_dinkelbachVal_sub hKne hKc hf hg hr,
    dinkelbachVal_sub_le_mul_sSup hKne hKc hf hg hr⟩

/-- On a nonempty compact set $K$, a continuous function $g$ satisfying $g > 0$ on $K$ has strictly
positive infimum $\inf_{x \in K} g(x) > 0$. -/
theorem sInf_image_pos_of_isCompact {g : X → ℝ} {K : Set X}
    (hKne : K.Nonempty) (hKc : IsCompact K) (hg : ContinuousOn g K)
    (hgpos : ∀ x ∈ K, 0 < g x) :
    0 < sInf (g '' K) := by
  obtain ⟨x₀, hx₀, hmin⟩ := hKc.exists_isMinOn hKne hg
  have heq : sInf (g '' K) = g x₀ :=
    le_antisymm (csInf_le hmin.bddBelow ⟨x₀, hx₀, rfl⟩)
      (le_csInf ⟨g x₀, x₀, hx₀, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact hmin hy))
  rw [heq]
  exact hgpos x₀ hx₀

/-- Strict antitonicity of `Optimization.dinkelbachVal` on $\mathbb{R}$ when $K$ is nonempty and
compact, $f$ and $g$ are continuous on $K$, and $g > 0$ on $K$. -/
theorem strictAnti_dinkelbachVal {f g : X → ℝ} {K : Set X}
    (hKne : K.Nonempty) (hKc : IsCompact K) (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (hgpos : ∀ x ∈ K, 0 < g x) :
    StrictAnti (dinkelbachVal f g K) := by
  intro r₁ r₂ hr
  have hinf : 0 < sInf (g '' K) := sInf_image_pos_of_isCompact hKne hKc hg hgpos
  have hsub := mul_sInf_le_dinkelbachVal_sub hKne hKc hf hg hr.le
  have hpos : 0 < (r₂ - r₁) * sInf (g '' K) := mul_pos (sub_pos.mpr hr) hinf
  linarith

/-- Global Lipschitz continuity of `Optimization.dinkelbachVal` with constant
$\sup_{x \in K} |g(x)|$ on a nonempty compact set $K$ with continuous $f, g$ (requiring no sign
condition on $g$). -/
theorem lipschitzWith_abs_dinkelbachVal {f g : X → ℝ} {K : Set X}
    (hKne : K.Nonempty) (hKc : IsCompact K) (hf : ContinuousOn f K) (hg : ContinuousOn g K) :
    LipschitzWith (Real.toNNReal (sSup ((fun x ↦ |g x|) '' K))) (dinkelbachVal f g K) :=
  lipschitzWith_abs_dinkelbachVal_of_bddBelow hKne
    (fun _ hx ↦
      le_csSup (hKc.image_of_continuousOn (continuous_abs.comp_continuousOn hg)).bddAbove
        ⟨_, hx, rfl⟩)
    (bddBelow_image_dinkelbachObj hKc hf hg)

/-- Global Lipschitz continuity of `Optimization.dinkelbachVal` with constant
$\sup_{x \in K} g(x)$ when $K$ is nonempty and compact, $f, g$ are continuous on $K$, and
$g > 0$ on $K$. -/
theorem lipschitzWith_dinkelbachVal {f g : X → ℝ} {K : Set X}
    (hKne : K.Nonempty) (hKc : IsCompact K) (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (hgpos : ∀ x ∈ K, 0 < g x) :
    LipschitzWith (Real.toNNReal (sSup (g '' K))) (dinkelbachVal f g K) := by
  have heq : ((fun x ↦ |g x|) '' K) = g '' K :=
    Set.image_congr fun x hx ↦ abs_of_pos (hgpos x hx)
  simpa [heq] using lipschitzWith_abs_dinkelbachVal hKne hKc hf hg

/-- Continuity of `Optimization.dinkelbachVal` on $\mathbb{R}$ when $K$ is nonempty and compact and
$f, g$ are continuous on $K$. -/
theorem continuous_dinkelbachVal {f g : X → ℝ} {K : Set X}
    (hKne : K.Nonempty) (hKc : IsCompact K) (hf : ContinuousOn f K) (hg : ContinuousOn g K) :
    Continuous (dinkelbachVal f g K) :=
  (lipschitzWith_abs_dinkelbachVal hKne hKc hf hg).continuous

end CompactRegularity

/-! ### 3. Dinkelbach's Optimality Theorem (Root Characterization) -/

section OptimalityTheorem

variable {X : Type*} [TopologicalSpace X]

/-- Nonnegativity characterization of `Optimization.dinkelbachVal`:
$0 \le F(r) \iff \forall x \in K,\; r \le f(x)/g(x)$. -/
theorem dinkelbachVal_nonneg_iff {f g : X → ℝ} {K : Set X}
    (hKne : K.Nonempty) (hKc : IsCompact K) (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (hgpos : ∀ x ∈ K, 0 < g x) (r : ℝ) :
    0 ≤ dinkelbachVal f g K r ↔ ∀ x ∈ K, r ≤ f x / g x := by
  rw [le_dinkelbachVal_iff hKne (bddBelow_image_dinkelbachObj hKc hf hg r)]
  exact forall₂_congr fun x hx ↦ dinkelbachObj_nonneg_iff (hgpos x hx)

/-- Nonpositivity characterization of `Optimization.dinkelbachVal`:
$F(r) \le 0 \iff \exists x \in K,\; f(x)/g(x) \le r$. -/
theorem dinkelbachVal_nonpos_iff {f g : X → ℝ} {K : Set X}
    (hKne : K.Nonempty) (hKc : IsCompact K) (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (hgpos : ∀ x ∈ K, 0 < g x) (r : ℝ) :
    dinkelbachVal f g K r ≤ 0 ↔ ∃ x ∈ K, f x / g x ≤ r := by
  refine ⟨fun hle ↦ ?_, ?_⟩
  · obtain ⟨xStar, hxK, hmin⟩ := exists_isMinOn_dinkelbachObj hKne hKc hf hg r
    refine ⟨xStar, hxK, (dinkelbachObj_nonpos_iff (hgpos xStar hxK)).mp ?_⟩
    rwa [← IsMinOn.dinkelbachVal_eq hxK hmin]
  · rintro ⟨x, hxK, hxr⟩
    exact (dinkelbachVal_le_of_mem (bddBelow_image_dinkelbachObj hKc hf hg r) hxK).trans
      ((dinkelbachObj_nonpos_iff (hgpos x hxK)).mpr hxr)

/-- Strict negativity characterization of `Optimization.dinkelbachVal`:
$F(r) < 0 \iff \exists x \in K,\; f(x)/g(x) < r$. -/
theorem dinkelbachVal_neg_iff {f g : X → ℝ} {K : Set X}
    (hKne : K.Nonempty) (hKc : IsCompact K) (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (hgpos : ∀ x ∈ K, 0 < g x) (r : ℝ) :
    dinkelbachVal f g K r < 0 ↔ ∃ x ∈ K, f x / g x < r := by
  rw [dinkelbachVal_lt_iff hKne (bddBelow_image_dinkelbachObj hKc hf hg r)]
  exact exists_congr fun x ↦ and_congr_right fun hx ↦ dinkelbachObj_neg_iff (hgpos x hx)

/-- Strict positivity characterization of `Optimization.dinkelbachVal`:
$0 < F(r) \iff \forall x \in K,\; r < f(x)/g(x)$. -/
theorem dinkelbachVal_pos_iff {f g : X → ℝ} {K : Set X}
    (hKne : K.Nonempty) (hKc : IsCompact K) (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (hgpos : ∀ x ∈ K, 0 < g x) (r : ℝ) :
    0 < dinkelbachVal f g K r ↔ ∀ x ∈ K, r < f x / g x := by
  rw [← not_le, dinkelbachVal_nonpos_iff hKne hKc hf hg hgpos r]
  push Not
  rfl

/-- **Dinkelbach's Optimality Theorem (Root Characterization)**: on a nonempty compact set $K$ with
continuous $f, g$ and $g > 0$ on $K$, $F(r) = 0$ if and only if $r$ is the least element of the
fractional objective image `(fun x ↦ f x / g x) '' K`. -/
theorem dinkelbachVal_eq_zero_iff_isLeast {f g : X → ℝ} {K : Set X}
    (hKne : K.Nonempty) (hKc : IsCompact K) (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (hgpos : ∀ x ∈ K, 0 < g x) (r : ℝ) :
    dinkelbachVal f g K r = 0 ↔ IsLeast ((fun x ↦ f x / g x) '' K) r := by
  rw [le_antisymm_iff, dinkelbachVal_nonpos_iff hKne hKc hf hg hgpos r,
    dinkelbachVal_nonneg_iff hKne hKc hf hg hgpos r]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨xStar, hxK, hle⟩, hlb⟩
    have heq : f xStar / g xStar = r := le_antisymm hle (hlb xStar hxK)
    exact ⟨⟨xStar, hxK, heq⟩, by rintro _ ⟨x, hx, rfl⟩; exact hlb x hx⟩
  · rintro ⟨⟨xStar, hxK, heq⟩, hlb⟩
    exact ⟨⟨xStar, hxK, heq.le⟩, fun x hx ↦ hlb ⟨x, hx, rfl⟩⟩

/-- Root characterization in terms of `sInf`: under compactness and $g > 0$ on $K$,
$F(r) = 0 \iff r = \inf_{x \in K} f(x)/g(x)$. -/
theorem dinkelbachVal_eq_zero_iff_eq_sInf {f g : X → ℝ} {K : Set X}
    (hKne : K.Nonempty) (hKc : IsCompact K) (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (hgpos : ∀ x ∈ K, 0 < g x) (r : ℝ) :
    dinkelbachVal f g K r = 0 ↔ r = sInf ((fun x ↦ f x / g x) '' K) := by
  obtain ⟨rStar, hrStar⟩ := exists_isLeast_div_of_isCompact hKne hKc hf hg hgpos
  rw [dinkelbachVal_eq_zero_iff_isLeast hKne hKc hf hg hgpos r, hrStar.csInf_eq]
  exact ⟨fun hr ↦ hr.unique hrStar, fun heq ↦ heq ▸ hrStar⟩

/-- Existence and uniqueness of the root of `Optimization.dinkelbachVal` on $\mathbb{R}$ when $K$
is nonempty and compact, $f, g$ are continuous on $K$, and $g > 0$ on $K$. -/
theorem existsUnique_dinkelbachVal_eq_zero {f g : X → ℝ} {K : Set X}
    (hKne : K.Nonempty) (hKc : IsCompact K) (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (hgpos : ∀ x ∈ K, 0 < g x) :
    ∃! r, dinkelbachVal f g K r = 0 := by
  obtain ⟨rStar, hrStar⟩ := exists_isLeast_div_of_isCompact hKne hKc hf hg hgpos
  refine ⟨rStar, (dinkelbachVal_eq_zero_iff_isLeast hKne hKc hf hg hgpos rStar).mpr hrStar,
    fun r hr ↦ ?_⟩
  exact ((dinkelbachVal_eq_zero_iff_isLeast hKne hKc hf hg hgpos r).mp hr).unique hrStar

/-- Pointwise optimality bridge: on a compact set $K$ with continuous $f, g$ and $g > 0$ on $K$, a
feasible point $x^\star \in K$ globally minimizes $x \mapsto f(x)/g(x)$ on $K$ if and only if
`dinkelbachVal f g K (f xStar / g xStar) = 0`. -/
theorem isMinOn_div_iff_dinkelbachVal_eq_zero {f g : X → ℝ} {K : Set X}
    (hKc : IsCompact K) (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (hgpos : ∀ x ∈ K, 0 < g x) {xStar : X} (hxStar : xStar ∈ K) :
    IsMinOn (fun x ↦ f x / g x) K xStar ↔
      dinkelbachVal f g K (f xStar / g xStar) = 0 := by
  rw [isMinOn_div_iff_isMinOn_dinkelbachObj hgpos hxStar,
    isMinOn_dinkelbachObj_iff_dinkelbachVal_eq hxStar
      (bddBelow_image_dinkelbachObj hKc hf hg (f xStar / g xStar)),
    dinkelbachObj_div_self f (hgpos xStar hxStar).ne', eq_comm]

end OptimalityTheorem

/-! ### 4. Dinkelbach's Two-Step Iterative Method -/

section DinkelbachIteration

variable {X : Type*}

/-- Predicate asserting that $(x_k, r_k)_{k \in \mathbb{N}}$ is a Dinkelbach fractional-programming
iteration sequence on a feasible set $K \subseteq X$: at each step $k \ge 0$, $x_{k+1} \in K$
globally minimizes the parametric objective `dinkelbachObj f g (r k)` over $K$, and the next
parameter is updated to the attained ratio $r_{k+1} = f(x_{k+1}) / g(x_{k+1})$. Notice that $x_0$
is not required to belong to $K$. -/
def IsDinkelbachSeq (K : Set X) (f g : X → ℝ) (x : ℕ → X) (r : ℕ → ℝ) : Prop :=
  ∀ k, x (k + 1) ∈ K ∧ IsMinOn (dinkelbachObj f g (r k)) K (x (k + 1)) ∧
    r (k + 1) = f (x (k + 1)) / g (x (k + 1))

theorem isDinkelbachSeq_def (K : Set X) (f g : X → ℝ) (x : ℕ → X) (r : ℕ → ℝ) :
    IsDinkelbachSeq K f g x r =
      (∀ k, x (k + 1) ∈ K ∧ IsMinOn (dinkelbachObj f g (r k)) K (x (k + 1)) ∧
        r (k + 1) = f (x (k + 1)) / g (x (k + 1))) := by rfl

theorem isDinkelbachSeq_iff {K : Set X} {f g : X → ℝ} {x : ℕ → X} {r : ℕ → ℝ} :
    IsDinkelbachSeq K f g x r ↔
      ∀ k, x (k + 1) ∈ K ∧ IsMinOn (dinkelbachObj f g (r k)) K (x (k + 1)) ∧
        r (k + 1) = f (x (k + 1)) / g (x (k + 1)) := by rfl

/-- Minimizing a step-dependent positively scaled auxiliary objective
`c k • dinkelbachObj f g (r k)` (`∀ k, 0 < c k`) defines an `Optimization.IsDinkelbachSeq`. -/
theorem isDinkelbachSeq_of_isMinOn_seq_smul {K : Set X} {f g : X → ℝ} {x : ℕ → X} {r : ℕ → ℝ}
    {c : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (hstep : ∀ k, x (k + 1) ∈ K ∧ IsMinOn (c k • dinkelbachObj f g (r k)) K (x (k + 1)) ∧
      r (k + 1) = f (x (k + 1)) / g (x (k + 1))) :
    IsDinkelbachSeq K f g x r := by
  intro k
  obtain ⟨hxK, hmin, hr⟩ := hstep k
  refine ⟨hxK, fun y hy ↦ ?_, hr⟩
  have hle : c k * dinkelbachObj f g (r k) (x (k + 1)) ≤ c k * dinkelbachObj f g (r k) y := hmin hy
  exact le_of_mul_le_mul_left hle (hc k)

/-- Minimizing a positively scaled auxiliary objective `c • dinkelbachObj f g (r k)` (`0 < c`) at
every step defines an `Optimization.IsDinkelbachSeq`. -/
theorem isDinkelbachSeq_of_isMinOn_smul {K : Set X} {f g : X → ℝ} {x : ℕ → X} {r : ℕ → ℝ}
    {c : ℝ} (hc : 0 < c)
    (hstep : ∀ k, x (k + 1) ∈ K ∧ IsMinOn (c • dinkelbachObj f g (r k)) K (x (k + 1)) ∧
      r (k + 1) = f (x (k + 1)) / g (x (k + 1))) :
    IsDinkelbachSeq K f g x r :=
  isDinkelbachSeq_of_isMinOn_seq_smul (fun _ ↦ hc) hstep

/-- Feasible-point initializer for the overestimation condition `∃ y ∈ K, f y / g y ≤ r₀`. -/
theorem exists_div_le_of_mem {K : Set X} (f g : X → ℝ) {x₀ : X} {r₀ : ℝ}
    (hx₀ : x₀ ∈ K) (hr₀ : f x₀ / g x₀ ≤ r₀) : ∃ y ∈ K, f y / g y ≤ r₀ := ⟨x₀, hx₀, hr₀⟩

namespace IsDinkelbachSeq

variable {K : Set X} {f g : X → ℝ} {x : ℕ → X} {r : ℕ → ℝ}

/-- Feasibility of the iterate $x_{k+1} \in K$ in a Dinkelbach sequence. -/
theorem mem_succ (hseq : IsDinkelbachSeq K f g x r) (k : ℕ) : x (k + 1) ∈ K :=
  (hseq k).1

/-- Subproblem optimality of $x_{k+1}$ for `dinkelbachObj f g (r k)` over $K$. -/
theorem isMinOn_succ (hseq : IsDinkelbachSeq K f g x r) (k : ℕ) :
    IsMinOn (dinkelbachObj f g (r k)) K (x (k + 1)) :=
  (hseq k).2.1

/-- Parameter update law $r_{k+1} = f(x_{k+1}) / g(x_{k+1})$ in a Dinkelbach sequence. -/
theorem ratio_succ (hseq : IsDinkelbachSeq K f g x r) (k : ℕ) :
    r (k + 1) = f (x (k + 1)) / g (x (k + 1)) :=
  (hseq k).2.2

/-- Shifting $(x_k, r_k)$ by one step preserves `Optimization.IsDinkelbachSeq`. -/
theorem shift_one (hseq : IsDinkelbachSeq K f g x r) :
    IsDinkelbachSeq K f g (fun k ↦ x (k + 1)) (fun k ↦ r (k + 1)) :=
  fun k ↦ hseq (k + 1)

/-- **Exact Dinkelbach step identity**: at every iteration $k \in \mathbb{N}$ (when $g > 0$ on $K$),
$$F(r_k) = g(x_{k+1})(r_{k+1} - r_k).$$ -/
theorem dinkelbachVal_eq_mul_sub (hseq : IsDinkelbachSeq K f g x r)
    (hgpos : ∀ y ∈ K, 0 < g y) (k : ℕ) :
    dinkelbachVal f g K (r k) = g (x (k + 1)) * (r (k + 1) - r k) := by
  have hg_ne : g (x (k + 1)) ≠ 0 := (hgpos (x (k + 1)) (hseq.mem_succ k)).ne'
  rw [IsMinOn.dinkelbachVal_eq (hseq.mem_succ k) (hseq.isMinOn_succ k),
    dinkelbachObj_eq_mul_div_sub f (r k) hg_ne, ← hseq.ratio_succ k]

/-- Strict single-step decrease $r_{k+1} < r_k$ occurs if and only if
`dinkelbachVal f g K (r k) < 0`. -/
theorem iter_succ_lt_iff_dinkelbachVal_neg (hseq : IsDinkelbachSeq K f g x r)
    (hgpos : ∀ y ∈ K, 0 < g y) (k : ℕ) :
    r (k + 1) < r k ↔ dinkelbachVal f g K (r k) < 0 := by
  rw [hseq.dinkelbachVal_eq_mul_sub hgpos k]
  have hgk_pos : 0 < g (x (k + 1)) := hgpos (x (k + 1)) (hseq.mem_succ k)
  refine ⟨fun hlt ↦ mul_neg_of_pos_of_neg hgk_pos (sub_neg.mpr hlt), fun hneg ↦ ?_⟩
  exact sub_neg.mp (neg_of_mul_neg_right hneg hgk_pos.le)

/-- Zero-step stationarity $r_{k+1} = r_k$ occurs if and only if
`dinkelbachVal f g K (r k) = 0`. -/
theorem iter_succ_eq_iff_dinkelbachVal_eq_zero (hseq : IsDinkelbachSeq K f g x r)
    (hgpos : ∀ y ∈ K, 0 < g y) (k : ℕ) :
    r (k + 1) = r k ↔ dinkelbachVal f g K (r k) = 0 := by
  rw [hseq.dinkelbachVal_eq_mul_sub hgpos k, mul_eq_zero,
    or_iff_right (hgpos (x (k + 1)) (hseq.mem_succ k)).ne', sub_eq_zero]

/-- **One-step quotient error bound**: for any $x^\star \in K$ (with $g > 0$ on $K$), setting
$r^\star = f(x^\star)/g(x^\star)$ yields
$$r_{k+1} - r^\star \le (r_k - r^\star)\left(1 - \frac{g(x^\star)}{g(x_{k+1})}\right).$$ -/
theorem iter_sub_le_mul_one_sub_div (hseq : IsDinkelbachSeq K f g x r)
    (hgpos : ∀ y ∈ K, 0 < g y) {xStar : X} (hxStar : xStar ∈ K) (k : ℕ) :
    r (k + 1) - f xStar / g xStar ≤
      (r k - f xStar / g xStar) * (1 - g xStar / g (x (k + 1))) := by
  have hgk_pos : 0 < g (x (k + 1)) := hgpos _ (hseq.mem_succ k)
  have hstep := dinkelbachStep_sub_mul_le hxStar hgk_pos.ne' (hgpos xStar hxStar).ne'
    (hseq.isMinOn_succ k)
  rw [← hseq.ratio_succ k] at hstep
  have hdiv : (r (k + 1) - f xStar / g xStar) ≤
      (r k - f xStar / g xStar) * (g (x (k + 1)) - g xStar) / g (x (k + 1)) :=
    (le_div_iff₀ hgk_pos).mpr hstep
  calc r (k + 1) - f xStar / g xStar
      ≤ (r k - f xStar / g xStar) * (g (x (k + 1)) - g xStar) / g (x (k + 1)) := hdiv
    _ = (r k - f xStar / g xStar) * (1 - g xStar / g (x (k + 1))) := by
        have hne := hgk_pos.ne'; field_simp

/-- From $k \ge 1$ onward, $r_{k+1} \le r_k$ holds unconditionally without any assumption on
$r_0$. -/
theorem iter_succ_le_of_pos (hseq : IsDinkelbachSeq K f g x r)
    (hgpos : ∀ y ∈ K, 0 < g y) (m : ℕ) :
    r (m + 2) ≤ r (m + 1) := by
  have hgk_pos : 0 < g (x (m + 2)) := hgpos (x (m + 2)) (hseq.mem_succ (m + 1))
  have hprev_ne : g (x (m + 1)) ≠ 0 := (hgpos (x (m + 1)) (hseq.mem_succ m)).ne'
  have hobj_prev : dinkelbachObj f g (r (m + 1)) (x (m + 1)) = 0 := by
    rw [hseq.ratio_succ m]
    exact dinkelbachObj_div_self f hprev_ne
  have hval_le : g (x (m + 2)) * (r (m + 2) - r (m + 1)) ≤ 0 := by
    calc g (x (m + 2)) * (r (m + 2) - r (m + 1))
        = dinkelbachVal f g K (r (m + 1)) := (hseq.dinkelbachVal_eq_mul_sub hgpos (m + 1)).symm
      _ = dinkelbachObj f g (r (m + 1)) (x (m + 2)) :=
          IsMinOn.dinkelbachVal_eq (hseq.mem_succ (m + 1)) (hseq.isMinOn_succ (m + 1))
      _ ≤ dinkelbachObj f g (r (m + 1)) (x (m + 1)) :=
          hseq.isMinOn_succ (m + 1) (hseq.mem_succ m)
      _ = 0 := hobj_prev
  have hsub : r (m + 2) - r (m + 1) ≤ 0 := nonpos_of_mul_nonpos_right hval_le hgk_pos
  linarith

/-- Under the initial overestimation condition `∃ y ∈ K, f y / g y ≤ r 0`, the Dinkelbach ratio
sequence satisfies $r_{k+1} \le r_k$ for all $k \in \mathbb{N}$. -/
theorem iter_succ_le (hseq : IsDinkelbachSeq K f g x r)
    (hgpos : ∀ y ∈ K, 0 < g y) (hr0 : ∃ y ∈ K, f y / g y ≤ r 0) (k : ℕ) :
    r (k + 1) ≤ r k := by
  rcases k with _ | m
  · obtain ⟨y₀, hy₀, hy₀_le⟩ := hr0
    have hgk_pos : 0 < g (x 1) := hgpos (x 1) (hseq.mem_succ 0)
    have hy₀_obj : dinkelbachObj f g (r 0) y₀ ≤ 0 :=
      (dinkelbachObj_nonpos_iff (hgpos y₀ hy₀)).mpr hy₀_le
    have hval_le : g (x 1) * (r 1 - r 0) ≤ 0 := by
      calc g (x 1) * (r 1 - r 0)
          = dinkelbachVal f g K (r 0) := (hseq.dinkelbachVal_eq_mul_sub hgpos 0).symm
        _ = dinkelbachObj f g (r 0) (x 1) :=
            IsMinOn.dinkelbachVal_eq (hseq.mem_succ 0) (hseq.isMinOn_succ 0)
        _ ≤ dinkelbachObj f g (r 0) y₀ := hseq.isMinOn_succ 0 hy₀
        _ ≤ 0 := hy₀_obj
    have hsub : r 1 - r 0 ≤ 0 := nonpos_of_mul_nonpos_right hval_le hgk_pos
    linarith
  · exact hseq.iter_succ_le_of_pos hgpos m

/-- Under `∃ y ∈ K, f y / g y ≤ r 0`, the parameter sequence $r$ is `Antitone`. -/
theorem antitone (hseq : IsDinkelbachSeq K f g x r)
    (hgpos : ∀ y ∈ K, 0 < g y) (hr0 : ∃ y ∈ K, f y / g y ≤ r 0) :
    Antitone r :=
  antitone_nat_of_succ_le (hseq.iter_succ_le hgpos hr0)

/-- Under `∃ y ∈ K, f y / g y ≤ r 0`, `dinkelbachVal f g K (r k) ≤ 0` for all $k \in \mathbb{N}$. -/
theorem dinkelbachVal_nonpos (hseq : IsDinkelbachSeq K f g x r)
    (hgpos : ∀ y ∈ K, 0 < g y) (hr0 : ∃ y ∈ K, f y / g y ≤ r 0) (k : ℕ) :
    dinkelbachVal f g K (r k) ≤ 0 := by
  rw [hseq.dinkelbachVal_eq_mul_sub hgpos k]
  exact mul_nonpos_of_nonneg_of_nonpos (hgpos (x (k + 1)) (hseq.mem_succ k)).le
    (sub_nonpos.mpr (hseq.iter_succ_le hgpos hr0 k))

/-- Lower bound on every Dinkelbach iterate $r_k$ against any lower bound $r^\star$ of $f/g$ on $K$,
assuming `∃ y ∈ K, f y / g y ≤ r 0`. -/
theorem le_iter_of_forall_le (hseq : IsDinkelbachSeq K f g x r)
    (hr0 : ∃ y ∈ K, f y / g y ≤ r 0) {rStar : ℝ} (hlb : ∀ y ∈ K, rStar ≤ f y / g y) (k : ℕ) :
    rStar ≤ r k := by
  rcases k with _ | m
  · obtain ⟨y₀, hy₀, hy₀_le⟩ := hr0
    exact (hlb y₀ hy₀).trans hy₀_le
  · rw [hseq.ratio_succ m]
    exact hlb (x (m + 1)) (hseq.mem_succ m)

/-- Lower bound on every Dinkelbach iterate $r_k$ against the optimal value $r^\star$ when
`IsLeast ((fun y ↦ f y / g y) '' K) rStar` and `∃ y ∈ K, f y / g y ≤ r 0`. -/
theorem le_iter_of_isLeast (hseq : IsDinkelbachSeq K f g x r)
    (hr0 : ∃ y ∈ K, f y / g y ≤ r 0) {rStar : ℝ}
    (hrStar : IsLeast ((fun y ↦ f y / g y) '' K) rStar) (k : ℕ) :
    rStar ≤ r k :=
  hseq.le_iter_of_forall_le hr0 (fun y hy ↦ hrStar.2 ⟨y, hy, rfl⟩) k

end IsDinkelbachSeq

end DinkelbachIteration

/-! ### 5. Initialization Bridges and Global Convergence on Compact Sets -/

section CompactConvergence

variable {X : Type*} [TopologicalSpace X]

/-- Compactness initializer: if $r_0 \ge \inf_{y \in K} f(y)/g(y)$ on a nonempty compact set $K$
with continuous $f, g$ and $g > 0$ on $K$, then `∃ y ∈ K, f y / g y ≤ r 0`. -/
theorem exists_div_le_of_sInf_le {f g : X → ℝ} {K : Set X}
    (hKne : K.Nonempty) (hKc : IsCompact K) (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (hgpos : ∀ y ∈ K, 0 < g y) {r₀ : ℝ} (hsInf : sInf ((fun y ↦ f y / g y) '' K) ≤ r₀) :
    ∃ y ∈ K, f y / g y ≤ r₀ := by
  obtain ⟨rStar, hrStar⟩ := exists_isLeast_div_of_isCompact hKne hKc hf hg hgpos
  obtain ⟨yStar, hyStar, rfl⟩ := hrStar.1
  refine ⟨yStar, hyStar, ?_⟩
  rwa [hrStar.csInf_eq] at hsInf

/-- Ambient-set infimum initializer: if $x_0$ belongs to an ambient set $S$ on which $f/g$ is
bounded below with $\inf_{y \in K} f(y)/g(y) \le \inf_{y \in S} f(y)/g(y)$ (for example when the two
infima coincide) and $r_0 = f(x_0)/g(x_0)$, then `∃ y ∈ K, f y / g y ≤ r 0`. -/
theorem exists_div_le_of_ambient_sInf_eq {f g : X → ℝ} {K S : Set X}
    (hKne : K.Nonempty) (hKc : IsCompact K) (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (hgpos : ∀ y ∈ K, 0 < g y) (hbddS : BddBelow ((fun y ↦ f y / g y) '' S))
    (hsInf_le : sInf ((fun y ↦ f y / g y) '' K) ≤ sInf ((fun y ↦ f y / g y) '' S))
    {x₀ : X} (hx₀ : x₀ ∈ S) {r₀ : ℝ} (hr₀ : r₀ = f x₀ / g x₀) :
    ∃ y ∈ K, f y / g y ≤ r₀ := by
  refine exists_div_le_of_sInf_le hKne hKc hf hg hgpos ?_
  rw [hr₀]
  exact hsInf_le.trans (csInf_le hbddS ⟨x₀, hx₀, rfl⟩)

/-- Existence of a Dinkelbach iteration sequence starting from any initial pair $(x_0, r_0)$ on a
nonempty compact set $K$ with continuous $f, g$. -/
theorem exists_isDinkelbachSeq {f g : X → ℝ} {K : Set X}
    (hKne : K.Nonempty) (hKc : IsCompact K) (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (x₀ : X) (r₀ : ℝ) :
    ∃ (x : ℕ → X) (r : ℕ → ℝ), x 0 = x₀ ∧ r 0 = r₀ ∧ IsDinkelbachSeq K f g x r := by
  let stepX (rk : ℝ) : X := (exists_isMinOn_dinkelbachObj hKne hKc hf hg rk).choose
  have hstepX (rk : ℝ) : stepX rk ∈ K ∧ IsMinOn (dinkelbachObj f g rk) K (stepX rk) :=
    (exists_isMinOn_dinkelbachObj hKne hKc hf hg rk).choose_spec
  let pair : ℕ → X × ℝ :=
    Nat.rec (x₀, r₀) fun _ prev ↦
      let xNext := stepX prev.2
      (xNext, f xNext / g xNext)
  refine ⟨fun k ↦ (pair k).1, fun k ↦ (pair k).2, rfl, rfl, fun k ↦ ?_⟩
  exact ⟨(hstepX (pair k).2).1, (hstepX (pair k).2).2, rfl⟩

/-- **Global convergence of Dinkelbach's two-step method**: on any topological space $X$ with
nonempty compact $K \subseteq X$, continuous $f, g$ on $K$, and $g > 0$ on $K$, every
`Optimization.IsDinkelbachSeq` converges unconditionally (for arbitrary $r_0 \in \mathbb{R}$) to
the global minimum $r^\star$ of $x \mapsto f(x)/g(x)$ on $K$. -/
theorem exists_isLeast_and_tendsto_of_isDinkelbachSeq {f g : X → ℝ} {K : Set X}
    {x : ℕ → X} {r : ℕ → ℝ}
    (hKne : K.Nonempty) (hKc : IsCompact K) (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (hgpos : ∀ y ∈ K, 0 < g y) (hseq : IsDinkelbachSeq K f g x r) :
    ∃ rStar, IsLeast ((fun y ↦ f y / g y) '' K) rStar ∧ Tendsto r atTop (𝓝 rStar) := by
  obtain ⟨rStar, hrStar⟩ := exists_isLeast_div_of_isCompact hKne hKc hf hg hgpos
  -- Shifting by one step guarantees the initial overestimation hypothesis at `k = 0`.
  let x' : ℕ → X := fun k ↦ x (k + 1)
  let r' : ℕ → ℝ := fun k ↦ r (k + 1)
  have hseq' : IsDinkelbachSeq K f g x' r' := hseq.shift_one
  have hr'0 : ∃ y ∈ K, f y / g y ≤ r' 0 :=
    ⟨x 1, hseq.mem_succ 0, (hseq.ratio_succ 0).symm.le⟩
  have hanti' : Antitone r' := hseq'.antitone hgpos hr'0
  have hbdd' : BddBelow (Set.range r') := by
    refine ⟨rStar, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hseq'.le_iter_of_isLeast hr'0 hrStar k
  let rLim : ℝ := ⨅ k, r' k
  have htend' : Tendsto r' atTop (𝓝 rLim) := tendsto_atTop_ciInf hanti' hbdd'
  have htend_val_cont : Tendsto (fun k ↦ dinkelbachVal f g K (r' k)) atTop
      (𝓝 (dinkelbachVal f g K rLim)) :=
    (continuous_dinkelbachVal hKne hKc hf hg).continuousAt.tendsto.comp htend'
  have hg_bdd : BddAbove (g '' K) := (hKc.image_of_continuousOn hg).bddAbove
  let M : ℝ := sSup (g '' K)
  have htend_diff : Tendsto (fun k ↦ -(M * (r' k - r' (k + 1)))) atTop (𝓝 0) := by
    have hsub : Tendsto (fun k ↦ r' k - r' (k + 1)) atTop (𝓝 (rLim - rLim)) :=
      htend'.sub ((tendsto_add_atTop_iff_nat 1).mpr htend')
    rw [sub_self] at hsub
    simpa using (tendsto_const_nhds.mul hsub).neg
  have htend_val_zero : Tendsto (fun k ↦ dinkelbachVal f g K (r' k)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le htend_diff tendsto_const_nhds
      (fun k ↦ ?_) (fun k ↦ hseq'.dinkelbachVal_nonpos hgpos hr'0 k)
    rw [hseq'.dinkelbachVal_eq_mul_sub hgpos k]
    have hstep_nn : 0 ≤ r' k - r' (k + 1) :=
      sub_nonneg.mpr (hseq'.iter_succ_le hgpos hr'0 k)
    have hg_le : g (x' (k + 1)) ≤ M := le_csSup hg_bdd ⟨x' (k + 1), hseq'.mem_succ k, rfl⟩
    have hmul : g (x' (k + 1)) * (r' k - r' (k + 1)) ≤ M * (r' k - r' (k + 1)) :=
      mul_le_mul_of_nonneg_right hg_le hstep_nn
    linarith
  have hval_zero : dinkelbachVal f g K rLim = 0 :=
    tendsto_nhds_unique htend_val_cont htend_val_zero
  have hrLim_least : IsLeast ((fun y ↦ f y / g y) '' K) rLim :=
    (dinkelbachVal_eq_zero_iff_isLeast hKne hKc hf hg hgpos rLim).mp hval_zero
  have htend_r : Tendsto r atTop (𝓝 rLim) := (tendsto_add_atTop_iff_nat 1).mp htend'
  exact ⟨rLim, hrLim_least, htend_r⟩

/-- Direct convergence of `r` to a prescribed optimal value `rStar` when
`IsLeast ((fun y ↦ f y / g y) '' K) rStar`. -/
theorem tendsto_of_isDinkelbachSeq_of_isLeast {f g : X → ℝ} {K : Set X}
    {x : ℕ → X} {r : ℕ → ℝ} {rStar : ℝ}
    (hKne : K.Nonempty) (hKc : IsCompact K) (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (hgpos : ∀ y ∈ K, 0 < g y) (hseq : IsDinkelbachSeq K f g x r)
    (hrStar : IsLeast ((fun y ↦ f y / g y) '' K) rStar) :
    Tendsto r atTop (𝓝 rStar) := by
  obtain ⟨rLim, hrLim, htend⟩ :=
    exists_isLeast_and_tendsto_of_isDinkelbachSeq hKne hKc hf hg hgpos hseq
  rwa [hrStar.unique hrLim]

/-- Combined monotone-descent and global-convergence theorem under the initial overestimation
hypothesis `∃ y ∈ K, f y / g y ≤ r 0`. -/
theorem antitone_and_tendsto_of_isDinkelbachSeq {f g : X → ℝ} {K : Set X}
    {x : ℕ → X} {r : ℕ → ℝ}
    (hKne : K.Nonempty) (hKc : IsCompact K) (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (hgpos : ∀ y ∈ K, 0 < g y) (hseq : IsDinkelbachSeq K f g x r)
    (hr0 : ∃ y ∈ K, f y / g y ≤ r 0) :
    Antitone r ∧ ∃ rStar, IsLeast ((fun y ↦ f y / g y) '' K) rStar ∧
      (∀ k, rStar ≤ r k) ∧ Tendsto r atTop (𝓝 rStar) := by
  obtain ⟨rStar, hrStar, htend⟩ :=
    exists_isLeast_and_tendsto_of_isDinkelbachSeq hKne hKc hf hg hgpos hseq
  exact ⟨hseq.antitone hgpos hr0, rStar, hrStar, hseq.le_iter_of_isLeast hr0 hrStar, htend⟩

end CompactConvergence

/-! ### 6. Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Concrete two-dimensional positive witness on `Fin 2 → ℝ`: on the unit square
$K = [0, 1]^2$, the fractional objective $(x_0 + 2 x_1 + 2)/(x_0 + 1)$ has strictly positive
denominator $g(x) = x_0 + 1 \ge 1$, attains its exact global minimum $r^\star = 3/2$ at
$x^\star = (1, 0)$ where `dinkelbachVal f g K (3 / 2) = 0`, and admits an explicit active
`IsDinkelbachSeq` starting at $x_0 = (0, 1)$, $r_0 = 4$ that strictly decreases at step $1$ to
$r_1 = 3/2$. -/
private theorem exists_dinkelbach_fin2_witness :
    ∃ (K : Set (Fin 2 → ℝ)) (f g : (Fin 2 → ℝ) → ℝ) (x : ℕ → (Fin 2 → ℝ)) (r : ℕ → ℝ),
      K.Nonempty ∧ IsCompact K ∧ ContinuousOn f K ∧ ContinuousOn g K ∧
      (∀ y ∈ K, 0 < g y) ∧ IsDinkelbachSeq K f g x r ∧ r 1 < r 0 ∧
      dinkelbachVal f g K (3 / 2 : ℝ) = 0 ∧
      IsLeast ((fun y ↦ f y / g y) '' K) (3 / 2 : ℝ) ∧
      Tendsto r atTop (𝓝 (3 / 2 : ℝ)) := by
  let K : Set (Fin 2 → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1
  let f : (Fin 2 → ℝ) → ℝ := fun y ↦ y 0 + 2 * y 1 + 2
  let g : (Fin 2 → ℝ) → ℝ := fun y ↦ y 0 + 1
  let xInit : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  let xOpt : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let x : ℕ → (Fin 2 → ℝ) := fun k ↦ if k = 0 then xInit else xOpt
  let r : ℕ → ℝ := fun k ↦ if k = 0 then 4 else (3 / 2 : ℝ)
  have hxOpt_mem : xOpt ∈ K := by
    intro i _
    fin_cases i <;> simp [xOpt]
  have hKne : K.Nonempty := ⟨xOpt, hxOpt_mem⟩
  have hKc : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hf : ContinuousOn f K :=
    (((continuous_apply 0).add (continuous_const.mul (continuous_apply 1))).add
      continuous_const).continuousOn
  have hg : ContinuousOn g K := ((continuous_apply 0).add continuous_const).continuousOn
  have hgpos : ∀ y ∈ K, 0 < g y := fun y hy ↦ by
    have hy0 : 0 ≤ y 0 := (hy 0 trivial).1
    dsimp [g]
    linarith
  have hxOpt0 : xOpt 0 = 1 := rfl
  have hxOpt1 : xOpt 1 = 0 := rfl
  have hmin_r (rk : ℝ) (hrk : (3 / 2 : ℝ) ≤ rk) :
      IsMinOn (dinkelbachObj f g rk) K xOpt :=
    isMinOn_iff.mpr fun y hy ↦ by
      have hy0 : y 0 ≤ 1 := (hy 0 trivial).2
      have hy1 : 0 ≤ y 1 := (hy 1 trivial).1
      have hmul : (rk - 3 / 2) * (y 0 - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      simp only [dinkelbachObj_apply, f, g, hxOpt0, hxOpt1]
      linarith
  have hseq : IsDinkelbachSeq K f g x r := by
    intro k
    rcases k with _ | m
    · refine ⟨hxOpt_mem, ?_, ?_⟩
      · simpa [x, r] using hmin_r 4 (by norm_num)
      · simp [x, r, f, g, hxOpt0, hxOpt1]
        norm_num
    · refine ⟨hxOpt_mem, ?_, ?_⟩
      · simpa [x, r] using hmin_r (3 / 2 : ℝ) le_rfl
      · simp [x, r, f, g, hxOpt0, hxOpt1]
        norm_num
  have hmin_opt : IsMinOn (dinkelbachObj f g (3 / 2 : ℝ)) K xOpt := hmin_r (3 / 2 : ℝ) le_rfl
  have hroot : dinkelbachVal f g K (3 / 2 : ℝ) = 0 := by
    rw [IsMinOn.dinkelbachVal_eq hxOpt_mem hmin_opt]
    simp [f, g, hxOpt0, hxOpt1]
    norm_num
  have hleast : IsLeast ((fun y ↦ f y / g y) '' K) (3 / 2 : ℝ) :=
    (dinkelbachVal_eq_zero_iff_isLeast hKne hKc hf hg hgpos (3 / 2 : ℝ)).mp hroot
  have htend : Tendsto r atTop (𝓝 (3 / 2 : ℝ)) :=
    tendsto_of_isDinkelbachSeq_of_isLeast hKne hKc hf hg hgpos hseq hleast
  have hdec : r 1 < r 0 := by simp [r]; norm_num
  exact ⟨K, f, g, x, r, hKne, hKc, hf, hg, hgpos, hseq, hdec, hroot, hleast, htend⟩

/-- Non-tautology witness on `Fin 2 → ℝ`: exhibiting a feasible sequence on $[0, 1]^2$ that fails
`Optimization.IsDinkelbachSeq` because its iterate fails subproblem optimality. -/
theorem exists_not_isDinkelbachSeq_fin2 :
    ∃ (K : Set (Fin 2 → ℝ)) (f g : (Fin 2 → ℝ) → ℝ) (x : ℕ → (Fin 2 → ℝ)) (r : ℕ → ℝ),
      K.Nonempty ∧ IsCompact K ∧ (∀ k, x k ∈ K) ∧ ¬ IsDinkelbachSeq K f g x r := by
  let K : Set (Fin 2 → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1
  let f : (Fin 2 → ℝ) → ℝ := fun y ↦ y 0
  let g : (Fin 2 → ℝ) → ℝ := fun _ ↦ 1
  let xSub : Fin 2 → ℝ := fun _ ↦ 1
  let xZero : Fin 2 → ℝ := fun _ ↦ 0
  have hxSub : xSub ∈ K := fun _ _ ↦ ⟨zero_le_one, le_rfl⟩
  have hxZero : xZero ∈ K := fun _ _ ↦ ⟨le_rfl, zero_le_one⟩
  refine ⟨K, f, g, fun _ ↦ xSub, fun _ ↦ 1, ⟨xSub, hxSub⟩,
    isCompact_univ_pi fun _ ↦ isCompact_Icc, fun _ ↦ hxSub, fun hseq ↦ ?_⟩
  have hle : dinkelbachObj f g 1 xSub ≤ dinkelbachObj f g 1 xZero :=
    isMinOn_iff.mp (hseq.isMinOn_succ 0) xZero hxZero
  simp [f, g, xSub, xZero] at hle
  linarith

/-- **Sharpness of compactness**: on the nonempty closed convex non-compact ray
$K = [1, \infty) \subseteq \mathbb{R}$ with continuous $f(x) = 1/x$ and $g(x) = 1 > 0$, every
parametric image `dinkelbachObj f g r '' K` is bounded below and `dinkelbachVal f g K 0 = 0`, yet
$f/g$ attains no minimum on $K$ and both `dinkelbachVal_nonpos_iff` and
`dinkelbachVal_eq_zero_iff_isLeast` fail at $r = 0$. -/
theorem exists_noncompact_dinkelbach_counterexample :
    ∃ (K : Set ℝ) (f g : ℝ → ℝ),
      K.Nonempty ∧ IsClosed K ∧ ¬ IsCompact K ∧
      ContinuousOn f K ∧ ContinuousOn g K ∧ (∀ x ∈ K, 0 < g x) ∧
      (∀ r, BddBelow (dinkelbachObj f g r '' K)) ∧
      dinkelbachVal f g K 0 = 0 ∧
      ¬ (∃ x ∈ K, f x / g x ≤ 0) ∧
      ¬ IsLeast ((fun x ↦ f x / g x) '' K) 0 := by
  let K : Set ℝ := Set.Ici 1
  let f : ℝ → ℝ := fun x ↦ 1 / x
  let g : ℝ → ℝ := fun _ ↦ 1
  have hKne : K.Nonempty := ⟨1, Set.mem_Ici.mpr le_rfl⟩
  have hKcl : IsClosed K := isClosed_Ici
  have hKnc : ¬ IsCompact K := by
    intro hKc
    have hbdd : BddAbove K := hKc.bddAbove
    obtain ⟨M, hM⟩ := hbdd
    have hmem : max M 1 + 1 ∈ K := by
      change (1 : ℝ) ≤ max M 1 + 1
      linarith [le_max_right M 1]
    have hle : max M 1 + 1 ≤ M := hM hmem
    linarith [le_max_left M 1]
  have hf : ContinuousOn f K :=
    continuousOn_const.div continuousOn_id fun x hx ↦ by
      have hx1 : (1 : ℝ) ≤ x := hx
      linarith
  have hg : ContinuousOn g K := continuousOn_const
  have hgpos : ∀ x ∈ K, 0 < g x := fun _ _ ↦ zero_lt_one
  have hbdd : ∀ r, BddBelow (dinkelbachObj f g r '' K) := fun r ↦ by
    refine ⟨-r, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hx1 : (1 : ℝ) ≤ x := hx
    have hpos : 0 ≤ 1 / x := div_nonneg zero_le_one (zero_le_one.trans hx1)
    simp only [dinkelbachObj_apply, f, g, mul_one]
    linarith
  have hval0 : dinkelbachVal f g K 0 = 0 := by
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      let xε : ℝ := max 1 (1 / ε)
      have hxε_mem : xε ∈ K := le_max_left 1 (1 / ε)
      have hxε_pos : 0 < xε := lt_of_lt_of_le zero_lt_one hxε_mem
      have hle_val := dinkelbachVal_le_of_mem (hbdd 0) hxε_mem
      have hdiv_le : 1 / xε ≤ ε := by
        rw [div_le_iff₀ hxε_pos]
        have h1 : 1 / ε ≤ xε := le_max_right 1 (1 / ε)
        have h2 : 1 ≤ ε * xε := by
          have hmul := mul_le_mul_of_nonneg_left h1 hε.le
          rwa [mul_one_div_cancel hε.ne'] at hmul
        linarith
      have hobj_le : dinkelbachObj f g 0 xε ≤ ε := by
        simpa [dinkelbachObj_apply, f, g] using hdiv_le
      exact hle_val.trans hobj_le
    · rw [le_dinkelbachVal_iff hKne (hbdd 0)]
      intro x hx
      have hx1 : (1 : ℝ) ≤ x := hx
      simp only [dinkelbachObj_apply, f, g, zero_mul, sub_zero]
      exact div_nonneg zero_le_one (zero_le_one.trans hx1)
  have hno_nonpos : ¬ ∃ x ∈ K, f x / g x ≤ 0 := by
    rintro ⟨x, hx, hle⟩
    have hx1 : (1 : ℝ) ≤ x := hx
    have hpos : 0 < 1 / x := div_pos zero_lt_one (lt_of_lt_of_le zero_lt_one hx1)
    simp only [f, g, div_one] at hle
    linarith
  have hnot_least : ¬ IsLeast ((fun x ↦ f x / g x) '' K) 0 := by
    rintro ⟨⟨x, hx, heq⟩, _⟩
    exact hno_nonpos ⟨x, hx, heq.le⟩
  exact ⟨K, f, g, hKne, hKcl, hKnc, hf, hg, hgpos, hbdd, hval0, hno_nonpos, hnot_least⟩

/-- **Sharpness of strict denominator positivity**: on the nonempty compact interval
$K = [0, 1] \subseteq \mathbb{R}$ with continuous nonnegative denominator $g(x) = x$ (vanishing at
$0 \in K$),
1. for $f_1(x) = 0$, every $r \le 0$ satisfies `dinkelbachVal f₁ g K r = 0`, refuting both
   `StrictAnti` and uniqueness of the Dinkelbach root;
2. for $f_2(x) = -1$, every $r \in \mathbb{R}$ satisfies `dinkelbachVal f₂ g K r ≤ -1 < 0`,
   refuting root existence altogether. -/
theorem exists_zero_denom_dinkelbach_counterexample :
    ∃ (K : Set ℝ) (f₁ f₂ g : ℝ → ℝ),
      K.Nonempty ∧ IsCompact K ∧
      ContinuousOn f₁ K ∧ ContinuousOn f₂ K ∧ ContinuousOn g K ∧
      (∀ x ∈ K, 0 ≤ g x) ∧ (∃ x ∈ K, g x = 0) ∧
      (∀ r ≤ 0, dinkelbachVal f₁ g K r = 0) ∧
      ¬ StrictAnti (dinkelbachVal f₁ g K) ∧
      (∀ r, dinkelbachVal f₂ g K r ≤ -1) ∧
      ¬ (∃ r, dinkelbachVal f₂ g K r = 0) := by
  let K : Set ℝ := Set.Icc 0 1
  let f₁ : ℝ → ℝ := fun _ ↦ 0
  let f₂ : ℝ → ℝ := fun _ ↦ -1
  let g : ℝ → ℝ := fun x ↦ x
  have h0K : (0 : ℝ) ∈ K := ⟨le_rfl, zero_le_one⟩
  have hKne : K.Nonempty := ⟨0, h0K⟩
  have hKc : IsCompact K := isCompact_Icc
  have hf₁ : ContinuousOn f₁ K := continuousOn_const
  have hf₂ : ContinuousOn f₂ K := continuousOn_const
  have hg : ContinuousOn g K := continuousOn_id
  have hgnn : ∀ x ∈ K, 0 ≤ g x := fun _ hx ↦ hx.1
  have hg0 : ∃ x ∈ K, g x = 0 := ⟨0, h0K, rfl⟩
  have hf₁_roots : ∀ r ≤ 0, dinkelbachVal f₁ g K r = 0 := fun r hr ↦ by
    have hmin : IsMinOn (dinkelbachObj f₁ g r) K 0 := fun x hx ↦ by
      simp only [dinkelbachObj_apply, f₁, g, mul_zero, sub_zero, zero_sub]
      exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hr hx.1)
    simpa [f₁, g] using IsMinOn.dinkelbachVal_eq h0K hmin
  have hnot_anti : ¬ StrictAnti (dinkelbachVal f₁ g K) := fun hanti ↦ by
    have hlt := hanti (show (-1 : ℝ) < 0 by norm_num)
    rw [hf₁_roots (-1) (by norm_num), hf₁_roots 0 le_rfl] at hlt
    exact lt_irrefl 0 hlt
  have hf₂_neg : ∀ r, dinkelbachVal f₂ g K r ≤ -1 := fun r ↦ by
    have hle := dinkelbachVal_le_of_mem (bddBelow_image_dinkelbachObj hKc hf₂ hg r) h0K
    simpa [f₂, g] using hle
  have hf₂_no_root : ¬ ∃ r, dinkelbachVal f₂ g K r = 0 := by
    rintro ⟨r, hr⟩
    linarith [hf₂_neg r]
  exact ⟨K, f₁, f₂, g, hKne, hKc, hf₁, hf₂, hg, hgnn, hg0,
    hf₁_roots, hnot_anti, hf₂_neg, hf₂_no_root⟩

end Witnesses

end Optimization
