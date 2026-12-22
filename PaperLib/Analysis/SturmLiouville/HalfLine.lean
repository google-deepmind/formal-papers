module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.ODE.DysonSeries
import TauCeti.Analysis.ODE.Gronwall

/-!
# Half-Line Sturm–Liouville Equations, Wronskians, and Regular Fundamental Pairs

This module develops the general theory of complex-valued second-order Sturm–Liouville equations on
the half-line $[0, \infty)$:
$$-(p(x) u'(x))' - q(x) u(x) = z u(x), \qquad x \in [0, \infty),\; z \in \mathbb{C},$$
with real regular coefficients $p \in C^1([0, \infty))$, $p(x) > 0$, and $q \in C([0, \infty))$.

## Main declarations

* `SturmLiouville.BoundaryParam`, `SturmLiouville.satisfiesBCZero`,
  `SturmLiouville.satisfiesBCZero_iff_det_zero`:
  boundary condition parameter at $x = 0$ (Robin/Neumann $\alpha \in \mathbb{R}$ or Dirichlet
  $\alpha = \infty$) and its linear, conjugation, and determinantal characterizations.
* `SturmLiouville.IsRegularCoeff`, `SturmLiouville.isRegularCoeff_iff`:
  regularity predicate $p \in C^1([0, \infty))$, $p > 0$, $q \in C([0, \infty))$ with derivative
  and continuity projections.
* `SturmLiouville.IsSolOn`, `SturmLiouville.IsSol`, `SturmLiouville.IsSolOn.conj`:
  quasi-derivative solution predicates on intervals $I \subseteq [0, \infty)$ and $[0, \infty)$,
  closure under vector-space operations and complex conjugation, and $C^2$ regularity.
* `SturmLiouville.wronskian`, `SturmLiouville.IsSolOn.wronskian_eq`,
  `SturmLiouville.IsSolOn.eqOn_of_init`,
  `SturmLiouville.IsSolOn.eq_linear_comb_of_wronskian_ne_zero`,
  `SturmLiouville.IsSolOn.wronskian_eq_zero_iff_proportional`:
  weighted Wronskian $\{u, v\} = p(u' v - u v')$, constancy on order-connected intervals,
  Grönwall Cauchy uniqueness, basis expansion, and linear-dependence dichotomy.
* `SturmLiouville.solIVP`, `SturmLiouville.solIVPDeriv`, `SturmLiouville.isSol_solIVP`,
  `SturmLiouville.eqOn_solIVP_of_isSol`, `SturmLiouville.exists_isSol_eqOn_of_isSolOn_Ici`,
  `SturmLiouville.solIVP_conj`, `SturmLiouville.solIVPDeriv_conj`,
  `SturmLiouville.differentiable_solIVP_param`, `SturmLiouville.differentiable_solIVPDeriv_param`:
  global Cauchy IVP existence, uniqueness, tail-to-half-line extension, conjugation symmetry, and
  entire dependence on $z \in \mathbb{C}$.
* `SturmLiouville.regPhi`, `SturmLiouville.regPhiDeriv`, `SturmLiouville.regTheta`,
  `SturmLiouville.regThetaDeriv`, `SturmLiouville.wronskian_regPhi_regTheta`,
  `SturmLiouville.eq_smul_regPhi_of_isSol_of_satisfiesBCZero`,
  `SturmLiouville.IsSolOn.green_identity`,
  `SturmLiouville.neg_im_mul_regPhiDeriv_mul_conj_regPhi`,
  `SturmLiouville.neg_im_mul_regThetaDeriv_mul_conj_regTheta`:
  canonical regular fundamental pair $(\varphi_z, \theta_z)$ with
  $\{\varphi_z, \theta_z\} \equiv 1$, Green's identity, and the imaginary-part boundary identities.
* `SturmLiouville.isRegularCoeff_one_one`, `SturmLiouville.regPhi_one_one_finite_zero_eq`,
  `SturmLiouville.regTheta_one_one_finite_zero_eq`,
  `SturmLiouville.regPhi_one_one_dirichlet_zero_eq`,
  `SturmLiouville.regTheta_one_one_dirichlet_zero_eq`,
  `SturmLiouville.wronskian_regPhi_regTheta_one_one`:
  explicit constant-coefficient example for $p \equiv 1$, $q \equiv 1$ at $z = 0$.

## References

* D. R. Yafaev, *Semiclassical analysis in the limit circle case*, arXiv:2106.04196 (2021)
  (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Set Filter MeasureTheory
open scoped Matrix Matrix.Norms.Operator Nat Topology

namespace SturmLiouville

/-! ### 1. Boundary Condition Parameter at $x = 0$ -/

/-- Self-adjoint boundary condition parameter at $x = 0$: either a finite real parameter
$\alpha \in \mathbb{R}$ encoding $u'(0) = \alpha u(0)$, or `.dirichlet` ($\alpha = \infty$)
encoding $u(0) = 0$. -/
inductive BoundaryParam : Type
  /-- Finite Robin/Neumann boundary condition $u'(0) = \alpha u(0)$. -/
  | finite (α : ℝ)
  /-- Dirichlet boundary condition $u(0) = 0$. -/
  | dirichlet

/-- Predicate asserting that initial data $(u_0, u_1) = (u(0), u'(0)) \in \mathbb{C}^2$ satisfy
the boundary condition specified by `α : BoundaryParam`. -/
@[expose] def satisfiesBCZero (α : BoundaryParam) (u0 u1 : ℂ) : Prop :=
  match α with
  | .finite a => u1 = (a : ℂ) * u0
  | .dirichlet => u0 = 0

/-- Unfolded match formula for `satisfiesBCZero`. -/
theorem satisfiesBCZero_def (α : BoundaryParam) (u0 u1 : ℂ) :
    satisfiesBCZero α u0 u1 =
      match α with
      | .finite a => u1 = (a : ℂ) * u0
      | .dirichlet => u0 = 0 := rfl

@[simp, grind =]
theorem satisfiesBCZero_finite (a : ℝ) (u0 u1 : ℂ) :
    satisfiesBCZero (.finite a) u0 u1 ↔ u1 = (a : ℂ) * u0 := Iff.rfl

@[simp, grind =]
theorem satisfiesBCZero_dirichlet (u0 u1 : ℂ) :
    satisfiesBCZero .dirichlet u0 u1 ↔ u0 = 0 := Iff.rfl

@[simp]
theorem satisfiesBCZero_zero (α : BoundaryParam) : satisfiesBCZero α 0 0 := by
  cases α <;> simp

/-- Closure of `satisfiesBCZero` under addition. -/
theorem satisfiesBCZero_add {α : BoundaryParam} {u0 u1 v0 v1 : ℂ}
    (hu : satisfiesBCZero α u0 u1) (hv : satisfiesBCZero α v0 v1) :
    satisfiesBCZero α (u0 + v0) (u1 + v1) := by
  cases α with
  | finite a => simp only [satisfiesBCZero_finite] at hu hv ⊢; rw [hu, hv]; ring
  | dirichlet => simp only [satisfiesBCZero_dirichlet] at hu hv ⊢; rw [hu, hv, add_zero]

/-- Closure of `satisfiesBCZero` under complex scalar multiplication. -/
theorem satisfiesBCZero_smul {α : BoundaryParam} (c : ℂ) {u0 u1 : ℂ}
    (hu : satisfiesBCZero α u0 u1) : satisfiesBCZero α (c • u0) (c • u1) := by
  cases α with
  | finite a =>
    simp only [satisfiesBCZero_finite, smul_eq_mul] at hu ⊢; rw [hu]; ring
  | dirichlet =>
    simp only [satisfiesBCZero_dirichlet, smul_eq_mul] at hu ⊢; rw [hu, mul_zero]

/-- Closure of `satisfiesBCZero` under complex conjugation (since the boundary parameter is
real). -/
theorem satisfiesBCZero_conj {α : BoundaryParam} {u0 u1 : ℂ}
    (hu : satisfiesBCZero α u0 u1) :
    satisfiesBCZero α (starRingEnd ℂ u0) (starRingEnd ℂ u1) := by
  cases α with
  | finite a =>
    simp only [satisfiesBCZero_finite] at hu ⊢
    rw [hu, map_mul, Complex.conj_ofReal]
  | dirichlet =>
    simp only [satisfiesBCZero_dirichlet] at hu ⊢
    rw [hu, map_zero]

/-- Any two pairs satisfying the same real boundary condition at $0$ have vanishing determinant
$u_1 v_0 - u_0 v_1 = 0$. -/
theorem det_eq_zero_of_satisfiesBCZero {α : BoundaryParam} {u0 u1 v0 v1 : ℂ}
    (hu : satisfiesBCZero α u0 u1) (hv : satisfiesBCZero α v0 v1) :
    u1 * v0 - u0 * v1 = 0 := by
  cases α with
  | finite a => simp only [satisfiesBCZero_finite] at hu hv; rw [hu, hv]; ring
  | dirichlet => simp only [satisfiesBCZero_dirichlet] at hu hv; rw [hu, hv]; ring

/-- Relative to any nontrivial reference pair $(v_0, v_1)$ satisfying the boundary condition `α`,
a pair $(u_0, u_1)$ satisfies `α` if and only if $u_1 v_0 - u_0 v_1 = 0$. -/
theorem satisfiesBCZero_iff_det_zero {α : BoundaryParam} {u0 u1 v0 v1 : ℂ}
    (hv : satisfiesBCZero α v0 v1) (hne : v0 ≠ 0 ∨ v1 ≠ 0) :
    satisfiesBCZero α u0 u1 ↔ u1 * v0 - u0 * v1 = 0 := by
  refine ⟨fun hu ↦ det_eq_zero_of_satisfiesBCZero hu hv, fun hdet ↦ ?_⟩
  cases α with
  | finite a =>
    simp only [satisfiesBCZero_finite] at hv ⊢
    have hv0 : v0 ≠ 0 := by
      rcases hne with h | h
      · exact h
      · intro h0; rw [h0, mul_zero] at hv; exact h hv
    have hmul : (u1 - (a : ℂ) * u0) * v0 = 0 := by
      calc (u1 - (a : ℂ) * u0) * v0 = u1 * v0 - u0 * ((a : ℂ) * v0) := by ring
        _ = u1 * v0 - u0 * v1 := by rw [← hv]
        _ = 0 := hdet
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hv0)
  | dirichlet =>
    simp only [satisfiesBCZero_dirichlet] at hv ⊢
    have hv1 : v1 ≠ 0 := hne.resolve_left (not_not.mpr hv)
    rw [hv, mul_zero, zero_sub, neg_eq_zero] at hdet
    exact (mul_eq_zero.mp hdet).resolve_right hv1

/-! ### 2. Coefficient Regularity on $[0, \infty)$ -/

/-- Regularity assumptions on the real Sturm–Liouville coefficients $p, q : \mathbb{R} \to
\mathbb{R}$ on $[0, \infty)$: $p > 0$, $p \in C^1([0, \infty))$, and $q \in C([0, \infty))$. -/
structure IsRegularCoeff (p q : ℝ → ℝ) : Prop where
  /-- Strict positivity $p(x) > 0$ on $[0, \infty)$. -/
  hp_pos : ∀ x ∈ Set.Ici (0 : ℝ), 0 < p x
  /-- Continuous differentiability $p \in C^1([0, \infty))$. -/
  hp_contDiff : ContDiffOn ℝ 1 p (Set.Ici 0)
  /-- Continuity $q \in C([0, \infty))$. -/
  hq_cont : ContinuousOn q (Set.Ici 0)

theorem isRegularCoeff_iff {p q : ℝ → ℝ} :
    IsRegularCoeff p q ↔
      (∀ x ∈ Set.Ici (0 : ℝ), 0 < p x) ∧
        ContDiffOn ℝ 1 p (Set.Ici 0) ∧ ContinuousOn q (Set.Ici 0) :=
  ⟨fun h ↦ ⟨h.hp_pos, h.hp_contDiff, h.hq_cont⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

namespace IsRegularCoeff

/-- Continuity of $p$ on $[0, \infty)$. -/
theorem continuousOn_p {p q : ℝ → ℝ} (h : IsRegularCoeff p q) : ContinuousOn p (Set.Ici 0) :=
  h.hp_contDiff.continuousOn

/-- Continuity of $q$ on $[0, \infty)$. -/
theorem continuousOn_q {p q : ℝ → ℝ} (h : IsRegularCoeff p q) : ContinuousOn q (Set.Ici 0) :=
  h.hq_cont

/-- Pointwise positivity $0 < p(x)$ for $x \ge 0$. -/
theorem pos_p {p q : ℝ → ℝ} (h : IsRegularCoeff p q) {x : ℝ} (hx : x ∈ Set.Ici (0 : ℝ)) :
    0 < p x := h.hp_pos x hx

/-- Pointwise nonvanishing $p(x) \ne 0$ for $x \ge 0$. -/
theorem ne_zero_p {p q : ℝ → ℝ} (h : IsRegularCoeff p q) {x : ℝ} (hx : x ∈ Set.Ici (0 : ℝ)) :
    p x ≠ 0 := (h.pos_p hx).ne'

/-- Within-$[0, \infty)$ differentiability of $p$ at every $x \ge 0$. -/
theorem hasDerivWithinAt_p {p q : ℝ → ℝ} (h : IsRegularCoeff p q) {x : ℝ}
    (hx : x ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt p (derivWithin p (Set.Ici 0) x) (Set.Ici 0) x :=
  (((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mp h.hp_contDiff).1 x hx).hasDerivWithinAt

/-- Continuity of `derivWithin p (Set.Ici 0)` on $[0, \infty)$. -/
theorem continuousOn_derivWithin_p {p q : ℝ → ℝ} (h : IsRegularCoeff p q) :
    ContinuousOn (derivWithin p (Set.Ici 0)) (Set.Ici 0) :=
  h.hp_contDiff.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl

end IsRegularCoeff

/-! ### 3. Half-Line Sturm–Liouville Solution Predicates -/

/-- A pair $(u, u')$ is a quasi-derivative solution of $-(p u')' - q u = z u$ on `I` if at every
$x \in I$, $u$ has derivative $u'(x)$ within $I$ and $p u'$ has derivative $-(q(x) + z) u(x)$
within $I$. -/
@[expose] def IsSolOn (p q : ℝ → ℝ) (z : ℂ) (I : Set ℝ) (u u' : ℝ → ℂ) : Prop :=
  ∀ x ∈ I, HasDerivWithinAt u (u' x) I x ∧
    HasDerivWithinAt (fun t ↦ (p t : ℂ) * u' t) (-((q x : ℂ) + z) * u x) I x

/-- Definitional formula for `IsSolOn`. -/
theorem isSolOn_def (p q : ℝ → ℝ) (z : ℂ) (I : Set ℝ) (u u' : ℝ → ℂ) :
    IsSolOn p q z I u u' =
      (∀ x ∈ I, HasDerivWithinAt u (u' x) I x ∧
        HasDerivWithinAt (fun t ↦ (p t : ℂ) * u' t) (-((q x : ℂ) + z) * u x) I x) := rfl

theorem isSolOn_iff (p q : ℝ → ℝ) (z : ℂ) (I : Set ℝ) (u u' : ℝ → ℂ) :
    IsSolOn p q z I u u' ↔
      ∀ x ∈ I, HasDerivWithinAt u (u' x) I x ∧
        HasDerivWithinAt (fun t ↦ (p t : ℂ) * u' t) (-((q x : ℂ) + z) * u x) I x := Iff.rfl

/-- A global half-line solution of $-(p u')' - q u = z u$ on $[0, \infty)$. -/
@[expose] def IsSol (p q : ℝ → ℝ) (z : ℂ) (u u' : ℝ → ℂ) : Prop :=
  IsSolOn p q z (Set.Ici 0) u u'

/-- Definitional formula for `IsSol`. -/
theorem isSol_def (p q : ℝ → ℝ) (z : ℂ) (u u' : ℝ → ℂ) :
    IsSol p q z u u' = IsSolOn p q z (Set.Ici 0) u u' := rfl

theorem isSol_iff (p q : ℝ → ℝ) (z : ℂ) (u u' : ℝ → ℂ) :
    IsSol p q z u u' ↔ IsSolOn p q z (Set.Ici 0) u u' := Iff.rfl

namespace IsSolOn

/-- Restriction of a Sturm–Liouville solution to a smaller domain. -/
theorem mono {p q : ℝ → ℝ} {z : ℂ} {I J : Set ℝ} {u u' : ℝ → ℂ}
    (h : IsSolOn p q z I u u') (hJI : J ⊆ I) : IsSolOn p q z J u u' := fun x hx ↦
  ⟨(h x (hJI hx)).1.mono hJI, (h x (hJI hx)).2.mono hJI⟩

/-- The identically zero pair $(0, 0)$ solves $-(p u')' - q u = z u$ on any set. -/
theorem zero (p q : ℝ → ℝ) (z : ℂ) (I : Set ℝ) : IsSolOn p q z I 0 0 := fun x _ ↦
  ⟨hasDerivWithinAt_const x I (0 : ℂ), by
    simpa only [Pi.zero_apply, mul_zero] using hasDerivWithinAt_const x I (0 : ℂ)⟩

/-- Linearity: the sum of two solutions at the same spectral parameter $z$ is a solution. -/
theorem add {p q : ℝ → ℝ} {z : ℂ} {I : Set ℝ} {u u' v v' : ℝ → ℂ}
    (hu : IsSolOn p q z I u u') (hv : IsSolOn p q z I v v') :
    IsSolOn p q z I (u + v) (u' + v') := fun x hx ↦ by
  refine ⟨(hu x hx).1.add (hv x hx).1, ?_⟩
  have h2 := ((hu x hx).2.add (hv x hx).2).congr_deriv
    (show -((q x : ℂ) + z) * u x + -((q x : ℂ) + z) * v x = -((q x : ℂ) + z) * (u + v) x by
      simp only [Pi.add_apply]; ring)
  exact h2.congr (fun t _ ↦ by simp only [Pi.add_apply]; ring) (by simp only [Pi.add_apply]; ring)

/-- Negation of a solution is a solution. -/
theorem neg {p q : ℝ → ℝ} {z : ℂ} {I : Set ℝ} {u u' : ℝ → ℂ}
    (hu : IsSolOn p q z I u u') : IsSolOn p q z I (-u) (-u') := fun x hx ↦ by
  refine ⟨(hu x hx).1.neg, ?_⟩
  have h2 := (hu x hx).2.neg.congr_deriv
    (show -(-((q x : ℂ) + z) * u x) = -((q x : ℂ) + z) * (-u) x by
      simp only [Pi.neg_apply]; ring)
  exact h2.congr (fun t _ ↦ by simp only [Pi.neg_apply]; ring) (by simp only [Pi.neg_apply]; ring)

/-- Difference of two solutions at the same spectral parameter $z$ is a solution. -/
theorem sub {p q : ℝ → ℝ} {z : ℂ} {I : Set ℝ} {u u' v v' : ℝ → ℂ}
    (hu : IsSolOn p q z I u u') (hv : IsSolOn p q z I v v') :
    IsSolOn p q z I (u - v) (u' - v') := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

/-- Constant scalar multiples of a solution are solutions. -/
theorem const_mul {p q : ℝ → ℝ} {z : ℂ} {I : Set ℝ} {u u' : ℝ → ℂ}
    (hu : IsSolOn p q z I u u') (c : ℂ) :
    IsSolOn p q z I (fun x ↦ c * u x) (fun x ↦ c * u' x) := fun x hx ↦ by
  refine ⟨(hu x hx).1.const_mul c, ?_⟩
  have h2 := ((hu x hx).2.const_mul c).congr_deriv
    (show c * (-((q x : ℂ) + z) * u x) = -((q x : ℂ) + z) * (c * u x) by ring)
  exact h2.congr (fun t _ ↦ by ring) (by ring)

/-- Continuity of $u$ on $I$ for any solution $(u, u')$. -/
theorem continuousOn_u {p q : ℝ → ℝ} {z : ℂ} {I : Set ℝ} {u u' : ℝ → ℂ}
    (hu : IsSolOn p q z I u u') : ContinuousOn u I :=
  fun x hx ↦ (hu x hx).1.continuousWithinAt

/-- Continuity of $u'$ on $I$ when $p$ is continuous and strictly positive on $I$. -/
theorem continuousOn_u' {p q : ℝ → ℝ} {z : ℂ} {I : Set ℝ} {u u' : ℝ → ℂ}
    (hu : IsSolOn p q z I u u') (hp_cont : ContinuousOn p I)
    (hp_pos : ∀ x ∈ I, 0 < p x) : ContinuousOn u' I := by
  have hpu' : ContinuousOn (fun t ↦ (p t : ℂ) * u' t) I :=
    fun x hx ↦ (hu x hx).2.continuousWithinAt
  have hp_c : ContinuousOn (fun t ↦ (p t : ℂ)) I :=
    Complex.continuous_ofReal.comp_continuousOn hp_cont
  have hdiv : ContinuousOn (fun t ↦ ((p t : ℂ) * u' t) / (p t : ℂ)) I :=
    hpu'.div hp_c fun x hx ↦ Complex.ofReal_ne_zero.mpr (hp_pos x hx).ne'
  exact hdiv.congr fun x hx ↦
    (mul_div_cancel_left₀ (u' x) (Complex.ofReal_ne_zero.mpr (hp_pos x hx).ne')).symm

/-- At any interior point $x > 0$ of $[0, \infty)$, a half-line solution has two-sided
derivatives. -/
theorem hasDerivAt_of_pos {p q : ℝ → ℝ} {z : ℂ} {I : Set ℝ} {u u' : ℝ → ℂ}
    (hu : IsSolOn p q z I u u') (hI : Set.Ici (0 : ℝ) ⊆ I) {x : ℝ} (hx : 0 < x) :
    HasDerivAt u (u' x) x ∧
      HasDerivAt (fun t ↦ (p t : ℂ) * u' t) (-((q x : ℂ) + z) * u x) x := by
  have hmem : I ∈ 𝓝 x := Filter.mem_of_superset (Ici_mem_nhds hx) hI
  exact ⟨(hu x (hI hx.le)).1.hasDerivAt hmem, (hu x (hI hx.le)).2.hasDerivAt hmem⟩

/-- Under regular coefficients, $u'$ is differentiable within $I \subseteq [0, \infty)$ with
derivative $(-(q(x) + z) u(x) - p'(x) u'(x)) / p(x)$. -/
theorem hasDerivWithinAt_u' {p q : ℝ → ℝ} {z : ℂ} {I : Set ℝ} {u u' : ℝ → ℂ}
    (hu : IsSolOn p q z I u u') (hI : I ⊆ Set.Ici (0 : ℝ))
    (hcoeff : IsRegularCoeff p q) {x : ℝ} (hx : x ∈ I) :
    HasDerivWithinAt u'
      ((-((q x : ℂ) + z) * u x - ((derivWithin p (Set.Ici 0) x : ℝ) : ℂ) * u' x) / (p x : ℂ))
      I x := by
  have hpc :
      HasDerivWithinAt (fun t ↦ (p t : ℂ)) ((derivWithin p (Set.Ici 0) x : ℝ) : ℂ) I x :=
    (hcoeff.hasDerivWithinAt_p (hI hx)).ofReal_comp.mono hI
  have hpne : (p x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hcoeff.ne_zero_p (hI hx))
  have hdiv := (hu x hx).2.div hpc hpne
  have hcongr :
      HasDerivWithinAt u'
        ((-((q x : ℂ) + z) * u x * (p x : ℂ) -
            (p x : ℂ) * u' x * ((derivWithin p (Set.Ici 0) x : ℝ) : ℂ)) / (p x : ℂ) ^ 2) I x :=
    hdiv.congr
      (fun t ht ↦ (mul_div_cancel_left₀ (u' t)
        (Complex.ofReal_ne_zero.mpr (hcoeff.ne_zero_p (hI ht)))).symm)
      (mul_div_cancel_left₀ (u' x) hpne).symm
  exact hcongr.congr_deriv (by field_simp [hpne])

/-- Complex conjugation maps solutions at spectral parameter $z$ to solutions at
$\overline{z}$. -/
theorem conj {p q : ℝ → ℝ} {z : ℂ} {I : Set ℝ} {u u' : ℝ → ℂ}
    (hu : IsSolOn p q z I u u') :
    IsSolOn p q (starRingEnd ℂ z) I (fun x ↦ starRingEnd ℂ (u x))
      (fun x ↦ starRingEnd ℂ (u' x)) := fun x hx ↦ by
  refine ⟨(hu x hx).1.star, ?_⟩
  have h2 := (hu x hx).2.star
  have hfun : (fun t ↦ star ((p t : ℂ) * u' t)) = fun t ↦ (p t : ℂ) * starRingEnd ℂ (u' t) := by
    ext t; simp [Complex.conj_ofReal]
  rw [hfun] at h2
  exact h2.congr_deriv (by simp [Complex.conj_ofReal])

end IsSolOn

/-! ### 4. Weighted Wronskian and Uniqueness on Order-Connected Intervals -/

/-- The weighted Sturm–Liouville Wronskian $\{u, v\}(x) = p(x)(u'(x) v(x) - u(x) v'(x))$. -/
@[expose] def wronskian (p : ℝ → ℝ) (u u' v v' : ℝ → ℂ) (x : ℝ) : ℂ :=
  (p x : ℂ) * (u' x * v x - u x * v' x)

/-- Definitional formula for `wronskian`. -/
theorem wronskian_def (p : ℝ → ℝ) (u u' v v' : ℝ → ℂ) :
    wronskian p u u' v v' = fun x ↦ (p x : ℂ) * (u' x * v x - u x * v' x) := rfl

@[simp, grind =]
theorem wronskian_apply (p : ℝ → ℝ) (u u' v v' : ℝ → ℂ) (x : ℝ) :
    wronskian p u u' v v' x = (p x : ℂ) * (u' x * v x - u x * v' x) := rfl

/-- Self-Wronskian $\{u, u\}(x) = 0$. -/
theorem wronskian_self (p : ℝ → ℝ) (u u' : ℝ → ℂ) (x : ℝ) :
    wronskian p u u' u u' x = 0 := by
  simp only [wronskian_apply]; ring

/-- Antisymmetry of the weighted Wronskian. -/
theorem wronskian_swap (p : ℝ → ℝ) (u u' v v' : ℝ → ℂ) (x : ℝ) :
    wronskian p v v' u u' x = -wronskian p u u' v v' x := by
  simp only [wronskian_apply]; ring

/-- Additivity of the weighted Wronskian in its first pair. -/
theorem wronskian_add_left (p : ℝ → ℝ) (u₁ u₁' u₂ u₂' v v' : ℝ → ℂ) (x : ℝ) :
    wronskian p (u₁ + u₂) (u₁' + u₂') v v' x =
      wronskian p u₁ u₁' v v' x + wronskian p u₂ u₂' v v' x := by
  simp only [wronskian_apply, Pi.add_apply]; ring

/-- Additivity of the weighted Wronskian in its second pair. -/
theorem wronskian_add_right (p : ℝ → ℝ) (u u' v₁ v₁' v₂ v₂' : ℝ → ℂ) (x : ℝ) :
    wronskian p u u' (v₁ + v₂) (v₁' + v₂') x =
      wronskian p u u' v₁ v₁' x + wronskian p u u' v₂ v₂' x := by
  simp only [wronskian_apply, Pi.add_apply]; ring

/-- Scalar homogeneity of the weighted Wronskian in its first pair. -/
theorem wronskian_smul_left (p : ℝ → ℝ) (c : ℂ) (u u' v v' : ℝ → ℂ) (x : ℝ) :
    wronskian p (c • u) (c • u') v v' x = c * wronskian p u u' v v' x := by
  simp only [wronskian_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Scalar homogeneity of the weighted Wronskian in its second pair. -/
theorem wronskian_smul_right (p : ℝ → ℝ) (c : ℂ) (u u' v v' : ℝ → ℂ) (x : ℝ) :
    wronskian p u u' (c • v) (c • v') x = c * wronskian p u u' v v' x := by
  simp only [wronskian_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Complex conjugation commutes with the weighted Wronskian (since $p$ is real-valued). -/
theorem wronskian_conj (p : ℝ → ℝ) (u u' v v' : ℝ → ℂ) (x : ℝ) :
    wronskian p (fun t ↦ starRingEnd ℂ (u t)) (fun t ↦ starRingEnd ℂ (u' t))
      (fun t ↦ starRingEnd ℂ (v t)) (fun t ↦ starRingEnd ℂ (v' t)) x =
      starRingEnd ℂ (wronskian p u u' v v' x) := by
  simp only [wronskian_apply, map_mul, map_sub, Complex.conj_ofReal]

private lemma hasDerivWithinAt_wronskian {p q : ℝ → ℝ} {z w : ℂ} {I : Set ℝ}
    {u u' v v' : ℝ → ℂ} (hu : IsSolOn p q z I u u') (hv : IsSolOn p q w I v v')
    {x : ℝ} (hx : x ∈ I) :
    HasDerivWithinAt (wronskian p u u' v v') (-(z - w) * (u x * v x)) I x := by
  have h1 : HasDerivWithinAt (fun t ↦ ((p t : ℂ) * u' t) * v t - u t * ((p t : ℂ) * v' t))
      ((-(q x : ℂ) - z) * u x * v x + (p x : ℂ) * u' x * v' x -
        (u' x * ((p x : ℂ) * v' x) + u x * ((-(q x : ℂ) - w) * v x))) I x := by
    have ha := (hu x hx).2.mul (hv x hx).1
    have hb := (hu x hx).1.mul (hv x hx).2
    exact (ha.sub hb).congr_deriv (by ring)
  have hfun : (fun t ↦ ((p t : ℂ) * u' t) * v t - u t * ((p t : ℂ) * v' t)) =
      wronskian p u u' v v' := by
    ext t; simp only [wronskian_apply]; ring
  rw [hfun] at h1
  exact h1.congr_deriv (by ring)

namespace IsSolOn

/-- **Constancy of the weighted Wronskian.** For any two solutions of $-(p u')' - q u = z u$ on
an order-connected interval $I$, $\{u, v\}(x) = \{u, v\}(y)$ for all $x, y \in I$. -/
theorem wronskian_eq {p q : ℝ → ℝ} {z : ℂ} {I : Set ℝ} (hI : I.OrdConnected)
    {u u' v v' : ℝ → ℂ} (hu : IsSolOn p q z I u u') (hv : IsSolOn p q z I v v')
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    wronskian p u u' v v' x = wronskian p u u' v v' y := by
  have hsub : uIcc x y ⊆ I := hI.uIcc_subset hx hy
  have hderiv : ∀ t ∈ uIcc x y, HasDerivWithinAt (wronskian p u u' v v') 0 (uIcc x y) t := by
    intro t ht
    simpa only [sub_self, neg_zero, zero_mul] using
      (hasDerivWithinAt_wronskian (hu.mono hsub) (hv.mono hsub) ht)
  have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv
    (fun _ _ ↦ norm_zero.le) (convex_uIcc x y) right_mem_uIcc left_mem_uIcc
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle

/-- **Cauchy uniqueness on order-connected intervals.** Two solutions on an order-connected
interval $I \subseteq [0, \infty)$ under regular coefficients that agree in value and derivative
at a single point $x_0 \in I$ coincide everywhere on $I$. -/
theorem eqOn_of_init {p q : ℝ → ℝ} {z : ℂ} {I : Set ℝ} (hI : I.OrdConnected)
    (hI0 : I ⊆ Set.Ici (0 : ℝ)) (hcoeff : IsRegularCoeff p q)
    {u u' v v' : ℝ → ℂ} (hu : IsSolOn p q z I u u') (hv : IsSolOn p q z I v v')
    {x₀ : ℝ} (hx₀ : x₀ ∈ I) (h0 : u x₀ = v x₀) (h1 : u' x₀ = v' x₀) :
    Set.EqOn u v I ∧ Set.EqOn u' v' I := by
  let w : ℝ → ℂ := u - v
  let w' : ℝ → ℂ := u' - v'
  have hw : IsSolOn p q z I w w' := hu.sub hv
  have hzero : ∀ x ∈ I, w x = 0 ∧ w' x = 0 := fun x hx ↦ by
    let a : ℝ := min x₀ x
    let b : ℝ := max x₀ x
    have hsub : Icc a b ⊆ I := hI.uIcc_subset hx₀ hx
    have hsub0 : Icc a b ⊆ Set.Ici (0 : ℝ) := hsub.trans hI0
    let Y : ℝ → ℂ × ℂ := fun t ↦ (w t, (p t : ℂ) * w' t)
    let Y' : ℝ → ℂ × ℂ := fun t ↦ (w' t, -((q t : ℂ) + z) * w t)
    have hY_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt Y (Y' t) (Icc a b) t := fun t ht ↦
      ((hw t (hsub ht)).1.mono hsub).prodMk ((hw t (hsub ht)).2.mono hsub)
    have hpinv_cont : ContinuousOn (fun t ↦ (p t)⁻¹) (Icc a b) :=
      (hcoeff.continuousOn_p.mono hsub0).inv₀ fun t ht ↦ hcoeff.ne_zero_p (hsub0 ht)
    have hqz_cont : ContinuousOn (fun t ↦ -((q t : ℂ) + z)) (Icc a b) :=
      ((Complex.continuous_ofReal.comp_continuousOn (hcoeff.continuousOn_q.mono hsub0)).add
        continuousOn_const).neg
    obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hpinv_cont
    obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hqz_cont
    let K : ℝ := max C₁ C₂
    have hbound : ∀ t ∈ Icc a b, ‖Y' t‖ ≤ K * ‖Y t‖ := fun t ht ↦ by
      have hp_pos : 0 < p t := hcoeff.pos_p (hsub0 ht)
      have hp_ne : (p t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp_pos.ne'
      have hfst : ‖w' t‖ ≤ K * ‖Y t‖ := by
        have hw'_eq : w' t = ((p t)⁻¹ : ℝ) * ((p t : ℂ) * w' t) := by
          rw [Complex.ofReal_inv, ← mul_assoc, inv_mul_cancel₀ hp_ne, one_mul]
        calc ‖w' t‖ = ‖((p t)⁻¹ : ℝ) * ((p t : ℂ) * w' t)‖ := congrArg norm hw'_eq
          _ = ‖(p t)⁻¹‖ * ‖(p t : ℂ) * w' t‖ := by rw [norm_mul, Complex.norm_real]
          _ ≤ C₁ * ‖Y t‖ :=
              mul_le_mul (hC₁ t ht) (norm_snd_le (Y t)) (norm_nonneg _)
                ((norm_nonneg _).trans (hC₁ t ht))
          _ ≤ K * ‖Y t‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      have hsnd : ‖-((q t : ℂ) + z) * w t‖ ≤ K * ‖Y t‖ :=
        calc ‖-((q t : ℂ) + z) * w t‖ = ‖-((q t : ℂ) + z)‖ * ‖w t‖ := norm_mul _ _
          _ ≤ C₂ * ‖Y t‖ :=
              mul_le_mul (hC₂ t ht) (norm_fst_le (Y t)) (norm_nonneg _)
                ((norm_nonneg _).trans (hC₂ t ht))
          _ ≤ K * ‖Y t‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
      exact (Prod.norm_def (Y' t)).le.trans (max_le hfst hsnd)
    have hY0 : Y x₀ = 0 := Prod.ext (sub_eq_zero.mpr h0) (by
      simp only [Y, w', Pi.sub_apply, sub_eq_zero.mpr h1, mul_zero, Prod.snd_zero])
    have hx₀_mem : x₀ ∈ Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
    have hx_mem : x ∈ Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
    have hYx : Y x = 0 :=
      TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc hY_deriv hbound hx₀_mem hY0 x hx_mem
    have hwx : w x = 0 := congrArg Prod.fst hYx
    have hpw'x : (p x : ℂ) * w' x = 0 := congrArg Prod.snd hYx
    exact ⟨hwx, (mul_eq_zero.mp hpw'x).resolve_left
      (Complex.ofReal_ne_zero.mpr (hcoeff.ne_zero_p (hI0 hx)))⟩
  exact ⟨fun x hx ↦ sub_eq_zero.mp (hzero x hx).1, fun x hx ↦ sub_eq_zero.mp (hzero x hx).2⟩

/-- **Basis expansion.** When two solutions $(u, u')$ and $(v, v')$ have nonvanishing Wronskian at
$x_0 \in I$, every solution $(f, f')$ on $I$ equals the linear combination
$\frac{\{f, v\}}{\{u, v\}} u - \frac{\{f, u\}}{\{u, v\}} v$ together with its derivative. -/
theorem eq_linear_comb_of_wronskian_ne_zero {p q : ℝ → ℝ} {z : ℂ} {I : Set ℝ}
    (hI : I.OrdConnected) (hI0 : I ⊆ Set.Ici (0 : ℝ)) (hcoeff : IsRegularCoeff p q)
    {u u' v v' f f' : ℝ → ℂ} (hu : IsSolOn p q z I u u') (hv : IsSolOn p q z I v v')
    (hf : IsSolOn p q z I f f') {x₀ : ℝ} (hx₀ : x₀ ∈ I)
    (hW : wronskian p u u' v v' x₀ ≠ 0) :
    Set.EqOn f
      (fun x ↦ (wronskian p f f' v v' x₀ / wronskian p u u' v v' x₀) * u x -
        (wronskian p f f' u u' x₀ / wronskian p u u' v v' x₀) * v x) I ∧
    Set.EqOn f'
      (fun x ↦ (wronskian p f f' v v' x₀ / wronskian p u u' v v' x₀) * u' x -
        (wronskian p f f' u u' x₀ / wronskian p u u' v v' x₀) * v' x) I := by
  let c₁ : ℂ := wronskian p f f' v v' x₀ / wronskian p u u' v v' x₀
  let c₂ : ℂ := wronskian p f f' u u' x₀ / wronskian p u u' v v' x₀
  have hcomb : IsSolOn p q z I (fun x ↦ c₁ * u x - c₂ * v x) (fun x ↦ c₁ * u' x - c₂ * v' x) :=
    (hu.const_mul c₁).sub (hv.const_mul c₂)
  refine hf.eqOn_of_init hI hI0 hcoeff hcomb hx₀ ?_ ?_
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, eq_div_iff hW]
    simp only [wronskian_apply]
    ring
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, eq_div_iff hW]
    simp only [wronskian_apply]
    ring

/-- **Linear-dependence dichotomy.** On an order-connected interval $I \subseteq [0, \infty)$ under
regular coefficients, the Wronskian of two solutions vanishes at $x_0 \in I$ if and only if they
satisfy a nontrivial linear dependence $c_1 (u, u') + c_2 (v, v') = 0$ on $I$. -/
theorem wronskian_eq_zero_iff_proportional {p q : ℝ → ℝ} {z : ℂ} {I : Set ℝ}
    (hI : I.OrdConnected) (hI0 : I ⊆ Set.Ici (0 : ℝ)) (hcoeff : IsRegularCoeff p q)
    {u u' v v' : ℝ → ℂ} (hu : IsSolOn p q z I u u') (hv : IsSolOn p q z I v v')
    {x₀ : ℝ} (hx₀ : x₀ ∈ I) :
    wronskian p u u' v v' x₀ = 0 ↔
      ∃ c₁ c₂ : ℂ, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧
        ∀ x ∈ I, c₁ * u x + c₂ * v x = 0 ∧ c₁ * u' x + c₂ * v' x = 0 := by
  constructor
  · intro hW
    have hpne : (p x₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hcoeff.ne_zero_p (hI0 hx₀))
    have hdet : u' x₀ * v x₀ - u x₀ * v' x₀ = 0 :=
      (mul_eq_zero.mp hW).resolve_left hpne
    by_cases hu0 : u x₀ = 0
    · by_cases hu1 : u' x₀ = 0
      · refine ⟨1, 0, Or.inl one_ne_zero, fun x hx ↦ ?_⟩
        have hzero := hu.eqOn_of_init hI hI0 hcoeff (IsSolOn.zero p q z I) hx₀ hu0 hu1
        simp [hzero.1 hx, hzero.2 hx]
      · refine ⟨v' x₀, -u' x₀, Or.inr (neg_ne_zero.mpr hu1), fun x hx ↦ ?_⟩
        have hcomb := (hu.const_mul (v' x₀)).add (hv.const_mul (-u' x₀))
        have hzero := hcomb.eqOn_of_init hI hI0 hcoeff (IsSolOn.zero p q z I) hx₀
          (by simp only [Pi.add_apply, Pi.zero_apply]; linear_combination -hdet)
          (by simp only [Pi.add_apply, Pi.zero_apply]; ring)
        exact ⟨hzero.1 hx, hzero.2 hx⟩
    · refine ⟨v x₀, -u x₀, Or.inr (neg_ne_zero.mpr hu0), fun x hx ↦ ?_⟩
      have hcomb := (hu.const_mul (v x₀)).add (hv.const_mul (-u x₀))
      have hzero := hcomb.eqOn_of_init hI hI0 hcoeff (IsSolOn.zero p q z I) hx₀
        (by simp only [Pi.add_apply, Pi.zero_apply]; ring)
        (by simp only [Pi.add_apply, Pi.zero_apply]; linear_combination hdet)
      exact ⟨hzero.1 hx, hzero.2 hx⟩
  · rintro ⟨c₁, c₂, hne, hdep⟩
    obtain ⟨h0, h1⟩ := hdep x₀ hx₀
    simp only [wronskian_apply]
    rcases hne with hc1 | hc2
    · have hdet : c₁ * (u' x₀ * v x₀ - u x₀ * v' x₀) = 0 := by
        calc c₁ * (u' x₀ * v x₀ - u x₀ * v' x₀)
            = (c₁ * u' x₀ + c₂ * v' x₀) * v x₀ - (c₁ * u x₀ + c₂ * v x₀) * v' x₀ := by ring
          _ = 0 := by rw [h0, h1]; ring
      rw [(mul_eq_zero.mp hdet).resolve_left hc1, mul_zero]
    · have hdet : c₂ * (u' x₀ * v x₀ - u x₀ * v' x₀) = 0 := by
        calc c₂ * (u' x₀ * v x₀ - u x₀ * v' x₀)
            = u' x₀ * (c₁ * u x₀ + c₂ * v x₀) - u x₀ * (c₁ * u' x₀ + c₂ * v' x₀) := by ring
          _ = 0 := by rw [h0, h1]; ring
      rw [(mul_eq_zero.mp hdet).resolve_left hc2, mul_zero]

end IsSolOn

/-! ### 5. Global Cauchy IVP Existence, Uniqueness, Extension, and Entire Dependence -/

private def slMatrix (p q : ℝ → ℝ) (z : ℂ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then ((p (max x 0) : ℂ))⁻¹
    else if i = 1 ∧ j = 0 then -((q (max x 0) : ℂ) + z)
    else 0

private lemma slMatrix_apply (p q : ℝ → ℝ) (z : ℂ) (x : ℝ) (i j : Fin 2) :
    slMatrix p q z x i j =
      if i = 0 ∧ j = 1 then ((p (max x 0) : ℂ))⁻¹
      else if i = 1 ∧ j = 0 then -((q (max x 0) : ℂ) + z)
      else 0 := rfl

private def slMatrixBase (p q : ℝ → ℝ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  slMatrix p q 0 x

private def slMatrixStep : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then (-1 : ℂ) else 0

private lemma slMatrix_eq_affine (p q : ℝ → ℝ) (z : ℂ) (x : ℝ) :
    slMatrix p q z x = slMatrixBase p q x + z • slMatrixStep := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [slMatrix, slMatrixBase, slMatrixStep]
  ring

private lemma continuous_slMatrix {p q : ℝ → ℝ} (hcoeff : IsRegularCoeff p q) (z : ℂ) :
    Continuous (slMatrix p q z) := by
  have hclamp : Continuous (fun x : ℝ ↦ max x 0) := continuous_id.max continuous_const
  have hp_cl : Continuous (fun x : ℝ ↦ (p (max x 0) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (hcoeff.continuousOn_p.comp_continuous hclamp fun x ↦ le_max_right x 0)
  have hq_cl : Continuous (fun x : ℝ ↦ (q (max x 0) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (hcoeff.continuousOn_q.comp_continuous hclamp fun x ↦ le_max_right x 0)
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  fin_cases i <;> fin_cases j
  · simp only [slMatrix_apply, Fin.isValue]
    exact continuous_const
  · simp only [slMatrix_apply, Fin.isValue]
    exact hp_cl.inv₀ fun x ↦
      Complex.ofReal_ne_zero.mpr (hcoeff.ne_zero_p (le_max_right x 0))
  · simp only [slMatrix_apply, Fin.isValue]
    exact (hq_cl.add continuous_const).neg
  · simp only [slMatrix_apply, Fin.isValue]
    exact continuous_const

private def slProp (p q : ℝ → ℝ) (z : ℂ) (x x₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.dysonSeriesLeft (slMatrix p q z) x * TauCeti.dysonSeries (-(slMatrix p q z)) x₀

private def matrixEntryCLM (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ →L[𝕜] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun A ↦ by
      change ‖A i j‖ ≤ 1 * ‖A‖
      simpa only [one_mul] using Matrix.norm_apply_le_linfty_opNorm A i j)

private def matrixTransposeCLM : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.mkContinuous
    { toFun := Matrix.transpose
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    2 (fun A ↦ by
      change ‖Aᵀ‖ ≤ 2 * ‖A‖
      rw [Matrix.linfty_opNorm_def]
      have hle : ∀ i : Fin 2, ∑ j : Fin 2, ‖Aᵀ i j‖₊ ≤ 2 * ‖A‖₊ := fun i ↦ by
        calc ∑ j : Fin 2, ‖A j i‖₊ ≤ ∑ _ : Fin 2, ‖A‖₊ :=
              Finset.sum_le_sum fun j _ ↦ Matrix.nnNorm_apply_le_linfty_opNNNorm A j i
          _ = 2 * ‖A‖₊ := by simp [two_mul]
      have hsup : (Finset.univ.sup fun i : Fin 2 ↦ ∑ j : Fin 2, ‖Aᵀ i j‖₊) ≤ 2 * ‖A‖₊ :=
        Finset.sup_le fun i _ ↦ hle i
      exact_mod_cast hsup)

private lemma hasDerivAt_slProp_entry {p q : ℝ → ℝ} (hcoeff : IsRegularCoeff p q) (z : ℂ)
    (x x₀ : ℝ) (i j : Fin 2) :
    HasDerivAt (fun t ↦ slProp p q z t x₀ i j)
      ((slMatrix p q z x * slProp p q z x x₀) i j) x := by
  have hd := (TauCeti.hasDerivAt_dysonSeriesLeft (continuous_slMatrix hcoeff z) x).mul_const
    (TauCeti.dysonSeries (-(slMatrix p q z)) x₀)
  exact ((matrixEntryCLM ℝ i j).hasFDerivAt.comp_hasDerivAt x hd).congr_deriv (by
    change ((slMatrix p q z x * TauCeti.dysonSeriesLeft (slMatrix p q z) x) *
      TauCeti.dysonSeries (-(slMatrix p q z)) x₀) i j = (slMatrix p q z x * slProp p q z x x₀) i j
    rw [Matrix.mul_assoc]; rfl)

/-- Unique global solution $u$ of the Cauchy initial value problem $-(p u')' - q u = z u$ with
initial data $u(x_0) = u_0$ and $u'(x_0) = u_1$, built via the clamped $2 \times 2$
quasi-derivative propagator. -/
def solIVP (p q : ℝ → ℝ) (z : ℂ) (x₀ : ℝ) (u0 u1 : ℂ) (x : ℝ) : ℂ :=
  let M := slProp p q z x x₀
  M 0 0 * u0 + M 0 1 * ((p (max x₀ 0) : ℂ) * u1)

/-- Derivative profile $u'$ accompanying `solIVP p q z x₀ u0 u1`. -/
def solIVPDeriv (p q : ℝ → ℝ) (z : ℂ) (x₀ : ℝ) (u0 u1 : ℂ) (x : ℝ) : ℂ :=
  let M := slProp p q z x x₀
  ((p (max x 0) : ℂ))⁻¹ * (M 1 0 * u0 + M 1 1 * ((p (max x₀ 0) : ℂ) * u1))

/-- `(solIVP, solIVPDeriv)` is a global half-line solution on $[0, \infty)$. -/
theorem isSol_solIVP {p q : ℝ → ℝ} (hcoeff : IsRegularCoeff p q) (z : ℂ) (x₀ : ℝ)
    (u0 u1 : ℂ) :
    IsSol p q z (solIVP p q z x₀ u0 u1) (solIVPDeriv p q z x₀ u0 u1) := by
  intro x hx
  have hx_max : max x 0 = x := max_eq_left hx
  let v0 : ℂ := (p (max x₀ 0) : ℂ) * u1
  have hM00 := hasDerivAt_slProp_entry hcoeff z x x₀ 0 0
  have hM01 := hasDerivAt_slProp_entry hcoeff z x x₀ 0 1
  have hM10 := hasDerivAt_slProp_entry hcoeff z x x₀ 1 0
  have hM11 := hasDerivAt_slProp_entry hcoeff z x x₀ 1 1
  have hU : HasDerivAt (solIVP p q z x₀ u0 u1) (solIVPDeriv p q z x₀ u0 u1 x) x := by
    have h := (hM00.mul_const u0).add (hM01.mul_const v0)
    refine h.congr_deriv ?_
    simp only [solIVPDeriv, v0, Matrix.mul_apply, Fin.sum_univ_two, slMatrix_apply,
      Fin.isValue, true_and, false_and, zero_ne_one, ite_true, ite_false,
      zero_mul, zero_add]
    ring
  have hV : HasDerivAt (fun t ↦ slProp p q z t x₀ 1 0 * u0 + slProp p q z t x₀ 1 1 * v0)
      (-((q x : ℂ) + z) * solIVP p q z x₀ u0 u1 x) x := by
    have h := (hM10.mul_const u0).add (hM11.mul_const v0)
    refine h.congr_deriv ?_
    simp only [solIVP, v0, Matrix.mul_apply, Fin.sum_univ_two, slMatrix_apply,
      Fin.isValue, true_and, false_and, one_ne_zero, ite_true, ite_false,
      zero_mul, add_zero, hx_max]
    ring
  refine ⟨hU.hasDerivWithinAt, hV.hasDerivWithinAt.congr (fun t ht ↦ ?_) ?_⟩
  · have ht_max : max t 0 = t := max_eq_left ht
    have hpne : (p t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hcoeff.ne_zero_p ht)
    simp only [solIVPDeriv, v0, ht_max, ← mul_assoc, mul_inv_cancel₀ hpne, one_mul]
  · have hpne : (p x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hcoeff.ne_zero_p hx)
    simp only [solIVPDeriv, v0, hx_max, ← mul_assoc, mul_inv_cancel₀ hpne, one_mul]

/-- Initial value `solIVP p q z x₀ u0 u1 x₀ = u0`. -/
theorem solIVP_at_init {p q : ℝ → ℝ} (hcoeff : IsRegularCoeff p q) (z : ℂ) (x₀ : ℝ)
    (u0 u1 : ℂ) : solIVP p q z x₀ u0 u1 x₀ = u0 := by
  have h1 : slProp p q z x₀ x₀ = 1 :=
    TauCeti.dysonSeriesLeft_mul_dysonSeries_neg (continuous_slMatrix hcoeff z) x₀
  simp [solIVP, h1]

/-- Initial derivative `solIVPDeriv p q z x₀ u0 u1 x₀ = u1`. -/
theorem solIVPDeriv_at_init {p q : ℝ → ℝ} (hcoeff : IsRegularCoeff p q) (z : ℂ) (x₀ : ℝ)
    (u0 u1 : ℂ) : solIVPDeriv p q z x₀ u0 u1 x₀ = u1 := by
  have h1 : slProp p q z x₀ x₀ = 1 :=
    TauCeti.dysonSeriesLeft_mul_dysonSeries_neg (continuous_slMatrix hcoeff z) x₀
  have hpne : (p (max x₀ 0) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hcoeff.ne_zero_p (le_max_right x₀ 0))
  simp [solIVPDeriv, h1, inv_mul_cancel_left₀ hpne]

/-- Every half-line solution $(u, u')$ coincides on $[0, \infty)$ with `solIVP` initialized at
any $x_0 \ge 0$. -/
theorem eqOn_solIVP_of_isSol {p q : ℝ → ℝ} {z : ℂ} (hcoeff : IsRegularCoeff p q)
    {u u' : ℝ → ℂ} (hu : IsSol p q z u u') {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ici (0 : ℝ)) :
    Set.EqOn u (solIVP p q z x₀ (u x₀) (u' x₀)) (Set.Ici 0) ∧
      Set.EqOn u' (solIVPDeriv p q z x₀ (u x₀) (u' x₀)) (Set.Ici 0) :=
  (isSol_iff p q z u u' |>.mp hu).eqOn_of_init ordConnected_Ici subset_rfl hcoeff
    (isSol_solIVP hcoeff z x₀ (u x₀) (u' x₀)) hx₀
    (solIVP_at_init hcoeff z x₀ (u x₀) (u' x₀)).symm
    (solIVPDeriv_at_init hcoeff z x₀ (u x₀) (u' x₀)).symm

/-- Any solution defined on a tail $[x_0, \infty)$ ($x_0 \ge 0$) extends uniquely to a global
half-line solution on $[0, \infty)$. -/
theorem exists_isSol_eqOn_of_isSolOn_Ici {p q : ℝ → ℝ} {z : ℂ} (hcoeff : IsRegularCoeff p q)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ici (0 : ℝ)) {u u' : ℝ → ℂ}
    (hu : IsSolOn p q z (Set.Ici x₀) u u') :
    ∃ v v' : ℝ → ℂ, IsSol p q z v v' ∧
      Set.EqOn v u (Set.Ici x₀) ∧ Set.EqOn v' u' (Set.Ici x₀) := by
  refine ⟨solIVP p q z x₀ (u x₀) (u' x₀), solIVPDeriv p q z x₀ (u x₀) (u' x₀),
    isSol_solIVP hcoeff z x₀ (u x₀) (u' x₀), ?_⟩
  have hv_tail : IsSolOn p q z (Set.Ici x₀)
      (solIVP p q z x₀ (u x₀) (u' x₀)) (solIVPDeriv p q z x₀ (u x₀) (u' x₀)) :=
    (isSol_solIVP hcoeff z x₀ (u x₀) (u' x₀)).mono (Ici_subset_Ici.mpr hx₀)
  exact hv_tail.eqOn_of_init ordConnected_Ici (Ici_subset_Ici.mpr hx₀) hcoeff hu self_mem_Ici
    (solIVP_at_init hcoeff z x₀ (u x₀) (u' x₀))
    (solIVPDeriv_at_init hcoeff z x₀ (u x₀) (u' x₀))

/-- Conjugation symmetry of `solIVP` on $[0, \infty)$. -/
theorem solIVP_conj {p q : ℝ → ℝ} (hcoeff : IsRegularCoeff p q) (z : ℂ) {x₀ x : ℝ}
    (hx₀ : x₀ ∈ Set.Ici (0 : ℝ)) (hx : x ∈ Set.Ici (0 : ℝ)) (u0 u1 : ℂ) :
    starRingEnd ℂ (solIVP p q z x₀ u0 u1 x) =
      solIVP p q (starRingEnd ℂ z) x₀ (starRingEnd ℂ u0) (starRingEnd ℂ u1) x := by
  have hconj := (isSol_solIVP hcoeff z x₀ u0 u1).conj
  have heq := (eqOn_solIVP_of_isSol hcoeff hconj hx₀).1 hx
  rw [solIVP_at_init hcoeff z x₀ u0 u1, solIVPDeriv_at_init hcoeff z x₀ u0 u1] at heq
  exact heq

/-- Conjugation symmetry of `solIVPDeriv` on $[0, \infty)$. -/
theorem solIVPDeriv_conj {p q : ℝ → ℝ} (hcoeff : IsRegularCoeff p q) (z : ℂ) {x₀ x : ℝ}
    (hx₀ : x₀ ∈ Set.Ici (0 : ℝ)) (hx : x ∈ Set.Ici (0 : ℝ)) (u0 u1 : ℂ) :
    starRingEnd ℂ (solIVPDeriv p q z x₀ u0 u1 x) =
      solIVPDeriv p q (starRingEnd ℂ z) x₀ (starRingEnd ℂ u0) (starRingEnd ℂ u1) x := by
  have hconj := (isSol_solIVP hcoeff z x₀ u0 u1).conj
  have heq := (eqOn_solIVP_of_isSol hcoeff hconj hx₀).2 hx
  rw [solIVP_at_init hcoeff z x₀ u0 u1, solIVPDeriv_at_init hcoeff z x₀ u0 u1] at heq
  exact heq

private lemma exists_dysonTerm_affine_poly
    {F G : ℝ → Matrix (Fin 2) (Fin 2) ℂ} (hF : Continuous F) (hG : Continuous G) :
    ∀ n : ℕ, ∃ c : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ k, Continuous (c k)) ∧
      ∀ (z : ℂ) (t : ℝ), TauCeti.dysonTerm (fun s ↦ F s + z • G s) n t =
        ∑ k ∈ Finset.range (n + 1), z ^ k • c k t
  | 0 => ⟨fun _ _ ↦ 1, fun _ ↦ continuous_const, fun _ _ ↦ by simp⟩
  | n + 1 => by
    obtain ⟨c, hc_cont, hc_eq⟩ := exists_dysonTerm_affine_poly hF hG n
    let a : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun k t ↦ ∫ s in 0..t, c k s * F s
    let b : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun k t ↦ ∫ s in 0..t, c k s * G s
    have ha_cont : ∀ k, Continuous (a k) := fun k ↦
      intervalIntegral.continuous_primitive
        (fun _ _ ↦ ((hc_cont k).mul hF).intervalIntegrable _ _) 0
    have hb_cont : ∀ k, Continuous (b k) := fun k ↦
      intervalIntegral.continuous_primitive
        (fun _ _ ↦ ((hc_cont k).mul hG).intervalIntegrable _ _) 0
    let c' : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun k t ↦
      (if k ≤ n then a k t else 0) + (if 1 ≤ k then b (k - 1) t else 0)
    refine ⟨c', fun k ↦ ?_, fun z t ↦ ?_⟩
    · by_cases h1 : k ≤ n <;> by_cases h2 : 1 ≤ k <;> simp only [c', h1, h2, ↓reduceIte]
      · exact (ha_cont k).add (hb_cont (k - 1))
      · exact (ha_cont k).add continuous_const
      · exact continuous_const.add (hb_cont (k - 1))
      · exact continuous_const.add continuous_const
    · rw [TauCeti.dysonTerm_succ]
      have hcongr : (∫ s in (0 : ℝ)..t,
          TauCeti.dysonTerm (fun τ ↦ F τ + z • G τ) n s * (F s + z • G s)) =
        ∫ s in (0 : ℝ)..t, ∑ k ∈ Finset.range (n + 1),
          (z ^ k • (c k s * F s) + z ^ (k + 1) • (c k s * G s)) := by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [hc_eq z s, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_succ]
      rw [hcongr, intervalIntegral.integral_finsetSum]
      · have hsplit :
            (∑ k ∈ Finset.range (n + 1),
              ∫ s in (0 : ℝ)..t, (z ^ k • (c k s * F s) + z ^ (k + 1) • (c k s * G s))) =
            (∑ k ∈ Finset.range (n + 1), z ^ k • a k t) +
              ∑ k ∈ Finset.range (n + 1), z ^ (k + 1) • b k t := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hiF :=
            (((hc_cont k).mul hF).const_smul (z ^ k)).intervalIntegrable (μ := volume) 0 t
          have hiG :=
            (((hc_cont k).mul hG).const_smul (z ^ (k + 1))).intervalIntegrable (μ := volume) 0 t
          have hadd : (∫ s in (0 : ℝ)..t, z ^ k • (c k s * F s) + z ^ (k + 1) • (c k s * G s)) =
              (∫ s in (0 : ℝ)..t, z ^ k • (c k s * F s)) +
                ∫ s in (0 : ℝ)..t, z ^ (k + 1) • (c k s * G s) :=
            intervalIntegral.integral_add hiF hiG
          rw [hadd, intervalIntegral.integral_smul, intervalIntegral.integral_smul]
        rw [hsplit]
        have hsumA : (∑ k ∈ Finset.range (n + 1 + 1),
            z ^ k • (if k ≤ n then a k t else 0)) =
            ∑ k ∈ Finset.range (n + 1), z ^ k • a k t := by
          rw [Finset.sum_range_succ, ite_eq_right (Nat.not_le.mpr (Nat.lt_succ_self n)), smul_zero,
            add_zero]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
        have hsumB : (∑ k ∈ Finset.range (n + 1 + 1),
            z ^ k • (if 1 ≤ k then b (k - 1) t else 0)) =
            ∑ k ∈ Finset.range (n + 1), z ^ (k + 1) • b k t := by
          rw [Finset.sum_range_succ', ite_eq_right (by decide : ¬(1 ≤ 0)), smul_zero, add_zero]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [ite_eq_left (Nat.succ_le_succ (Nat.zero_le k)), Nat.add_sub_cancel]
        rw [← hsumA, ← hsumB, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ (smul_add _ _ _).symm
      · intro k _
        exact ((((hc_cont k).mul hF).const_smul (z ^ k)).add
          (((hc_cont k).mul hG).const_smul (z ^ (k + 1)))).intervalIntegrable 0 t

private lemma differentiable_dysonSeries_affine
    {F G : ℝ → Matrix (Fin 2) (Fin 2) ℂ} (hF : Continuous F) (hG : Continuous G) (t : ℝ) :
    Differentiable ℂ (fun z : ℂ ↦ TauCeti.dysonSeries (fun s ↦ F s + z • G s) t) := by
  intro z₀
  let r : ℝ := ‖z₀‖ + 1
  obtain ⟨CF, hCF⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hF.continuousOn (s := Icc (-|t|) |t|))
  obtain ⟨CG, hCG⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hG.continuousOn (s := Icc (-|t|) |t|))
  let C : ℝ := CF + r * CG
  have hdiff_n : ∀ n : ℕ,
      DifferentiableOn ℂ (fun z : ℂ ↦ TauCeti.dysonTerm (fun s ↦ F s + z • G s) n t)
        (Metric.ball 0 r) := fun n ↦ by
    obtain ⟨c, _, hc_eq⟩ := exists_dysonTerm_affine_poly hF hG n
    exact (DifferentiableOn.fun_sum fun k _ ↦
      (differentiableOn_id.pow k).smul_const (c k t)).congr fun z _ ↦ hc_eq z t
  have hbound : ∀ (n : ℕ) (z : ℂ), z ∈ Metric.ball (0 : ℂ) r →
      ‖TauCeti.dysonTerm (fun s ↦ F s + z • G s) n t‖ ≤
        ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ * ((C * |t|) ^ n / (n ! : ℝ)) := fun n z hz ↦ by
    have hz_le : ‖z‖ ≤ r := (mem_ball_zero_iff.mp hz).le
    have hCG0 : 0 ≤ CG :=
      (norm_nonneg _).trans (hCG 0 ⟨neg_nonpos.mpr (abs_nonneg t), abs_nonneg t⟩)
    have hstep : ∀ s, |s| ≤ |t| → ‖F s + z • G s‖ ≤ C := fun s hs ↦ by
      have hsI : s ∈ Icc (-|t|) |t| := abs_le.mp hs
      calc ‖F s + z • G s‖ ≤ ‖F s‖ + ‖z • G s‖ := norm_add_le _ _
        _ = ‖F s‖ + ‖z‖ * ‖G s‖ := by rw [norm_smul]
        _ ≤ CF + r * CG := add_le_add (hCF s hsI)
            (mul_le_mul hz_le (hCG s hsI) (norm_nonneg _) (by positivity))
    rw [← mul_div_assoc]
    exact TauCeti.norm_dysonTerm_le hstep n le_rfl
  have htsum_diff :
      DifferentiableOn ℂ (fun z : ℂ ↦ ∑' n, TauCeti.dysonTerm (fun s ↦ F s + z • G s) n t)
        (Metric.ball 0 r) :=
    Complex.differentiableOn_tsum_of_summable_norm
      ((Real.summable_pow_div_factorial (C * |t|)).mul_left ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖)
      hdiff_n Metric.isOpen_ball hbound
  have hcongr : DifferentiableOn ℂ (fun z : ℂ ↦ TauCeti.dysonSeries (fun s ↦ F s + z • G s) t)
      (Metric.ball 0 r) :=
    htsum_diff.congr fun z _ ↦
      (TauCeti.hasSum_dysonSeries (p := fun s ↦ F s + z • G s)
        (hF.add (hG.const_smul z)) t).tsum_eq.symm
  exact hcongr.differentiableAt
    (Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; linarith))

private lemma dysonSeriesLeft_eq_transpose_dysonSeries
    {M : ℝ → Matrix (Fin 2) (Fin 2) ℂ} (hM : Continuous M) (t : ℝ) :
    TauCeti.dysonSeriesLeft M t = (TauCeti.dysonSeries (fun s ↦ (M s)ᵀ) t)ᵀ := by
  let T : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    matrixTransposeCLM.restrictScalars ℝ
  have hMT : Continuous (fun s ↦ (M s)ᵀ) := T.continuous.comp hM
  have hd : ∀ s, HasDerivAt (fun τ ↦ (TauCeti.dysonSeries (fun r ↦ (M r)ᵀ) τ)ᵀ)
      (M s * (TauCeti.dysonSeries (fun r ↦ (M r)ᵀ) s)ᵀ) s := fun s ↦ by
    have h := T.hasFDerivAt.comp_hasDerivAt s (TauCeti.hasDerivAt_dysonSeries hMT s)
    refine h.congr_deriv ?_
    change ((TauCeti.dysonSeries (fun r ↦ (M r)ᵀ) s) * (M s)ᵀ)ᵀ = _
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have heq := TauCeti.eq_dysonSeriesLeft_mul hM hd t
  simpa only [TauCeti.dysonSeries_zero, Matrix.transpose_one, mul_one] using heq.symm

private lemma differentiable_slProp_param {p q : ℝ → ℝ} (hcoeff : IsRegularCoeff p q)
    (x x₀ : ℝ) : Differentiable ℂ (fun z ↦ slProp p q z x x₀) := by
  have hF : Continuous (slMatrixBase p q) := continuous_slMatrix hcoeff 0
  have hG : Continuous (fun _ : ℝ ↦ slMatrixStep) := continuous_const
  have hFT : Continuous (fun s ↦ (slMatrixBase p q s)ᵀ) :=
    (matrixTransposeCLM.restrictScalars ℝ).continuous.comp hF
  have hGT : Continuous (fun _ : ℝ ↦ slMatrixStepᵀ) := continuous_const
  have hleft : Differentiable ℂ (fun z ↦ TauCeti.dysonSeriesLeft (slMatrix p q z) x) := by
    have h1 := differentiable_dysonSeries_affine hFT hGT x
    have h2 : Differentiable ℂ (fun z : ℂ ↦ matrixTransposeCLM
        (TauCeti.dysonSeries (fun s ↦ (slMatrixBase p q s)ᵀ + z • slMatrixStepᵀ) x)) :=
      matrixTransposeCLM.differentiable.comp h1
    refine fun z ↦ (h2 z).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
    change TauCeti.dysonSeriesLeft (slMatrix p q w) x =
      (TauCeti.dysonSeries (fun s ↦ (slMatrixBase p q s)ᵀ + w • slMatrixStepᵀ) x)ᵀ
    rw [dysonSeriesLeft_eq_transpose_dysonSeries (continuous_slMatrix hcoeff w) x]
    congr 2; ext s i j; simp [slMatrix_eq_affine]
  have hright : Differentiable ℂ (fun z ↦ TauCeti.dysonSeries (-(slMatrix p q z)) x₀) := by
    have h1 := differentiable_dysonSeries_affine hF.neg hG.neg x₀
    refine fun z ↦ (h1 z).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
    have heq : -(slMatrix p q w) =
        fun s ↦ (-slMatrixBase p q) s + w • (-fun _ : ℝ ↦ slMatrixStep) s := by
      ext s i j
      simp [slMatrix_eq_affine]
      ring
    exact congrArg (fun M ↦ TauCeti.dysonSeries M x₀) heq
  exact hleft.mul hright

/-- Entire dependence of `solIVP p q z x₀ u0 u1 x` on the spectral parameter $z \in \mathbb{C}$. -/
theorem differentiable_solIVP_param {p q : ℝ → ℝ} (hcoeff : IsRegularCoeff p q)
    (x₀ : ℝ) (u0 u1 : ℂ) (x : ℝ) :
    Differentiable ℂ (fun z ↦ solIVP p q z x₀ u0 u1 x) := by
  have hP := differentiable_slProp_param hcoeff x x₀
  exact (((matrixEntryCLM ℂ 0 0).differentiable.comp hP).mul_const u0).add
    (((matrixEntryCLM ℂ 0 1).differentiable.comp hP).mul_const ((p (max x₀ 0) : ℂ) * u1))

/-- Entire dependence of `solIVPDeriv p q z x₀ u0 u1 x` on the spectral parameter
$z \in \mathbb{C}$. -/
theorem differentiable_solIVPDeriv_param {p q : ℝ → ℝ} (hcoeff : IsRegularCoeff p q)
    (x₀ : ℝ) (u0 u1 : ℂ) (x : ℝ) :
    Differentiable ℂ (fun z ↦ solIVPDeriv p q z x₀ u0 u1 x) := by
  have hP := differentiable_slProp_param hcoeff x x₀
  exact ((((matrixEntryCLM ℂ 1 0).differentiable.comp hP).mul_const u0).add
    (((matrixEntryCLM ℂ 1 1).differentiable.comp hP).mul_const
      ((p (max x₀ 0) : ℂ) * u1))).const_mul ((p (max x 0) : ℂ))⁻¹

/-! ### 6. Canonical Regular Fundamental Pair $(\varphi_z, \theta_z)$ and Green's Identity -/

/-- Canonical regular solution $\varphi_z$ satisfying the boundary condition `α` at $x = 0$:
$\varphi_z(0) = 1, \varphi_z'(0) = a$ for `.finite a`, and
$\varphi_z(0) = 0, \varphi_z'(0) = 1$ for `.dirichlet`. -/
@[expose] def regPhi (p q : ℝ → ℝ) (α : BoundaryParam) (z : ℂ) : ℝ → ℂ :=
  match α with
  | .finite a => solIVP p q z 0 1 (a : ℂ)
  | .dirichlet => solIVP p q z 0 0 1

/-- Definitional formula for `regPhi`. -/
theorem regPhi_def (p q : ℝ → ℝ) (α : BoundaryParam) (z : ℂ) :
    regPhi p q α z =
      match α with
      | .finite a => solIVP p q z 0 1 (a : ℂ)
      | .dirichlet => solIVP p q z 0 0 1 := rfl

/-- Derivative profile $\varphi_z'$ of the canonical regular solution `regPhi`. -/
@[expose] def regPhiDeriv (p q : ℝ → ℝ) (α : BoundaryParam) (z : ℂ) : ℝ → ℂ :=
  match α with
  | .finite a => solIVPDeriv p q z 0 1 (a : ℂ)
  | .dirichlet => solIVPDeriv p q z 0 0 1

/-- Definitional formula for `regPhiDeriv`. -/
theorem regPhiDeriv_def (p q : ℝ → ℝ) (α : BoundaryParam) (z : ℂ) :
    regPhiDeriv p q α z =
      match α with
      | .finite a => solIVPDeriv p q z 0 1 (a : ℂ)
      | .dirichlet => solIVPDeriv p q z 0 0 1 := rfl

/-- Complementary canonical solution $\theta_z$ normalized so that
$\{\varphi_z, \theta_z\} \equiv 1$:
$\theta_z(0) = 0, \theta_z'(0) = -p(0)^{-1}$ for `.finite a`, and
$\theta_z(0) = p(0)^{-1}, \theta_z'(0) = 0$ for `.dirichlet`. -/
@[expose] def regTheta (p q : ℝ → ℝ) (α : BoundaryParam) (z : ℂ) : ℝ → ℂ :=
  match α with
  | .finite _ => solIVP p q z 0 0 (-((p 0 : ℂ))⁻¹)
  | .dirichlet => solIVP p q z 0 ((p 0 : ℂ))⁻¹ 0

/-- Definitional formula for `regTheta`. -/
theorem regTheta_def (p q : ℝ → ℝ) (α : BoundaryParam) (z : ℂ) :
    regTheta p q α z =
      match α with
      | .finite _ => solIVP p q z 0 0 (-((p 0 : ℂ))⁻¹)
      | .dirichlet => solIVP p q z 0 ((p 0 : ℂ))⁻¹ 0 := rfl

/-- Derivative profile $\theta_z'$ of the complementary canonical solution `regTheta`. -/
@[expose] def regThetaDeriv (p q : ℝ → ℝ) (α : BoundaryParam) (z : ℂ) : ℝ → ℂ :=
  match α with
  | .finite _ => solIVPDeriv p q z 0 0 (-((p 0 : ℂ))⁻¹)
  | .dirichlet => solIVPDeriv p q z 0 ((p 0 : ℂ))⁻¹ 0

/-- Definitional formula for `regThetaDeriv`. -/
theorem regThetaDeriv_def (p q : ℝ → ℝ) (α : BoundaryParam) (z : ℂ) :
    regThetaDeriv p q α z =
      match α with
      | .finite _ => solIVPDeriv p q z 0 0 (-((p 0 : ℂ))⁻¹)
      | .dirichlet => solIVPDeriv p q z 0 ((p 0 : ℂ))⁻¹ 0 := rfl

/-- `regPhi` and `regPhiDeriv` solve the half-line Sturm–Liouville equation on $[0, \infty)$. -/
theorem isSol_regPhi {p q : ℝ → ℝ} (hcoeff : IsRegularCoeff p q) (α : BoundaryParam) (z : ℂ) :
    IsSol p q z (regPhi p q α z) (regPhiDeriv p q α z) := by
  cases α with
  | finite a => exact isSol_solIVP hcoeff z 0 1 (a : ℂ)
  | dirichlet => exact isSol_solIVP hcoeff z 0 0 1

/-- `regTheta` and `regThetaDeriv` solve the half-line Sturm–Liouville equation on $[0, \infty)$. -/
theorem isSol_regTheta {p q : ℝ → ℝ} (hcoeff : IsRegularCoeff p q) (α : BoundaryParam) (z : ℂ) :
    IsSol p q z (regTheta p q α z) (regThetaDeriv p q α z) := by
  cases α with
  | finite _ => exact isSol_solIVP hcoeff z 0 0 (-((p 0 : ℂ))⁻¹)
  | dirichlet => exact isSol_solIVP hcoeff z 0 ((p 0 : ℂ))⁻¹ 0

/-- Initial value $\varphi_z(0) = 1$ for a finite boundary parameter. -/
theorem regPhi_finite_zero {p q : ℝ → ℝ} (hcoeff : IsRegularCoeff p q) (a : ℝ) (z : ℂ) :
    regPhi p q (.finite a) z 0 = 1 :=
  solIVP_at_init hcoeff z 0 1 (a : ℂ)

/-- Initial derivative $\varphi_z'(0) = a$ for a finite boundary parameter. -/
theorem regPhiDeriv_finite_zero {p q : ℝ → ℝ} (hcoeff : IsRegularCoeff p q) (a : ℝ) (z : ℂ) :
    regPhiDeriv p q (.finite a) z 0 = (a : ℂ) :=
  solIVPDeriv_at_init hcoeff z 0 1 (a : ℂ)

/-- Initial value $\varphi_z(0) = 0$ for the Dirichlet boundary condition. -/
theorem regPhi_dirichlet_zero {p q : ℝ → ℝ} (hcoeff : IsRegularCoeff p q) (z : ℂ) :
    regPhi p q .dirichlet z 0 = 0 :=
  solIVP_at_init hcoeff z 0 0 1

/-- Initial derivative $\varphi_z'(0) = 1$ for the Dirichlet boundary condition. -/
theorem regPhiDeriv_dirichlet_zero {p q : ℝ → ℝ} (hcoeff : IsRegularCoeff p q) (z : ℂ) :
    regPhiDeriv p q .dirichlet z 0 = 1 :=
  solIVPDeriv_at_init hcoeff z 0 0 1

/-- Initial value $\theta_z(0) = 0$ for a finite boundary parameter. -/
theorem regTheta_finite_zero {p q : ℝ → ℝ} (hcoeff : IsRegularCoeff p q) (a : ℝ) (z : ℂ) :
    regTheta p q (.finite a) z 0 = 0 :=
  solIVP_at_init hcoeff z 0 0 (-((p 0 : ℂ))⁻¹)

/-- Initial derivative $\theta_z'(0) = -p(0)^{-1}$ for a finite boundary parameter. -/
theorem regThetaDeriv_finite_zero {p q : ℝ → ℝ} (hcoeff : IsRegularCoeff p q) (a : ℝ) (z : ℂ) :
    regThetaDeriv p q (.finite a) z 0 = -((p 0 : ℂ))⁻¹ :=
  solIVPDeriv_at_init hcoeff z 0 0 (-((p 0 : ℂ))⁻¹)

/-- Initial value $\theta_z(0) = p(0)^{-1}$ for the Dirichlet boundary condition. -/
theorem regTheta_dirichlet_zero {p q : ℝ → ℝ} (hcoeff : IsRegularCoeff p q) (z : ℂ) :
    regTheta p q .dirichlet z 0 = ((p 0 : ℂ))⁻¹ :=
  solIVP_at_init hcoeff z 0 ((p 0 : ℂ))⁻¹ 0

/-- Initial derivative $\theta_z'(0) = 0$ for the Dirichlet boundary condition. -/
theorem regThetaDeriv_dirichlet_zero {p q : ℝ → ℝ} (hcoeff : IsRegularCoeff p q) (z : ℂ) :
    regThetaDeriv p q .dirichlet z 0 = 0 :=
  solIVPDeriv_at_init hcoeff z 0 ((p 0 : ℂ))⁻¹ 0

/-- The canonical solution $\varphi_z$ satisfies the boundary condition `α` at $x = 0$. -/
theorem satisfiesBCZero_regPhi {p q : ℝ → ℝ} (hcoeff : IsRegularCoeff p q) (α : BoundaryParam)
    (z : ℂ) : satisfiesBCZero α (regPhi p q α z 0) (regPhiDeriv p q α z 0) := by
  cases α with
  | finite a =>
    simp [regPhi_finite_zero hcoeff a z, regPhiDeriv_finite_zero hcoeff a z]
  | dirichlet =>
    simp [regPhi_dirichlet_zero hcoeff z]

/-- The complementary solution $\theta_z$ does not satisfy the boundary condition `α` at
$x = 0$. -/
theorem not_satisfiesBCZero_regTheta {p q : ℝ → ℝ} (hcoeff : IsRegularCoeff p q)
    (α : BoundaryParam) (z : ℂ) :
    ¬satisfiesBCZero α (regTheta p q α z 0) (regThetaDeriv p q α z 0) := by
  have hpne : (p 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hcoeff.ne_zero_p self_mem_Ici)
  cases α with
  | finite a =>
    simp [regTheta_finite_zero hcoeff a z, regThetaDeriv_finite_zero hcoeff a z, hpne]
  | dirichlet =>
    simp [regTheta_dirichlet_zero hcoeff z, hpne]

/-- The canonical regular fundamental pair satisfies $\{\varphi_z, \theta_z\}(x) = 1$ for every
$x \ge 0$. -/
theorem wronskian_regPhi_regTheta {p q : ℝ → ℝ} (hcoeff : IsRegularCoeff p q) (α : BoundaryParam)
    (z : ℂ) {x : ℝ} (hx : x ∈ Set.Ici (0 : ℝ)) :
    wronskian p (regPhi p q α z) (regPhiDeriv p q α z)
      (regTheta p q α z) (regThetaDeriv p q α z) x = 1 := by
  rw [(isSol_regPhi hcoeff α z).wronskian_eq ordConnected_Ici (isSol_regTheta hcoeff α z) hx
    self_mem_Ici, wronskian_apply]
  have hpne : (p 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hcoeff.ne_zero_p self_mem_Ici)
  cases α with
  | finite a =>
    rw [regPhi_finite_zero hcoeff a z, regPhiDeriv_finite_zero hcoeff a z,
      regTheta_finite_zero hcoeff a z, regThetaDeriv_finite_zero hcoeff a z]
    field_simp [hpne]; ring
  | dirichlet =>
    rw [regPhi_dirichlet_zero hcoeff z, regPhiDeriv_dirichlet_zero hcoeff z,
      regTheta_dirichlet_zero hcoeff z, regThetaDeriv_dirichlet_zero hcoeff z]
    field_simp [hpne]; ring

/-- Conjugation symmetry $\overline{\varphi_z(x)} = \varphi_{\overline{z}}(x)$ on $[0, \infty)$. -/
theorem regPhi_conj {p q : ℝ → ℝ} (hcoeff : IsRegularCoeff p q) (α : BoundaryParam) (z : ℂ)
    {x : ℝ} (hx : x ∈ Set.Ici (0 : ℝ)) :
    starRingEnd ℂ (regPhi p q α z x) = regPhi p q α (starRingEnd ℂ z) x := by
  cases α with
  | finite a =>
    simpa [regPhi, Complex.conj_ofReal] using solIVP_conj hcoeff z self_mem_Ici hx 1 (a : ℂ)
  | dirichlet =>
    simpa [regPhi] using solIVP_conj hcoeff z self_mem_Ici hx 0 1

/-- Conjugation symmetry $\overline{\varphi_z'(x)} = \varphi_{\overline{z}}'(x)$ on
$[0, \infty)$. -/
theorem regPhiDeriv_conj {p q : ℝ → ℝ} (hcoeff : IsRegularCoeff p q) (α : BoundaryParam) (z : ℂ)
    {x : ℝ} (hx : x ∈ Set.Ici (0 : ℝ)) :
    starRingEnd ℂ (regPhiDeriv p q α z x) = regPhiDeriv p q α (starRingEnd ℂ z) x := by
  cases α with
  | finite a =>
    simpa [regPhiDeriv, Complex.conj_ofReal] using
      solIVPDeriv_conj hcoeff z self_mem_Ici hx 1 (a : ℂ)
  | dirichlet =>
    simpa [regPhiDeriv] using solIVPDeriv_conj hcoeff z self_mem_Ici hx 0 1

/-- Conjugation symmetry $\overline{\theta_z(x)} = \theta_{\overline{z}}(x)$ on $[0, \infty)$. -/
theorem regTheta_conj {p q : ℝ → ℝ} (hcoeff : IsRegularCoeff p q) (α : BoundaryParam) (z : ℂ)
    {x : ℝ} (hx : x ∈ Set.Ici (0 : ℝ)) :
    starRingEnd ℂ (regTheta p q α z x) = regTheta p q α (starRingEnd ℂ z) x := by
  cases α with
  | finite _ =>
    simpa [regTheta, Complex.conj_ofReal] using
      solIVP_conj hcoeff z self_mem_Ici hx 0 (-((p 0 : ℂ))⁻¹)
  | dirichlet =>
    simpa [regTheta, Complex.conj_ofReal] using
      solIVP_conj hcoeff z self_mem_Ici hx ((p 0 : ℂ))⁻¹ 0

/-- Conjugation symmetry $\overline{\theta_z'(x)} = \theta_{\overline{z}}'(x)$ on
$[0, \infty)$. -/
theorem regThetaDeriv_conj {p q : ℝ → ℝ} (hcoeff : IsRegularCoeff p q) (α : BoundaryParam)
    (z : ℂ) {x : ℝ} (hx : x ∈ Set.Ici (0 : ℝ)) :
    starRingEnd ℂ (regThetaDeriv p q α z x) = regThetaDeriv p q α (starRingEnd ℂ z) x := by
  cases α with
  | finite _ =>
    simpa [regThetaDeriv, Complex.conj_ofReal] using
      solIVPDeriv_conj hcoeff z self_mem_Ici hx 0 (-((p 0 : ℂ))⁻¹)
  | dirichlet =>
    simpa [regThetaDeriv, Complex.conj_ofReal] using
      solIVPDeriv_conj hcoeff z self_mem_Ici hx ((p 0 : ℂ))⁻¹ 0

/-- Entire dependence of $z \mapsto \varphi_z(x)$ on $\mathbb{C}$. -/
theorem differentiable_regPhi {p q : ℝ → ℝ} (hcoeff : IsRegularCoeff p q) (α : BoundaryParam)
    (x : ℝ) : Differentiable ℂ (fun z ↦ regPhi p q α z x) := by
  cases α with
  | finite a => exact differentiable_solIVP_param hcoeff 0 1 (a : ℂ) x
  | dirichlet => exact differentiable_solIVP_param hcoeff 0 0 1 x

/-- Entire dependence of $z \mapsto \varphi_z'(x)$ on $\mathbb{C}$. -/
theorem differentiable_regPhiDeriv {p q : ℝ → ℝ} (hcoeff : IsRegularCoeff p q) (α : BoundaryParam)
    (x : ℝ) : Differentiable ℂ (fun z ↦ regPhiDeriv p q α z x) := by
  cases α with
  | finite a => exact differentiable_solIVPDeriv_param hcoeff 0 1 (a : ℂ) x
  | dirichlet => exact differentiable_solIVPDeriv_param hcoeff 0 0 1 x

/-- Entire dependence of $z \mapsto \theta_z(x)$ on $\mathbb{C}$. -/
theorem differentiable_regTheta {p q : ℝ → ℝ} (hcoeff : IsRegularCoeff p q) (α : BoundaryParam)
    (x : ℝ) : Differentiable ℂ (fun z ↦ regTheta p q α z x) := by
  cases α with
  | finite _ => exact differentiable_solIVP_param hcoeff 0 0 (-((p 0 : ℂ))⁻¹) x
  | dirichlet => exact differentiable_solIVP_param hcoeff 0 ((p 0 : ℂ))⁻¹ 0 x

/-- Entire dependence of $z \mapsto \theta_z'(x)$ on $\mathbb{C}$. -/
theorem differentiable_regThetaDeriv {p q : ℝ → ℝ} (hcoeff : IsRegularCoeff p q)
    (α : BoundaryParam) (x : ℝ) :
    Differentiable ℂ (fun z ↦ regThetaDeriv p q α z x) := by
  cases α with
  | finite _ => exact differentiable_solIVPDeriv_param hcoeff 0 0 (-((p 0 : ℂ))⁻¹) x
  | dirichlet => exact differentiable_solIVPDeriv_param hcoeff 0 ((p 0 : ℂ))⁻¹ 0 x

/-- Every half-line solution satisfying the boundary condition `α` at $x = 0$ is a constant
multiple of $(\varphi_z, \varphi_z')$ on $[0, \infty)$. -/
theorem eq_smul_regPhi_of_isSol_of_satisfiesBCZero {p q : ℝ → ℝ} {α : BoundaryParam} {z : ℂ}
    (hcoeff : IsRegularCoeff p q) {u u' : ℝ → ℂ} (hu : IsSol p q z u u')
    (hbc : satisfiesBCZero α (u 0) (u' 0)) :
    ∃ c : ℂ, Set.EqOn u (fun x ↦ c * regPhi p q α z x) (Set.Ici 0) ∧
      Set.EqOn u' (fun x ↦ c * regPhiDeriv p q α z x) (Set.Ici 0) := by
  cases α with
  | finite a =>
    simp only [satisfiesBCZero_finite] at hbc
    refine ⟨u 0, (isSol_iff p q z u u' |>.mp hu).eqOn_of_init ordConnected_Ici subset_rfl hcoeff
      ((isSol_regPhi hcoeff (.finite a) z).const_mul (u 0)) self_mem_Ici ?_ ?_⟩
    · simp [regPhi_finite_zero hcoeff a z]
    · rw [regPhiDeriv_finite_zero hcoeff a z, hbc, mul_comm]
  | dirichlet =>
    simp only [satisfiesBCZero_dirichlet] at hbc
    refine ⟨u' 0, (isSol_iff p q z u u' |>.mp hu).eqOn_of_init ordConnected_Ici subset_rfl hcoeff
      ((isSol_regPhi hcoeff .dirichlet z).const_mul (u' 0)) self_mem_Ici ?_ ?_⟩
    · simp [regPhi_dirichlet_zero hcoeff z, hbc]
    · simp [regPhiDeriv_dirichlet_zero hcoeff z]

/-- **Green's identity** for a solution $(u, u')$ at spectral parameter $z$ and a solution
$(v, v')$ at spectral parameter $w$ on $[0, x]$ ($0 \le x$):
$$(z - \overline{w}) \int_0^x u(y)\,\overline{v(y)}\,dy
  = \{u, \overline{v}\}(0) - \{u, \overline{v}\}(x).$$ -/
theorem IsSolOn.green_identity {p q : ℝ → ℝ} {z w : ℂ} {x : ℝ} (hx : 0 ≤ x)
    {u u' v v' : ℝ → ℂ} (hu : IsSolOn p q z (Set.Icc 0 x) u u')
    (hv : IsSolOn p q w (Set.Icc 0 x) v v') :
    (z - starRingEnd ℂ w) * ∫ y in (0 : ℝ)..x, u y * starRingEnd ℂ (v y) =
      wronskian p u u' (fun t ↦ starRingEnd ℂ (v t)) (fun t ↦ starRingEnd ℂ (v' t)) 0 -
        wronskian p u u' (fun t ↦ starRingEnd ℂ (v t)) (fun t ↦ starRingEnd ℂ (v' t)) x := by
  let W : ℝ → ℂ := wronskian p u u' (fun t ↦ starRingEnd ℂ (v t)) (fun t ↦ starRingEnd ℂ (v' t))
  have hW_deriv : ∀ y ∈ Set.Icc 0 x,
      HasDerivWithinAt (fun t ↦ -W t) ((z - starRingEnd ℂ w) * (u y * starRingEnd ℂ (v y)))
        (Set.Icc 0 x) y := fun y hy ↦ by
    have hd := (hasDerivWithinAt_wronskian hu hv.conj hy).neg
    exact hd.congr_deriv (by ring)
  have hW_cont : ContinuousOn (fun t ↦ -W t) (Set.Icc 0 x) :=
    fun y hy ↦ (hW_deriv y hy).continuousWithinAt
  have hint : IntervalIntegrable
      (fun y ↦ (z - starRingEnd ℂ w) * (u y * starRingEnd ℂ (v y))) volume 0 x :=
    (continuousOn_const.mul
      (hu.continuousOn_u.mul (Complex.continuous_conj.comp_continuousOn hv.continuousOn_u))
      ).intervalIntegrable_of_Icc hx
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx hW_cont
    (fun y hy ↦ (hW_deriv y (Ioo_subset_Icc_self hy)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGT_of_mem (Ioo_subset_Ico_self hy)))
    hint
  rw [intervalIntegral.integral_const_mul] at hftc
  simpa only [W, sub_neg_eq_add, neg_add_eq_sub] using hftc

private lemma neg_im_mul_deriv_mul_conj_of_wronskian_zero {p q : ℝ → ℝ} {z : ℂ} {x : ℝ}
    (hx : 0 ≤ x) {u u' : ℝ → ℂ} (hsol : IsSolOn p q z (Set.Icc 0 x) u u')
    (hW0 : wronskian p u u' (fun t ↦ starRingEnd ℂ (u t))
      (fun t ↦ starRingEnd ℂ (u' t)) 0 = 0) :
    -((p x : ℂ) * u' x * starRingEnd ℂ (u x)).im =
      z.im * ∫ y in (0 : ℝ)..x, ‖u y‖ ^ 2 := by
  have hgreen := hsol.green_identity hx hsol
  have hint_eq : (∫ y in (0 : ℝ)..x, u y * starRingEnd ℂ (u y)) =
      ((∫ y in (0 : ℝ)..x, ‖u y‖ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  let a : ℂ := (p x : ℂ) * u' x * starRingEnd ℂ (u x)
  have hWx : wronskian p u u' (fun t ↦ starRingEnd ℂ (u t))
      (fun t ↦ starRingEnd ℂ (u' t)) x = (2 * a.im : ℝ) * Complex.I := by
    have hsub : wronskian p u u' (fun t ↦ starRingEnd ℂ (u t))
        (fun t ↦ starRingEnd ℂ (u' t)) x = a - starRingEnd ℂ a := by
      simp only [wronskian_apply, a, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
      ring
    rw [hsub, Complex.sub_conj]
  rw [hW0, zero_sub, hWx, hint_eq, Complex.sub_conj] at hgreen
  have him := congrArg Complex.im hgreen
  have him_lhs : ((2 * z.im : ℝ) * Complex.I *
      ((∫ y in (0 : ℝ)..x, ‖u y‖ ^ 2 : ℝ) : ℂ)).im =
      2 * z.im * ∫ y in (0 : ℝ)..x, ‖u y‖ ^ 2 := by
    simp [Complex.mul_im]
  have him_rhs : (-((2 * a.im : ℝ) * Complex.I)).im = -(2 * a.im) := by
    simp [Complex.mul_im]
  rw [him_lhs, him_rhs] at him
  change -a.im = z.im * ∫ y in (0 : ℝ)..x, ‖u y‖ ^ 2
  linarith

/-- Boundary imaginary-part identity for the regular solution $\varphi_z$ on $[0, x]$ ($0 \le x$):
$$-\mathrm{Im}\bigl(p(x)\,\varphi_z'(x)\,\overline{\varphi_z(x)}\bigr)
  = (\mathrm{Im}\, z) \int_0^x \|\varphi_z(y)\|^2\,dy.$$ -/
theorem neg_im_mul_regPhiDeriv_mul_conj_regPhi {p q : ℝ → ℝ} (hcoeff : IsRegularCoeff p q)
    (α : BoundaryParam) (z : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    -((p x : ℂ) * regPhiDeriv p q α z x * starRingEnd ℂ (regPhi p q α z x)).im =
      z.im * ∫ y in (0 : ℝ)..x, ‖regPhi p q α z y‖ ^ 2 := by
  have hsol : IsSolOn p q z (Set.Icc 0 x) (regPhi p q α z) (regPhiDeriv p q α z) :=
    (isSol_regPhi hcoeff α z).mono Icc_subset_Ici_self
  have hW0 : wronskian p (regPhi p q α z) (regPhiDeriv p q α z)
      (fun t ↦ starRingEnd ℂ (regPhi p q α z t))
      (fun t ↦ starRingEnd ℂ (regPhiDeriv p q α z t)) 0 = 0 := by
    have hbc := satisfiesBCZero_regPhi hcoeff α z
    rw [wronskian_apply, det_eq_zero_of_satisfiesBCZero hbc (satisfiesBCZero_conj hbc), mul_zero]
  exact neg_im_mul_deriv_mul_conj_of_wronskian_zero hx hsol hW0

/-- Boundary imaginary-part identity for the complementary regular solution $\theta_z$ on $[0, x]$
($0 \le x$):
$$-\mathrm{Im}\bigl(p(x)\,\theta_z'(x)\,\overline{\theta_z(x)}\bigr)
  = (\mathrm{Im}\, z) \int_0^x \|\theta_z(y)\|^2\,dy.$$ -/
theorem neg_im_mul_regThetaDeriv_mul_conj_regTheta {p q : ℝ → ℝ} (hcoeff : IsRegularCoeff p q)
    (α : BoundaryParam) (z : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    -((p x : ℂ) * regThetaDeriv p q α z x * starRingEnd ℂ (regTheta p q α z x)).im =
      z.im * ∫ y in (0 : ℝ)..x, ‖regTheta p q α z y‖ ^ 2 := by
  have hsol : IsSolOn p q z (Set.Icc 0 x) (regTheta p q α z) (regThetaDeriv p q α z) :=
    (isSol_regTheta hcoeff α z).mono Icc_subset_Ici_self
  have hW0 : wronskian p (regTheta p q α z) (regThetaDeriv p q α z)
      (fun t ↦ starRingEnd ℂ (regTheta p q α z t))
      (fun t ↦ starRingEnd ℂ (regThetaDeriv p q α z t)) 0 = 0 := by
    cases α with
    | finite a => simp [wronskian_apply, regTheta_finite_zero hcoeff a z]
    | dirichlet => simp [wronskian_apply, regThetaDeriv_dirichlet_zero hcoeff z]
  exact neg_im_mul_deriv_mul_conj_of_wronskian_zero hx hsol hW0

/-! ### 7. Concrete Non-Vacuity Witness ($p \equiv 1$, $q \equiv 1$, $z = 0$) -/

/-- The constant coefficients $p \equiv 1$, $q \equiv 1$ are regular on $[0, \infty)$. -/
theorem isRegularCoeff_one_one : IsRegularCoeff (fun _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) where
  hp_pos _ _ := zero_lt_one
  hp_contDiff := contDiffOn_const
  hq_cont := continuousOn_const

private lemma isSol_cos_sin_one_one (c₁ c₂ : ℂ) :
    IsSol (fun _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) 0
      (fun x ↦ c₁ * (Real.cos x : ℂ) + c₂ * (Real.sin x : ℂ))
      (fun x ↦ -c₁ * (Real.sin x : ℂ) + c₂ * (Real.cos x : ℂ)) := fun x _ ↦ by
  have hcos : HasDerivAt (fun t : ℝ ↦ (Real.cos t : ℂ)) (-(Real.sin x : ℂ)) x := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (Real.hasDerivAt_cos x)
    exact h.congr_deriv (by simp)
  have hsin : HasDerivAt (fun t : ℝ ↦ (Real.sin t : ℂ)) (Real.cos x : ℂ) x := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (Real.hasDerivAt_sin x)
    exact h.congr_deriv (by simp)
  refine ⟨((hcos.const_mul c₁).add (hsin.const_mul c₂)).hasDerivWithinAt.congr_deriv (by ring), ?_⟩
  have h2 := ((hsin.const_mul (-c₁)).add (hcos.const_mul c₂)).hasDerivWithinAt (s := Set.Ici 0)
  refine (h2.congr_deriv ?_).congr (fun t _ ↦ by simp) (by simp)
  simp only [Complex.ofReal_one, add_zero]
  ring

/-- Concrete witness: for $p \equiv 1$, $q \equiv 1$, finite boundary parameter $a$, and $z = 0$,
$\varphi_0(x) = \cos x + a \sin x$ on $[0, \infty)$. -/
theorem regPhi_one_one_finite_zero_eq (a : ℝ) {x : ℝ} (hx : x ∈ Set.Ici (0 : ℝ)) :
    regPhi (fun _ ↦ 1) (fun _ ↦ 1) (.finite a) 0 x =
      (Real.cos x : ℂ) + (a : ℂ) * (Real.sin x : ℂ) := by
  have h := (isSol_regPhi isRegularCoeff_one_one (.finite a) 0).eqOn_of_init
    ordConnected_Ici subset_rfl isRegularCoeff_one_one (isSol_cos_sin_one_one 1 (a : ℂ))
    self_mem_Ici (by simp [regPhi_finite_zero isRegularCoeff_one_one a 0])
    (by simp [regPhiDeriv_finite_zero isRegularCoeff_one_one a 0])
  simpa using h.1 hx

/-- Concrete witness: for $p \equiv 1$, $q \equiv 1$, finite boundary parameter $a$, and $z = 0$,
$\theta_0(x) = -\sin x$ on $[0, \infty)$. -/
theorem regTheta_one_one_finite_zero_eq (a : ℝ) {x : ℝ} (hx : x ∈ Set.Ici (0 : ℝ)) :
    regTheta (fun _ ↦ 1) (fun _ ↦ 1) (.finite a) 0 x = -(Real.sin x : ℂ) := by
  have h := (isSol_regTheta isRegularCoeff_one_one (.finite a) 0).eqOn_of_init
    ordConnected_Ici subset_rfl isRegularCoeff_one_one (isSol_cos_sin_one_one 0 (-1))
    self_mem_Ici (by simp [regTheta_finite_zero isRegularCoeff_one_one a 0])
    (by simp [regThetaDeriv_finite_zero isRegularCoeff_one_one a 0])
  simpa using h.1 hx

/-- Concrete witness: for $p \equiv 1$, $q \equiv 1$, Dirichlet boundary condition, and $z = 0$,
$\varphi_0(x) = \sin x$ on $[0, \infty)$. -/
theorem regPhi_one_one_dirichlet_zero_eq {x : ℝ} (hx : x ∈ Set.Ici (0 : ℝ)) :
    regPhi (fun _ ↦ 1) (fun _ ↦ 1) .dirichlet 0 x = (Real.sin x : ℂ) := by
  have h := (isSol_regPhi isRegularCoeff_one_one .dirichlet 0).eqOn_of_init
    ordConnected_Ici subset_rfl isRegularCoeff_one_one (isSol_cos_sin_one_one 0 1)
    self_mem_Ici (by simp [regPhi_dirichlet_zero isRegularCoeff_one_one 0])
    (by simp [regPhiDeriv_dirichlet_zero isRegularCoeff_one_one 0])
  simpa using h.1 hx

/-- Concrete witness: for $p \equiv 1$, $q \equiv 1$, Dirichlet boundary condition, and $z = 0$,
$\theta_0(x) = \cos x$ on $[0, \infty)$. -/
theorem regTheta_one_one_dirichlet_zero_eq {x : ℝ} (hx : x ∈ Set.Ici (0 : ℝ)) :
    regTheta (fun _ ↦ 1) (fun _ ↦ 1) .dirichlet 0 x = (Real.cos x : ℂ) := by
  have h := (isSol_regTheta isRegularCoeff_one_one .dirichlet 0).eqOn_of_init
    ordConnected_Ici subset_rfl isRegularCoeff_one_one (isSol_cos_sin_one_one 1 0)
    self_mem_Ici (by simp [regTheta_dirichlet_zero isRegularCoeff_one_one 0])
    (by simp [regThetaDeriv_dirichlet_zero isRegularCoeff_one_one 0])
  simpa using h.1 hx

/-- Concrete witness: the canonical fundamental pair for $p \equiv 1$, $q \equiv 1$ has
Wronskian identically equal to $1$ on $[0, \infty)$. -/
theorem wronskian_regPhi_regTheta_one_one (α : BoundaryParam) (z : ℂ) {x : ℝ}
    (hx : x ∈ Set.Ici (0 : ℝ)) :
    wronskian (fun _ ↦ 1)
      (regPhi (fun _ ↦ 1) (fun _ ↦ 1) α z) (regPhiDeriv (fun _ ↦ 1) (fun _ ↦ 1) α z)
      (regTheta (fun _ ↦ 1) (fun _ ↦ 1) α z) (regThetaDeriv (fun _ ↦ 1) (fun _ ↦ 1) α z) x = 1 :=
  wronskian_regPhi_regTheta isRegularCoeff_one_one α z hx

end SturmLiouville
