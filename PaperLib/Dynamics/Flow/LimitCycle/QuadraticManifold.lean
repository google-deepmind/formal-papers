module

public import PaperLib.Dynamics.CenterManifoldReduction.SpectralSplitting
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Positivity

/-!
# Quadratic Invariant-Manifold Jet Calculus for Planar-Plus-Stable Systems

Quadratic invariant-manifold jet calculus for three-dimensional block-diagonal planar-plus-stable
semilinear systems on $(\mathbb{R} \times \mathbb{R}) \times \mathbb{R}$, specializing the
coupled/reduced vector-field invariance PDE infrastructure of
`PaperLib.Dynamics.CenterManifoldReduction.SpectralSplitting` to homogeneous planar quadratic
graphs $z = a_0 x^2 + a_1 x y + a_2 y^2$, trivariate quadratic couplings, cubic-order tangency
equations, and the $3 \times 3$ Sylvester determinant governing nonresonant quadratic jet
solvability, all proved under standard Lean axioms.

## Main definitions
- `PaperLib.Dynamics.quadraticForm2D`, `PaperLib.Dynamics.quadraticForm2DFDeriv`: homogeneous
  planar quadratic forms on `ℝ × ℝ` and their candidate Fréchet derivatives.
- `PaperLib.Dynamics.quadraticCoupling3D`: homogeneous trivariate quadratic couplings on
  `(ℝ × ℝ) × ℝ`.
- `PaperLib.Dynamics.planarProdCLM`, `PaperLib.Dynamics.stableScalarCLM`: continuous linear planar
  block operators on `ℝ × ℝ` and scalar stable operators `u ↦ -lam * u` on `ℝ`.
- `PaperLib.Dynamics.quadJetCoeffX2`, `PaperLib.Dynamics.quadJetCoeffXY`,
  `PaperLib.Dynamics.quadJetCoeffY2`: quadratic invariance defect jet coefficients along
  homogeneous quadratic graphs.
- `PaperLib.Dynamics.quadSylvesterDet`, `PaperLib.Dynamics.quadSylvesterMatrix`: explicit $3 \times
  3$ Sylvester matrix and determinant governing quadratic jet solvability.

## Main results
- `PaperLib.Dynamics.quadraticForm2D_add_sub_fderiv`, `PaperLib.Dynamics.norm_quadraticForm2D_le`,
  `PaperLib.Dynamics.norm_quadraticForm2DFDeriv_apply_le`,
  `PaperLib.Dynamics.hasFDerivAt_quadraticForm2D`, `PaperLib.Dynamics.isBigO_quadraticForm2D_sq`:
  exact second-order Taylor identity, Fréchet derivatives, and quadratic `=O(‖p‖ ^ 2)` bounds for
  homogeneous planar quadratic forms.
- `PaperLib.Dynamics.isBigO_quadraticCoupling3D_comp_graph_sq`,
  `PaperLib.Dynamics.quadraticCoupling3D_sub_xy_isBigO_cube`: `=O(‖p‖ ^ 2)` and cubic-remainder
  `=O(‖p‖ ^ 3)` asymptotics of trivariate quadratic couplings along quadratic graphs.
- `PaperLib.Dynamics.quadraticForm2D_isBigO_cube_iff`,
  `PaperLib.Dynamics.invarianceDefect_sub_quadraticForm2D_isBigO_cube`,
  `PaperLib.Dynamics.invarianceDefect_isBigO_cube_iff`: cubic-order tangency characterization of
  `Dynamics.invarianceDefect` along quadratic graphs, together with center-nonlinearity Big-O
  helpers `PaperLib.Dynamics.isBigO_cubicRadial_smul_sq`, `PaperLib.Dynamics.isBigO_cubicRadial_sq`,
  `PaperLib.Dynamics.isBigO_norm_of_differentiableAt_zero`, and
  `PaperLib.Dynamics.isBigO_lienardNonlinearDamping_sq`.
- `PaperLib.Dynamics.det_quadSylvesterMatrix`, `PaperLib.Dynamics.quadSylvesterDet_eq_det`,
  `PaperLib.Dynamics.quadSylvesterDet_pos`, `PaperLib.Dynamics.existsUnique_quadJet_solution`,
  `PaperLib.Dynamics.forall_existsUnique_quadJet_solution_iff`,
  `PaperLib.Dynamics.quadSylvesterDet_eq_zero_of_add_trace_eq_zero`,
  `PaperLib.Dynamics.quadJet_compatibility_of_add_trace_eq_zero`,
  `PaperLib.Dynamics.quadJet_scalar_iff_of_add_trace_eq_zero`,
  `PaperLib.Dynamics.not_exists_quadJet_solution_resonant`: explicit $3 \times 3$ Sylvester
  determinant formula, positivity under non-negative trace and positive planar determinant with
  `0 < lam`, necessary and sufficient unique solvability of the quadratic jet system, and
  trace-resonance obstructions.
- `PaperLib.Dynamics.quadSylvesterDet_companion`,
  `PaperLib.Dynamics.quadSylvesterDet_companion_pos`,
  `PaperLib.Dynamics.quadJet_companion_zero_iff`: closed-form Sylvester determinant and quadratic
  jet solution for coupled Liénard companion linearizations.

## References
- J. Carr, *Applications of Centre Manifold Theory*, Springer, 1981,
  `doi:10.1007/978-1-4612-5929-9`.
- M. Haragus and G. Iooss, *Local Bifurcations, Center Manifolds, and Normal Forms in
  Infinite-Dimensional Dynamical Systems*, Springer, 2010, `doi:10.1007/978-0-85729-112-7`.
- J. Guckenheimer and P. Holmes, *Nonlinear Oscillations, Dynamical Systems, and Bifurcations of
  Vector Fields*, Springer, 1983, `doi:10.1007/978-1-4612-1140-2`.
- Y. A. Kuznetsov, *Elements of Applied Bifurcation Theory*, Springer, 2004,
  `doi:10.1007/978-1-4757-3978-7`.
* Souma Mazumdar, Premashis Kumar, Gautam Gangopadhyay, *Limit Cycle Analysis of 3-D Nonlinear
  systems*, arXiv:2106.06456 (2021) (source licensed under CC BY 4.0).
-/

public section

open Asymptotics Filter Topology Dynamics

namespace PaperLib.Dynamics

/-! ### Part 1: Homogeneous planar quadratic graphs and trivariate quadratic couplings -/

section QuadraticFormsAndCouplings

/-- Homogeneous planar quadratic form `a₀ * p.1 ^ 2 + a₁ * p.1 * p.2 + a₂ * p.2 ^ 2` on `ℝ × ℝ`. -/
@[expose] def quadraticForm2D (a₀ a₁ a₂ : ℝ) (p : ℝ × ℝ) : ℝ :=
  a₀ * p.1 ^ 2 + a₁ * p.1 * p.2 + a₂ * p.2 ^ 2

/-- Definitional expansion of `PaperLib.Dynamics.quadraticForm2D`. -/
lemma quadraticForm2D_def (a₀ a₁ a₂ : ℝ) :
    quadraticForm2D a₀ a₁ a₂ = fun p : ℝ × ℝ ↦ a₀ * p.1 ^ 2 + a₁ * p.1 * p.2 + a₂ * p.2 ^ 2 :=
  rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.quadraticForm2D`. -/
@[simp, grind =] lemma quadraticForm2D_apply (a₀ a₁ a₂ : ℝ) (p : ℝ × ℝ) :
    quadraticForm2D a₀ a₁ a₂ p = a₀ * p.1 ^ 2 + a₁ * p.1 * p.2 + a₂ * p.2 ^ 2 :=
  rfl

/-- `PaperLib.Dynamics.quadraticForm2D` vanishes at the origin `0 : ℝ × ℝ`. -/
@[simp high] lemma quadraticForm2D_zero (a₀ a₁ a₂ : ℝ) : quadraticForm2D a₀ a₁ a₂ 0 = 0 := by
  simp

private lemma abs_fst_le_norm (p : ℝ × ℝ) : |p.1| ≤ ‖p‖ := by
  simpa only [Real.norm_eq_abs] using norm_fst_le p

private lemma abs_snd_le_norm (p : ℝ × ℝ) : |p.2| ≤ ‖p‖ := by
  simpa only [Real.norm_eq_abs] using norm_snd_le p

private lemma isBigO_norm_cube_sq :
    (fun p : ℝ × ℝ ↦ ‖p‖ ^ 3) =O[nhds 0] (fun p : ℝ × ℝ ↦ ‖p‖ ^ 2) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) zero_lt_one] with p hp
  have hp1 : ‖p‖ ≤ 1 := le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hp)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg p) 3), Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg ‖p‖), one_mul]
  nlinarith [sq_nonneg ‖p‖]

/-- Explicit quadratic norm bound `‖h(p)‖ ≤ (|a₀| + |a₁| + |a₂|) ‖p‖ ^ 2` for
`PaperLib.Dynamics.quadraticForm2D`. -/
theorem norm_quadraticForm2D_le (a₀ a₁ a₂ : ℝ) (p : ℝ × ℝ) :
    ‖quadraticForm2D a₀ a₁ a₂ p‖ ≤ (|a₀| + |a₁| + |a₂|) * ‖p‖ ^ 2 := by
  have hx := abs_fst_le_norm p
  have hy := abs_snd_le_norm p
  have hx2 : p.1 ^ 2 ≤ ‖p‖ ^ 2 := by nlinarith [sq_abs p.1, abs_nonneg p.1]
  have hy2 : p.2 ^ 2 ≤ ‖p‖ ^ 2 := by nlinarith [sq_abs p.2, abs_nonneg p.2]
  have hxy : |p.1 * p.2| ≤ ‖p‖ ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul hx hy (abs_nonneg _) (norm_nonneg _)
  rw [quadraticForm2D_apply, Real.norm_eq_abs]
  calc
    |a₀ * p.1 ^ 2 + a₁ * p.1 * p.2 + a₂ * p.2 ^ 2|
        ≤ |a₀ * p.1 ^ 2 + a₁ * p.1 * p.2| + |a₂ * p.2 ^ 2| := abs_add_le _ _
    _ ≤ |a₀ * p.1 ^ 2| + |a₁ * p.1 * p.2| + |a₂ * p.2 ^ 2| := by
        linarith [abs_add_le (a₀ * p.1 ^ 2) (a₁ * p.1 * p.2)]
    _ = |a₀| * p.1 ^ 2 + |a₁| * |p.1 * p.2| + |a₂| * p.2 ^ 2 := by
        rw [abs_mul a₀, abs_of_nonneg (sq_nonneg p.1), mul_assoc a₁ p.1 p.2, abs_mul a₁,
          abs_mul a₂, abs_of_nonneg (sq_nonneg p.2)]
    _ ≤ (|a₀| + |a₁| + |a₂|) * ‖p‖ ^ 2 := by
        nlinarith [abs_nonneg a₀, abs_nonneg a₁, abs_nonneg a₂]

/-- Every homogeneous planar quadratic form `PaperLib.Dynamics.quadraticForm2D a₀ a₁ a₂` is
`O(‖p‖ ^ 2)` near the origin `0 : ℝ × ℝ`. -/
theorem isBigO_quadraticForm2D_sq (a₀ a₁ a₂ : ℝ) :
    quadraticForm2D a₀ a₁ a₂ =O[nhds 0] (fun p : ℝ × ℝ ↦ ‖p‖ ^ 2) :=
  IsBigO.of_bound (|a₀| + |a₁| + |a₂|) <| Eventually.of_forall fun p ↦ by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖p‖)] using
      norm_quadraticForm2D_le a₀ a₁ a₂ p

/-- Candidate Fréchet derivative of `PaperLib.Dynamics.quadraticForm2D a₀ a₁ a₂` at `p : ℝ × ℝ`,
given by `(2 * a₀ * p.1 + a₁ * p.2) • fst + (a₁ * p.1 + 2 * a₂ * p.2) • snd`. -/
@[expose] def quadraticForm2DFDeriv (a₀ a₁ a₂ : ℝ) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  (2 * a₀ * p.1 + a₁ * p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (a₁ * p.1 + 2 * a₂ * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- Definitional expansion of `PaperLib.Dynamics.quadraticForm2DFDeriv`. -/
lemma quadraticForm2DFDeriv_def (a₀ a₁ a₂ : ℝ) (p : ℝ × ℝ) :
    quadraticForm2DFDeriv a₀ a₁ a₂ p =
      (2 * a₀ * p.1 + a₁ * p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (a₁ * p.1 + 2 * a₂ * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ :=
  rfl

/-- Evaluation of `PaperLib.Dynamics.quadraticForm2DFDeriv a₀ a₁ a₂ p` on a tangent vector
`v : ℝ × ℝ`. -/
@[simp, grind =] lemma quadraticForm2DFDeriv_apply (a₀ a₁ a₂ : ℝ) (p v : ℝ × ℝ) :
    quadraticForm2DFDeriv a₀ a₁ a₂ p v =
      (2 * a₀ * p.1 + a₁ * p.2) * v.1 + (a₁ * p.1 + 2 * a₂ * p.2) * v.2 := by
  simp [quadraticForm2DFDeriv]

/-- At the origin `0 : ℝ × ℝ`, `PaperLib.Dynamics.quadraticForm2DFDeriv` vanishes as a continuous
linear functional. -/
@[simp] lemma quadraticForm2DFDeriv_zero (a₀ a₁ a₂ : ℝ) :
    quadraticForm2DFDeriv a₀ a₁ a₂ 0 = 0 := by
  apply ContinuousLinearMap.ext; intro v; simp

/-- Exact second-order Taylor identity `h(p + w) - h(p) - Dh(p)(w) = h(w)` for
`PaperLib.Dynamics.quadraticForm2D`. -/
theorem quadraticForm2D_add_sub_fderiv (a₀ a₁ a₂ : ℝ) (p w : ℝ × ℝ) :
    quadraticForm2D a₀ a₁ a₂ (p + w) - quadraticForm2D a₀ a₁ a₂ p -
      quadraticForm2DFDeriv a₀ a₁ a₂ p w = quadraticForm2D a₀ a₁ a₂ w := by
  simp only [quadraticForm2D_apply, quadraticForm2DFDeriv_apply, Prod.fst_add, Prod.snd_add]
  ring

/-- Exact Fréchet derivative of `PaperLib.Dynamics.quadraticForm2D a₀ a₁ a₂` at every point
`p : ℝ × ℝ`. -/
theorem hasFDerivAt_quadraticForm2D (a₀ a₁ a₂ : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (quadraticForm2D a₀ a₁ a₂) (quadraticForm2DFDeriv a₀ a₁ a₂ p) p := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hrem : (fun v : ℝ × ℝ ↦
      quadraticForm2D a₀ a₁ a₂ (p + v) - quadraticForm2D a₀ a₁ a₂ p -
        quadraticForm2DFDeriv a₀ a₁ a₂ p v) = quadraticForm2D a₀ a₁ a₂ := by
    ext v
    exact quadraticForm2D_add_sub_fderiv a₀ a₁ a₂ p v
  rw [hrem]
  refine (isBigO_quadraticForm2D_sq a₀ a₁ a₂).trans_isLittleO (isLittleO_iff.mpr fun c hc ↦ ?_)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hc] with v hv
  have hvc : ‖v‖ ≤ c := le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hv)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖v‖), sq]
  exact mul_le_mul_of_nonneg_right hvc (norm_nonneg v)

/-- Homogeneous trivariate quadratic form
`c₀ * x ^ 2 + c₁ * y ^ 2 + c₂ * z ^ 2 + c₃ * x * y + c₄ * y * z + c₅ * z * x` on
`(ℝ × ℝ) × ℝ`. -/
@[expose] def quadraticCoupling3D (c₀ c₁ c₂ c₃ c₄ c₅ : ℝ) (z : (ℝ × ℝ) × ℝ) : ℝ :=
  c₀ * z.1.1 ^ 2 + c₁ * z.1.2 ^ 2 + c₂ * z.2 ^ 2 +
    c₃ * z.1.1 * z.1.2 + c₄ * z.1.2 * z.2 + c₅ * z.2 * z.1.1

/-- Definitional expansion of `PaperLib.Dynamics.quadraticCoupling3D`. -/
lemma quadraticCoupling3D_def (c₀ c₁ c₂ c₃ c₄ c₅ : ℝ) :
    quadraticCoupling3D c₀ c₁ c₂ c₃ c₄ c₅ = fun z : (ℝ × ℝ) × ℝ ↦
      c₀ * z.1.1 ^ 2 + c₁ * z.1.2 ^ 2 + c₂ * z.2 ^ 2 +
        c₃ * z.1.1 * z.1.2 + c₄ * z.1.2 * z.2 + c₅ * z.2 * z.1.1 :=
  rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.quadraticCoupling3D`. -/
@[simp, grind =] lemma quadraticCoupling3D_apply (c₀ c₁ c₂ c₃ c₄ c₅ : ℝ) (z : (ℝ × ℝ) × ℝ) :
    quadraticCoupling3D c₀ c₁ c₂ c₃ c₄ c₅ z =
      c₀ * z.1.1 ^ 2 + c₁ * z.1.2 ^ 2 + c₂ * z.2 ^ 2 +
        c₃ * z.1.1 * z.1.2 + c₄ * z.1.2 * z.2 + c₅ * z.2 * z.1.1 :=
  rfl

/-- `PaperLib.Dynamics.quadraticCoupling3D` vanishes at the origin `0 : (ℝ × ℝ) × ℝ`. -/
@[simp high] lemma quadraticCoupling3D_zero (c₀ c₁ c₂ c₃ c₄ c₅ : ℝ) :
    quadraticCoupling3D c₀ c₁ c₂ c₃ c₄ c₅ 0 = 0 := by simp

/-- Restricting `PaperLib.Dynamics.quadraticCoupling3D e₀ e₁ e₂ e₃ e₄ e₅` to the quadratic graph
`(p, quadraticForm2D a₀ a₁ a₂ p)` agrees with the planar quadratic form
`quadraticForm2D e₀ e₃ e₁ p = e₀ * p.1 ^ 2 + e₃ * p.1 * p.2 + e₁ * p.2 ^ 2` up to `O(‖p‖ ^ 3)`
near the origin. -/
theorem quadraticCoupling3D_sub_xy_isBigO_cube (e₀ e₁ e₂ e₃ e₄ e₅ a₀ a₁ a₂ : ℝ) :
    (fun p : ℝ × ℝ ↦
      quadraticCoupling3D e₀ e₁ e₂ e₃ e₄ e₅ (p, quadraticForm2D a₀ a₁ a₂ p) -
        quadraticForm2D e₀ e₃ e₁ p) =O[nhds 0] (fun p : ℝ × ℝ ↦ ‖p‖ ^ 3) := by
  set M : ℝ := |a₀| + |a₁| + |a₂|
  refine IsBigO.of_bound (M * (|e₂| * M + |e₄| + |e₅|)) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) zero_lt_one] with p hp
  have hp1 : ‖p‖ ≤ 1 := le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hp)
  have hφ : |quadraticForm2D a₀ a₁ a₂ p| ≤ M * ‖p‖ ^ 2 := by
    simpa only [Real.norm_eq_abs] using norm_quadraticForm2D_le a₀ a₁ a₂ p
  have hφ1 : |quadraticForm2D a₀ a₁ a₂ p| ≤ M * ‖p‖ := by
    have hsq : ‖p‖ ^ 2 ≤ ‖p‖ := by nlinarith [norm_nonneg p]
    have hM0 : 0 ≤ M := by positivity
    nlinarith
  have hfac : quadraticCoupling3D e₀ e₁ e₂ e₃ e₄ e₅ (p, quadraticForm2D a₀ a₁ a₂ p) -
      quadraticForm2D e₀ e₃ e₁ p =
      quadraticForm2D a₀ a₁ a₂ p *
        (e₂ * quadraticForm2D a₀ a₁ a₂ p + e₄ * p.2 + e₅ * p.1) := by
    simp only [quadraticCoupling3D_apply, quadraticForm2D_apply]
    ring
  have hlin : |e₂ * quadraticForm2D a₀ a₁ a₂ p + e₄ * p.2 + e₅ * p.1| ≤
      (|e₂| * M + |e₄| + |e₅|) * ‖p‖ := by
    calc
      |e₂ * quadraticForm2D a₀ a₁ a₂ p + e₄ * p.2 + e₅ * p.1|
          ≤ |e₂ * quadraticForm2D a₀ a₁ a₂ p + e₄ * p.2| + |e₅ * p.1| := abs_add_le _ _
      _ ≤ |e₂ * quadraticForm2D a₀ a₁ a₂ p| + |e₄ * p.2| + |e₅ * p.1| := by
          linarith [abs_add_le (e₂ * quadraticForm2D a₀ a₁ a₂ p) (e₄ * p.2)]
      _ = |e₂| * |quadraticForm2D a₀ a₁ a₂ p| + |e₄| * |p.2| + |e₅| * |p.1| := by
          rw [abs_mul, abs_mul, abs_mul]
      _ ≤ (|e₂| * M + |e₄| + |e₅|) * ‖p‖ := by
          nlinarith [abs_fst_le_norm p, abs_snd_le_norm p,
            abs_nonneg e₂, abs_nonneg e₄, abs_nonneg e₅]
  rw [hfac, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (norm_nonneg p) 3)]
  calc
    |quadraticForm2D a₀ a₁ a₂ p| * |e₂ * quadraticForm2D a₀ a₁ a₂ p + e₄ * p.2 + e₅ * p.1|
        ≤ (M * ‖p‖ ^ 2) * ((|e₂| * M + |e₄| + |e₅|) * ‖p‖) :=
        mul_le_mul hφ hlin (abs_nonneg _) (by positivity)
    _ = M * (|e₂| * M + |e₄| + |e₅|) * ‖p‖ ^ 3 := by ring

/-- Restricting `PaperLib.Dynamics.quadraticCoupling3D` to a homogeneous quadratic graph over
`ℝ × ℝ` yields an `O(‖p‖ ^ 2)` function near the origin. -/
theorem isBigO_quadraticCoupling3D_comp_graph_sq (c₀ c₁ c₂ c₃ c₄ c₅ a₀ a₁ a₂ : ℝ) :
    (fun p : ℝ × ℝ ↦
      quadraticCoupling3D c₀ c₁ c₂ c₃ c₄ c₅ (p, quadraticForm2D a₀ a₁ a₂ p)) =O[nhds 0]
      (fun p : ℝ × ℝ ↦ ‖p‖ ^ 2) := by
  have hcube_sq : (fun p : ℝ × ℝ ↦ ‖p‖ ^ 3) =O[nhds 0] (fun p : ℝ × ℝ ↦ ‖p‖ ^ 2) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) zero_lt_one] with p hp
    have hp1 : ‖p‖ ≤ 1 := le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hp)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg p) 3), Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg ‖p‖), one_mul]
    nlinarith [sq_nonneg ‖p‖]
  have hrem := (quadraticCoupling3D_sub_xy_isBigO_cube c₀ c₁ c₂ c₃ c₄ c₅ a₀ a₁ a₂).trans hcube_sq
  have hsum := hrem.add (isBigO_quadraticForm2D_sq c₀ c₃ c₁)
  simpa only [sub_add_cancel] using hsum

/-- Continuous `ℝ`-linear operator on `ℝ × ℝ` with matrix entries `((a₁₁, a₁₂), (a₂₁, a₂₂))`. -/
@[expose] def planarProdCLM (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (a₁₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + a₁₂ • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (a₂₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + a₂₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- Definitional expansion of `PaperLib.Dynamics.planarProdCLM`. -/
lemma planarProdCLM_def (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) :
    planarProdCLM a₁₁ a₁₂ a₂₁ a₂₂ =
      (a₁₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + a₁₂ • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (a₂₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + a₂₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) :=
  rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.planarProdCLM`. -/
@[simp, grind =] lemma planarProdCLM_apply (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (p : ℝ × ℝ) :
    planarProdCLM a₁₁ a₁₂ a₂₁ a₂₂ p = (a₁₁ * p.1 + a₁₂ * p.2, a₂₁ * p.1 + a₂₂ * p.2) := by
  simp [planarProdCLM]

/-- First coordinate of `PaperLib.Dynamics.planarProdCLM`. -/
lemma planarProdCLM_fst (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (p : ℝ × ℝ) :
    (planarProdCLM a₁₁ a₁₂ a₂₁ a₂₂ p).1 = a₁₁ * p.1 + a₁₂ * p.2 := by
  simp

/-- Second coordinate of `PaperLib.Dynamics.planarProdCLM`. -/
lemma planarProdCLM_snd (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (p : ℝ × ℝ) :
    (planarProdCLM a₁₁ a₁₂ a₂₁ a₂₂ p).2 = a₂₁ * p.1 + a₂₂ * p.2 := by
  simp

/-- Continuous `ℝ`-linear scalar stable operator `u ↦ -lam * u` on `ℝ`. -/
@[expose] def stableScalarCLM (lam : ℝ) : ℝ →L[ℝ] ℝ :=
  (-lam) • ContinuousLinearMap.id ℝ ℝ

/-- Definitional expansion of `PaperLib.Dynamics.stableScalarCLM`. -/
lemma stableScalarCLM_def (lam : ℝ) :
    stableScalarCLM lam = (-lam) • ContinuousLinearMap.id ℝ ℝ :=
  rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.stableScalarCLM`. -/
@[simp, grind =] lemma stableScalarCLM_apply (lam u : ℝ) :
    stableScalarCLM lam u = -lam * u := by
  simp [stableScalarCLM]

end QuadraticFormsAndCouplings

/-! ### Part 2: Cubic-order tangency characterization -/

section CubicTangencyCharacterization

private lemma apply_eq_zero_of_quadraticForm2D_isBigO_cube {c₂₀ c₁₁ c₀₂ : ℝ}
    (h : quadraticForm2D c₂₀ c₁₁ c₀₂ =O[nhds 0] (fun p : ℝ × ℝ ↦ ‖p‖ ^ 3)) (u : ℝ × ℝ) :
    quadraticForm2D c₂₀ c₁₁ c₀₂ u = 0 := by
  by_contra hne
  have hq : 0 < |quadraticForm2D c₂₀ c₁₁ c₀₂ u| := abs_pos.mpr hne
  have hu0 : u ≠ 0 := fun hu ↦ hne (by simp [hu])
  have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  obtain ⟨C, hC, hbound⟩ := isBigO_iff'.mp h
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hbound
  set t : ℝ := min (δ / (2 * ‖u‖)) (|quadraticForm2D c₂₀ c₁₁ c₀₂ u| / (2 * C * ‖u‖ ^ 3))
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have ht_le₁ : t ≤ δ / (2 * ‖u‖) := min_le_left _ _
  have ht_le₂ : t ≤ |quadraticForm2D c₂₀ c₁₁ c₀₂ u| / (2 * C * ‖u‖ ^ 3) := min_le_right _ _
  have htu_norm : ‖t • u‖ = t * ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have htu_lt : dist (t • u) 0 < δ := by
    rw [dist_zero_right, htu_norm]
    have h1 : t * ‖u‖ ≤ (δ / (2 * ‖u‖)) * ‖u‖ :=
      mul_le_mul_of_nonneg_right ht_le₁ hun.le
    have h2 : (δ / (2 * ‖u‖)) * ‖u‖ = δ / 2 := by field_simp [hun.ne']
    linarith
  have hpt := hball (y := t • u) htu_lt
  have hhom : quadraticForm2D c₂₀ c₁₁ c₀₂ (t • u) = t ^ 2 * quadraticForm2D c₂₀ c₁₁ c₀₂ u := by
    simp only [quadraticForm2D_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [hhom, Real.norm_eq_abs, abs_mul, abs_of_pos (sq_pos_of_pos ht), Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (norm_nonneg _) 3), htu_norm] at hpt
  have hcancel : |quadraticForm2D c₂₀ c₁₁ c₀₂ u| ≤ C * ‖u‖ ^ 3 * t := by
    have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
    nlinarith [show C * (t * ‖u‖) ^ 3 = t ^ 2 * (C * ‖u‖ ^ 3 * t) by ring]
  have hcu : 0 < C * ‖u‖ ^ 3 := by positivity
  have hhalf : C * ‖u‖ ^ 3 * t ≤ |quadraticForm2D c₂₀ c₁₁ c₀₂ u| / 2 := by
    calc
      C * ‖u‖ ^ 3 * t ≤ C * ‖u‖ ^ 3 * (|quadraticForm2D c₂₀ c₁₁ c₀₂ u| / (2 * C * ‖u‖ ^ 3)) :=
        mul_le_mul_of_nonneg_left ht_le₂ hcu.le
      _ = |quadraticForm2D c₂₀ c₁₁ c₀₂ u| / 2 := by field_simp [hC.ne', hun.ne']
  linarith

/-- A homogeneous planar quadratic form `PaperLib.Dynamics.quadraticForm2D c₂₀ c₁₁ c₀₂` is
`O(‖p‖ ^ 3)` near the origin iff all three coefficients vanish. -/
theorem quadraticForm2D_isBigO_cube_iff (c₂₀ c₁₁ c₀₂ : ℝ) :
    quadraticForm2D c₂₀ c₁₁ c₀₂ =O[nhds 0] (fun p : ℝ × ℝ ↦ ‖p‖ ^ 3) ↔
      c₂₀ = 0 ∧ c₁₁ = 0 ∧ c₀₂ = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h10 := apply_eq_zero_of_quadraticForm2D_isBigO_cube h (1, 0)
    have h01 := apply_eq_zero_of_quadraticForm2D_isBigO_cube h (0, 1)
    have h11 := apply_eq_zero_of_quadraticForm2D_isBigO_cube h (1, 1)
    simp only [quadraticForm2D_apply] at h10 h01 h11
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    have hzero : quadraticForm2D 0 0 0 = 0 := by ext p; simp
    rw [hzero]
    exact isBigO_zero _ _

/-- Coefficient of `x ^ 2` in the quadratic invariance defect jet along
`z = a₀ * x ^ 2 + a₁ * x * y + a₂ * y ^ 2`. -/
@[expose] def quadJetCoeffX2 (a₁₁ a₂₁ lam e₀ a₀ a₁ : ℝ) : ℝ :=
  (2 * a₁₁ + lam) * a₀ + a₂₁ * a₁ - e₀

/-- Definitional expansion of `PaperLib.Dynamics.quadJetCoeffX2`. -/
lemma quadJetCoeffX2_def (a₁₁ a₂₁ lam e₀ a₀ a₁ : ℝ) :
    quadJetCoeffX2 a₁₁ a₂₁ lam e₀ a₀ a₁ = (2 * a₁₁ + lam) * a₀ + a₂₁ * a₁ - e₀ :=
  rfl

/-- Evaluation of `PaperLib.Dynamics.quadJetCoeffX2`. -/
@[simp, grind =] lemma quadJetCoeffX2_apply (a₁₁ a₂₁ lam e₀ a₀ a₁ : ℝ) :
    quadJetCoeffX2 a₁₁ a₂₁ lam e₀ a₀ a₁ = (2 * a₁₁ + lam) * a₀ + a₂₁ * a₁ - e₀ :=
  rfl

/-- Coefficient of `x * y` in the quadratic invariance defect jet along
`z = a₀ * x ^ 2 + a₁ * x * y + a₂ * y ^ 2`. -/
@[expose] def quadJetCoeffXY (a₁₁ a₁₂ a₂₁ a₂₂ lam e₃ a₀ a₁ a₂ : ℝ) : ℝ :=
  2 * a₁₂ * a₀ + (a₁₁ + a₂₂ + lam) * a₁ + 2 * a₂₁ * a₂ - e₃

/-- Definitional expansion of `PaperLib.Dynamics.quadJetCoeffXY`. -/
lemma quadJetCoeffXY_def (a₁₁ a₁₂ a₂₁ a₂₂ lam e₃ a₀ a₁ a₂ : ℝ) :
    quadJetCoeffXY a₁₁ a₁₂ a₂₁ a₂₂ lam e₃ a₀ a₁ a₂ =
      2 * a₁₂ * a₀ + (a₁₁ + a₂₂ + lam) * a₁ + 2 * a₂₁ * a₂ - e₃ :=
  rfl

/-- Evaluation of `PaperLib.Dynamics.quadJetCoeffXY`. -/
@[simp, grind =] lemma quadJetCoeffXY_apply (a₁₁ a₁₂ a₂₁ a₂₂ lam e₃ a₀ a₁ a₂ : ℝ) :
    quadJetCoeffXY a₁₁ a₁₂ a₂₁ a₂₂ lam e₃ a₀ a₁ a₂ =
      2 * a₁₂ * a₀ + (a₁₁ + a₂₂ + lam) * a₁ + 2 * a₂₁ * a₂ - e₃ :=
  rfl

/-- Coefficient of `y ^ 2` in the quadratic invariance defect jet along
`z = a₀ * x ^ 2 + a₁ * x * y + a₂ * y ^ 2`. -/
@[expose] def quadJetCoeffY2 (a₁₂ a₂₂ lam e₁ a₁ a₂ : ℝ) : ℝ :=
  a₁₂ * a₁ + (2 * a₂₂ + lam) * a₂ - e₁

/-- Definitional expansion of `PaperLib.Dynamics.quadJetCoeffY2`. -/
lemma quadJetCoeffY2_def (a₁₂ a₂₂ lam e₁ a₁ a₂ : ℝ) :
    quadJetCoeffY2 a₁₂ a₂₂ lam e₁ a₁ a₂ = a₁₂ * a₁ + (2 * a₂₂ + lam) * a₂ - e₁ :=
  rfl

/-- Evaluation of `PaperLib.Dynamics.quadJetCoeffY2`. -/
@[simp, grind =] lemma quadJetCoeffY2_apply (a₁₂ a₂₂ lam e₁ a₁ a₂ : ℝ) :
    quadJetCoeffY2 a₁₂ a₂₂ lam e₁ a₁ a₂ = a₁₂ * a₁ + (2 * a₂₂ + lam) * a₂ - e₁ :=
  rfl

/-- Explicit operator-application bound
`‖Dh(p)(v)‖ ≤ 2 (|a₀| + |a₁| + |a₂|) ‖p‖ ‖v‖` for `PaperLib.Dynamics.quadraticForm2DFDeriv`. -/
theorem norm_quadraticForm2DFDeriv_apply_le (a₀ a₁ a₂ : ℝ) (p v : ℝ × ℝ) :
    ‖quadraticForm2DFDeriv a₀ a₁ a₂ p v‖ ≤ 2 * (|a₀| + |a₁| + |a₂|) * ‖p‖ * ‖v‖ := by
  have hx := abs_fst_le_norm p
  have hy := abs_snd_le_norm p
  have hvx := abs_fst_le_norm v
  have hvy := abs_snd_le_norm v
  have hc1 : |2 * a₀ * p.1 + a₁ * p.2| ≤ (2 * |a₀| + |a₁|) * ‖p‖ := by
    calc
      |2 * a₀ * p.1 + a₁ * p.2| ≤ |2 * a₀ * p.1| + |a₁ * p.2| := abs_add_le _ _
      _ = 2 * |a₀| * |p.1| + |a₁| * |p.2| := by
          rw [mul_assoc 2 a₀ p.1, abs_mul 2, abs_of_pos zero_lt_two, abs_mul a₀, abs_mul a₁,
            mul_assoc]
      _ ≤ (2 * |a₀| + |a₁|) * ‖p‖ := by nlinarith [abs_nonneg a₀, abs_nonneg a₁]
  have hc2 : |a₁ * p.1 + 2 * a₂ * p.2| ≤ (|a₁| + 2 * |a₂|) * ‖p‖ := by
    calc
      |a₁ * p.1 + 2 * a₂ * p.2| ≤ |a₁ * p.1| + |2 * a₂ * p.2| := abs_add_le _ _
      _ = |a₁| * |p.1| + 2 * |a₂| * |p.2| := by
          rw [abs_mul a₁, mul_assoc 2 a₂ p.2, abs_mul 2,
            show |(2 : ℝ)| = 2 from abs_of_pos zero_lt_two, abs_mul a₂, mul_assoc]
      _ ≤ (|a₁| + 2 * |a₂|) * ‖p‖ := by nlinarith [abs_nonneg a₁, abs_nonneg a₂]
  rw [quadraticForm2DFDeriv_apply, Real.norm_eq_abs]
  calc
    |(2 * a₀ * p.1 + a₁ * p.2) * v.1 + (a₁ * p.1 + 2 * a₂ * p.2) * v.2|
        ≤ |(2 * a₀ * p.1 + a₁ * p.2) * v.1| + |(a₁ * p.1 + 2 * a₂ * p.2) * v.2| := abs_add_le _ _
    _ = |2 * a₀ * p.1 + a₁ * p.2| * |v.1| + |a₁ * p.1 + 2 * a₂ * p.2| * |v.2| := by
        rw [abs_mul, abs_mul]
    _ ≤ ((2 * |a₀| + |a₁|) * ‖p‖) * ‖v‖ + ((|a₁| + 2 * |a₂|) * ‖p‖) * ‖v‖ := by
        exact add_le_add (mul_le_mul hc1 hvx (abs_nonneg _) (by positivity))
          (mul_le_mul hc2 hvy (abs_nonneg _) (by positivity))
    _ = 2 * (|a₀| + |a₁| + |a₂|) * ‖p‖ * ‖v‖ := by ring

/-- **Quadratic jet expansion of the invariance defect.** When `fc` is `O(‖p‖ ^ 2)` along the
quadratic graph `z = quadraticForm2D a₀ a₁ a₂ p` and `fh` agrees with `quadraticForm2D e₀ e₃ e₁`
along that graph up to `O(‖p‖ ^ 3)`, subtracting the homogeneous quadratic jet form with
coefficients `quadJetCoeffX2`, `quadJetCoeffXY`, `quadJetCoeffY2` from `invarianceDefect` leaves an
`O(‖p‖ ^ 3)` remainder near the origin. -/
theorem invarianceDefect_sub_quadraticForm2D_isBigO_cube (a₁₁ a₁₂ a₂₁ a₂₂ lam : ℝ)
    {fc : (ℝ × ℝ) × ℝ → ℝ × ℝ} {fh : (ℝ × ℝ) × ℝ → ℝ} {e₀ e₁ e₃ a₀ a₁ a₂ : ℝ}
    (hfc : (fun p ↦ fc (p, quadraticForm2D a₀ a₁ a₂ p)) =O[nhds 0] (fun p : ℝ × ℝ ↦ ‖p‖ ^ 2))
    (hfh : (fun p ↦ fh (p, quadraticForm2D a₀ a₁ a₂ p) - quadraticForm2D e₀ e₃ e₁ p) =O[nhds 0]
      (fun p : ℝ × ℝ ↦ ‖p‖ ^ 3)) :
    (fun p ↦ invarianceDefect (planarProdCLM a₁₁ a₁₂ a₂₁ a₂₂) (stableScalarCLM lam) fc fh
        (quadraticForm2D a₀ a₁ a₂) (quadraticForm2DFDeriv a₀ a₁ a₂ p) p -
      quadraticForm2D (quadJetCoeffX2 a₁₁ a₂₁ lam e₀ a₀ a₁)
        (quadJetCoeffXY a₁₁ a₁₂ a₂₁ a₂₂ lam e₃ a₀ a₁ a₂)
        (quadJetCoeffY2 a₁₂ a₂₂ lam e₁ a₁ a₂) p) =O[nhds 0] (fun p : ℝ × ℝ ↦ ‖p‖ ^ 3) := by
  have hdf_fc : (fun p : ℝ × ℝ ↦
      quadraticForm2DFDeriv a₀ a₁ a₂ p (fc (p, quadraticForm2D a₀ a₁ a₂ p))) =O[nhds 0]
      (fun p : ℝ × ℝ ↦ ‖p‖ ^ 3) := by
    obtain ⟨C, _, hfc_bound⟩ := isBigO_iff'.mp hfc
    refine IsBigO.of_bound (2 * (|a₀| + |a₁| + |a₂|) * C) ?_
    filter_upwards [hfc_bound] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖p‖)] at hp
    rw [Real.norm_eq_abs (‖p‖ ^ 3), abs_of_nonneg (pow_nonneg (norm_nonneg p) 3)]
    calc
      ‖quadraticForm2DFDeriv a₀ a₁ a₂ p (fc (p, quadraticForm2D a₀ a₁ a₂ p))‖
          ≤ 2 * (|a₀| + |a₁| + |a₂|) * ‖p‖ * ‖fc (p, quadraticForm2D a₀ a₁ a₂ p)‖ :=
        norm_quadraticForm2DFDeriv_apply_le a₀ a₁ a₂ p _
      _ ≤ 2 * (|a₀| + |a₁| + |a₂|) * ‖p‖ * (C * ‖p‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = 2 * (|a₀| + |a₁| + |a₂|) * C * ‖p‖ ^ 3 := by ring
  have hsub := hdf_fc.sub hfh
  refine hsub.congr' (Eventually.of_forall fun p ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [invarianceDefect_apply, ContinuousLinearMap.map_add]
  simp only [planarProdCLM_apply, stableScalarCLM_apply, quadraticForm2DFDeriv_apply,
    quadraticForm2D_apply, quadJetCoeffX2_apply, quadJetCoeffXY_apply, quadJetCoeffY2_apply]
  ring

/-- **Cubic-order tangency characterization along a quadratic graph.** Under the quadratic jet
hypotheses on `fc` and `fh`, `invarianceDefect` is `O(‖p‖ ^ 3)` near `0` iff all three quadratic
jet coefficients `quadJetCoeffX2`, `quadJetCoeffXY`, and `quadJetCoeffY2` vanish. -/
theorem invarianceDefect_isBigO_cube_iff (a₁₁ a₁₂ a₂₁ a₂₂ lam : ℝ)
    {fc : (ℝ × ℝ) × ℝ → ℝ × ℝ} {fh : (ℝ × ℝ) × ℝ → ℝ} {e₀ e₁ e₃ a₀ a₁ a₂ : ℝ}
    (hfc : (fun p ↦ fc (p, quadraticForm2D a₀ a₁ a₂ p)) =O[nhds 0] (fun p : ℝ × ℝ ↦ ‖p‖ ^ 2))
    (hfh : (fun p ↦ fh (p, quadraticForm2D a₀ a₁ a₂ p) - quadraticForm2D e₀ e₃ e₁ p) =O[nhds 0]
      (fun p : ℝ × ℝ ↦ ‖p‖ ^ 3)) :
    (fun p ↦ invarianceDefect (planarProdCLM a₁₁ a₁₂ a₂₁ a₂₂) (stableScalarCLM lam) fc fh
      (quadraticForm2D a₀ a₁ a₂) (quadraticForm2DFDeriv a₀ a₁ a₂ p) p) =O[nhds 0]
        (fun p : ℝ × ℝ ↦ ‖p‖ ^ 3) ↔
      quadJetCoeffX2 a₁₁ a₂₁ lam e₀ a₀ a₁ = 0 ∧
        quadJetCoeffXY a₁₁ a₁₂ a₂₁ a₂₂ lam e₃ a₀ a₁ a₂ = 0 ∧
        quadJetCoeffY2 a₁₂ a₂₂ lam e₁ a₁ a₂ = 0 := by
  have hrem := invarianceDefect_sub_quadraticForm2D_isBigO_cube a₁₁ a₁₂ a₂₁ a₂₂ lam hfc hfh
  rw [← quadraticForm2D_isBigO_cube_iff]
  refine ⟨fun hdef ↦ ?_, fun hq ↦ ?_⟩
  · simpa only [sub_sub_cancel] using hdef.sub hrem
  · simpa only [sub_add_cancel] using hrem.add hq

/-- For every real coefficient `β : ℝ`, the cubic radial planar nonlinearity
`p ↦ (β * (p.1 ^ 2 + p.2 ^ 2) * p.1, β * (p.1 ^ 2 + p.2 ^ 2) * p.2)` is `O(‖p‖ ^ 2)` near
`0 : ℝ × ℝ`. -/
theorem isBigO_cubicRadial_smul_sq (β : ℝ) :
    (fun p : ℝ × ℝ ↦ (β * (p.1 ^ 2 + p.2 ^ 2) * p.1, β * (p.1 ^ 2 + p.2 ^ 2) * p.2)) =O[nhds 0]
      (fun p : ℝ × ℝ ↦ ‖p‖ ^ 2) := by
  refine IsBigO.of_bound (2 * |β|) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) zero_lt_one] with p hp
  have hp1 : ‖p‖ ≤ 1 := le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hp)
  have hx := abs_fst_le_norm p
  have hy := abs_snd_le_norm p
  have hr2 : p.1 ^ 2 + p.2 ^ 2 ≤ 2 * ‖p‖ ^ 2 := by
    nlinarith [sq_abs p.1, sq_abs p.2, abs_nonneg p.1, abs_nonneg p.2]
  have h1 : |β * (p.1 ^ 2 + p.2 ^ 2) * p.1| ≤ 2 * |β| * ‖p‖ ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (add_nonneg (sq_nonneg p.1) (sq_nonneg p.2))]
    calc
      |β| * (p.1 ^ 2 + p.2 ^ 2) * |p.1|
          ≤ |β| * (2 * ‖p‖ ^ 2) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hr2 (abs_nonneg β)) (hx.trans hp1)
          (abs_nonneg p.1) (by positivity)
      _ = 2 * |β| * ‖p‖ ^ 2 := by ring
  have h2 : |β * (p.1 ^ 2 + p.2 ^ 2) * p.2| ≤ 2 * |β| * ‖p‖ ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (add_nonneg (sq_nonneg p.1) (sq_nonneg p.2))]
    calc
      |β| * (p.1 ^ 2 + p.2 ^ 2) * |p.2|
          ≤ |β| * (2 * ‖p‖ ^ 2) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hr2 (abs_nonneg β)) (hy.trans hp1)
          (abs_nonneg p.2) (by positivity)
      _ = 2 * |β| * ‖p‖ ^ 2 := by ring
  rw [Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg ‖p‖)]
  exact max_le h1 h2

/-- The cubic radial planar nonlinearity
`p ↦ (-p.1 * (p.1 ^ 2 + p.2 ^ 2), -p.2 * (p.1 ^ 2 + p.2 ^ 2))` is `O(‖p‖ ^ 2)` near `0 : ℝ × ℝ`. -/
theorem isBigO_cubicRadial_sq :
    (fun p : ℝ × ℝ ↦ (-p.1 * (p.1 ^ 2 + p.2 ^ 2), -p.2 * (p.1 ^ 2 + p.2 ^ 2))) =O[nhds 0]
      (fun p : ℝ × ℝ ↦ ‖p‖ ^ 2) :=
  (isBigO_cubicRadial_smul_sq (-1)).congr'
    (Eventually.of_forall fun p ↦ by ext <;> (dsimp; ring)) EventuallyEq.rfl

/-- A scalar map `F : ℝ × ℝ → ℝ` vanishing and differentiable at `(0, 0)` satisfies
`F =O[nhds 0] (fun p ↦ ‖p‖)`. -/
theorem isBigO_norm_of_differentiableAt_zero {F : ℝ × ℝ → ℝ}
    (hF0 : F (0, 0) = 0) (hFd : DifferentiableAt ℝ F (0, 0)) :
    F =O[nhds 0] (fun p : ℝ × ℝ ↦ ‖p‖) := by
  rw [Prod.mk_zero_zero] at hF0 hFd
  have h1 : F =O[nhds 0] (fun p : ℝ × ℝ ↦ p) := by
    simpa only [hF0, sub_zero] using hFd.hasFDerivAt.isBigO_sub
  exact h1.norm_right

/-- When `F : ℝ × ℝ → ℝ` satisfies `F =O[nhds 0] (fun p ↦ ‖p‖)`, the Liénard nonlinear damping term
`p ↦ (0, -F p * p.2)` is `O(‖p‖ ^ 2)` near the origin. -/
theorem isBigO_lienardNonlinearDamping_sq {F : ℝ × ℝ → ℝ}
    (hF : F =O[nhds 0] (fun p : ℝ × ℝ ↦ ‖p‖)) :
    (fun p : ℝ × ℝ ↦ ((0 : ℝ), -F p * p.2)) =O[nhds 0] (fun p : ℝ × ℝ ↦ ‖p‖ ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := isBigO_iff'.mp hF
  refine IsBigO.of_bound C ?_
  filter_upwards [hbound] with p hp
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg p)] at hp
  rw [Prod.norm_mk, norm_zero, Real.norm_eq_abs, max_eq_right (abs_nonneg _), abs_mul, abs_neg,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖p‖)]
  have hprod : |F p| * |p.2| ≤ (C * ‖p‖) * ‖p‖ :=
    mul_le_mul hp (abs_snd_le_norm p) (abs_nonneg _) (by positivity)
  linarith [show (C * ‖p‖) * ‖p‖ = C * ‖p‖ ^ 2 by ring]

end CubicTangencyCharacterization

/-! ### Part 3: Sylvester determinant and unique solvability -/

section SylvesterDeterminantAndSolvability

/-- Closed-form Sylvester determinant
`(lam + a₁₁ + a₂₂) * (lam ^ 2 + 2 * (a₁₁ + a₂₂) * lam + 4 * (a₁₁ * a₂₂ - a₁₂ * a₂₁))` of the
`3 × 3` quadratic invariance jet linear system. -/
@[expose] def quadSylvesterDet (a₁₁ a₁₂ a₂₁ a₂₂ lam : ℝ) : ℝ :=
  (lam + a₁₁ + a₂₂) * (lam ^ 2 + 2 * (a₁₁ + a₂₂) * lam + 4 * (a₁₁ * a₂₂ - a₁₂ * a₂₁))

/-- Definitional expansion of `PaperLib.Dynamics.quadSylvesterDet`. -/
lemma quadSylvesterDet_def (a₁₁ a₁₂ a₂₁ a₂₂ lam : ℝ) :
    quadSylvesterDet a₁₁ a₁₂ a₂₁ a₂₂ lam =
      (lam + a₁₁ + a₂₂) * (lam ^ 2 + 2 * (a₁₁ + a₂₂) * lam + 4 * (a₁₁ * a₂₂ - a₁₂ * a₂₁)) :=
  rfl

/-- Evaluation of `PaperLib.Dynamics.quadSylvesterDet`. -/
@[simp, grind =] lemma quadSylvesterDet_apply (a₁₁ a₁₂ a₂₁ a₂₂ lam : ℝ) :
    quadSylvesterDet a₁₁ a₁₂ a₂₁ a₂₂ lam =
      (lam + a₁₁ + a₂₂) * (lam ^ 2 + 2 * (a₁₁ + a₂₂) * lam + 4 * (a₁₁ * a₂₂ - a₁₂ * a₂₁)) :=
  rfl

/-- The `3 × 3` linear system matrix governing the quadratic invariance jet equations
`(quadJetCoeffX2 = 0, quadJetCoeffXY = 0, quadJetCoeffY2 = 0)` in `(a₀, a₁, a₂)`. -/
@[expose] def quadSylvesterMatrix (a₁₁ a₁₂ a₂₁ a₂₂ lam : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 2 * a₁₁ + lam
    | ⟨0, _⟩, ⟨1, _⟩ => a₂₁
    | ⟨0, _⟩, ⟨2, _⟩ => 0
    | ⟨1, _⟩, ⟨0, _⟩ => 2 * a₁₂
    | ⟨1, _⟩, ⟨1, _⟩ => a₁₁ + a₂₂ + lam
    | ⟨1, _⟩, ⟨2, _⟩ => 2 * a₂₁
    | ⟨2, _⟩, ⟨0, _⟩ => 0
    | ⟨2, _⟩, ⟨1, _⟩ => a₁₂
    | ⟨2, _⟩, ⟨2, _⟩ => 2 * a₂₂ + lam

/-- Definitional expansion of `PaperLib.Dynamics.quadSylvesterMatrix`. -/
lemma quadSylvesterMatrix_def (a₁₁ a₁₂ a₂₁ a₂₂ lam : ℝ) :
    quadSylvesterMatrix a₁₁ a₁₂ a₂₁ a₂₂ lam =
      Matrix.of fun i j : Fin 3 ↦
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => 2 * a₁₁ + lam
        | ⟨0, _⟩, ⟨1, _⟩ => a₂₁
        | ⟨0, _⟩, ⟨2, _⟩ => 0
        | ⟨1, _⟩, ⟨0, _⟩ => 2 * a₁₂
        | ⟨1, _⟩, ⟨1, _⟩ => a₁₁ + a₂₂ + lam
        | ⟨1, _⟩, ⟨2, _⟩ => 2 * a₂₁
        | ⟨2, _⟩, ⟨0, _⟩ => 0
        | ⟨2, _⟩, ⟨1, _⟩ => a₁₂
        | ⟨2, _⟩, ⟨2, _⟩ => 2 * a₂₂ + lam :=
  rfl

/-- The determinant of `PaperLib.Dynamics.quadSylvesterMatrix` equals
`PaperLib.Dynamics.quadSylvesterDet`. -/
@[simp, grind =] theorem det_quadSylvesterMatrix (a₁₁ a₁₂ a₂₁ a₂₂ lam : ℝ) :
    (quadSylvesterMatrix a₁₁ a₁₂ a₂₁ a₂₂ lam).det = quadSylvesterDet a₁₁ a₁₂ a₂₁ a₂₂ lam := by
  rw [Matrix.det_fin_three, quadSylvesterDet_apply]
  dsimp [quadSylvesterMatrix]
  ring

/-- `PaperLib.Dynamics.quadSylvesterDet` coincides with the determinant of
`PaperLib.Dynamics.quadSylvesterMatrix`. -/
theorem quadSylvesterDet_eq_det (a₁₁ a₁₂ a₂₁ a₂₂ lam : ℝ) :
    quadSylvesterDet a₁₁ a₁₂ a₂₁ a₂₂ lam = (quadSylvesterMatrix a₁₁ a₁₂ a₂₁ a₂₂ lam).det :=
  (det_quadSylvesterMatrix a₁₁ a₁₂ a₂₁ a₂₂ lam).symm

/-- **Sylvester determinant positivity.** When `0 < lam`, the planar trace `a₁₁ + a₂₂` is
non-negative, and the planar determinant `a₁₁ * a₂₂ - a₁₂ * a₂₁` is strictly positive,
`PaperLib.Dynamics.quadSylvesterDet a₁₁ a₁₂ a₂₁ a₂₂ lam` is strictly positive. -/
theorem quadSylvesterDet_pos {a₁₁ a₁₂ a₂₁ a₂₂ lam : ℝ}
    (hlam : 0 < lam) (htr : 0 ≤ a₁₁ + a₂₂) (hdet : 0 < a₁₁ * a₂₂ - a₁₂ * a₂₁) :
    0 < quadSylvesterDet a₁₁ a₁₂ a₂₁ a₂₂ lam := by
  rw [quadSylvesterDet_apply]
  exact mul_pos (by linarith) (by nlinarith)

/-- **Unique solvability of the quadratic invariance jet equations.** Whenever
`quadSylvesterDet a₁₁ a₁₂ a₂₁ a₂₂ lam ≠ 0`, every right-hand side `(e₀, e₁, e₃)` admits a unique
triple `a = (a₀, a₁, a₂) : ℝ × ℝ × ℝ` solving `quadJetCoeffX2 = 0`, `quadJetCoeffXY = 0`, and
`quadJetCoeffY2 = 0`. -/
theorem existsUnique_quadJet_solution {a₁₁ a₁₂ a₂₁ a₂₂ lam : ℝ}
    (hdet : quadSylvesterDet a₁₁ a₁₂ a₂₁ a₂₂ lam ≠ 0) (e₀ e₁ e₃ : ℝ) :
    ∃! a : ℝ × ℝ × ℝ,
      quadJetCoeffX2 a₁₁ a₂₁ lam e₀ a.1 a.2.1 = 0 ∧
        quadJetCoeffXY a₁₁ a₁₂ a₂₁ a₂₂ lam e₃ a.1 a.2.1 a.2.2 = 0 ∧
        quadJetCoeffY2 a₁₂ a₂₂ lam e₁ a.2.1 a.2.2 = 0 := by
  set Δ : ℝ := quadSylvesterDet a₁₁ a₁₂ a₂₁ a₂₂ lam with hΔ_def
  set p : ℝ := 2 * a₁₁ + lam
  set q : ℝ := a₁₁ + a₂₂ + lam
  set r : ℝ := 2 * a₂₂ + lam
  set N₀ : ℝ := (q * r - 2 * a₁₂ * a₂₁) * e₀ - a₂₁ * r * e₃ + 2 * a₂₁ ^ 2 * e₁
  set N₁ : ℝ := -2 * a₁₂ * r * e₀ + p * r * e₃ - 2 * a₂₁ * p * e₁
  set N₂ : ℝ := 2 * a₁₂ ^ 2 * e₀ - a₁₂ * p * e₃ + (p * q - 2 * a₁₂ * a₂₁) * e₁
  have hΔ_poly : Δ = p * q * r - 2 * a₁₂ * a₂₁ * p - 2 * a₁₂ * a₂₁ * r := by
    rw [hΔ_def, quadSylvesterDet_apply]; ring
  refine ⟨(N₀ / Δ, N₁ / Δ, N₂ / Δ), ?_, ?_⟩
  · simp only [quadJetCoeffX2_apply, quadJetCoeffXY_apply, quadJetCoeffY2_apply]
    refine ⟨?_, ?_, ?_⟩
    · field_simp [hdet]; rw [hΔ_poly]; ring
    · field_simp [hdet]; rw [hΔ_poly]; ring
    · field_simp [hdet]; rw [hΔ_poly]; ring
  · rintro ⟨b₀, b₁, b₂⟩ ⟨h₁, h₂, h₃⟩
    simp only [quadJetCoeffX2_apply, quadJetCoeffXY_apply, quadJetCoeffY2_apply] at h₁ h₂ h₃
    have hb₀ : b₀ = N₀ / Δ := by
      rw [eq_div_iff hdet, hΔ_poly]
      linear_combination (q * r - 2 * a₁₂ * a₂₁) * h₁ - a₂₁ * r * h₂ + 2 * a₂₁ ^ 2 * h₃
    have hb₁ : b₁ = N₁ / Δ := by
      rw [eq_div_iff hdet, hΔ_poly]
      linear_combination -2 * a₁₂ * r * h₁ + p * r * h₂ - 2 * a₂₁ * p * h₃
    have hb₂ : b₂ = N₂ / Δ := by
      rw [eq_div_iff hdet, hΔ_poly]
      linear_combination 2 * a₁₂ ^ 2 * h₁ - a₁₂ * p * h₂ + (p * q - 2 * a₁₂ * a₂₁) * h₃
    exact Prod.ext hb₀ (Prod.ext hb₁ hb₂)

/-- **Necessary and sufficient unique solvability of the quadratic invariance jet equations.**
Every right-hand side `(e₀, e₁, e₃) ∈ ℝ³` admits a unique triple `a = (a₀, a₁, a₂)` solving
`quadJetCoeffX2 = 0`, `quadJetCoeffXY = 0`, and `quadJetCoeffY2 = 0` if and only if
`quadSylvesterDet a₁₁ a₁₂ a₂₁ a₂₂ lam ≠ 0`. -/
theorem forall_existsUnique_quadJet_solution_iff {a₁₁ a₁₂ a₂₁ a₂₂ lam : ℝ} :
    (∀ e₀ e₁ e₃ : ℝ, ∃! a : ℝ × ℝ × ℝ,
      quadJetCoeffX2 a₁₁ a₂₁ lam e₀ a.1 a.2.1 = 0 ∧
        quadJetCoeffXY a₁₁ a₁₂ a₂₁ a₂₂ lam e₃ a.1 a.2.1 a.2.2 = 0 ∧
        quadJetCoeffY2 a₁₂ a₂₂ lam e₁ a.2.1 a.2.2 = 0) ↔
      quadSylvesterDet a₁₁ a₁₂ a₂₁ a₂₂ lam ≠ 0 := by
  refine ⟨fun hall hdet0 ↦ ?_, fun hdet e₀ e₁ e₃ ↦ existsUnique_quadJet_solution hdet e₀ e₁ e₃⟩
  have hdetM : (quadSylvesterMatrix a₁₁ a₁₂ a₂₁ a₂₂ lam).det = 0 := by
    rw [det_quadSylvesterMatrix, hdet0]
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetM
  obtain ⟨a_uniq, -, huniq⟩ := hall 0 0 0
  have h0_sol :
      quadJetCoeffX2 a₁₁ a₂₁ lam 0 0 0 = 0 ∧
        quadJetCoeffXY a₁₁ a₁₂ a₂₁ a₂₂ lam 0 0 0 0 = 0 ∧
        quadJetCoeffY2 a₁₂ a₂₂ lam 0 0 0 = 0 := by
    simp
  have hv0 := congrFun hv_mul 0
  have hv1 := congrFun hv_mul 1
  have hv2 := congrFun hv_mul 2
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, quadSylvesterMatrix_def,
    Matrix.of_apply, Pi.zero_apply] at hv0 hv1 hv2
  have hv_sol :
      quadJetCoeffX2 a₁₁ a₂₁ lam 0 (v 0) (v 1) = 0 ∧
        quadJetCoeffXY a₁₁ a₁₂ a₂₁ a₂₂ lam 0 (v 0) (v 1) (v 2) = 0 ∧
        quadJetCoeffY2 a₁₂ a₂₂ lam 0 (v 1) (v 2) = 0 := by
    simp only [quadJetCoeffX2_apply, quadJetCoeffXY_apply, quadJetCoeffY2_apply, sub_zero]
    exact ⟨by linarith, by linarith, by linarith⟩
  have heq : (v 0, v 1, v 2) = ((0 : ℝ), (0 : ℝ), (0 : ℝ)) :=
    (huniq (v 0, v 1, v 2) hv_sol).trans (huniq (0, 0, 0) h0_sol).symm
  have hv_zero : v = 0 := by
    ext i
    fin_cases i
    · exact congrArg Prod.fst heq
    · exact congrArg (fun x ↦ x.2.1) heq
    · exact congrArg (fun x ↦ x.2.2) heq
  exact hv_ne hv_zero

/-- At the trace resonance `lam + a₁₁ + a₂₂ = 0`, `PaperLib.Dynamics.quadSylvesterDet` vanishes. -/
theorem quadSylvesterDet_eq_zero_of_add_trace_eq_zero {a₁₁ a₁₂ a₂₁ a₂₂ lam : ℝ}
    (htr : lam + a₁₁ + a₂₂ = 0) :
    quadSylvesterDet a₁₁ a₁₂ a₂₁ a₂₂ lam = 0 := by
  rw [quadSylvesterDet_apply, htr, zero_mul]

/-- **Linear compatibility obstruction at the trace resonance `lam + a₁₁ + a₂₂ = 0`.** Whenever
`lam + a₁₁ + a₂₂ = 0` and `(a₀, a₁, a₂)` solves the quadratic jet equations for `(e₀, e₁, e₃)`,
the right-hand side necessarily satisfies `2 * a₁₂ * e₀ - 2 * a₂₁ * e₁ - (a₁₁ - a₂₂) * e₃ = 0`. -/
theorem quadJet_compatibility_of_add_trace_eq_zero {a₁₁ a₁₂ a₂₁ a₂₂ lam e₀ e₁ e₃ a₀ a₁ a₂ : ℝ}
    (htr : lam + a₁₁ + a₂₂ = 0)
    (h₁ : quadJetCoeffX2 a₁₁ a₂₁ lam e₀ a₀ a₁ = 0)
    (h₂ : quadJetCoeffXY a₁₁ a₁₂ a₂₁ a₂₂ lam e₃ a₀ a₁ a₂ = 0)
    (h₃ : quadJetCoeffY2 a₁₂ a₂₂ lam e₁ a₁ a₂ = 0) :
    2 * a₁₂ * e₀ - 2 * a₂₁ * e₁ - (a₁₁ - a₂₂) * e₃ = 0 := by
  simp only [quadJetCoeffX2_apply, quadJetCoeffXY_apply, quadJetCoeffY2_apply] at h₁ h₂ h₃
  linear_combination -2 * a₁₂ * h₁ + (a₁₁ - a₂₂) * h₂ + 2 * a₂₁ * h₃ +
    (2 * a₁₂ * a₀ - (a₁₁ - a₂₂) * a₁ - 2 * a₂₁ * a₂) * htr

/-- **Scalar-matrix resonance collapse (`A = μ I₂`, `lam = -2 * μ`).** When `A = μ I₂` and
`lam + 2 * μ = 0`, the quadratic jet equations admit a solution `(a₀, a₁, a₂)` if and only if
`e₀ = 0 ∧ e₁ = 0 ∧ e₃ = 0`. -/
theorem quadJet_scalar_iff_of_add_trace_eq_zero {μ lam e₀ e₁ e₃ : ℝ}
    (htr : lam + 2 * μ = 0) :
    (∃ a : ℝ × ℝ × ℝ,
      quadJetCoeffX2 μ 0 lam e₀ a.1 a.2.1 = 0 ∧
        quadJetCoeffXY μ 0 0 μ lam e₃ a.1 a.2.1 a.2.2 = 0 ∧
        quadJetCoeffY2 0 μ lam e₁ a.2.1 a.2.2 = 0) ↔
      e₀ = 0 ∧ e₁ = 0 ∧ e₃ = 0 := by
  have hlam : 2 * μ + lam = 0 := by linarith
  have hlam' : μ + μ + lam = 0 := by linarith
  constructor
  · rintro ⟨⟨a₀, a₁, a₂⟩, h₁, h₂, h₃⟩
    simp only [quadJetCoeffX2_apply, quadJetCoeffXY_apply, quadJetCoeffY2_apply, hlam, hlam']
      at h₁ h₂ h₃
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨(0, 0, 0), by simp⟩

/-- **Resonance sharpness witness (`lam = 0`, purely imaginary planar rotation).** For
`a₁₁ = 0`, `a₁₂ = -1`, `a₂₁ = 1`, `a₂₂ = 0`, `lam = 0` (where `quadSylvesterDet = 0`) and
forcing `e₀ = 1`, `e₁ = 1`, `e₃ = 0`, no quadratic jet `(a₀, a₁, a₂)` solves the cubic-order
tangency equations. -/
theorem not_exists_quadJet_solution_resonant :
    ¬∃ a : ℝ × ℝ × ℝ,
      quadJetCoeffX2 0 1 0 1 a.1 a.2.1 = 0 ∧
        quadJetCoeffXY 0 (-1) 1 0 0 0 a.1 a.2.1 a.2.2 = 0 ∧
        quadJetCoeffY2 (-1) 0 0 1 a.2.1 a.2.2 = 0 := by
  rintro ⟨⟨a₀, a₁, a₂⟩, h₁, h₂, h₃⟩
  have hcomp := quadJet_compatibility_of_add_trace_eq_zero (by norm_num) h₁ h₂ h₃
  norm_num at hcomp

/-- Sylvester determinant formula for the coupled Liénard companion matrix
`A_k = [[0, 1], [-1, k]]`:
`quadSylvesterDet 0 1 (-1) k lam = (lam + k) * (lam ^ 2 + 2 * k * lam + 4)`. -/
theorem quadSylvesterDet_companion (k lam : ℝ) :
    quadSylvesterDet 0 1 (-1) k lam = (lam + k) * (lam ^ 2 + 2 * k * lam + 4) := by
  rw [quadSylvesterDet_apply]
  ring

/-- Positivity of the Sylvester determinant for the coupled Liénard companion matrix
`A_k = [[0, 1], [-1, k]]` whenever `0 ≤ k` and `0 < lam`. -/
theorem quadSylvesterDet_companion_pos {k lam : ℝ} (hk : 0 ≤ k) (hlam : 0 < lam) :
    0 < quadSylvesterDet 0 1 (-1) k lam :=
  quadSylvesterDet_pos hlam (by linarith) (by norm_num)

/-- **Closed-form quadratic jet for the conservative Liénard companion center (`k = 0`).** Whenever
`lam ≠ 0`, a triple `(a₀, a₁, a₂)` solves the quadratic jet equations for `A₀ = [[0, 1], [-1, 0]]`
if and only if
`a₀ = ((lam ^ 2 + 2) * e₀ + 2 * e₁ + lam * e₃) / (lam * (lam ^ 2 + 4))`,
`a₁ = (-2 * e₀ + 2 * e₁ + lam * e₃) / (lam ^ 2 + 4)`, and
`a₂ = (2 * e₀ + (lam ^ 2 + 2) * e₁ - lam * e₃) / (lam * (lam ^ 2 + 4))`. -/
theorem quadJet_companion_zero_iff {lam : ℝ} (hlam : lam ≠ 0) (e₀ e₁ e₃ a₀ a₁ a₂ : ℝ) :
    (quadJetCoeffX2 0 (-1) lam e₀ a₀ a₁ = 0 ∧
      quadJetCoeffXY 0 1 (-1) 0 lam e₃ a₀ a₁ a₂ = 0 ∧
      quadJetCoeffY2 1 0 lam e₁ a₁ a₂ = 0) ↔
      a₀ = ((lam ^ 2 + 2) * e₀ + 2 * e₁ + lam * e₃) / (lam * (lam ^ 2 + 4)) ∧
        a₁ = (-2 * e₀ + 2 * e₁ + lam * e₃) / (lam ^ 2 + 4) ∧
        a₂ = (2 * e₀ + (lam ^ 2 + 2) * e₁ - lam * e₃) / (lam * (lam ^ 2 + 4)) := by
  have hd4 : lam ^ 2 + 4 ≠ 0 := by positivity
  have hdl : lam * (lam ^ 2 + 4) ≠ 0 := mul_ne_zero hlam hd4
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    simp only [quadJetCoeffX2_apply, quadJetCoeffXY_apply, quadJetCoeffY2_apply] at h₁ h₂ h₃
    refine ⟨?_, ?_, ?_⟩
    · rw [eq_div_iff hdl]
      linear_combination (lam ^ 2 + 2) * h₁ + lam * h₂ + 2 * h₃
    · rw [eq_div_iff hd4]
      linear_combination -2 * h₁ + lam * h₂ + 2 * h₃
    · rw [eq_div_iff hdl]
      linear_combination 2 * h₁ - lam * h₂ + (lam ^ 2 + 2) * h₃
  · rintro ⟨rfl, rfl, rfl⟩
    simp only [quadJetCoeffX2_apply, quadJetCoeffXY_apply, quadJetCoeffY2_apply]
    refine ⟨?_, ?_, ?_⟩ <;> (field_simp [hlam, hd4]; ring)

end SylvesterDeterminantAndSolvability

end PaperLib.Dynamics
