module

public import PaperLib.Analysis.Complex.AngularDerivative
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.Complex.BoundarySchwarz.Interior
import PaperLib.Analysis.Complex.InnerFunction.SchwarzReflection
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Dubinin's Arc-Bounded Boundary Schwarz Inequality

This module develops unit-circle arcs, the Cayley half-plane conformal equivalence, the
twice-slit conformal map between $\mathbb{C} \setminus ((-\infty, -1] \cup [1, \infty))$ and
the open unit disk `Metric.ball (0 : ℂ) 1`, and Dubinin's sharp arc-bounded boundary Schwarz
inequality: if $f \colon B(0, 1) \to B(0, 1)$ is holomorphic, extends continuously to a boundary
arc `unitCircleArc 1 α` mapping it into `unitCircleArc 1 β` with $f(1) = 1$, and has angular
derivative $f'$ at $1$, then $\|f'\| \le \tan(\beta / 2) / \tan(\alpha / 2)$, with equality
attained by `id` when $\alpha = \beta$.

## Main declarations

- `PaperLib.Complex.unitCircleArc`, `PaperLib.Complex.mem_unitCircleArc_iff`,
  `PaperLib.Complex.exp_mul_I_mem_unitCircleArc_iff`,
  `PaperLib.Complex.mem_unitCircleArc_iff_exists_exp`.
- `PaperLib.Complex.halfPlaneCayley`, `PaperLib.Complex.halfPlaneCayleyInv`,
  `PaperLib.Complex.im_halfPlaneCayley_pos_of_mem_ball`,
  `PaperLib.Complex.halfPlaneCayleyInv_mem_ball_of_im_pos`,
  `PaperLib.Complex.halfPlaneCayley_exp_mul_I`.
- `PaperLib.Complex.slitPlaneIntervalCompl`, `PaperLib.Complex.slitComplToBall`,
  `PaperLib.Complex.ballToSlitCompl`, `PaperLib.Complex.mapsTo_slitComplToBall`,
  `PaperLib.Complex.differentiableOn_slitComplToBall`,
  `PaperLib.Complex.mapsTo_ballToSlitCompl`,
  `PaperLib.Complex.differentiableOn_ballToSlitCompl`.
- `PaperLib.Complex.norm_angularDeriv_le_tan_div_tan_of_mapsTo_unitCircleArc`,
  `PaperLib.Complex.norm_angularDeriv_id_eq_tan_div_tan`.

## References

- S. L. Wali and W. M. Shah, *Some applications of Dubinin's lemma to rational functions with
  prescribed poles*, J. Math. Anal. Appl. (2017), DOI `10.1016/j.jmaa.2017.01.069`.
- C. C. Cowen and Ch. Pommerenke, *Inequalities for the Angular Derivative of an Analytic
  Function in the Unit Disk*, J. London Math. Soc. (1982), DOI `10.1112/jlms/s2-26.2.271`.
- S. G. Krantz, *The Schwarz lemma at the boundary*, Complex Var. Elliptic Equ. (2010),
  DOI `10.1080/17476931003728438`.
- Ch. Pommerenke, *Boundary Behaviour of Conformal Maps*, Springer, 1992,
  DOI `10.1007/978-3-662-02770-7`.
- O. Lehto, *Univalent Functions and Teichmüller Spaces*, Springer, 1987,
  DOI `10.1007/978-1-4613-8652-0`.
* V. N. Dubinin, *Some remarks on rotation theorems for complex polynomials*, arXiv:2102.01376
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set
open scoped ComplexConjugate Real Topology

namespace PaperLib.Complex

open _root_.Complex

/-! ### Unit-circle arcs -/

section UnitCircleArc

/-- The open arc of the unit circle `Metric.sphere (0 : ℂ) 1` centered at `z₀` of angular
half-width `α`: `{z : ℂ | ‖z‖ = 1 ∧ |(z / z₀).arg| < α}`. -/
@[expose] def unitCircleArc (z₀ : ℂ) (α : ℝ) : Set ℂ :=
  {z : ℂ | ‖z‖ = 1 ∧ |(z / z₀).arg| < α}

/-- Definitional unfolding of `PaperLib.Complex.unitCircleArc`. -/
theorem unitCircleArc_def (z₀ : ℂ) (α : ℝ) :
    unitCircleArc z₀ α = {z : ℂ | ‖z‖ = 1 ∧ |(z / z₀).arg| < α} := rfl

/-- Membership characterization for `PaperLib.Complex.unitCircleArc`. -/
@[simp, grind =]
theorem mem_unitCircleArc_iff {z₀ : ℂ} {α : ℝ} {z : ℂ} :
    z ∈ unitCircleArc z₀ α ↔ ‖z‖ = 1 ∧ |(z / z₀).arg| < α := Iff.rfl

/-- Every unit-circle arc is a subset of `Metric.sphere (0 : ℂ) 1`. -/
theorem unitCircleArc_subset_sphere (z₀ : ℂ) (α : ℝ) :
    unitCircleArc z₀ α ⊆ sphere (0 : ℂ) 1 := fun _ hz ↦
  mem_sphere_zero_iff_norm.mpr hz.1

/-- The center `z₀` of a unit-circle arc lies in `unitCircleArc z₀ α` whenever `‖z₀‖ = 1` and
`0 < α`. -/
theorem mem_unitCircleArc_self {z₀ : ℂ} (hz₀ : ‖z₀‖ = 1) {α : ℝ} (hα : 0 < α) :
    z₀ ∈ unitCircleArc z₀ α := by
  have hz₀_ne : z₀ ≠ 0 := norm_ne_zero_iff.mp (hz₀.symm ▸ one_ne_zero)
  refine ⟨hz₀, ?_⟩
  rw [div_self hz₀_ne, Complex.arg_one, abs_zero]
  exact hα

/-- Angular-coordinate characterization on `(-π, π)` for `z₀ * exp (t * I) ∈ unitCircleArc z₀ α`
when `‖z₀‖ = 1`. -/
theorem exp_mul_I_mem_unitCircleArc_iff {z₀ : ℂ} (hz₀ : ‖z₀‖ = 1) (α : ℝ)
    {t : ℝ} (htπ : t ∈ Ioo (-π) π) :
    z₀ * exp ((t : ℂ) * I) ∈ unitCircleArc z₀ α ↔ |t| < α := by
  have hz₀_ne : z₀ ≠ 0 := norm_ne_zero_iff.mp (hz₀.symm ▸ one_ne_zero)
  have hnorm : ‖z₀ * exp ((t : ℂ) * I)‖ = 1 := by
    rw [norm_mul, hz₀, one_mul, Complex.norm_exp_ofReal_mul_I]
  have harg : (z₀ * exp ((t : ℂ) * I) / z₀).arg = t := by
    rw [mul_div_cancel_left₀ _ hz₀_ne, Complex.arg_exp_mul_I]
    exact (_root_.toIocMod_eq_self Real.two_pi_pos).mpr ⟨htπ.1, by linarith [htπ.2]⟩
  rw [mem_unitCircleArc_iff, harg]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hnorm, h⟩⟩

/-- Parametric characterization of `PaperLib.Complex.unitCircleArc z₀ α` for `‖z₀‖ = 1` and `α < π`
via `z₀ * exp (t * I)` with `t ∈ Ioo (-α) α`. -/
theorem mem_unitCircleArc_iff_exists_exp {z₀ : ℂ} (hz₀ : ‖z₀‖ = 1) {α : ℝ}
    (hαπ : α < π) {z : ℂ} :
    z ∈ unitCircleArc z₀ α ↔ ∃ t ∈ Ioo (-α) α, z = z₀ * exp ((t : ℂ) * I) := by
  have hz₀_ne : z₀ ≠ 0 := norm_ne_zero_iff.mp (hz₀.symm ▸ one_ne_zero)
  constructor
  · rintro ⟨hz, harg⟩
    refine ⟨(z / z₀).arg, abs_lt.mp harg, ?_⟩
    have hnorm : ‖z / z₀‖ = 1 := by rw [norm_div, hz, hz₀, div_one]
    have hexp : exp (((z / z₀).arg : ℂ) * I) = z / z₀ := by
      have h := Complex.norm_mul_exp_arg_mul_I (z / z₀)
      rwa [hnorm, Complex.ofReal_one, one_mul] at h
    rw [hexp, mul_div_cancel₀ _ hz₀_ne]
  · rintro ⟨t, ht, rfl⟩
    have htπ : t ∈ Ioo (-π) π := ⟨by linarith [hαπ, ht.1], by linarith [hαπ, ht.2]⟩
    exact (exp_mul_I_mem_unitCircleArc_iff hz₀ α htπ).mpr (abs_lt.mpr ht)

private lemma exists_ball_inter_sphere_subset_unitCircleArc {z₀ : ℂ} (hz₀ : ‖z₀‖ = 1)
    {α : ℝ} (hαπ : α ≤ π) {ξ : ℂ} (hξ : ξ ∈ unitCircleArc z₀ α) :
    ∃ r ∈ Ioo (0 : ℝ) 1, ball ξ r ∩ sphere (0 : ℂ) 1 ⊆ unitCircleArc z₀ α := by
  have hz₀_ne : z₀ ≠ 0 := norm_ne_zero_iff.mp (hz₀.symm ▸ one_ne_zero)
  have hξ_ne : ξ ≠ 0 := norm_ne_zero_iff.mp (hξ.1.symm ▸ one_ne_zero)
  have hdiv_ne : ξ / z₀ ≠ 0 := div_ne_zero hξ_ne hz₀_ne
  have hslit : ξ / z₀ ∈ slitPlane := by
    rw [Complex.mem_slitPlane_iff_not_le_zero]
    intro hle
    have harg : (ξ / z₀).arg = π := (Complex.arg_eq_pi_iff).mpr ⟨lt_of_le_of_ne hle.1
      (fun h0 ↦ hdiv_ne (Complex.ext h0 hle.2)), hle.2⟩
    have hlt := hξ.2
    rw [harg, abs_of_pos Real.pi_pos] at hlt
    linarith
  have hcont : ContinuousAt (fun z : ℂ ↦ |(z / z₀).arg|) ξ :=
    continuous_abs.continuousAt.comp
      ((Complex.continuousAt_arg hslit).comp (f := fun z : ℂ ↦ z / z₀)
        (continuousAt_id.div_const z₀))
  obtain ⟨r₁, hr₁_pos, hr₁_spec⟩ := Metric.continuousAt_iff.mp hcont (α - |(ξ / z₀).arg|)
    (sub_pos.mpr hξ.2)
  refine ⟨min r₁ (1 / 2), ⟨lt_min hr₁_pos (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num)⟩, fun ζ hζ ↦ ?_⟩
  refine ⟨mem_sphere_zero_iff_norm.mp hζ.2, ?_⟩
  have hdist := hr₁_spec (lt_of_lt_of_le (mem_ball.mp hζ.1) (min_le_left _ _))
  rw [Real.dist_eq, abs_lt] at hdist
  linarith

end UnitCircleArc

/-! ### Cayley half-plane map and twice-slit conformal map -/

section CayleyAndSlitMaps

/-- The Cayley transform `z ↦ I * (1 - z) / (1 + z)` mapping the open unit disk `ball 0 1` onto
the open upper half-plane `{w : ℂ | 0 < w.im}` and sending `1` to `0`. -/
@[expose] noncomputable def halfPlaneCayley (z : ℂ) : ℂ :=
  I * (1 - z) / (1 + z)

/-- Definitional unfolding of `PaperLib.Complex.halfPlaneCayley`. -/
theorem halfPlaneCayley_def (z : ℂ) :
    halfPlaneCayley z = I * (1 - z) / (1 + z) := rfl

/-- Evaluation formula for `PaperLib.Complex.halfPlaneCayley`. -/
theorem halfPlaneCayley_apply (z : ℂ) :
    halfPlaneCayley z = I * (1 - z) / (1 + z) := rfl

/-- The inverse Cayley transform `w ↦ (I - w) / (I + w)` mapping the open upper half-plane
`{w : ℂ | 0 < w.im}` onto the open unit disk `ball 0 1` and sending `0` to `1`. -/
@[expose] noncomputable def halfPlaneCayleyInv (w : ℂ) : ℂ :=
  (I - w) / (I + w)

/-- Definitional unfolding of `PaperLib.Complex.halfPlaneCayleyInv`. -/
theorem halfPlaneCayleyInv_def (w : ℂ) :
    halfPlaneCayleyInv w = (I - w) / (I + w) := rfl

/-- Evaluation formula for `PaperLib.Complex.halfPlaneCayleyInv`. -/
theorem halfPlaneCayleyInv_apply (w : ℂ) :
    halfPlaneCayleyInv w = (I - w) / (I + w) := rfl

/-- `halfPlaneCayley 1 = 0`. -/
@[simp]
theorem halfPlaneCayley_one : halfPlaneCayley 1 = 0 := by
  simp [halfPlaneCayley_apply]

/-- `halfPlaneCayleyInv 0 = 1`. -/
@[simp]
theorem halfPlaneCayleyInv_zero : halfPlaneCayleyInv 0 = 1 := by
  simp [halfPlaneCayleyInv_apply]

/-- Derivative of `halfPlaneCayley` at `1`: `-I / 2`. -/
theorem hasDerivAt_halfPlaneCayley_one :
    HasDerivAt halfPlaneCayley (-I / 2) 1 := by
  have h1 : HasDerivAt (fun z : ℂ ↦ I * (1 - z)) (-I) 1 := by
    simpa using ((hasDerivAt_id (1 : ℂ)).const_sub (1 : ℂ)).const_mul I
  have h2 : HasDerivAt (fun z : ℂ ↦ (1 : ℂ) + z) 1 1 :=
    (hasDerivAt_id (1 : ℂ)).const_add (1 : ℂ)
  refine (h1.div h2 (by norm_num)).congr_deriv ?_
  ring

/-- Derivative of `halfPlaneCayleyInv` at `0`: `2 * I`. -/
theorem hasDerivAt_halfPlaneCayleyInv_zero :
    HasDerivAt halfPlaneCayleyInv (2 * I) 0 := by
  have h1 : HasDerivAt (fun w : ℂ ↦ I - w) (-1) 0 :=
    (hasDerivAt_id (0 : ℂ)).const_sub I
  have h2 : HasDerivAt (fun w : ℂ ↦ I + w) 1 0 :=
    (hasDerivAt_id (0 : ℂ)).const_add I
  refine (h1.div h2 (by simp)).congr_deriv ?_
  simp only [add_zero, sub_zero]
  rw [div_eq_iff (pow_ne_zero 2 I_ne_zero)]
  calc (-1 * I - I * 1) = -2 * I := by ring
    _ = 2 * I * (-1) := by ring
    _ = 2 * I * I ^ 2 := by rw [I_sq]

private lemma one_add_ne_zero_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 : ℂ) + z ≠ 0 := by
  intro h
  have hz' : z = -1 := eq_neg_of_add_eq_zero_right h
  have h1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [hz', norm_neg, norm_one] at h1
  exact lt_irrefl 1 h1

private lemma I_add_ne_zero_of_im_pos {w : ℂ} (hw : 0 < w.im) : I + w ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [add_im, I_im, zero_im] at him
  linarith

/-- `halfPlaneCayley` maps the open unit disk `ball 0 1` into the open upper half-plane
`{w : ℂ | 0 < w.im}`. -/
theorem im_halfPlaneCayley_pos_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 < (halfPlaneCayley z).im := by
  have hden : (1 : ℂ) + z ≠ 0 := one_add_ne_zero_of_mem_ball hz
  have hpos : 0 < Complex.normSq ((1 : ℂ) + z) := Complex.normSq_pos.mpr hden
  have him : (I * (1 - z)).im * ((1 : ℂ) + z).re - (I * (1 - z)).re * ((1 : ℂ) + z).im =
      1 - ‖z‖ ^ 2 := by
    have hz2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    simp only [mul_im, mul_re, I_re, I_im, sub_re, sub_im, one_re, one_im, add_re, add_im]
    linarith
  rw [halfPlaneCayley_apply, Complex.div_im, ← sub_div, him]
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  exact div_pos (by nlinarith [norm_nonneg z]) hpos

/-- `halfPlaneCayleyInv` maps the open upper half-plane `{w : ℂ | 0 < w.im}` into the open unit
disk `ball 0 1`. -/
theorem halfPlaneCayleyInv_mem_ball_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    halfPlaneCayleyInv w ∈ ball (0 : ℂ) 1 := by
  have hden : I + w ≠ 0 := I_add_ne_zero_of_im_pos hw
  have hpos : 0 < ‖I + w‖ := norm_pos_iff.mpr hden
  have hsq : ‖I + w‖ ^ 2 - ‖I - w‖ ^ 2 = 4 * w.im := by
    have h1 : ‖I + w‖ ^ 2 = w.re ^ 2 + (1 + w.im) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [add_re, I_re, zero_add, add_im, I_im]; ring
    have h2 : ‖I - w‖ ^ 2 = w.re ^ 2 + (1 - w.im) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [sub_re, I_re, zero_sub, sub_im, I_im]; ring
    linarith
  rw [mem_ball_zero_iff, halfPlaneCayleyInv_apply, norm_div, div_lt_one hpos,
    ← sq_lt_sq₀ (norm_nonneg _) hpos.le]
  linarith

/-- On `(-π, π)`, `halfPlaneCayley (exp (t * I)) = tan (t / 2)`. -/
theorem halfPlaneCayley_exp_mul_I {t : ℝ} (htπ : t ∈ Ioo (-π) π) :
    halfPlaneCayley (exp ((t : ℂ) * I)) = (Real.tan (t / 2) : ℂ) := by
  have ht2 : t / 2 ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [htπ.1], by linarith [htπ.2]⟩
  have hcos_pos : 0 < Real.cos (t / 2) := Real.cos_pos_of_mem_Ioo ht2
  set c : ℂ := (Real.cos (t / 2) : ℂ)
  set s : ℂ := (Real.sin (t / 2) : ℂ)
  have hcs_sq : c ^ 2 + s ^ 2 = 1 := by
    dsimp only [c, s]
    exact_mod_cast Real.cos_sq_add_sin_sq (t / 2)
  have hexp_half : exp (((t / 2 : ℝ) : ℂ) * I) = c + s * I := by
    rw [Complex.exp_ofReal_mul_I]
  have hexp_sq : exp ((t : ℂ) * I) = (c + s * I) ^ 2 := by
    rw [← hexp_half, ← exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hcs_ne : c + s * I ≠ 0 := by
    rw [← hexp_half]
    exact Complex.exp_ne_zero _
  have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr hcos_pos.ne'
  have hnum : I * (1 - (c + s * I) ^ 2) = 2 * s * (c + s * I) := by
    calc I * (1 - (c + s * I) ^ 2)
        = I - I * c ^ 2 - 2 * c * s * I ^ 2 - s ^ 2 * I ^ 2 * I := by ring
      _ = I * 1 - I * c ^ 2 + 2 * c * s + s ^ 2 * I := by rw [I_sq]; ring
      _ = I * (c ^ 2 + s ^ 2) - I * c ^ 2 + 2 * c * s + s ^ 2 * I := by rw [hcs_sq]
      _ = 2 * s * (c + s * I) := by ring
  have hden : 1 + (c + s * I) ^ 2 = 2 * c * (c + s * I) := by
    calc 1 + (c + s * I) ^ 2
        = 1 + c ^ 2 + s ^ 2 * I ^ 2 + 2 * c * s * I := by ring
      _ = 1 + c ^ 2 - s ^ 2 + 2 * c * s * I := by rw [I_sq]; ring
      _ = c ^ 2 + s ^ 2 + c ^ 2 - s ^ 2 + 2 * c * s * I := by rw [hcs_sq]
      _ = 2 * c * (c + s * I) := by ring
  rw [halfPlaneCayley_apply, hexp_sq, hnum, hden, Real.tan_eq_sin_div_cos, Complex.ofReal_div]
  change 2 * s * (c + s * I) / (2 * c * (c + s * I)) = s / c
  field_simp [hc_ne, hcs_ne]

/-- Circle-reflection equivariance of `halfPlaneCayley`: for `z ≠ 0`,
`halfPlaneCayley (1 / conj z) = conj (halfPlaneCayley z)`. -/
theorem halfPlaneCayley_inv_conj {z : ℂ} (hz : z ≠ 0) :
    halfPlaneCayley (1 / starRingEnd ℂ z) = starRingEnd ℂ (halfPlaneCayley z) := by
  have hcz : starRingEnd ℂ z ≠ 0 := star_ne_zero.mpr hz
  rw [halfPlaneCayley_apply, halfPlaneCayley_apply, map_div₀, map_mul, Complex.conj_I,
    map_sub, map_add, map_one]
  by_cases h1 : (1 : ℂ) + starRingEnd ℂ z = 0
  · have hcz1 : starRingEnd ℂ z = -1 := eq_neg_of_add_eq_zero_right h1
    simp [hcz1]
  · have h2 : (1 : ℂ) + 1 / starRingEnd ℂ z ≠ 0 := by
      rw [one_add_div hcz]
      exact div_ne_zero (by rw [add_comm]; exact h1) hcz
    rw [div_eq_div_iff h2 h1]
    field_simp [hcz]
    ring

/-- Circle-reflection equivariance of `halfPlaneCayleyInv`:
`halfPlaneCayleyInv (conj w) = 1 / conj (halfPlaneCayleyInv w)`. -/
theorem halfPlaneCayleyInv_conj (w : ℂ) :
    halfPlaneCayleyInv (starRingEnd ℂ w) = 1 / starRingEnd ℂ (halfPlaneCayleyInv w) := by
  rw [halfPlaneCayleyInv_apply, halfPlaneCayleyInv_apply, map_div₀, map_sub, map_add,
    Complex.conj_I, one_div, inv_div]
  have hnum : -I + starRingEnd ℂ w = -(I - starRingEnd ℂ w) := by ring
  have hden : -I - starRingEnd ℂ w = -(I + starRingEnd ℂ w) := by ring
  rw [hnum, hden, neg_div_neg_eq]

private lemma halfPlaneCayley_halfPlaneCayleyInv {w : ℂ} (hw : w ≠ -I) :
    halfPlaneCayley (halfPlaneCayleyInv w) = w := by
  have hden : I + w ≠ 0 := fun h ↦ hw (eq_neg_of_add_eq_zero_right h)
  rw [halfPlaneCayley_apply, halfPlaneCayleyInv_apply]
  have hsum : 1 + (I - w) / (I + w) = 2 * I / (I + w) := by
    field_simp [hden]; ring
  have hsub : 1 - (I - w) / (I + w) = 2 * w / (I + w) := by
    field_simp [hden]; ring
  rw [hsum, hsub]
  field_simp [hden, I_ne_zero]

private lemma halfPlaneCayleyInv_halfPlaneCayley {z : ℂ} (hz : z ≠ -1) :
    halfPlaneCayleyInv (halfPlaneCayley z) = z := by
  have hden : 1 + z ≠ 0 := fun h ↦ hz (eq_neg_of_add_eq_zero_right h)
  rw [halfPlaneCayleyInv_apply, halfPlaneCayley_apply]
  have hsum : I + I * (1 - z) / (1 + z) = 2 * I / (1 + z) := by
    field_simp [hden]; ring
  have hsub : I - I * (1 - z) / (1 + z) = 2 * I * z / (1 + z) := by
    field_simp [hden]; ring
  rw [hsum, hsub]
  field_simp [hden, I_ne_zero]

private lemma halfPlaneCayleyInv_ofReal_tan {t : ℝ} (htπ : t ∈ Ioo (-π) π) :
    halfPlaneCayleyInv (Real.tan (t / 2) : ℂ) = exp ((t : ℂ) * I) := by
  rw [← halfPlaneCayley_exp_mul_I htπ]
  refine halfPlaneCayleyInv_halfPlaneCayley fun h ↦ ?_
  have harg := congrArg Complex.arg h
  rw [Complex.arg_exp_mul_I, (_root_.toIocMod_eq_self Real.two_pi_pos).mpr
    ⟨htπ.1, by linarith [htπ.2]⟩, Complex.arg_neg_one] at harg
  linarith [htπ.2]

/-- The twice-slit domain `Ω_a = ℂ \ ((-∞, -a] ∪ [a, ∞))`:
`{w : ℂ | 0 < w.im ∨ w.im < 0 ∨ |w.re| < a}`. -/
@[expose] def slitPlaneIntervalCompl (a : ℝ) : Set ℂ :=
  {w : ℂ | 0 < w.im ∨ w.im < 0 ∨ |w.re| < a}

/-- Definitional unfolding of `PaperLib.Complex.slitPlaneIntervalCompl`. -/
theorem slitPlaneIntervalCompl_def (a : ℝ) :
    slitPlaneIntervalCompl a = {w : ℂ | 0 < w.im ∨ w.im < 0 ∨ |w.re| < a} := rfl

/-- Membership characterization for `PaperLib.Complex.slitPlaneIntervalCompl`. -/
@[simp, grind =]
theorem mem_slitPlaneIntervalCompl_iff {a : ℝ} {w : ℂ} :
    w ∈ slitPlaneIntervalCompl a ↔ 0 < w.im ∨ w.im < 0 ∨ |w.re| < a := Iff.rfl

/-- `slitPlaneIntervalCompl a` is open in `ℂ`. -/
theorem isOpen_slitPlaneIntervalCompl (a : ℝ) : IsOpen (slitPlaneIntervalCompl a) :=
  (isOpen_lt continuous_const Complex.continuous_im).union
    ((isOpen_lt Complex.continuous_im continuous_const).union
      (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const))

/-- Conformal map from the twice-slit domain `slitPlaneIntervalCompl 1` onto `ball 0 1`:
`w ↦ w / (1 + exp ((1 / 2) * log (1 - w ^ 2)))`. -/
@[expose] noncomputable def slitComplToBall (w : ℂ) : ℂ :=
  w / (1 + exp ((1 / 2 : ℂ) * log (1 - w ^ 2)))

/-- Definitional unfolding of `PaperLib.Complex.slitComplToBall`. -/
theorem slitComplToBall_def (w : ℂ) :
    slitComplToBall w = w / (1 + exp ((1 / 2 : ℂ) * log (1 - w ^ 2))) := rfl

/-- Evaluation formula for `PaperLib.Complex.slitComplToBall`. -/
theorem slitComplToBall_apply (w : ℂ) :
    slitComplToBall w = w / (1 + exp ((1 / 2 : ℂ) * log (1 - w ^ 2))) := rfl

/-- Inverse conformal map from `ball 0 1` onto `slitPlaneIntervalCompl 1`:
`ζ ↦ 2 * ζ / (1 + ζ ^ 2)`. -/
@[expose] noncomputable def ballToSlitCompl (ζ : ℂ) : ℂ :=
  2 * ζ / (1 + ζ ^ 2)

/-- Definitional unfolding of `PaperLib.Complex.ballToSlitCompl`. -/
theorem ballToSlitCompl_def (ζ : ℂ) :
    ballToSlitCompl ζ = 2 * ζ / (1 + ζ ^ 2) := rfl

/-- Evaluation formula for `PaperLib.Complex.ballToSlitCompl`. -/
theorem ballToSlitCompl_apply (ζ : ℂ) :
    ballToSlitCompl ζ = 2 * ζ / (1 + ζ ^ 2) := rfl

/-- For every `w ∈ slitPlaneIntervalCompl 1`, `1 - w ^ 2` lies in `Complex.slitPlane`. -/
theorem one_sub_sq_mem_slitPlane_of_mem_slitPlaneIntervalCompl {w : ℂ}
    (hw : w ∈ slitPlaneIntervalCompl 1) : 1 - w ^ 2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  have hre : (1 - w ^ 2).re = 1 - (w.re ^ 2 - w.im ^ 2) := by
    simp only [sub_re, one_re, sq, mul_re]
  have him : (1 - w ^ 2).im = -2 * w.re * w.im := by
    simp only [sub_im, one_im, sq, mul_im]; ring
  rcases hw with hpos | hneg | habs
  · by_cases hre0 : w.re = 0
    · left; rw [hre, hre0]; nlinarith [sq_nonneg w.im]
    · right; rw [him]; exact mul_ne_zero (mul_ne_zero (by norm_num) hre0) hpos.ne'
  · by_cases hre0 : w.re = 0
    · left; rw [hre, hre0]; nlinarith [sq_nonneg w.im]
    · right; rw [him]; exact mul_ne_zero (mul_ne_zero (by norm_num) hre0) hneg.ne
  · left
    rw [hre]
    have hsq : w.re ^ 2 < 1 := by
      have h1 : |w.re| ^ 2 < 1 ^ 2 := sq_lt_sq' (by linarith [abs_nonneg w.re]) habs
      simpa [sq_abs] using h1
    nlinarith [sq_nonneg w.im]

/-- For every `z ∈ Complex.slitPlane`, the principal square root `exp ((1 / 2) * log z)` has
strictly positive real part. -/
theorem re_exp_half_log_pos_of_mem_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    0 < (exp ((1 / 2 : ℂ) * log z)).re := by
  have hne_pi : z.arg ≠ π := by
    intro hpi
    rw [Complex.arg_eq_pi_iff] at hpi
    rw [Complex.mem_slitPlane_iff] at hz
    rcases hz with hre | him
    · linarith
    · exact him hpi.2
  have harg_lt : |z.arg| < π :=
    abs_lt.mpr ⟨Complex.neg_pi_lt_arg z, (Complex.arg_le_pi z).lt_of_ne hne_pi⟩
  have harg2 : z.arg / 2 ∈ Ioo (-(π / 2)) (π / 2) := by
    have h := abs_lt.mp harg_lt
    exact ⟨by linarith, by linarith⟩
  have hcos : 0 < Real.cos (z.arg / 2) := Real.cos_pos_of_mem_Ioo harg2
  have hexp_eq : (1 / 2 : ℂ) * log z =
      ((Real.log ‖z‖ / 2 : ℝ) : ℂ) + ((z.arg / 2 : ℝ) : ℂ) * I := by
    rw [Complex.log]
    push_cast
    ring
  rw [hexp_eq, Complex.exp_add, Complex.exp_ofReal_mul_I, ← Complex.ofReal_exp]
  have hre : (↑(Real.exp (Real.log ‖z‖ / 2)) *
      (↑(Real.cos (z.arg / 2)) + ↑(Real.sin (z.arg / 2)) * I)).re =
      Real.exp (Real.log ‖z‖ / 2) * Real.cos (z.arg / 2) := by
    simp only [mul_re, ofReal_re, ofReal_im, add_re, add_im, mul_im, I_re, I_im]
    ring
  rw [hre]
  exact mul_pos (Real.exp_pos _) hcos

/-- `slitComplToBall` is holomorphic on `slitPlaneIntervalCompl 1`. -/
theorem differentiableOn_slitComplToBall :
    DifferentiableOn ℂ slitComplToBall (slitPlaneIntervalCompl 1) := by
  intro w hw
  have hslit := one_sub_sq_mem_slitPlane_of_mem_slitPlaneIntervalCompl hw
  have hre_pos := re_exp_half_log_pos_of_mem_slitPlane hslit
  have hden_ne : (1 : ℂ) + exp ((1 / 2 : ℂ) * log (1 - w ^ 2)) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [add_re, one_re, zero_re] at hre
    linarith
  have hlog : DifferentiableAt ℂ (fun u ↦ log (1 - u ^ 2)) w :=
    (Complex.hasDerivAt_log hslit).differentiableAt.comp w (f := fun u : ℂ ↦ 1 - u ^ 2)
      ((differentiableAt_id.fun_pow 2).const_sub (1 : ℂ))
  have hden : DifferentiableAt ℂ (fun u ↦ 1 + exp ((1 / 2 : ℂ) * log (1 - u ^ 2))) w :=
    ((hlog.const_mul (1 / 2 : ℂ)).cexp).const_add (1 : ℂ)
  exact ((differentiableAt_id.fun_div hden hden_ne)).differentiableWithinAt

/-- `slitComplToBall` maps `slitPlaneIntervalCompl 1` into `ball 0 1`. -/
theorem mapsTo_slitComplToBall :
    MapsTo slitComplToBall (slitPlaneIntervalCompl 1) (ball 0 1) := by
  intro w hw
  have hslit := one_sub_sq_mem_slitPlane_of_mem_slitPlaneIntervalCompl hw
  have hnz : 1 - w ^ 2 ≠ 0 := Complex.slitPlane_ne_zero hslit
  set s : ℂ := exp ((1 / 2 : ℂ) * log (1 - w ^ 2)) with hs_def
  have hs_re : 0 < s.re := re_exp_half_log_pos_of_mem_slitPlane hslit
  have hs_sq : s ^ 2 = 1 - w ^ 2 := by
    rw [hs_def, ← exp_natCast_mul]
    rw [show ((2 : ℕ) : ℂ) * ((1 / 2 : ℂ) * log (1 - w ^ 2)) = log (1 - w ^ 2) by
      push_cast; ring]
    exact Complex.exp_log hnz
  have hw_sq : w ^ 2 = (1 - s) * (1 + s) := by
    rw [show (1 - s) * (1 + s) = 1 - s ^ 2 by ring, hs_sq]
    ring
  have hnorm_lt : ‖1 - s‖ < ‖1 + s‖ := by
    have hdiff : ‖1 + s‖ ^ 2 - ‖1 - s‖ ^ 2 = 4 * s.re := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [add_re, one_re, add_im, one_im, sub_re, sub_im]
      ring
    have hsq_lt : ‖1 - s‖ ^ 2 < ‖1 + s‖ ^ 2 := by linarith
    nlinarith [norm_nonneg (1 - s), norm_nonneg (1 + s)]
  have h1s_pos : 0 < ‖1 + s‖ := (norm_nonneg (1 - s)).trans_lt hnorm_lt
  have hwnorm_lt : ‖w‖ < ‖1 + s‖ := by
    have hsq : ‖w‖ ^ 2 = ‖1 - s‖ * ‖1 + s‖ := by
      rw [← norm_pow, hw_sq, norm_mul]
    have hsq_lt : ‖w‖ ^ 2 < ‖1 + s‖ ^ 2 := by
      rw [hsq, sq]
      exact mul_lt_mul_of_pos_right hnorm_lt h1s_pos
    nlinarith [norm_nonneg w, h1s_pos]
  rw [mem_ball_zero_iff, slitComplToBall_apply, ← hs_def, norm_div]
  exact (div_lt_one h1s_pos).mpr hwnorm_lt

/-- `slitComplToBall 0 = 0`. -/
@[simp]
theorem slitComplToBall_zero : slitComplToBall 0 = 0 := by
  simp [slitComplToBall_apply]

/-- Derivative of `slitComplToBall` at `0`: `1 / 2`. -/
theorem hasDerivAt_slitComplToBall_zero :
    HasDerivAt slitComplToBall (1 / 2) 0 := by
  have hslit : (1 - (0 : ℂ) ^ 2) ∈ Complex.slitPlane := by norm_num
  have hsub : HasDerivAt (fun u : ℂ ↦ 1 - u ^ 2) 0 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).fun_pow 2).const_sub (1 : ℂ)
  have hlog : HasDerivAt (fun u : ℂ ↦ log (1 - u ^ 2)) 0 0 := by
    have h := (Complex.hasDerivAt_log hslit).comp (0 : ℂ) hsub
    simpa [Function.comp_def] using h
  have hden : HasDerivAt (fun u : ℂ ↦ 1 + exp ((1 / 2 : ℂ) * log (1 - u ^ 2))) 0 0 := by
    simpa using ((hlog.const_mul (1 / 2 : ℂ)).cexp).const_add (1 : ℂ)
  have h0_val : (1 : ℂ) + exp ((1 / 2 : ℂ) * log (1 - (0 : ℂ) ^ 2)) = 2 := by norm_num
  have hdiv := (hasDerivAt_id 0).fun_div hden (by rw [h0_val]; norm_num)
  rw [h0_val] at hdiv
  refine hdiv.congr_deriv ?_
  norm_num

/-- `ballToSlitCompl` is holomorphic on `ball 0 1`. -/
theorem differentiableOn_ballToSlitCompl :
    DifferentiableOn ℂ ballToSlitCompl (ball 0 1) := by
  intro ζ hζ
  have hζ_lt : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
  have hden : (1 : ℂ) + ζ ^ 2 ≠ 0 := by
    intro h0
    have h1 : ‖ζ ^ 2‖ = 1 := by rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one]
    rw [norm_pow] at h1
    nlinarith [norm_nonneg ζ]
  have hpow : DifferentiableAt ℂ (fun u : ℂ ↦ 1 + u ^ 2) ζ :=
    (differentiableAt_id.fun_pow 2).const_add (1 : ℂ)
  exact (((differentiableAt_id.const_mul 2).fun_div hpow hden)).differentiableWithinAt

/-- `ballToSlitCompl` maps `ball 0 1` into `slitPlaneIntervalCompl 1`. -/
theorem mapsTo_ballToSlitCompl :
    MapsTo ballToSlitCompl (ball 0 1) (slitPlaneIntervalCompl 1) := by
  intro ζ hζ
  have hζ_lt : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
  have hden : (1 : ℂ) + ζ ^ 2 ≠ 0 := by
    intro h0
    have h1 : ‖ζ ^ 2‖ = 1 := by rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one]
    rw [norm_pow] at h1
    nlinarith [norm_nonneg ζ]
  rw [mem_slitPlaneIntervalCompl_iff]
  by_cases him0 : (ballToSlitCompl ζ).im = 0
  · right; right
    have him_num : (2 * ζ).im * (1 + ζ ^ 2).re - (2 * ζ).re * (1 + ζ ^ 2).im =
        2 * (1 - ‖ζ‖ ^ 2) * ζ.im := by
      have hnorm : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hsqre : (ζ ^ 2).re = ζ.re ^ 2 - ζ.im ^ 2 := by
        simp only [sq, mul_re]
      have hsqim : (ζ ^ 2).im = 2 * ζ.re * ζ.im := by
        simp only [sq, mul_im]; ring
      simp only [mul_im, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, add_zero, add_re,
        one_re, add_im, one_im, hsqre, hsqim]
      rw [hnorm]
      ring
    have hprod_im0 : 2 * (1 - ‖ζ‖ ^ 2) * ζ.im = 0 := by
      have hpos : 0 < Complex.normSq (1 + ζ ^ 2) := Complex.normSq_pos.mpr hden
      rw [ballToSlitCompl_apply, Complex.div_im, ← sub_div, him_num, div_eq_zero_iff] at him0
      exact him0.resolve_right hpos.ne'
    have h1ζ : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
    have hζim : ζ.im = 0 :=
      (mul_eq_zero.mp hprod_im0).resolve_left (mul_ne_zero two_ne_zero h1ζ.ne')
    have hζeq : ζ = (ζ.re : ℂ) := Complex.ext rfl hζim
    have hre_lt : |ζ.re| < 1 := by
      rw [hζeq, Complex.norm_real, Real.norm_eq_abs] at hζ_lt
      exact hζ_lt
    have hval : (ballToSlitCompl ζ).re = 2 * ζ.re / (1 + ζ.re ^ 2) := by
      have hsub : ballToSlitCompl ζ = ((2 * ζ.re / (1 + ζ.re ^ 2) : ℝ) : ℂ) := by
        rw [ballToSlitCompl_apply, hζeq]
        push_cast
        rfl
      rw [hsub, Complex.ofReal_re]
    rw [hval, abs_div, abs_of_pos (by positivity : 0 < 1 + ζ.re ^ 2),
      div_lt_one (by positivity)]
    have hsq : |ζ.re| ^ 2 = ζ.re ^ 2 := sq_abs _
    have hgap : (1 - |ζ.re|) ^ 2 = 1 + ζ.re ^ 2 - |2 * ζ.re| := by
      rw [abs_mul 2 ζ.re, abs_of_pos (by positivity : (0 : ℝ) < 2), ← hsq]; ring
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hre_lt.ne')]
  · exact (Ne.lt_or_gt him0).symm.imp_right Or.inl

/-- `ballToSlitCompl 0 = 0`. -/
@[simp]
theorem ballToSlitCompl_zero : ballToSlitCompl 0 = 0 := by
  simp [ballToSlitCompl_apply]

/-- Derivative of `ballToSlitCompl` at `0`: `2`. -/
theorem hasDerivAt_ballToSlitCompl_zero :
    HasDerivAt ballToSlitCompl 2 0 := by
  have h1 : HasDerivAt (fun ζ : ℂ ↦ 2 * ζ) 2 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul 2
  have h2 : HasDerivAt (fun ζ : ℂ ↦ (1 : ℂ) + ζ ^ 2) 0 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).fun_pow 2).const_add (1 : ℂ)
  refine (h1.fun_div h2 (by norm_num)).congr_deriv ?_
  norm_num

end CayleyAndSlitMaps

/-! ### Dubinin's arc-bounded boundary Schwarz inequality -/

section DubininBoundarySchwarz

private lemma differentiableOn_conj_comp_conj_ball {H : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hH : DifferentiableOn ℂ H (ball (starRingEnd ℂ c) r)) :
    DifferentiableOn ℂ (fun w ↦ starRingEnd ℂ (H (starRingEnd ℂ w))) (ball c r) := by
  intro w hw
  have hcw : starRingEnd ℂ w ∈ ball (starRingEnd ℂ c) r := by
    rwa [mem_ball, dist_eq_norm, ← map_sub, Complex.norm_conj, ← dist_eq_norm]
  have hd : HasDerivAt H (deriv H (starRingEnd ℂ w)) (starRingEnd ℂ w) :=
    (hH.differentiableAt (isOpen_ball.mem_nhds hcw)).hasDerivAt
  have hconj_at : HasDerivAt (fun u : ℂ ↦ starRingEnd ℂ (H (starRingEnd ℂ u)))
      (starRingEnd ℂ (deriv H (starRingEnd ℂ w))) w := by
    rw [hasDerivAt_iff_tendsto_slope] at hd ⊢
    have hcomp : Tendsto (fun u : ℂ ↦ starRingEnd ℂ (slope H (starRingEnd ℂ w) (starRingEnd ℂ u)))
        (𝓝[≠] w) (𝓝 (starRingEnd ℂ (deriv H (starRingEnd ℂ w)))) := by
      refine (Complex.continuous_conj.tendsto _).comp (hd.comp ?_)
      refine tendsto_nhdsWithin_iff.mpr ⟨(Complex.continuous_conj.tendsto w).mono_left
        nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun u hu ↦ ?_⟩
      simpa [ne_eq, (starRingEnd ℂ).injective.eq_iff] using hu
    refine hcomp.congr' (eventually_nhdsWithin_of_forall fun u _ ↦ ?_)
    simp [slope_def_field, map_div₀, map_sub]
  exact hconj_at.differentiableAt.differentiableWithinAt

private lemma mem_unitCircleArc_halfPlaneCayleyInv_of_im_zero {α : ℝ} (hα : 0 < α) (hαπ : α < π)
    {w : ℂ} (hw_im : w.im = 0) (hw_re : |w.re| < Real.tan (α / 2)) :
    halfPlaneCayleyInv w ∈ unitCircleArc 1 α := by
  have hw_eq : w = (w.re : ℂ) := Complex.ext rfl hw_im
  set t : ℝ := 2 * Real.arctan w.re with ht_def
  have hα2_pos : 0 < α / 2 := half_pos hα
  have hα2_lt : α / 2 < π / 2 := div_lt_div_of_pos_right hαπ two_pos
  have harctan_lt : |Real.arctan w.re| < α / 2 := by
    rw [abs_lt] at hw_re ⊢
    have htan_neg : Real.tan (-(α / 2)) = -Real.tan (α / 2) := Real.tan_neg _
    constructor
    · rw [← Real.arctan_tan (by linarith : -(π / 2) < -(α / 2)) (by linarith), htan_neg]
      exact Real.arctan_lt_arctan_iff.mpr hw_re.1
    · rw [← Real.arctan_tan (by linarith : -(π / 2) < α / 2) hα2_lt]
      exact Real.arctan_lt_arctan_iff.mpr hw_re.2
  have ht_mem : t ∈ Ioo (-α) α := by
    rw [mem_Ioo, ← abs_lt, ht_def, abs_mul, abs_of_pos two_pos]; linarith
  have htπ : t ∈ Ioo (-π) π := ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
  have htan : Real.tan (t / 2) = w.re := by
    rw [ht_def, mul_div_cancel_left₀ _ two_ne_zero, Real.tan_arctan]
  rw [hw_eq, ← htan, halfPlaneCayleyInv_ofReal_tan htπ,
    ← one_mul (exp ((t : ℂ) * I))]
  exact (exp_mul_I_mem_unitCircleArc_iff norm_one α htπ).mpr (abs_lt.mpr ht_mem)

private lemma nhdsWithin_ball_neBot_of_norm_eq_one {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    (𝓝[ball (0 : ℂ) 1] ζ).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  set r : ℝ := max 0 (1 - ε / 2)
  have hr0 : 0 ≤ r := le_max_left _ _
  have hr1 : r < 1 := max_lt one_pos (by linarith)
  refine ⟨(r : ℂ) * ζ, ?_, ?_⟩
  · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, hζ, mul_one]
    exact hr1
  · rw [dist_eq_norm, norm_sub_rev,
      show (r : ℂ) * ζ - ζ = ((r - 1 : ℝ) : ℂ) * ζ by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, hζ, mul_one, abs_of_nonpos (by linarith)]
    linarith [le_max_right (0 : ℝ) (1 - ε / 2)]

private lemma scale_mem_slitPlaneIntervalCompl {c : ℝ} (hc : 0 < c) {w : ℂ}
    (hw : w ∈ slitPlaneIntervalCompl 1) :
    (c : ℂ) * w ∈ slitPlaneIntervalCompl c := by
  rw [mem_slitPlaneIntervalCompl_iff] at hw ⊢
  have him : ((c : ℂ) * w).im = c * w.im := by simp
  have hre : ((c : ℂ) * w).re = c * w.re := by simp
  rcases hw with hpos | hneg | habs
  · left; rw [him]; exact mul_pos hc hpos
  · right; left; rw [him]; exact mul_neg_of_pos_of_neg hc hneg
  · right; right; rw [hre, abs_mul, abs_of_pos hc]
    exact (mul_lt_mul_of_pos_left habs hc).trans_eq (mul_one c)

private lemma unscale_mem_slitPlaneIntervalCompl {c : ℝ} (hc : 0 < c) {w : ℂ}
    (hw : w ∈ slitPlaneIntervalCompl c) :
    (c : ℂ)⁻¹ * w ∈ slitPlaneIntervalCompl 1 := by
  rw [mem_slitPlaneIntervalCompl_iff] at hw ⊢
  have hc_inv : 0 < c⁻¹ := inv_pos.mpr hc
  have him : ((c : ℂ)⁻¹ * w).im = c⁻¹ * w.im := by
    rw [← Complex.ofReal_inv]; simp
  have hre : ((c : ℂ)⁻¹ * w).re = c⁻¹ * w.re := by
    rw [← Complex.ofReal_inv]; simp
  rcases hw with hpos | hneg | habs
  · left; rw [him]; exact mul_pos hc_inv hpos
  · right; left; rw [him]; exact mul_neg_of_pos_of_neg hc_inv hneg
  · right; right
    rw [hre, abs_mul, abs_of_pos hc_inv]
    simpa [inv_mul_cancel₀ hc.ne'] using mul_lt_mul_of_pos_left habs hc_inv

private lemma hasDerivAt_f_ext_of_hasAngularDerivAt {f f_ext : ℂ → ℂ} {f' : ℂ} {r' : ℝ}
    (hr' : 0 < r') (hdiff : DifferentiableOn ℂ f_ext (ball 1 r'))
    (heq : EqOn f_ext f (ball 1 r' ∩ ball 0 1)) (hf1 : f_ext 1 = 1)
    (hang : HasAngularDerivAt f 1 1 f') :
    HasDerivAt f_ext f' 1 := by
  have hd : HasDerivAt f_ext (deriv f_ext 1) 1 :=
    (hdiff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr'))).hasDerivAt
  have hslope_ext : Tendsto (fun t : ℝ ↦ (1 - f_ext (t : ℂ)) / (1 - (t : ℂ))) (𝓝[<] (1 : ℝ))
      (𝓝 (deriv f_ext 1)) := by
    have h1 := (hasDerivAt_iff_tendsto_slope.mp hd).comp (show Tendsto ((↑) : ℝ → ℂ)
        (𝓝[<] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) from tendsto_nhdsWithin_iff.mpr
      ⟨Complex.continuous_ofReal.continuousWithinAt,
       eventually_nhdsWithin_of_forall fun t ht ↦ Complex.ofReal_ne_one.mpr (mem_Iio.mp ht).ne⟩)
    refine h1.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
    have ht1 : (t : ℂ) ≠ 1 := Complex.ofReal_ne_one.mpr (mem_Iio.mp ht).ne
    dsimp only [Function.comp_apply]
    rw [slope_def_field, hf1]
    field_simp [sub_ne_zero.mpr ht1, sub_ne_zero.mpr ht1.symm]
    ring
  have hslope_f : Tendsto (fun t : ℝ ↦ (1 - f_ext (t : ℂ)) / (1 - (t : ℂ))) (𝓝[<] (1 : ℝ))
      (𝓝 f') := by
    have hrad := hang.tendsto_radial_div
    refine hrad.congr' ?_
    have hmem : Ioo (max 0 (1 - r')) 1 ∈ 𝓝[<] (1 : ℝ) :=
      Ioo_mem_nhdsLT (max_lt one_pos (by linarith))
    filter_upwards [hmem] with t ht
    have ht0 : 0 ≤ t := (le_max_left _ _).trans ht.1.le
    have htr' : 1 - t < r' := by linarith [le_max_right 0 (1 - r'), ht.1]
    have ht_ball1 : (t : ℂ) ∈ ball (1 : ℂ) r' := by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr ht.2), neg_sub]
      exact htr'
    have ht_disc : (t : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht0]
      exact ht.2
    rw [heq ⟨ht_ball1, ht_disc⟩, mul_one]
  have hderiv_eq : deriv f_ext 1 = f' := tendsto_nhds_unique hslope_ext hslope_f
  rwa [hderiv_eq] at hd

/-- **Dubinin's arc-bounded boundary Schwarz inequality**: if `f` is a holomorphic self-map of
`Metric.ball (0 : ℂ) 1` extending continuously to `unitCircleArc 1 α` (`0 < α < π`), mapping
`unitCircleArc 1 α` into `unitCircleArc 1 β` (`0 < β < π`) with `f 1 = 1`, and possessing angular
derivative `f'` at `1` (`HasAngularDerivAt f 1 1 f'`), then
`‖f'‖ ≤ Real.tan (β / 2) / Real.tan (α / 2)`. -/
theorem norm_angularDeriv_le_tan_div_tan_of_mapsTo_unitCircleArc
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hmaps : MapsTo f (ball 0 1) (ball 0 1))
    {α β : ℝ} (hα : 0 < α) (hαπ : α < π) (hβ : 0 < β) (hβπ : β < π)
    (hcont : ∀ ζ ∈ unitCircleArc 1 α, Tendsto f (𝓝[ball 0 1] ζ) (𝓝 (f ζ)))
    (harc : MapsTo f (unitCircleArc 1 α) (unitCircleArc 1 β))
    (hf1 : f 1 = 1)
    {f' : ℂ} (hang : HasAngularDerivAt f 1 1 f') :
    ‖f'‖ ≤ Real.tan (β / 2) / Real.tan (α / 2) := by
  set a : ℝ := Real.tan (α / 2)
  set b : ℝ := Real.tan (β / 2)
  have ha_pos : 0 < a :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (half_pos hα) (div_lt_div_of_pos_right hαπ two_pos)
  have hb_pos : 0 < b :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (half_pos hβ) (div_lt_div_of_pos_right hβπ two_pos)
  let F : ℂ → ℂ := fun w ↦
    if 0 ≤ w.im then halfPlaneCayley (f (halfPlaneCayleyInv w))
    else starRingEnd ℂ (halfPlaneCayley (f (halfPlaneCayleyInv (starRingEnd ℂ w))))
  have hF_maps : MapsTo F (slitPlaneIntervalCompl a) (slitPlaneIntervalCompl b) := by
    intro w hw
    rcases lt_trichotomy w.im 0 with him | him | him
    · have hnot : ¬ (0 ≤ w.im) := not_le.mpr him
      have hcw_im : 0 < (starRingEnd ℂ w).im := by simp [him]
      have him_pos : 0 < (halfPlaneCayley (f (halfPlaneCayleyInv (starRingEnd ℂ w)))).im :=
        im_halfPlaneCayley_pos_of_mem_ball (hmaps (halfPlaneCayleyInv_mem_ball_of_im_pos hcw_im))
      have hF_im : (F w).im < 0 := by
        dsimp only [F]
        split_ifs
        simp only [Complex.conj_im]
        linarith
      exact Or.inr (Or.inl hF_im)
    · have hw_re : |w.re| < a := by
        rcases hw with h | h | h
        · linarith
        · linarith
        · exact h
      have hξ_arc : halfPlaneCayleyInv w ∈ unitCircleArc 1 α :=
        mem_unitCircleArc_halfPlaneCayleyInv_of_im_zero hα hαπ him hw_re
      have hfξ_arc : f (halfPlaneCayleyInv w) ∈ unitCircleArc 1 β := harc hξ_arc
      obtain ⟨s, hs_mem, hs_eq⟩ :=
        (mem_unitCircleArc_iff_exists_exp norm_one hβπ).mp hfξ_arc
      have hsπ : s ∈ Ioo (-π) π := ⟨by linarith [hβπ, hs_mem.1], by linarith [hβπ, hs_mem.2]⟩
      rw [one_mul] at hs_eq
      have hF_eq : F w = (Real.tan (s / 2) : ℂ) := by
        dsimp only [F]
        split_ifs with hle
        · rw [hs_eq, halfPlaneCayley_exp_mul_I hsπ]
        · exact (hle him.ge).elim
      have hs2 : s / 2 ∈ Ioo (-(β / 2)) (β / 2) := ⟨by linarith [hs_mem.1], by linarith [hs_mem.2]⟩
      have hβ2_lt : β / 2 < π / 2 := div_lt_div_of_pos_right hβπ two_pos
      have htan_lt : |Real.tan (s / 2)| < b := by
        rw [abs_lt]
        constructor
        · rw [← Real.tan_neg (β / 2)]
          exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith [hs2.2]) hs2.1
        · exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [hs2.1]) hβ2_lt hs2.2
      rw [mem_slitPlaneIntervalCompl_iff, hF_eq, Complex.ofReal_re]
      right; right; exact htan_lt
    · have him_pos : 0 < (F w).im := by
        dsimp only [F]
        split_ifs with hle
        · exact im_halfPlaneCayley_pos_of_mem_ball
            (hmaps (halfPlaneCayleyInv_mem_ball_of_im_pos him))
        · exact (hle him.le).elim
      exact Or.inl him_pos
  have h_upper : DifferentiableOn ℂ (fun w ↦ halfPlaneCayley (f (halfPlaneCayleyInv w)))
      {w : ℂ | 0 < w.im} := by
    intro w hw
    have hinv_diff : DifferentiableAt ℂ halfPlaneCayleyInv w :=
      (differentiableAt_id.const_sub I).fun_div
        (differentiableAt_id.const_add I) (I_add_ne_zero_of_im_pos hw)
    have hinv_ball : halfPlaneCayleyInv w ∈ ball (0 : ℂ) 1 :=
      halfPlaneCayleyInv_mem_ball_of_im_pos hw
    have hf_diff : DifferentiableAt ℂ f (halfPlaneCayleyInv w) :=
      hf.differentiableAt (isOpen_ball.mem_nhds hinv_ball)
    have hden_ne : (1 : ℂ) + f (halfPlaneCayleyInv w) ≠ 0 :=
      one_add_ne_zero_of_mem_ball (hmaps hinv_ball)
    have hcay_diff : DifferentiableAt ℂ halfPlaneCayley (f (halfPlaneCayleyInv w)) :=
      ((differentiableAt_id.const_sub (1 : ℂ)).const_mul I).fun_div
        (differentiableAt_id.const_add (1 : ℂ)) hden_ne
    exact (DifferentiableAt.comp w hcay_diff
      (DifferentiableAt.comp w hf_diff hinv_diff)).differentiableWithinAt
  have h_ext_at : ∀ w₀ : ℂ, w₀.im = 0 → |w₀.re| < a →
      ∃ r' ∈ Ioo (0 : ℝ) 1, ∃ f_ext : ℂ → ℂ,
        DifferentiableOn ℂ f_ext (ball (halfPlaneCayleyInv w₀) r') ∧
        EqOn f_ext f (ball (halfPlaneCayleyInv w₀) r' ∩ ball 0 1) ∧
        f_ext (halfPlaneCayleyInv w₀) = f (halfPlaneCayleyInv w₀) ∧
        (fun w ↦ halfPlaneCayley (f_ext (halfPlaneCayleyInv w))) =ᶠ[𝓝 w₀] F ∧
        DifferentiableAt ℂ F w₀ := by
    intro w₀ hw₀_im hw₀_re
    set ξ₀ : ℂ := halfPlaneCayleyInv w₀ with hξ₀_def
    have hξ₀_arc : ξ₀ ∈ unitCircleArc 1 α :=
      mem_unitCircleArc_halfPlaneCayleyInv_of_im_zero hα hαπ hw₀_im hw₀_re
    have hξ₀_sph : ξ₀ ∈ sphere (0 : ℂ) 1 := unitCircleArc_subset_sphere 1 α hξ₀_arc
    obtain ⟨r, hr, hr_sub⟩ := exists_ball_inter_sphere_subset_unitCircleArc norm_one hαπ.le hξ₀_arc
    have hbdy : ∀ ζ ∈ ball ξ₀ r ∩ sphere (0 : ℂ) 1,
        Tendsto (fun z ↦ ‖f z‖) (𝓝[ball (0 : ℂ) 1] ζ) (𝓝 1) := by
      intro ζ hζ
      have hζ_arc : ζ ∈ unitCircleArc 1 α := hr_sub hζ
      have hnorm : ‖f ζ‖ = 1 := (harc hζ_arc).1
      simpa [hnorm] using (hcont ζ hζ_arc).norm
    obtain ⟨r', hr', f_ext, hf_ext_diff, hf_ext_eq, _, hf_ext_refl⟩ :=
      exists_holomorphic_extension_of_tendsto_norm_eq_one hξ₀_sph hr (hf.mono inter_subset_right)
        hbdy
    have hf_ext_sph_eq : ∀ ζ ∈ ball ξ₀ r' ∩ sphere (0 : ℂ) 1, f_ext ζ = f ζ := by
      intro ζ hζ
      have hζ_arc : ζ ∈ unitCircleArc 1 α := hr_sub ⟨ball_subset_ball hr'.2.le hζ.1, hζ.2⟩
      have h_nebot : (𝓝[ball (0 : ℂ) 1] ζ).NeBot :=
        nhdsWithin_ball_neBot_of_norm_eq_one (mem_sphere_zero_iff_norm.mp hζ.2)
      have h_ext_cont : Tendsto f_ext (𝓝[ball (0 : ℂ) 1] ζ) (𝓝 (f_ext ζ)) :=
        ((hf_ext_diff.differentiableAt (isOpen_ball.mem_nhds hζ.1)).continuousAt.tendsto).mono_left
          nhdsWithin_le_nhds
      have hev_eq : f_ext =ᶠ[𝓝[ball (0 : ℂ) 1] ζ] f := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hζ.1), self_mem_nhdsWithin] with
          u hu1 hu2
        exact hf_ext_eq ⟨hu1, hu2⟩
      exact tendsto_nhds_unique h_ext_cont ((hcont ζ hζ_arc).congr' hev_eq.symm)
    have hf_ext_ξ₀ : f_ext ξ₀ = f ξ₀ := hf_ext_sph_eq ξ₀ ⟨mem_ball_self hr'.1, hξ₀_sph⟩
    have h1f_ne : (1 : ℂ) + f_ext ξ₀ ≠ 0 := by
      rw [hf_ext_ξ₀]
      intro h0
      have hf_neg1 : f ξ₀ = -1 := eq_neg_of_add_eq_zero_right h0
      have hf_arc : f ξ₀ ∈ unitCircleArc 1 β := harc hξ₀_arc
      rw [hf_neg1, mem_unitCircleArc_iff, div_one, Complex.arg_neg_one,
        abs_of_pos Real.pi_pos] at hf_arc
      linarith [hf_arc.2]
    have hIw₀_ne : I + w₀ ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp only [add_im, I_im, zero_im] at him
      linarith
    have hinv_cont : ContinuousAt halfPlaneCayleyInv w₀ :=
      (((continuousAt_const.sub continuousAt_id).div
        (continuousAt_const.add continuousAt_id) hIw₀_ne))
    have hinv_conj_cont : ContinuousAt (fun w ↦ halfPlaneCayleyInv (starRingEnd ℂ w)) w₀ := by
      have hw₀_conj : starRingEnd ℂ w₀ = w₀ := Complex.conj_eq_iff_im.mpr hw₀_im
      have h1 : ContinuousAt halfPlaneCayleyInv (starRingEnd ℂ w₀) := by rwa [hw₀_conj]
      exact ContinuousAt.comp (g := halfPlaneCayleyInv) (f := starRingEnd ℂ)
        h1 Complex.continuous_conj.continuousAt
    obtain ⟨r₁, hr₁_pos, hr₁_spec⟩ := Metric.eventually_nhds_iff.mp <| eventually_nhdsWithin_iff.mp
      (Metric.tendsto_nhds.mp (hcont ξ₀ hξ₀_arc) (1 / 2) (by norm_num))
    have hr₁_nz : ∀ u ∈ ball ξ₀ r₁ ∩ ball (0 : ℂ) 1, f u ≠ 0 := fun u hu h0 ↦ by
      have hdist := hr₁_spec (mem_ball.mp hu.1) hu.2
      rw [h0, dist_zero_left, (harc hξ₀_arc).1] at hdist
      norm_num at hdist
    have hev_mem1 : ∀ᶠ w in 𝓝 w₀, halfPlaneCayleyInv w ∈ ball ξ₀ r' :=
      hinv_cont.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hr'.1))
    have hev_mem2 : ∀ᶠ w in 𝓝 w₀, halfPlaneCayleyInv (starRingEnd ℂ w) ∈ ball ξ₀ r₁ :=
      hinv_conj_cont.preimage_mem_nhds (by
        rw [Complex.conj_eq_iff_im.mpr hw₀_im]
        exact isOpen_ball.mem_nhds (mem_ball_self hr₁_pos))
    have hev_ball_half : ∀ᶠ w in 𝓝 w₀, w ∈ ball w₀ (1 / 2) :=
      isOpen_ball.mem_nhds (mem_ball_self (by norm_num))
    have hev_I_add : ∀ᶠ w in 𝓝 w₀, I + w ≠ 0 :=
      (continuousAt_const.add continuousAt_id).preimage_mem_nhds
        (isOpen_compl_singleton.mem_nhds hIw₀_ne)
    have hev_eq : (fun w ↦ halfPlaneCayley (f_ext (halfPlaneCayleyInv w))) =ᶠ[𝓝 w₀] F := by
      filter_upwards [hev_mem1, hev_mem2, hev_ball_half, hev_I_add] with w hw1 hw2 _hw_half hw_Iw
      rcases lt_trichotomy w.im 0 with him | him | him
      · have hnot : ¬ (0 ≤ w.im) := not_le.mpr him
        have hcw_im : 0 < (starRingEnd ℂ w).im := by simp [him]
        have hcw_ball : halfPlaneCayleyInv (starRingEnd ℂ w) ∈ ball (0 : ℂ) 1 :=
          halfPlaneCayleyInv_mem_ball_of_im_pos hcw_im
        have hf_nz : f (halfPlaneCayleyInv (starRingEnd ℂ w)) ≠ 0 :=
          hr₁_nz _ ⟨hw2, hcw_ball⟩
        have hw_norm_gt : 1 < ‖halfPlaneCayleyInv w‖ := by
          have hpos : 0 < ‖I + w‖ := norm_pos_iff.mpr hw_Iw
          have hsq : ‖I - w‖ ^ 2 - ‖I + w‖ ^ 2 = -4 * w.im := by
            have h1 : ‖I + w‖ ^ 2 = w.re ^ 2 + (1 + w.im) ^ 2 := by
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
              simp only [add_re, I_re, zero_add, add_im, I_im]; ring
            have h2 : ‖I - w‖ ^ 2 = w.re ^ 2 + (1 - w.im) ^ 2 := by
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
              simp only [sub_re, I_re, zero_sub, sub_im, I_im]; ring
            linarith
          rw [halfPlaneCayleyInv_apply, norm_div, one_lt_div hpos,
            ← sq_lt_sq₀ hpos.le (norm_nonneg _)]
          linarith
        have hrefl := hf_ext_refl (halfPlaneCayleyInv w) hw1 hw_norm_gt
        rw [← halfPlaneCayleyInv_conj w, ← one_div] at hrefl
        dsimp only [F]
        split_ifs
        rw [hrefl, halfPlaneCayley_inv_conj hf_nz]
      · have hpos_norm : ‖halfPlaneCayleyInv w‖ = 1 := by
          have hI_add : I + w ≠ 0 := hw_Iw
          have hpos : 0 < ‖I + w‖ := norm_pos_iff.mpr hI_add
          have hsq : ‖I + w‖ ^ 2 = ‖I - w‖ ^ 2 := by
            have h1 : ‖I + w‖ ^ 2 = w.re ^ 2 + (1 + w.im) ^ 2 := by
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
              simp only [add_re, I_re, zero_add, add_im, I_im]; ring
            have h2 : ‖I - w‖ ^ 2 = w.re ^ 2 + (1 - w.im) ^ 2 := by
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
              simp only [sub_re, I_re, zero_sub, sub_im, I_im]; ring
            rw [him] at h1 h2; linarith
          rw [halfPlaneCayleyInv_apply, norm_div, div_eq_one_iff_eq hpos.ne',
            ← sq_eq_sq₀ (norm_nonneg _) hpos.le, hsq]
        dsimp only [F]
        split_ifs with hle
        · rw [hf_ext_sph_eq _ ⟨hw1, mem_sphere_zero_iff_norm.mpr hpos_norm⟩]
        · exact (hle him.ge).elim
      · dsimp only [F]
        split_ifs with hle
        · rw [hf_ext_eq ⟨hw1, halfPlaneCayleyInv_mem_ball_of_im_pos him⟩]
        · exact (hle him.le).elim
    have hG_diff : DifferentiableAt ℂ (fun w ↦ halfPlaneCayley (f_ext (halfPlaneCayleyInv w))) w₀ :=
      by
        have h1 : DifferentiableAt ℂ halfPlaneCayleyInv w₀ :=
          (differentiableAt_id.const_sub I).fun_div
            (differentiableAt_id.const_add I) hIw₀_ne
        have h2 : DifferentiableAt ℂ f_ext ξ₀ :=
          hf_ext_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr'.1))
        have h3 : DifferentiableAt ℂ halfPlaneCayley (f_ext ξ₀) :=
          ((differentiableAt_id.const_sub (1 : ℂ)).const_mul I).fun_div
            (differentiableAt_id.const_add (1 : ℂ)) h1f_ne
        exact DifferentiableAt.comp w₀ h3 (DifferentiableAt.comp w₀ h2 h1)
    exact ⟨r', ⟨hr'.1, hr'.2.trans hr.2⟩, f_ext, hf_ext_diff, hf_ext_eq, hf_ext_ξ₀, hev_eq,
      hG_diff.congr_of_eventuallyEq hev_eq.symm⟩
  have hF_diff : DifferentiableOn ℂ F (slitPlaneIntervalCompl a) := by
    intro w₀ hw₀
    rcases lt_trichotomy w₀.im 0 with him | him | him
    · have hc_im : 0 < (starRingEnd ℂ w₀).im := by simp [him]
      have hopen : IsOpen {u : ℂ | 0 < u.im} := isOpen_lt continuous_const Complex.continuous_im
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hopen (starRingEnd ℂ w₀) hc_im
      have hconj_diff : DifferentiableOn ℂ (fun w ↦
          starRingEnd ℂ (halfPlaneCayley (f (halfPlaneCayleyInv (starRingEnd ℂ w)))))
          (ball w₀ r) :=
        differentiableOn_conj_comp_conj_ball (h_upper.mono hsub)
      have hev :
          (fun w ↦ starRingEnd ℂ (halfPlaneCayley (f (halfPlaneCayleyInv (starRingEnd ℂ w)))))
          =ᶠ[𝓝 w₀] F := by
        filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds him] with w hw
        dsimp only [F]
        split_ifs with hle
        · exact (not_le.mpr hw hle).elim
        · rfl
      exact ((hconj_diff.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self hr))).congr_of_eventuallyEq
        hev.symm).differentiableWithinAt
    · have hw₀_re : |w₀.re| < a := by
        rcases hw₀ with h | h | h
        · linarith
        · linarith
        · exact h
      obtain ⟨_, _, _, _, _, _, _, hdiff⟩ := h_ext_at w₀ him hw₀_re
      exact hdiff.differentiableWithinAt
    · have hev : (fun w ↦ halfPlaneCayley (f (halfPlaneCayleyInv w))) =ᶠ[𝓝 w₀] F := by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds him] with w hw
        dsimp only [F]
        split_ifs with hle
        · rfl
        · exact (hle hw.le).elim
      exact ((h_upper.differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds him)).congr_of_eventuallyEq
        hev.symm).differentiableWithinAt
  have hF_0 : F 0 = 0 := by
    dsimp only [F]
    split_ifs with hle
    · rw [halfPlaneCayleyInv_zero, hf1, halfPlaneCayley_one]
    · exact (hle (by simp)).elim
  have hF_deriv0 : HasDerivAt F f' 0 := by
    obtain ⟨r', hr', f_ext, hf_ext_diff, hf_ext_eq, hf_ext_1, hev_eq, _⟩ :=
      h_ext_at 0 (by simp) (by simpa using ha_pos)
    rw [halfPlaneCayleyInv_zero] at hf_ext_diff hf_ext_eq hf_ext_1
    rw [hf1] at hf_ext_1
    have hf_ext_deriv : HasDerivAt f_ext f' 1 :=
      hasDerivAt_f_ext_of_hasAngularDerivAt hr'.1 hf_ext_diff hf_ext_eq hf_ext_1 hang
    have hcomp : HasDerivAt (fun w ↦ halfPlaneCayley (f_ext (halfPlaneCayleyInv w)))
        ((-I / 2) * f' * (2 * I)) 0 := by
      have hf0 : HasDerivAt f_ext f' (halfPlaneCayleyInv 0) := by
        rwa [halfPlaneCayleyInv_zero]
      have h1 : HasDerivAt (fun w ↦ f_ext (halfPlaneCayleyInv w)) (f' * (2 * I)) 0 := by
        simpa [Function.comp_def] using
          HasDerivAt.comp (0 : ℂ) hf0 hasDerivAt_halfPlaneCayleyInv_zero
      have hcay0 : HasDerivAt halfPlaneCayley (-I / 2) (f_ext (halfPlaneCayleyInv 0)) := by
        rw [halfPlaneCayleyInv_zero, hf_ext_1]
        exact hasDerivAt_halfPlaneCayley_one
      have h2 : HasDerivAt (fun w ↦ halfPlaneCayley (f_ext (halfPlaneCayleyInv w)))
          ((-I / 2) * (f' * (2 * I))) 0 := by
        simpa [Function.comp_def] using HasDerivAt.comp (0 : ℂ) hcay0 h1
      exact h2.congr_deriv (by ring)
    have hmul : (-I / 2) * f' * (2 * I) = f' := by
      have hI2 : I ^ 2 = -1 := I_sq
      linear_combination -f' * hI2
    rw [hmul] at hcomp
    exact hcomp.congr_of_eventuallyEq hev_eq.symm
  let H : ℂ → ℂ := fun ζ ↦ slitComplToBall ((b : ℂ)⁻¹ * F ((a : ℂ) * ballToSlitCompl ζ))
  have hH_schwarz : IsSchwarzMap H := by
    rw [isSchwarzMap_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro ζ hζ
      have h1 : DifferentiableAt ℂ ballToSlitCompl ζ :=
        differentiableOn_ballToSlitCompl.differentiableAt (isOpen_ball.mem_nhds hζ)
      have hw_mem : (a : ℂ) * ballToSlitCompl ζ ∈ slitPlaneIntervalCompl a :=
        scale_mem_slitPlaneIntervalCompl ha_pos (mapsTo_ballToSlitCompl hζ)
      have h2 : DifferentiableAt ℂ F ((a : ℂ) * ballToSlitCompl ζ) :=
        hF_diff.differentiableAt ((isOpen_slitPlaneIntervalCompl a).mem_nhds hw_mem)
      have h3 : DifferentiableAt ℂ slitComplToBall
          ((b : ℂ)⁻¹ * F ((a : ℂ) * ballToSlitCompl ζ)) :=
        differentiableOn_slitComplToBall.differentiableAt
          ((isOpen_slitPlaneIntervalCompl 1).mem_nhds
            (unscale_mem_slitPlaneIntervalCompl hb_pos (hF_maps hw_mem)))
      exact (DifferentiableAt.comp ζ h3 ((DifferentiableAt.comp ζ h2
        (h1.const_mul (a : ℂ))).const_mul (b : ℂ)⁻¹)).differentiableWithinAt
    · intro ζ hζ
      exact mapsTo_slitComplToBall (unscale_mem_slitPlaneIntervalCompl hb_pos
        (hF_maps (scale_mem_slitPlaneIntervalCompl ha_pos (mapsTo_ballToSlitCompl hζ))))
    · dsimp only [H]
      rw [ballToSlitCompl_zero, mul_zero, hF_0, mul_zero, slitComplToBall_zero]
  have hH_deriv : HasDerivAt H ((a / b : ℂ) * f') 0 := by
    have h1 : HasDerivAt (fun ζ ↦ (a : ℂ) * ballToSlitCompl ζ) ((a : ℂ) * 2) 0 :=
      hasDerivAt_ballToSlitCompl_zero.const_mul (a : ℂ)
    have hF0' : HasDerivAt F f' ((a : ℂ) * ballToSlitCompl 0) := by
      rwa [ballToSlitCompl_zero, mul_zero]
    have h2 : HasDerivAt (fun ζ ↦ F ((a : ℂ) * ballToSlitCompl ζ)) (f' * ((a : ℂ) * 2)) 0 := by
      simpa [Function.comp_def] using HasDerivAt.comp (0 : ℂ) hF0' h1
    have h3 : HasDerivAt (fun ζ ↦ (b : ℂ)⁻¹ * F ((a : ℂ) * ballToSlitCompl ζ))
        ((b : ℂ)⁻¹ * (f' * ((a : ℂ) * 2))) 0 := h2.const_mul (b : ℂ)⁻¹
    have hslit0 : HasDerivAt slitComplToBall (1 / 2)
        ((b : ℂ)⁻¹ * F ((a : ℂ) * ballToSlitCompl 0)) := by
      rw [ballToSlitCompl_zero, mul_zero, hF_0, mul_zero]
      exact hasDerivAt_slitComplToBall_zero
    have h4 : HasDerivAt H ((1 / 2 : ℂ) * ((b : ℂ)⁻¹ * (f' * ((a : ℂ) * 2)))) 0 := by
      simpa [H, Function.comp_def] using HasDerivAt.comp (0 : ℂ) hslit0 h3
    refine h4.congr_deriv ?_
    ring
  have hbd : ‖deriv H 0‖ ≤ 1 := norm_deriv_zero_le_one hH_schwarz
  rw [hH_deriv.deriv, norm_mul, ← Complex.ofReal_div, Complex.norm_real,
    Real.norm_of_nonneg (div_pos ha_pos hb_pos).le] at hbd
  calc ‖f'‖ = (b / a) * ((a / b) * ‖f'‖) := by field_simp [ha_pos.ne', hb_pos.ne']
    _ ≤ (b / a) * 1 := mul_le_mul_of_nonneg_left hbd (div_pos hb_pos ha_pos).le
    _ = Real.tan (β / 2) / Real.tan (α / 2) := mul_one _

/-- Equality attainment in Dubinin's arc-bounded boundary Schwarz inequality: for `α = β ∈ (0, π)`,
`id` satisfies all hypotheses of `norm_angularDeriv_le_tan_div_tan_of_mapsTo_unitCircleArc` and
achieves `‖1‖ = Real.tan (α / 2) / Real.tan (α / 2)`. -/
theorem norm_angularDeriv_id_eq_tan_div_tan {α : ℝ} (hα : 0 < α) (hαπ : α < π) :
    DifferentiableOn ℂ id (ball (0 : ℂ) 1) ∧ MapsTo id (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
      (∀ ζ ∈ unitCircleArc 1 α, Tendsto id (𝓝[ball (0 : ℂ) 1] ζ) (𝓝 (id ζ))) ∧
      MapsTo id (unitCircleArc 1 α) (unitCircleArc 1 α) ∧ id (1 : ℂ) = 1 ∧
      HasAngularDerivAt id 1 1 1 ∧ ‖(1 : ℂ)‖ = Real.tan (α / 2) / Real.tan (α / 2) := by
  have htan : Real.tan (α / 2) ≠ 0 :=
    (Real.tan_pos_of_pos_of_lt_pi_div_two (half_pos hα)
      (div_lt_div_of_pos_right hαπ two_pos)).ne'
  refine ⟨differentiableOn_id, mapsTo_id _, fun ζ _ ↦ tendsto_id.mono_left nhdsWithin_le_nhds,
    mapsTo_id _, rfl, hasAngularDerivAt_id norm_one, ?_⟩
  rw [norm_one, div_self htan]

end DubininBoundarySchwarz

end PaperLib.Complex
