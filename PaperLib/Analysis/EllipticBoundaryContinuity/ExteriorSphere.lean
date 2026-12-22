module

public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import TauCeti.Analysis.PDE.Ellipticity.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.SquaredDistance

/-!
# Radial Power Barriers and Exterior Sphere Geometry

This module develops universal radial negative-power barriers
`Φ_{R,q,y}(x) = (R²)⁻ᵍ - (‖x - y‖²)⁻ᵍ` for classical second-order linear elliptic operators
`TauCeti.PDE.nonDivergenceOp a b 0` with variable principal matrix `a` and drift `b`, together with
Apollonius quadratic collar separation for interpolated exterior spheres and automatic exterior
sphere regularity of supporting half-spaces and convex open domains in `ℝⁿ`.

## Main declarations

* `TauCeti.PDE.radialPowerBarrier`: radial negative-power barrier
  `Φ_{R,q,y}(x) = (R²)⁻ᵍ - (‖x - y‖²)⁻ᵍ`.
* `TauCeti.PDE.nonDivergenceOp_radialPowerBarrier`: exact evaluation of `ℒ_{a,b,0} Φ_{R,q,y}(x)`
  away from the pole `y`.
* `TauCeti.PDE.interpolatedPole`: affine interpolation `y_t = (1 - t) ξ + t y` shrinking an
  exterior ball tangent at `ξ`.
* `TauCeti.PDE.add_mul_norm_sub_sq_le_norm_sub_interpolatedPole_sq`: Apollonius quadratic collar
  lower bound `(t R)² + (1 - t) ‖x - ξ‖² ≤ ‖x - y_t‖²`.
* `TauCeti.PDE.exists_supporting_unit_normal_of_convex_isOpen` and
  `TauCeti.PDE.exists_exterior_sphere_of_convex_isOpen`: supporting unit inward normal and
  exterior balls of arbitrary radius at boundary points of convex open sets in `ℝⁿ`.
* `TauCeti.PDE.exteriorSphereExponent`: universal exponent
  `q = max 1 ((T + 2 R β) / (2 λ))` dominating trace and drift.
* `TauCeti.PDE.scale_invariant_radialPowerBarrier` and `TauCeti.PDE.strong_radialPowerBarrier`:
  homogeneous scale-invariant barrier family `(r²)ᵍ Φ_{r,q,y_r}` and fixed strong barrier `W`
  satisfying `ℒ_{a,b,0} W ≤ -1` on `Ω ∩ B_{R/2}(ξ)`.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open InnerProductSpace Matrix Metric Set
open scoped ContDiff RealInnerProductSpace

/-! ### Radial negative-power barrier and shell estimates -/

section RadialPowerBarrier

variable {n : ℕ}

/-- Radial negative-power barrier `Φ_{R,q,y}(x) = (R²)⁻ᵍ - (‖x - y‖²)⁻ᵍ` centered at an exterior
pole `y ∈ ℝⁿ` with reference radius `R` and exponent parameter `q`. -/
def radialPowerBarrier (R q : ℝ) (y x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (R ^ 2) ^ (-q) - (‖x - y‖ ^ 2) ^ (-q)

/-- Function-level unfolding equation for `TauCeti.PDE.radialPowerBarrier`. -/
theorem radialPowerBarrier_def (R q : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    radialPowerBarrier R q y = fun x ↦ (R ^ 2) ^ (-q) - (‖x - y‖ ^ 2) ^ (-q) := by
  ext x; rw [radialPowerBarrier]

/-- Pointwise evaluation of the radial negative-power barrier `TauCeti.PDE.radialPowerBarrier`. -/
@[simp, grind =]
theorem radialPowerBarrier_apply (R q : ℝ) (y x : EuclideanSpace ℝ (Fin n)) :
    radialPowerBarrier R q y x = (R ^ 2) ^ (-q) - (‖x - y‖ ^ 2) ^ (-q) := by
  rw [radialPowerBarrier]

/-- On the sphere `‖ξ - y‖ = R`, the radial negative-power barrier vanishes. -/
theorem radialPowerBarrier_eq_zero_of_norm_sub_eq {R : ℝ} (q : ℝ)
    {y ξ : EuclideanSpace ℝ (Fin n)} (hξ : ‖ξ - y‖ = R) :
    radialPowerBarrier R q y ξ = 0 := by
  rw [radialPowerBarrier_apply, hξ, sub_self]

/-- Strictly outside the ball `B_R(y)` (with `0 < R` and `0 < q`), `radialPowerBarrier R q y` is
strictly positive. -/
theorem radialPowerBarrier_pos_of_lt_norm_sub {R q : ℝ} {y x : EuclideanSpace ℝ (Fin n)}
    (hR : 0 < R) (hq : 0 < q) (hx : R < ‖x - y‖) :
    0 < radialPowerBarrier R q y x := by
  rw [radialPowerBarrier_apply, sub_pos]
  exact Real.rpow_lt_rpow_of_neg (sq_pos_of_pos hR) (pow_lt_pow_left₀ hx hR.le two_ne_zero)
    (neg_lt_zero.mpr hq)

/-- Inside the punctured ball `B_R(y) \ {y}` (with `0 < q`), `radialPowerBarrier R q y` is
strictly negative. -/
theorem radialPowerBarrier_neg_of_norm_sub_lt {R q : ℝ} {y x : EuclideanSpace ℝ (Fin n)}
    (hq : 0 < q) (hxy : x ≠ y) (hx : ‖x - y‖ < R) :
    radialPowerBarrier R q y x < 0 := by
  have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  rw [radialPowerBarrier_apply, sub_neg]
  exact Real.rpow_lt_rpow_of_neg (sq_pos_of_pos hnorm_pos)
    (pow_lt_pow_left₀ hx hnorm_pos.le two_ne_zero) (neg_lt_zero.mpr hq)

/-- Outside the open ball `B_R(y)` (`R ≤ ‖x - y‖`, with `0 < R` and `0 < q`),
`radialPowerBarrier R q y` is nonnegative. -/
theorem radialPowerBarrier_nonneg_of_le_norm_sub {R q : ℝ} {y x : EuclideanSpace ℝ (Fin n)}
    (hR : 0 < R) (hq : 0 < q) (hx : R ≤ ‖x - y‖) :
    0 ≤ radialPowerBarrier R q y x := by
  rcases hx.eq_or_lt with h_eq | h_lt
  · rw [radialPowerBarrier_eq_zero_of_norm_sub_eq q h_eq.symm]
  · exact (radialPowerBarrier_pos_of_lt_norm_sub hR hq h_lt).le

/-- At every point `x ≠ y`, `radialPowerBarrier R q y` is `C^k` for arbitrary `k : WithTop ℕ∞`. -/
theorem contDiffAt_radialPowerBarrier {k : WithTop ℕ∞} (R q : ℝ)
    {y x : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y) :
    ContDiffAt ℝ k (radialPowerBarrier R q y) x := by
  rw [radialPowerBarrier_def]
  have hsq_ne : ‖x - y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy))
  exact contDiffAt_const.sub
    (((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ).rpow_const_of_ne hsq_ne)

/-- `radialPowerBarrier R q y` is smooth (`C^∞`) on the punctured space `{y}ᶜ`. -/
theorem contDiffOn_radialPowerBarrier (R q : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ContDiffOn ℝ ⊤ (radialPowerBarrier R q y) ({y}ᶜ) :=
  fun _ hx ↦ (contDiffAt_radialPowerBarrier R q hx).contDiffWithinAt

/-- Exponent identity `(3 / 2) ^ p = (2 / 3) ^ (-p)` used in shell lower bounds. -/
private theorem three_halves_rpow_eq (p : ℝ) : (3 / 2 : ℝ) ^ p = (2 / 3 : ℝ) ^ (-p) := by
  rw [show (3 / 2 : ℝ) = (2 / 3 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by positivity),
    ← Real.rpow_neg (by positivity)]

/-- Exponent shift `s ^ (-q - 1) = s * s ^ (-q - 2)` for `0 < s`. -/
private theorem rpow_neg_sub_one_eq_mul_rpow_neg_sub_two {s : ℝ} (hs : 0 < s) (q : ℝ) :
    s ^ (-q - 1) = s * s ^ (-q - 2) := by
  rw [show -q - 1 = 1 + (-q - 2) by ring, Real.rpow_add hs, Real.rpow_one]

/-- Radial Lipschitz upper bound on `R ≤ ‖x - y‖`:
`Φ_{R,q,y}(x) ≤ 2 q R^(-2q - 1) (‖x - y‖ - R)`. -/
theorem radialPowerBarrier_le_mul_sub {R q : ℝ} {y x : EuclideanSpace ℝ (Fin n)}
    (hR : 0 < R) (hq : 0 < q) (hx : R ≤ ‖x - y‖) :
    radialPowerBarrier R q y x ≤ 2 * q * R ^ (-2 * q - 1) * (‖x - y‖ - R) := by
  let r := ‖x - y‖
  have hr : 0 < r := hR.trans_le hx
  have hR_sq : (R ^ 2) ^ (-q) = R ^ (-2 * q) := by
    rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le]; ring_nf
  have hr_sq : (r ^ 2) ^ (-q) = r ^ (-2 * q) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]; ring_nf
  let f : ℝ → ℝ := fun t ↦ -t ^ (-2 * q)
  have hf_deriv : ∀ t ∈ Icc R r, HasDerivAt f (2 * q * t ^ (-2 * q - 1)) t := fun t ht ↦ by
    have ht_pos : 0 < t := hR.trans_le ht.1
    convert (Real.hasDerivAt_rpow_const (x := t) (p := -2 * q) (Or.inl ht_pos.ne')).fun_neg using 1
    ring
  have hf_cont : ContinuousOn f (Icc R r) :=
    fun t ht ↦ (hf_deriv t ht).continuousAt.continuousWithinAt
  have hf_diff : DifferentiableOn ℝ f (interior (Icc R r)) :=
    fun t ht ↦ (hf_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hf_bound : ∀ t ∈ interior (Icc R r), deriv f t ≤ 2 * q * R ^ (-2 * q - 1) := fun t ht ↦ by
    rw [(hf_deriv t (interior_subset ht)).deriv]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hR (interior_subset ht).1 (by linarith)) (by positivity)
  have hmvt := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc R r) hf_cont hf_diff hf_bound
    R (left_mem_Icc.mpr hx) r (right_mem_Icc.mpr hx) hx
  rw [radialPowerBarrier_apply, hR_sq, show (‖x - y‖ ^ 2) ^ (-q) = r ^ (-2 * q) from hr_sq]
  simpa [f, r, sub_eq_add_neg, add_comm] using hmvt

/-- Boundary Lipschitz upper bound relative to a sphere point `ξ` with `‖ξ - y‖ = R`:
`Φ_{R,q,y}(x) ≤ 2 q R^(-2q - 1) ‖x - ξ‖` whenever `R ≤ ‖x - y‖`. -/
theorem radialPowerBarrier_le_mul_norm_sub {R q : ℝ} {y ξ x : EuclideanSpace ℝ (Fin n)}
    (hR : 0 < R) (hq : 0 < q) (hξ : ‖ξ - y‖ = R) (hx : R ≤ ‖x - y‖) :
    radialPowerBarrier R q y x ≤ 2 * q * R ^ (-2 * q - 1) * ‖x - ξ‖ := by
  have htri : ‖x - y‖ - R ≤ ‖x - ξ‖ := by
    have h := norm_add_le (x - ξ) (ξ - y)
    rw [sub_add_sub_cancel, hξ] at h; linarith
  exact (radialPowerBarrier_le_mul_sub hR hq hx).trans
    (mul_le_mul_of_nonneg_left htri (by positivity))

/-- Quadratic collar lower bound: if `0 ≤ δ ≤ R` and `R² + (1 / 2) δ² ≤ ‖x - y‖²`, then
`(q / 2) (2 / 3)^(q + 1) (R²)^(-q - 1) δ² ≤ Φ_{R,q,y}(x)`. -/
theorem mul_sq_le_radialPowerBarrier_of_add_half_sq_le {R q δ : ℝ}
    {y x : EuclideanSpace ℝ (Fin n)} (hR : 0 < R) (hq : 0 < q)
    (hδ₀ : 0 ≤ δ) (hδR : δ ≤ R) (hx : R ^ 2 + (1 / 2) * δ ^ 2 ≤ ‖x - y‖ ^ 2) :
    (q / 2) * (2 / 3) ^ (q + 1) * (R ^ 2) ^ (-q - 1) * δ ^ 2 ≤
      radialPowerBarrier R q y x := by
  have hδ_sq : δ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hδ₀ hδR 2
  let a := R ^ 2
  let b := R ^ 2 + (1 / 2) * δ ^ 2
  have ha_pos : 0 < a := sq_pos_of_pos hR
  have hab : a ≤ b := le_add_of_nonneg_right (by positivity)
  have hb_upper : b ≤ (3 / 2) * R ^ 2 := by dsimp only [b]; linarith
  have hmono : (‖x - y‖ ^ 2) ^ (-q) ≤ b ^ (-q) :=
    Real.rpow_le_rpow_of_nonpos (ha_pos.trans_le hab) hx (neg_nonpos.mpr hq.le)
  let g : ℝ → ℝ := fun τ ↦ -τ ^ (-q)
  have hg_deriv : ∀ τ ∈ Icc a b, HasDerivAt g (q * τ ^ (-q - 1)) τ := fun τ hτ ↦ by
    have hτ_pos : 0 < τ := ha_pos.trans_le hτ.1
    convert (Real.hasDerivAt_rpow_const (x := τ) (p := -q) (Or.inl hτ_pos.ne')).fun_neg using 1
    ring
  have hg_cont : ContinuousOn g (Icc a b) :=
    fun τ hτ ↦ (hg_deriv τ hτ).continuousAt.continuousWithinAt
  have hg_diff : DifferentiableOn ℝ g (interior (Icc a b)) :=
    fun τ hτ ↦ (hg_deriv τ (interior_subset hτ)).differentiableAt.differentiableWithinAt
  have hg_bound : ∀ τ ∈ interior (Icc a b),
      q * ((3 / 2) * R ^ 2) ^ (-q - 1) ≤ deriv g τ := fun τ hτ ↦ by
    have hτ_mem : τ ∈ Icc a b := interior_subset hτ
    rw [(hg_deriv τ hτ_mem).deriv]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (ha_pos.trans_le hτ_mem.1)
        (hτ_mem.2.trans hb_upper) (by linarith)) hq.le
  have hmvt := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc a b) hg_cont hg_diff hg_bound
    a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab) hab
  have hpow : ((3 / 2) * R ^ 2) ^ (-q - 1) = (2 / 3 : ℝ) ^ (q + 1) * (R ^ 2) ^ (-q - 1) := by
    rw [Real.mul_rpow (by positivity) (sq_nonneg R), three_halves_rpow_eq]; ring_nf
  have hba : b - a = (1 / 2) * δ ^ 2 := by dsimp only [a, b]; ring
  have hgb : g b - g a = (R ^ 2) ^ (-q) - b ^ (-q) := by dsimp only [g, a]; ring
  rw [hpow, hba] at hmvt
  rw [radialPowerBarrier_apply]
  linarith

/-- Uniform collar lower bound: if `(3 / 2) R² ≤ ‖x - y‖²` (with `0 < R` and `0 < q`), then
`(R²)⁻ᵍ (1 - (2 / 3)ᵍ) ≤ Φ_{R,q,y}(x)`. -/
theorem mul_le_radialPowerBarrier_of_three_halves_mul_sq_le {R q : ℝ}
    {y x : EuclideanSpace ℝ (Fin n)} (hR : 0 < R) (hq : 0 < q)
    (hx : (3 / 2) * R ^ 2 ≤ ‖x - y‖ ^ 2) :
    (R ^ 2) ^ (-q) * (1 - (2 / 3) ^ q) ≤ radialPowerBarrier R q y x := by
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
  have hmono : (‖x - y‖ ^ 2) ^ (-q) ≤ ((3 / 2) * R ^ 2) ^ (-q) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hx (neg_nonpos.mpr hq.le)
  have hpow : ((3 / 2) * R ^ 2) ^ (-q) = (2 / 3 : ℝ) ^ q * (R ^ 2) ^ (-q) := by
    rw [Real.mul_rpow (by positivity) hR2.le, three_halves_rpow_eq, neg_neg]
  rw [radialPowerBarrier_apply]
  linarith

/-- Pointwise evaluation of `nonDivergenceOp a b 0` on `radialPowerBarrier R q y` at any point
`x ≠ y`. -/
theorem nonDivergenceOp_radialPowerBarrier
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {R q : ℝ}
    {y x : EuclideanSpace ℝ (Fin n)} (hxy : x ≠ y) :
    nonDivergenceOp a b 0 (radialPowerBarrier R q y) x =
      -2 * q * (‖x - y‖ ^ 2) ^ (-q - 2) *
        (2 * (q + 1) * (a x).toQuadraticForm' (x - y) -
          ‖x - y‖ ^ 2 * (a x).trace - ‖x - y‖ ^ 2 * ⟪x - y, b x⟫_ℝ) := by
  set σ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ‖z - y‖ ^ 2
  set φ : ℝ → ℝ := fun s ↦ s ^ (-q)
  have hs : 0 < σ x := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
  have hσ2 : ContDiffAt ℝ 2 σ x := (contDiffAt_id.sub contDiffAt_const).norm_sq ℝ
  have hφ2 : ContDiffAt ℝ 2 φ (σ x) := Real.contDiffAt_rpow_const_of_ne hs.ne'
  have hbar_eq : radialPowerBarrier R q y = (fun _ ↦ (R ^ 2) ^ (-q)) - (φ ∘ σ) :=
    funext fun z ↦ radialPowerBarrier_apply R q y z
  rw [hbar_eq,
    nonDivergenceOp_sub a b (0 : EuclideanSpace ℝ (Fin n) → ℝ) contDiffAt_const (hφ2.comp x hσ2),
    nonDivergenceOp_const, Pi.zero_apply, zero_mul, zero_sub, nonDivergenceOp_apply,
    Pi.zero_apply, zero_mul, add_zero]
  have hid : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ z) =
      fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) :=
    funext fun _ ↦ fderiv_fun_id
  have hσ_fderiv : fderiv ℝ σ x = 2 • innerSL ℝ (x - y) := by
    simpa [σ, hid] using fderiv_norm_sq_sub_comp (i := fun z ↦ z) (a := y) (x := x)
      differentiableAt_id
  have hcomp_fderiv : fderiv ℝ (φ ∘ σ) x (b x) =
      -2 * q * (σ x) ^ (-q - 1) * ⟪x - y, b x⟫_ℝ := by
    have hd := (Real.hasDerivAt_rpow_const (x := σ x) (p := -q) (Or.inl hs.ne')).comp_hasFDerivAt
      x (hσ2.differentiableAt two_ne_zero).hasFDerivAt
    rw [hd.fderiv, hσ_fderiv]
    simp only [_root_.smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  have hcomp_hess (i j : Fin n) :
      fderiv ℝ (fderiv ℝ (φ ∘ σ)) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        4 * q * (q + 1) * (σ x) ^ (-q - 2) * (x - y) i * (x - y) j -
          2 * q * (σ x) ^ (-q - 1) *
            ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j 1⟫_ℝ := by
    rw [fderiv_fderiv_scalar_comp_apply hφ2 hσ2, hσ_fderiv,
      fderiv_fderiv_norm_sq_sub_comp_apply (i := fun z ↦ z) contDiffAt_id,
      iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const, Real.deriv_rpow_const]
    simp only [hid, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one, Nat.cast_one, Nat.cast_ofNat,
      Nat.cast_zero, Polynomial.eval_zero, _root_.smul_apply, innerSL_apply_apply,
      ContinuousLinearMap.id_apply, fderiv_fun_const, _root_.zero_apply,
      inner_zero_right, add_zero, EuclideanSpace.inner_single_right, one_mul, conj_trivial,
      smul_eq_mul]
    ring_nf
  have hpow := rpow_neg_sub_one_eq_mul_rpow_neg_sub_two hs q
  have hδ (i : Fin n) :
      ∑ j, a x i j * ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j 1⟫_ℝ = a x i i := by
    simp [EuclideanSpace.inner_single_right, PiLp.single_apply]
  have hterm (i j : Fin n) :
      a x i j * fderiv ℝ (fderiv ℝ (φ ∘ σ)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        4 * q * (q + 1) * (σ x) ^ (-q - 2) * ((x - y) i * (a x i j * (x - y) j)) -
          2 * q * σ x * (σ x) ^ (-q - 2) *
            (a x i j * ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j 1⟫_ℝ) := by
    rw [hcomp_hess, hpow]; ring
  simp only [hterm, hcomp_fderiv, hpow, Finset.sum_sub_distrib, ← Finset.mul_sum, hδ,
    toQuadraticForm'_apply, dotProduct, mulVec, trace, diag, WithLp.ofLp_sub]
  simp only [σ]
  ring

end RadialPowerBarrier

/-! ### Interpolated exterior spheres and Apollonius collar separation -/

section ApolloniusCollar

variable {n : ℕ}

/-- Affine interpolation `y_t = (1 - t) • ξ + t • y` between a boundary point `ξ` and an exterior
sphere center `y`. -/
def interpolatedPole (ξ y : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  (1 - t) • ξ + t • y

/-- Function-level unfolding equation for `TauCeti.PDE.interpolatedPole`. -/
theorem interpolatedPole_def (ξ y : EuclideanSpace ℝ (Fin n)) :
    interpolatedPole ξ y = fun t ↦ (1 - t) • ξ + t • y := by
  ext t i; rw [interpolatedPole]

/-- Pointwise evaluation of the interpolated exterior sphere center
`TauCeti.PDE.interpolatedPole`. -/
@[simp, grind =]
theorem interpolatedPole_apply (ξ y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    interpolatedPole ξ y t = (1 - t) • ξ + t • y := by
  rw [interpolatedPole]

/-- At `t = 0`, `interpolatedPole ξ y 0` equals `ξ`. Tagged `@[simp high]` so it simplifies
directly before `interpolatedPole_apply` expands the affine combination. -/
@[simp high]
theorem interpolatedPole_zero (ξ y : EuclideanSpace ℝ (Fin n)) :
    interpolatedPole ξ y 0 = ξ := by simp

/-- At `t = 1`, `interpolatedPole ξ y 1` equals `y`. Tagged `@[simp high]` so it simplifies
directly before `interpolatedPole_apply` expands the affine combination. -/
@[simp high]
theorem interpolatedPole_one (ξ y : EuclideanSpace ℝ (Fin n)) :
    interpolatedPole ξ y 1 = y := by simp

/-- For `0 ≤ t` and `‖ξ - y‖ = R`, the interpolated pole `y_t` lies at distance `t R` from `ξ`. -/
theorem norm_sub_interpolatedPole_self {ξ y : EuclideanSpace ℝ (Fin n)} {t R : ℝ}
    (ht : 0 ≤ t) (hξy : ‖ξ - y‖ = R) :
    ‖ξ - interpolatedPole ξ y t‖ = t * R := by
  have hsub : ξ - interpolatedPole ξ y t = t • (ξ - y) := by
    ext i
    simp only [interpolatedPole_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hsub, norm_smul, Real.norm_of_nonneg ht, hξy]

/-- Exact Euclidean Apollonius identity for `interpolatedPole`:
`‖x - y_t‖² = (1 - t) ‖x - ξ‖² + t ‖x - y‖² - t (1 - t) ‖ξ - y‖²`. -/
theorem norm_sub_interpolatedPole_sq (ξ y x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ‖x - interpolatedPole ξ y t‖ ^ 2 =
      (1 - t) * ‖x - ξ‖ ^ 2 + t * ‖x - y‖ ^ 2 - t * (1 - t) * ‖ξ - y‖ ^ 2 := by
  have hrel : x - interpolatedPole ξ y t = (1 - t) • (x - ξ) + t • (x - y) := by
    ext i
    simp only [interpolatedPole_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hdiff : ξ - y = (x - y) - (x - ξ) := (sub_sub_sub_cancel_left y ξ x).symm
  have h1 := norm_add_sq_real ((1 - t) • (x - ξ)) (t • (x - y))
  have h2 := norm_sub_sq_real (x - y) (x - ξ)
  rw [norm_smul, norm_smul, inner_smul_left, inner_smul_right, conj_trivial, Real.norm_eq_abs,
    Real.norm_eq_abs] at h1
  rw [← hdiff, real_inner_comm] at h2
  have habs1 : (|1 - t| * ‖x - ξ‖) ^ 2 = (1 - t) ^ 2 * ‖x - ξ‖ ^ 2 := by rw [mul_pow, sq_abs]
  have habs2 : (|t| * ‖x - y‖) ^ 2 = t ^ 2 * ‖x - y‖ ^ 2 := by rw [mul_pow, sq_abs]
  have hinner : 2 * ⟪x - ξ, x - y⟫_ℝ = ‖x - y‖ ^ 2 + ‖x - ξ‖ ^ 2 - ‖ξ - y‖ ^ 2 := by linarith
  have hcross : 2 * ((1 - t) * (t * ⟪x - ξ, x - y⟫_ℝ)) =
      (1 - t) * t * (2 * ⟪x - ξ, x - y⟫_ℝ) := by ring
  rw [hrel, h1, habs1, habs2, hcross, hinner]; ring

/-- Quadratic collar separation for interpolated exterior balls: if `0 ≤ t`, `‖ξ - y‖ = R`, and
`R ≤ ‖x - y‖`, then `(t R)² + (1 - t) ‖x - ξ‖² ≤ ‖x - y_t‖²`. -/
theorem add_mul_norm_sub_sq_le_norm_sub_interpolatedPole_sq
    {ξ y x : EuclideanSpace ℝ (Fin n)} {t R : ℝ}
    (ht : 0 ≤ t) (hξy : ‖ξ - y‖ = R) (hxy : R ≤ ‖x - y‖) :
    (t * R) ^ 2 + (1 - t) * ‖x - ξ‖ ^ 2 ≤ ‖x - interpolatedPole ξ y t‖ ^ 2 := by
  have hsq : R ^ 2 ≤ ‖x - y‖ ^ 2 := pow_le_pow_left₀ (hξy ▸ norm_nonneg (ξ - y)) hxy 2
  rw [norm_sub_interpolatedPole_sq, hξy]; nlinarith

/-- Uniform quadratic collar separation for `0 ≤ t ≤ 1 / 2`: when `‖ξ - y‖ = R` and `R ≤ ‖x - y‖`,
`(t R)² + (1 / 2) ‖x - ξ‖² ≤ ‖x - y_t‖²`. -/
theorem add_half_norm_sub_sq_le_norm_sub_interpolatedPole_sq
    {ξ y x : EuclideanSpace ℝ (Fin n)} {t R : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1 / 2) (hξy : ‖ξ - y‖ = R) (hxy : R ≤ ‖x - y‖) :
    (t * R) ^ 2 + (1 / 2) * ‖x - ξ‖ ^ 2 ≤ ‖x - interpolatedPole ξ y t‖ ^ 2 := by
  have hbase := add_mul_norm_sub_sq_le_norm_sub_interpolatedPole_sq ht₀ hξy hxy
  have hhalf : (1 / 2 : ℝ) * ‖x - ξ‖ ^ 2 ≤ (1 - t) * ‖x - ξ‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  linarith

/-- Strict exterior-ball separation away from `ξ`: for `0 ≤ t ≤ 1 / 2`, `‖ξ - y‖ = R`,
`R ≤ ‖x - y‖`, and `x ≠ ξ`, one has `t R < ‖x - y_t‖`. -/
theorem lt_norm_sub_interpolatedPole_of_ne
    {ξ y x : EuclideanSpace ℝ (Fin n)} {t R : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1 / 2) (hξy : ‖ξ - y‖ = R) (hxy : R ≤ ‖x - y‖) (hxξ : x ≠ ξ) :
    t * R < ‖x - interpolatedPole ξ y t‖ := by
  have hpos : 0 < ‖x - ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxξ))
  have hcol := add_half_norm_sub_sq_le_norm_sub_interpolatedPole_sq ht₀ ht₁ hξy hxy
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)

end ApolloniusCollar

/-! ### Supporting half-spaces and convex open domains -/

section SupportingHalfSpace

variable {n : ℕ}

/-- Moving outward from `ξ` along a unit vector `-ν` by `R ≥ 0` places `ξ - R • ν` at distance
`R` from `ξ`. -/
theorem norm_sub_supportingPole_self {ξ ν : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hν : ‖ν‖ = 1) (hR : 0 ≤ R) :
    ‖ξ - (ξ - R • ν)‖ = R := by
  rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg hR, hν, mul_one]

/-- Every point `x` in the supporting half-space `0 ≤ ⟪x - ξ, ν⟫_ℝ` (`‖ν‖ = 1`, `0 ≤ R`) satisfies
the quadratic exterior-ball separation `R² + ‖x - ξ‖² ≤ ‖x - (ξ - R • ν)‖²`. -/
theorem add_norm_sub_sq_le_of_supporting_halfSpace {ξ ν x : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hν : ‖ν‖ = 1) (hR : 0 ≤ R) (hx : 0 ≤ ⟪x - ξ, ν⟫_ℝ) :
    R ^ 2 + ‖x - ξ‖ ^ 2 ≤ ‖x - (ξ - R • ν)‖ ^ 2 := by
  have hsub : x - (ξ - R • ν) = (x - ξ) + R • ν := by abel
  rw [hsub, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hR, hν, mul_one]
  linarith [mul_nonneg hR hx]

/-- At every frontier point `ξ ∈ frontier Ω` of a convex open set `Ω ⊆ ℝⁿ`, there exists a unit
inward normal `ν` supporting `closure Ω` at `ξ` (`0 ≤ ⟪x - ξ, ν⟫_ℝ` for all `x ∈ closure Ω`). -/
theorem exists_supporting_unit_normal_of_convex_isOpen
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {ξ : EuclideanSpace ℝ (Fin n)}
    (hΩ_conv : Convex ℝ Ω) (hΩ_open : IsOpen Ω) (hξ : ξ ∈ frontier Ω) :
    ∃ ν : EuclideanSpace ℝ (Fin n), ‖ν‖ = 1 ∧ ∀ x ∈ closure Ω, 0 ≤ ⟪x - ξ, ν⟫_ℝ := by
  have hξ_not : ξ ∉ Ω := by simpa [hΩ_open.interior_eq] using hξ.2
  obtain ⟨x₀, hx₀⟩ := closure_nonempty_iff.mp ⟨ξ, hξ.1⟩
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hΩ_conv hΩ_open hξ_not
  let v : EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm f
  have hfv (z : EuclideanSpace ℝ (Fin n)) : ⟪z, v⟫_ℝ = f z := by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  have hv_pos : 0 < ⟪x₀ - ξ, v⟫_ℝ := by rw [hfv, map_sub, sub_pos]; exact hf x₀ hx₀
  have hv_ne : v ≠ 0 := fun hv0 ↦ lt_irrefl (0 : ℝ) (by rwa [hv0, inner_zero_right] at hv_pos)
  refine ⟨‖v‖⁻¹ • v, norm_smul_inv_norm hv_ne, ?_⟩
  have hΩ_sub : Ω ⊆ {x : EuclideanSpace ℝ (Fin n) | 0 ≤ ⟪x - ξ, ‖v‖⁻¹ • v⟫_ℝ} := fun x hx ↦ by
    rw [Set.mem_ofPred_eq, inner_smul_right]
    have hx_pos : 0 < ⟪x - ξ, v⟫_ℝ := by rw [hfv, map_sub, sub_pos]; exact hf x hx
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg v)) hx_pos.le
  have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin n) | 0 ≤ ⟪x - ξ, ‖v‖⁻¹ • v⟫_ℝ} :=
    isClosed_le continuous_const ((continuous_id.sub continuous_const).inner continuous_const)
  exact fun x hx ↦ closure_minimal hΩ_sub hclosed hx

/-- Every frontier point `ξ ∈ frontier Ω` of a convex open set `Ω ⊆ ℝⁿ` admits an exterior sphere
of any prescribed radius `R ≥ 0` with quadratic collar separation
`R² + ‖x - ξ‖² ≤ ‖x - y‖²` across `closure Ω`. -/
theorem exists_exterior_sphere_of_convex_isOpen
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {ξ : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hΩ_conv : Convex ℝ Ω) (hΩ_open : IsOpen Ω) (hξ : ξ ∈ frontier Ω) (hR : 0 ≤ R) :
    ∃ y : EuclideanSpace ℝ (Fin n),
      ‖ξ - y‖ = R ∧ ∀ x ∈ closure Ω, R ^ 2 + ‖x - ξ‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  obtain ⟨ν, hν, hsupp⟩ := exists_supporting_unit_normal_of_convex_isOpen hΩ_conv hΩ_open hξ
  exact ⟨ξ - R • ν, norm_sub_supportingPole_self hν hR,
    fun x hx ↦ add_norm_sub_sq_le_of_supporting_halfSpace hν hR (hsupp x hx)⟩

end SupportingHalfSpace

/-! ### Universal radial power barriers under the exterior sphere condition -/

section ExteriorSphereBarriers

/-- Universal radial barrier exponent `q = max 1 ((T + 2 R β) / (2 λ))` chosen so that inward
radial convexity dominates matrix trace bound `T` and drift bound `β` on `B_{R/2}(ξ)`. -/
def exteriorSphereExponent (R lam T β : ℝ) : ℝ :=
  max 1 ((T + 2 * R * β) / (2 * lam))

/-- Function-level unfolding equation for `TauCeti.PDE.exteriorSphereExponent`. -/
theorem exteriorSphereExponent_def :
    exteriorSphereExponent = fun R lam T β ↦ max 1 ((T + 2 * R * β) / (2 * lam)) := by
  ext R lam T β; rw [exteriorSphereExponent]

/-- Evaluation formula for the universal exterior-sphere barrier exponent
`TauCeti.PDE.exteriorSphereExponent`. -/
@[simp, grind =]
theorem exteriorSphereExponent_apply (R lam T β : ℝ) :
    exteriorSphereExponent R lam T β = max 1 ((T + 2 * R * β) / (2 * lam)) := by
  rw [exteriorSphereExponent]

/-- `exteriorSphereExponent R lam T β` is always at least `1`. -/
theorem one_le_exteriorSphereExponent (R lam T β : ℝ) :
    1 ≤ exteriorSphereExponent R lam T β := by
  rw [exteriorSphereExponent_apply]; exact le_max_left _ _

/-- `exteriorSphereExponent R lam T β` is always strictly positive. -/
theorem exteriorSphereExponent_pos (R lam T β : ℝ) :
    0 < exteriorSphereExponent R lam T β :=
  zero_lt_one.trans_le (one_le_exteriorSphereExponent R lam T β)

variable {n : ℕ}

/-- Shared regularity, positivity, and upper-Lipschitz properties of a positively rescaled
interpolated radial power barrier `x ↦ c * radialPowerBarrier (t R) q (interpolatedPole ξ y t) x`
for `t ∈ (0, 1 / 2]`. -/
private theorem rescaled_interpolated_radialPowerBarrier_props
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {ξ y : EuclideanSpace ℝ (Fin n)} {R q t c : ℝ}
    (hR : 0 < R) (hq : 0 < q) (ht₀ : 0 < t) (ht₁ : t ≤ 1 / 2) (hc : 0 < c)
    (hξy : ‖ξ - y‖ = R) (hΩ : ∀ x ∈ closure Ω, R ≤ ‖x - y‖) :
    let r := t * R
    let y_t := interpolatedPole ξ y t
    let w := fun x ↦ c * radialPowerBarrier r q y_t x
    y_t ∉ closure Ω ∧ ContDiffOn ℝ ⊤ w ({y_t}ᶜ) ∧ ContDiffOn ℝ 2 w Ω ∧
      ContinuousOn w (closure Ω) ∧ w ξ = 0 ∧ (∀ x ∈ closure Ω, x ≠ ξ → 0 < w x) ∧
      ∀ x ∈ closure Ω, 0 ≤ w x ∧ w x ≤ 2 * q * c * r ^ (-2 * q - 1) * ‖x - ξ‖ := by
  intro r y_t w
  have hr : 0 < r := mul_pos ht₀ hR
  have hξyt : ‖ξ - y_t‖ = r := norm_sub_interpolatedPole_self ht₀.le hξy
  have hnorm_ge (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ closure Ω) : r ≤ ‖x - y_t‖ := by
    have hcol := add_half_norm_sub_sq_le_norm_sub_interpolatedPole_sq ht₀.le ht₁ hξy (hΩ x hx)
    have hsq : r ^ 2 ≤ ‖x - y_t‖ ^ 2 := (le_add_of_nonneg_right (by positivity)).trans hcol
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq
  have hyt_not_mem : y_t ∉ closure Ω := fun hyt ↦ by
    have h := hnorm_ge y_t hyt
    rw [sub_self, norm_zero] at h; exact hr.not_ge h
  have hcl_sub : closure Ω ⊆ {y_t}ᶜ := fun x hx hxy ↦ hyt_not_mem (hxy ▸ hx)
  have hw_smooth : ContDiffOn ℝ ⊤ w ({y_t}ᶜ) :=
    (contDiffOn_radialPowerBarrier r q y_t).const_smul c
  refine ⟨hyt_not_mem, hw_smooth,
    (hw_smooth.mono (subset_closure.trans hcl_sub)).of_le le_top,
    (hw_smooth.mono hcl_sub).continuousOn, ?_, ?_, ?_⟩
  · dsimp only [w]; rw [radialPowerBarrier_eq_zero_of_norm_sub_eq q hξyt, mul_zero]
  · intro x hx hxξ
    exact mul_pos hc (radialPowerBarrier_pos_of_lt_norm_sub hr hq
      (lt_norm_sub_interpolatedPole_of_ne ht₀.le ht₁ hξy (hΩ x hx) hxξ))
  · intro x hx
    refine ⟨mul_nonneg hc.le
      (radialPowerBarrier_nonneg_of_le_norm_sub hr hq (hnorm_ge x hx)), ?_⟩
    have hup := mul_le_mul_of_nonneg_left
      (radialPowerBarrier_le_mul_norm_sub hr hq hξyt (hnorm_ge x hx)) hc.le
    linarith

/-- Quantitative strict supersolution bound for `radialPowerBarrier r q y_r` on `Ω ∩ B_r(ξ)` for
any `r ∈ (0, R / 2]`, used in both the scale-invariant family and the fixed strong barrier. -/
private theorem nonDivergenceOp_radialPowerBarrier_interpolatedPole_le
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ξ y x : EuclideanSpace ℝ (Fin n)} {R lam T β r : ℝ}
    (hR : 0 < R) (hξy : ‖ξ - y‖ = R) (hΩ : ∀ z ∈ closure Ω, R ≤ ‖z - y‖) (hlam : 0 < lam)
    (ha : ∀ z ∈ Ω ∩ ball ξ (R / 2),
      (∀ η : EuclideanSpace ℝ (Fin n), lam * ‖η‖ ^ 2 ≤ (a z).toQuadraticForm' η) ∧
        (a z).trace ≤ T ∧ ‖b z‖ ≤ β)
    (hr : r ∈ Ioc 0 (R / 2)) (hx : x ∈ Ω ∩ ball ξ r) :
    let q := exteriorSphereExponent R lam T β
    let y_r := interpolatedPole ξ y (r / R)
    nonDivergenceOp a b 0 (radialPowerBarrier r q y_r) x ≤
      -2 * q * lam * (4 * r ^ 2) ^ (-q - 1) := by
  intro q y_r
  have hr₀ : 0 < r := hr.1
  have ht₀ : 0 ≤ r / R := div_nonneg hr₀.le hR.le
  have ht₁ : r / R ≤ 1 / 2 := by rw [div_le_div_iff₀ hR two_pos]; linarith [hr.2]
  have htR : r / R * R = r := div_mul_cancel₀ r hR.ne'
  have hξyr : ‖ξ - y_r‖ = r := (norm_sub_interpolatedPole_self ht₀ hξy).trans htR
  have hcol := add_half_norm_sub_sq_le_norm_sub_interpolatedPole_sq ht₀ ht₁ hξy
    (hΩ x (subset_closure hx.1))
  rw [htR] at hcol
  have hs_pos : 0 < ‖x - y_r‖ ^ 2 :=
    (sq_pos_of_pos hr₀).trans_le ((le_add_of_nonneg_right (by positivity)).trans hcol)
  have hxyr : x ≠ y_r := fun h ↦
    lt_irrefl (0 : ℝ) (by rwa [h, sub_self, norm_zero, sq, zero_mul] at hs_pos)
  have hx_ball_r : ‖x - ξ‖ < r := by simpa [mem_ball, dist_eq_norm] using hx.2
  have hnorm_le_two_r : ‖x - y_r‖ ≤ 2 * r := by
    have htri := norm_add_le (x - ξ) (ξ - y_r)
    rw [sub_add_sub_cancel, hξyr] at htri; linarith
  have hnorm_le_R : ‖x - y_r‖ ≤ R := hnorm_le_two_r.trans (by linarith [hr.2])
  have hs_hi : ‖x - y_r‖ ^ 2 ≤ 4 * r ^ 2 := by
    calc ‖x - y_r‖ ^ 2 ≤ (2 * r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le_two_r 2
      _ = 4 * r ^ 2 := by ring
  obtain ⟨hQ, htr, hbx⟩ := ha x ⟨hx.1, ball_subset_ball hr.2 hx.2⟩
  have hβ_nonneg : 0 ≤ β := (norm_nonneg (b x)).trans hbx
  have hdrift : ⟪x - y_r, b x⟫_ℝ ≤ 2 * R * β := by
    have hcs := (le_abs_self _).trans (abs_real_inner_le_norm (x - y_r) (b x))
    have hmul := mul_le_mul hnorm_le_R hbx (norm_nonneg _) hR.le
    nlinarith
  have hq_pos : 0 < q := exteriorSphereExponent_pos R lam T β
  have hq_bound : T + 2 * R * β ≤ 2 * q * lam := by
    have hle : (T + 2 * R * β) / (2 * lam) ≤ q := by
      dsimp only [q]; rw [exteriorSphereExponent_apply]; exact le_max_right _ _
    rw [div_le_iff₀ (by positivity)] at hle; linarith
  let s := ‖x - y_r‖ ^ 2
  have hbrack : 2 * lam * s ≤
      2 * (q + 1) * (a x).toQuadraticForm' (x - y_r) -
        s * (a x).trace - s * ⟪x - y_r, b x⟫_ℝ := by
    have h1 := mul_le_mul_of_nonneg_left (hQ (x - y_r)) (show (0 : ℝ) ≤ 2 * (q + 1) by positivity)
    have h2 := mul_le_mul_of_nonneg_left htr hs_pos.le
    have h3 := mul_le_mul_of_nonneg_left hdrift hs_pos.le
    have h4 := mul_le_mul_of_nonneg_left hq_bound hs_pos.le
    simp only [s, WithLp.ofLp_sub] at h1 ⊢
    linarith
  rw [nonDivergenceOp_radialPowerBarrier hxyr]
  have hpow := rpow_neg_sub_one_eq_mul_rpow_neg_sub_two hs_pos q
  have hrpow_mono : (4 * r ^ 2) ^ (-q - 1) ≤ s ^ (-q - 1) :=
    Real.rpow_le_rpow_of_nonpos hs_pos hs_hi (by linarith)
  have hstep1 : -2 * q * s ^ (-q - 2) *
      (2 * (q + 1) * (a x).toQuadraticForm' (x - y_r) -
        s * (a x).trace - s * ⟪x - y_r, b x⟫_ℝ) ≤
      -2 * q * s ^ (-q - 2) * (2 * lam * s) := by
    have hfac : 0 ≤ 2 * q * s ^ (-q - 2) := by positivity
    nlinarith
  have hstep2 : -2 * q * s ^ (-q - 2) * (2 * lam * s) = -4 * q * lam * s ^ (-q - 1) := by
    dsimp only [s] at hpow ⊢; rw [hpow]; ring
  have hstep3 : -4 * q * lam * s ^ (-q - 1) ≤ -2 * q * lam * (4 * r ^ 2) ^ (-q - 1) := by
    have hqlam : 0 ≤ 2 * q * lam := by positivity
    have hpos4 : 0 ≤ (4 * r ^ 2) ^ (-q - 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hrpow_mono hqlam]
  dsimp only [s] at hstep1 hstep2 hstep3
  linarith

/-- Scale-invariant family of radial negative-power barriers at an exterior-sphere point `ξ`:
for every `r ∈ (0, R / 2]`, `w_r(x) = (r²)ᵍ Φ_{r, q, y_r}(x)` is smooth off `y_r ∉ closure Ω`,
vanishes at `ξ`, is strictly positive on `closure Ω \ {ξ}`, satisfies `w_r(x) ≤ (2q / r) ‖x - ξ‖`
on `closure Ω`, is bounded below by `1 - (2 / 3)ᵍ > 0` outside `B_r(ξ)`, and satisfies
`ℒ_{a,b,0} w_r ≤ 0` on `Ω ∩ B_r(ξ)`. -/
theorem scale_invariant_radialPowerBarrier
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ξ y : EuclideanSpace ℝ (Fin n)} {R lam T β r : ℝ}
    (hR : 0 < R) (hξy : ‖ξ - y‖ = R) (hΩ : ∀ x ∈ closure Ω, R ≤ ‖x - y‖) (hlam : 0 < lam)
    (ha : ∀ x ∈ Ω ∩ ball ξ (R / 2),
      (∀ η : EuclideanSpace ℝ (Fin n), lam * ‖η‖ ^ 2 ≤ (a x).toQuadraticForm' η) ∧
        (a x).trace ≤ T ∧ ‖b x‖ ≤ β)
    (hr : r ∈ Ioc 0 (R / 2)) :
    let q := exteriorSphereExponent R lam T β
    let y_r := interpolatedPole ξ y (r / R)
    let w_r := fun x ↦ (r ^ 2) ^ q * radialPowerBarrier r q y_r x
    y_r ∉ closure Ω ∧ ContDiffOn ℝ ⊤ w_r ({y_r}ᶜ) ∧ ContDiffOn ℝ 2 w_r Ω ∧
      ContinuousOn w_r (closure Ω) ∧ w_r ξ = 0 ∧ (∀ x ∈ closure Ω, x ≠ ξ → 0 < w_r x) ∧
      (∀ x ∈ closure Ω, 0 ≤ w_r x ∧ w_r x ≤ (2 * q / r) * ‖x - ξ‖) ∧
      (∀ x ∈ closure Ω, r ≤ ‖x - ξ‖ → 1 - (2 / 3) ^ q ≤ w_r x) ∧
      0 < 1 - (2 / 3 : ℝ) ^ q ∧ ∀ x ∈ Ω ∩ ball ξ r, nonDivergenceOp a b 0 w_r x ≤ 0 := by
  intro q y_r w_r
  have hr₀ : 0 < r := hr.1
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr₀
  have hscale_pos : 0 < (r ^ 2) ^ q := Real.rpow_pos_of_pos hr2_pos q
  have hq_pos : 0 < q := exteriorSphereExponent_pos R lam T β
  have ht_pos : 0 < r / R := div_pos hr₀ hR
  have ht₁ : r / R ≤ 1 / 2 := by rw [div_le_div_iff₀ hR two_pos]; linarith [hr.2]
  have htR : r / R * R = r := div_mul_cancel₀ r hR.ne'
  have hprops := rescaled_interpolated_radialPowerBarrier_props hR hq_pos ht_pos ht₁ hscale_pos
    hξy hΩ
  dsimp only at hprops
  rw [htR] at hprops
  obtain ⟨hyr_not, hw_smooth, hw_c2, hw_cont, hw_zero, hw_pos, hw_lip_raw⟩ := hprops
  have hscale_simp : 2 * q * (r ^ 2) ^ q * r ^ (-2 * q - 1) = 2 * q / r := by
    have hr2q : (r ^ 2) ^ q = r ^ (2 * q) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr₀.le]; norm_num
    have hprod : r ^ (2 * q) * r ^ (-2 * q - 1) = r⁻¹ := by
      rw [← Real.rpow_add hr₀, show 2 * q + (-2 * q - 1) = -1 by ring, Real.rpow_neg_one]
    calc 2 * q * (r ^ 2) ^ q * r ^ (-2 * q - 1)
        = 2 * q * (r ^ (2 * q) * r ^ (-2 * q - 1)) := by rw [hr2q]; ring
      _ = 2 * q * r⁻¹ := by rw [hprod]
      _ = 2 * q / r := (div_eq_mul_inv (2 * q) r).symm
  have hw_lip : ∀ x ∈ closure Ω, 0 ≤ w_r x ∧ w_r x ≤ (2 * q / r) * ‖x - ξ‖ := fun x hx ↦ by
    obtain ⟨h0, h1⟩ := hw_lip_raw x hx
    exact ⟨h0, hscale_simp ▸ h1⟩
  have hw_collar : ∀ x ∈ closure Ω, r ≤ ‖x - ξ‖ → 1 - (2 / 3) ^ q ≤ w_r x := fun x hx hrx ↦ by
    have hrx_sq : r ^ 2 ≤ ‖x - ξ‖ ^ 2 := pow_le_pow_left₀ hr₀.le hrx 2
    have hcol := add_half_norm_sub_sq_le_norm_sub_interpolatedPole_sq ht_pos.le ht₁ hξy (hΩ x hx)
    rw [htR] at hcol
    have h32 : (3 / 2) * r ^ 2 ≤ ‖x - y_r‖ ^ 2 := by linarith
    have hlo := mul_le_mul_of_nonneg_left
      (mul_le_radialPowerBarrier_of_three_halves_mul_sq_le hr₀ hq_pos h32) hscale_pos.le
    have hcancel : (r ^ 2) ^ q * (r ^ 2) ^ (-q) = 1 := by
      rw [← Real.rpow_add hr2_pos, add_neg_cancel, Real.rpow_zero]
    calc 1 - (2 / 3) ^ q = ((r ^ 2) ^ q * (r ^ 2) ^ (-q)) * (1 - (2 / 3) ^ q) := by
            rw [hcancel, one_mul]
      _ = (r ^ 2) ^ q * ((r ^ 2) ^ (-q) * (1 - (2 / 3) ^ q)) := by ring
      _ ≤ w_r x := hlo
  have hc_pos : 0 < 1 - (2 / 3 : ℝ) ^ q :=
    sub_pos.mpr (Real.rpow_lt_one (by positivity) (by norm_num) hq_pos)
  have hw_op : ∀ x ∈ Ω ∩ ball ξ r, nonDivergenceOp a b 0 w_r x ≤ 0 := fun x hx ↦ by
    have hw_eq : w_r = (r ^ 2) ^ q • radialPowerBarrier r q y_r := rfl
    rw [hw_eq, nonDivergenceOp_smul]
    have hop := nonDivergenceOp_radialPowerBarrier_interpolatedPole_le hR hξy hΩ hlam ha hr hx
    dsimp only at hop
    have hpos_rhs : 0 ≤ 2 * q * lam * (4 * r ^ 2) ^ (-q - 1) := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos hscale_pos.le (by linarith)
  exact ⟨hyr_not, hw_smooth, hw_c2, hw_cont, hw_zero, hw_pos, hw_lip, hw_collar, hc_pos, hw_op⟩

/-- Fixed strong radial negative-power barrier `W = C₀ Φ_{R/2, q, y_{1/2}}` under the exterior
sphere condition at `ξ`: `W` is smooth off `y_{1/2} ∉ closure Ω`, vanishes at `ξ`, is strictly
positive on `closure Ω \ {ξ}`, obeys linear upper and quadratic lower shell bounds on `closure Ω`,
and satisfies the normalized strong differential inequality `ℒ_{a,b,0} W ≤ -1` on
`Ω ∩ B_{R/2}(ξ)`. -/
theorem strong_radialPowerBarrier
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ξ y : EuclideanSpace ℝ (Fin n)} {R lam T β : ℝ}
    (hR : 0 < R) (hξy : ‖ξ - y‖ = R) (hΩ : ∀ x ∈ closure Ω, R ≤ ‖x - y‖) (hlam : 0 < lam)
    (ha : ∀ x ∈ Ω ∩ ball ξ (R / 2),
      (∀ η : EuclideanSpace ℝ (Fin n), lam * ‖η‖ ^ 2 ≤ (a x).toQuadraticForm' η) ∧
        (a x).trace ≤ T ∧ ‖b x‖ ≤ β) :
    let r₀ := R / 2
    let q := exteriorSphereExponent R lam T β
    let y₀ := interpolatedPole ξ y (1 / 2)
    let C₀ := (4 * r₀ ^ 2) ^ (q + 1) / (2 * q * lam)
    let W := fun x ↦ C₀ * radialPowerBarrier r₀ q y₀ x
    y₀ ∉ closure Ω ∧ ContDiffOn ℝ ⊤ W ({y₀}ᶜ) ∧ ContDiffOn ℝ 2 W Ω ∧
      ContinuousOn W (closure Ω) ∧ W ξ = 0 ∧ (∀ x ∈ closure Ω, x ≠ ξ → 0 < W x) ∧
      (∀ x ∈ closure Ω, W x ≤ 2 * q * C₀ * r₀ ^ (-2 * q - 1) * ‖x - ξ‖) ∧
      (∀ δ ∈ Icc 0 r₀, ∀ x ∈ closure Ω, δ ≤ ‖x - ξ‖ →
        (q * C₀ / 2) * (2 / 3) ^ (q + 1) * (r₀ ^ 2) ^ (-q - 1) * δ ^ 2 ≤ W x) ∧
      ∀ x ∈ Ω ∩ ball ξ (R / 2), nonDivergenceOp a b 0 W x ≤ -1 := by
  intro r₀ q y₀ C₀ W
  have hr₀_pos : 0 < r₀ := half_pos hR
  have hq_pos : 0 < q := exteriorSphereExponent_pos R lam T β
  have hC₀_pos : 0 < C₀ := by positivity
  have ht_pos : 0 < (1 / 2 : ℝ) := by norm_num
  have htR : (1 / 2 : ℝ) * R = r₀ := by dsimp only [r₀]; ring
  have hprops := rescaled_interpolated_radialPowerBarrier_props hR hq_pos ht_pos le_rfl hC₀_pos
    hξy hΩ
  dsimp only at hprops
  rw [htR] at hprops
  obtain ⟨hy₀_not, hW_smooth, hW_c2, hW_cont, hW_zero, hW_pos, hW_lip_raw⟩ := hprops
  have hW_quad : ∀ δ ∈ Icc 0 r₀, ∀ x ∈ closure Ω, δ ≤ ‖x - ξ‖ →
      (q * C₀ / 2) * (2 / 3) ^ (q + 1) * (r₀ ^ 2) ^ (-q - 1) * δ ^ 2 ≤ W x :=
    fun δ hδ x hx hδx ↦ by
      have hδ_sq : δ ^ 2 ≤ ‖x - ξ‖ ^ 2 := pow_le_pow_left₀ hδ.1 hδx 2
      have hcol := add_half_norm_sub_sq_le_norm_sub_interpolatedPole_sq ht_pos.le le_rfl hξy
        (hΩ x hx)
      rw [htR] at hcol
      have hsq_le : r₀ ^ 2 + (1 / 2) * δ ^ 2 ≤ ‖x - y₀‖ ^ 2 := by linarith
      have hlo := mul_le_mul_of_nonneg_left
        (mul_sq_le_radialPowerBarrier_of_add_half_sq_le hr₀_pos hq_pos hδ.1 hδ.2 hsq_le)
        hC₀_pos.le
      calc (q * C₀ / 2) * (2 / 3) ^ (q + 1) * (r₀ ^ 2) ^ (-q - 1) * δ ^ 2
          = C₀ * ((q / 2) * (2 / 3) ^ (q + 1) * (r₀ ^ 2) ^ (-q - 1) * δ ^ 2) := by ring
        _ ≤ W x := hlo
  have hW_op : ∀ x ∈ Ω ∩ ball ξ (R / 2), nonDivergenceOp a b 0 W x ≤ -1 := fun x hx ↦ by
    have hW_eq : W = C₀ • radialPowerBarrier r₀ q y₀ := rfl
    have hratio : r₀ / R = 1 / 2 := by dsimp only [r₀]; field_simp [hR.ne']
    have hy₀_eq : y₀ = interpolatedPole ξ y (r₀ / R) := by rw [hratio]
    rw [hW_eq, nonDivergenceOp_smul, hy₀_eq]
    have hop := nonDivergenceOp_radialPowerBarrier_interpolatedPole_le hR hξy hΩ hlam ha
      ⟨hr₀_pos, le_rfl⟩ hx
    have hmul := mul_le_mul_of_nonneg_left hop hC₀_pos.le
    have hcancel : C₀ * (-2 * q * lam * (4 * r₀ ^ 2) ^ (-q - 1)) = -1 := by
      have hbase_pos : 0 < 4 * r₀ ^ 2 := by positivity
      have hdenom_ne : 2 * q * lam ≠ 0 := by positivity
      have hrpow_cancel : (4 * r₀ ^ 2) ^ (q + 1) * (4 * r₀ ^ 2) ^ (-q - 1) = 1 := by
        rw [← Real.rpow_add hbase_pos, show q + 1 + (-q - 1) = 0 by ring, Real.rpow_zero]
      calc C₀ * (-2 * q * lam * (4 * r₀ ^ 2) ^ (-q - 1))
          = -(((4 * r₀ ^ 2) ^ (q + 1) / (2 * q * lam)) * (2 * q * lam) *
              (4 * r₀ ^ 2) ^ (-q - 1)) := by dsimp only [C₀]; ring
        _ = -((4 * r₀ ^ 2) ^ (q + 1) * (4 * r₀ ^ 2) ^ (-q - 1)) := by
            rw [div_mul_cancel₀ _ hdenom_ne]
        _ = -1 := by rw [hrpow_cancel]
    exact hmul.trans_eq hcancel
  exact ⟨hy₀_not, hW_smooth, hW_c2, hW_cont, hW_zero, hW_pos,
    fun x hx ↦ (hW_lip_raw x hx).2, hW_quad, hW_op⟩

/-- Specialization of `strong_radialPowerBarrier` to operators satisfying
`TauCeti.PDE.UniformlyEllipticOn (Ω ∩ B_{R/2}(ξ)) a lam Lam` and bounded drift `‖b(x)‖ ≤ β`,
using the trace bound `(a x).trace ≤ n * Lam`. -/
theorem strong_radialPowerBarrier_of_uniformlyEllipticOn
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ξ y : EuclideanSpace ℝ (Fin n)} {R lam Lam β : ℝ}
    (hR : 0 < R) (hξy : ‖ξ - y‖ = R) (hΩ : ∀ x ∈ closure Ω, R ≤ ‖x - y‖)
    (ha : UniformlyEllipticOn (Ω ∩ ball ξ (R / 2)) a lam Lam)
    (hb : ∀ x ∈ Ω ∩ ball ξ (R / 2), ‖b x‖ ≤ β) :
    let r₀ := R / 2
    let q := exteriorSphereExponent R lam (n * Lam) β
    let y₀ := interpolatedPole ξ y (1 / 2)
    let C₀ := (4 * r₀ ^ 2) ^ (q + 1) / (2 * q * lam)
    let W := fun x ↦ C₀ * radialPowerBarrier r₀ q y₀ x
    y₀ ∉ closure Ω ∧ ContDiffOn ℝ ⊤ W ({y₀}ᶜ) ∧ ContDiffOn ℝ 2 W Ω ∧
      ContinuousOn W (closure Ω) ∧ W ξ = 0 ∧ (∀ x ∈ closure Ω, x ≠ ξ → 0 < W x) ∧
      (∀ x ∈ closure Ω, W x ≤ 2 * q * C₀ * r₀ ^ (-2 * q - 1) * ‖x - ξ‖) ∧
      (∀ δ ∈ Icc 0 r₀, ∀ x ∈ closure Ω, δ ≤ ‖x - ξ‖ →
        (q * C₀ / 2) * (2 / 3) ^ (q + 1) * (r₀ ^ 2) ^ (-q - 1) * δ ^ 2 ≤ W x) ∧
      ∀ x ∈ Ω ∩ ball ξ (R / 2), nonDivergenceOp a b 0 W x ≤ -1 :=
  strong_radialPowerBarrier hR hξy hΩ ha.pos fun x hx ↦
    ⟨ha.lower_bound hx, by simpa using ha.trace_le hx, hb x hx⟩

end ExteriorSphereBarriers

/-! ### Concrete planar (`ℝ²`) non-vacuity witnesses -/

section PlanarWitnesses

/-- Concrete sign-change witness on the nontrivial carrier `EuclideanSpace ℝ (Fin 2)` for
`radialPowerBarrier 1 1 (-e₂)`: the barrier vanishes at `0`, is strictly positive outside the
unit exterior ball at `e₂`, and is strictly negative inside the punctured exterior ball at
`-(1 / 2) • e₂`. -/
theorem radialPowerBarrier_planar_sign_change :
    let e₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let y : EuclideanSpace ℝ (Fin 2) := -e₂
    radialPowerBarrier 1 1 y 0 = 0 ∧ 0 < radialPowerBarrier 1 1 y e₂ ∧
      radialPowerBarrier 1 1 y (-(1 / 2 : ℝ) • e₂) < 0 := by
  intro e₂ y
  have he₂ : ‖e₂‖ = 1 := by simp [e₂]
  have h0 : ‖(0 : EuclideanSpace ℝ (Fin 2)) - y‖ = 1 := by simpa [y] using he₂
  have hout : 1 < ‖e₂ - y‖ := by
    have h2 : e₂ - y = (2 : ℝ) • e₂ := by dsimp only [y]; rw [sub_neg_eq_add, ← two_smul ℝ e₂]
    rw [h2, norm_smul, Real.norm_of_nonneg (by positivity), he₂, mul_one]; norm_num
  have hin_ne : -(1 / 2 : ℝ) • e₂ ≠ y := fun h ↦ by
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h
    simp [e₂, y] at h1
  have hin_lt : ‖-(1 / 2 : ℝ) • e₂ - y‖ < 1 := by
    have hhalf : -(1 / 2 : ℝ) • e₂ - y = (1 / 2 : ℝ) • e₂ := by
      ext i
      simp only [y, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hhalf, norm_smul, Real.norm_of_nonneg (by positivity), he₂, mul_one]; norm_num
  exact ⟨radialPowerBarrier_eq_zero_of_norm_sub_eq 1 h0,
    radialPowerBarrier_pos_of_lt_norm_sub zero_lt_one zero_lt_one hout,
    radialPowerBarrier_neg_of_norm_sub_lt zero_lt_one hin_ne hin_lt⟩

/-- Concrete strong barrier instantiation on the planar open upper half-plane
`Ω = {x ∈ ℝ² | 0 < x₁}` at `0 ∈ frontier Ω` for the Euclidean Laplacian
`nonDivergenceOp (fun _ ↦ 1) 0 0`, exhibiting an active interior point
`x_* = (0, 1 / 4) ∈ Ω ∩ B_{1/2}(0)` where `0 < W x_*` and `ℒ_{1,0,0} W x_* ≤ -1`. -/
theorem exists_strong_radialPowerBarrier_upperHalfPlane_fin_two :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < x 1}
    let xStar : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 / 4 : ℝ)
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ frontier Ω ∧ xStar ∈ Ω ∩ ball 0 (1 / 2) ∧
      ∃ W : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContDiffOn ℝ 2 W Ω ∧ ContinuousOn W (closure Ω) ∧ W 0 = 0 ∧
        (∀ x ∈ closure Ω, x ≠ 0 → 0 < W x) ∧ 0 < W xStar ∧
        ∀ x ∈ Ω ∩ ball 0 (1 / 2), nonDivergenceOp (fun _ ↦ 1) 0 0 W x ≤ -1 := by
  intro Ω xStar
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)
  have hΩ_conv : Convex ℝ Ω := by
    intro x hx y hy a b ha hb hab
    simp only [Ω, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp only [zero_add] at hab; subst hab; simpa using hy
    · linarith [mul_nonneg hb hy.le, mul_pos ha_pos hx]
  have h0_not_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∉ Ω := by simp [Ω]
  have h0_cl : (0 : EuclideanSpace ℝ (Fin 2)) ∈ closure Ω := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ := min (ε / 2) 1
    have hδ_pos : 0 < δ := lt_min (half_pos hε) zero_lt_one
    refine ⟨EuclideanSpace.single 1 δ, by simp [Ω, hδ_pos], ?_⟩
    rw [dist_zero_left, PiLp.norm_single, Real.norm_of_nonneg hδ_pos.le]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  have h0_front : (0 : EuclideanSpace ℝ (Fin 2)) ∈ frontier Ω := by
    rw [frontier, hΩ_open.interior_eq]; exact ⟨h0_cl, h0_not_mem⟩
  have hxStar_mem : xStar ∈ Ω ∩ ball 0 (1 / 2) := by
    refine ⟨by simp [Ω, xStar], ?_⟩
    rw [mem_ball, dist_zero_right]; simp only [xStar, PiLp.norm_single]; norm_num
  obtain ⟨y, h0y, hyΩ⟩ :=
    exists_exterior_sphere_of_convex_isOpen hΩ_conv hΩ_open h0_front zero_le_one
  have hyΩ_norm : ∀ x ∈ closure Ω, 1 ≤ ‖x - y‖ := fun x hx ↦ by
    have hsq : 1 ^ 2 ≤ ‖x - y‖ ^ 2 := by nlinarith [hyΩ x hx, sq_nonneg ‖x - 0‖]
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq
  have ha_ell : UniformlyEllipticOn (Ω ∩ ball 0 (1 / 2))
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 1 :=
    uniformlyEllipticOn_const_one (Ω ∩ ball 0 (1 / 2)) zero_lt_one le_rfl le_rfl
  have hb_zero : ∀ x ∈ Ω ∩ ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2),
      ‖(0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x‖ ≤ 0 := fun _ _ ↦ by simp
  obtain ⟨_, _, hW_c2, hW_cont, hW_0, hW_pos, _, _, hW_op⟩ :=
    strong_radialPowerBarrier_of_uniformlyEllipticOn zero_lt_one h0y hyΩ_norm ha_ell hb_zero
  have hxStar_ne : xStar ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h; simp [xStar] at h1
  exact ⟨h0_front, hxStar_mem, _, hW_c2, hW_cont, hW_0, hW_pos,
    hW_pos xStar (subset_closure hxStar_mem.1) hxStar_ne, hW_op⟩

end PlanarWitnesses

end PDE

end TauCeti
