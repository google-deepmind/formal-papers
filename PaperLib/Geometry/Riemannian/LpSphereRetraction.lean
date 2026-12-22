/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Geometry and Normalization Retraction of the `ℓ_p`-Norm Unit Sphere

For `n ≥ 1` and real exponent `p ∈ (1, ∞)`, the `ℓ_p`-norm unit sphere
`S_p^{n-1} = {x ∈ ℝ^n | ‖x‖_p = 1}` is the level set `φ_p⁻¹({1})` of the potential
`φ_p(x) = ∑ i, |x_i|^p`. We develop the differentiable structure of `φ_p`, Euler's identity,
the tangent subspace `T_x S_p^{n-1} = {v | ⟪∇φ_p(x), v⟫ = 0}`, the second-order Hessian and
tangent-bundle defining map for `p ≥ 2`, the normalization retraction `R_x(v) = (x + v) / ‖x + v‖_p`
with its explicit open-hemisphere inverse `R_x⁻¹(y) = p y / ⟪∇φ_p(x), y⟫ - x`, and the
differentiated-retraction vector transport with its `p = 2` Euclidean orthogonal-projection
specialization.

## Main declarations

- `RiemannianGeometry.lpPotential`, `RiemannianGeometry.lpNorm`,
  `RiemannianGeometry.lpUnitSphere`, `RiemannianGeometry.hadamardProd`,
  `RiemannianGeometry.lpPotentialGrad`: `ℓ_p` potential, `ℓ_p` norm, unit sphere `S_p^{n-1}`,
  Hadamard product, and potential gradient `∇φ_p`.
- `RiemannianGeometry.hasFDerivAt_lpPotential`, `RiemannianGeometry.inner_lpPotentialGrad_self`,
  `RiemannianGeometry.lpTangentSubspace`, `RiemannianGeometry.mem_lpTangentSubspace_iff`:
  first derivative of `φ_p`, Euler's identity `⟪∇φ_p(x), x⟫ = p φ_p(x)`, and tangent subspace.
- `RiemannianGeometry.lpPotentialHess`, `RiemannianGeometry.hasFDerivAt_lpPotentialGrad`,
  `RiemannianGeometry.lpTangentBundleDefiningMap`,
  `RiemannianGeometry.hasFDerivAt_lpTangentBundleDefiningMap`: second-order Hessian and
  tangent-bundle defining map `ψ_p(x, v) = (φ_p(x), ⟪∇φ_p(x), v⟫)` for `p ≥ 2`.
- `RiemannianGeometry.lpNormalizationRetraction`, `RiemannianGeometry.lpOpenHemisphere`,
  `RiemannianGeometry.lpNormalizationRetractionInv`,
  `RiemannianGeometry.one_le_lpNorm_add_of_mem_lpTangentSubspace`,
  `RiemannianGeometry.lpNormalizationRetraction_mem_lpOpenHemisphere`,
  `RiemannianGeometry.lpNormalizationRetraction_zero`,
  `RiemannianGeometry.hasDerivAt_lpNormalizationRetraction_line_zero`,
  `RiemannianGeometry.lpNormalizationRetractionInv_lpNormalizationRetraction`,
  `RiemannianGeometry.lpNormalizationRetraction_lpNormalizationRetractionInv`:
  normalization retraction, local rigidity, and explicit open-hemisphere inverse.
- `RiemannianGeometry.lpNormGrad`, `RiemannianGeometry.lpDiffNormalizationTransport`,
  `RiemannianGeometry.lpDiffNormalizationTransport_two`: differentiated normalization transport
  and its `p = 2` reduction.

## References

* Estefanía Loayza-Romero, Benedikt Sibum, Kathrin Welker, *Retraction based regression methods
  on Riemannian manifolds*, arXiv:2606.02116 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Function Metric Module Set
open scoped InnerProductSpace RealInnerProductSpace Topology

noncomputable section

namespace RiemannianGeometry

/-! ### 1. Scalar power helpers for `|t|^p` -/

section ScalarPower

/-- Derivative of `t ↦ |t|^p` for `1 < p`: equals `p * Real.sign t * |t|^(p - 1)` everywhere,
including at `t = 0`. -/
private theorem hasDerivAt_abs_rpow {p : ℝ} (hp : 1 < p) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ p) (p * Real.sign t * |t| ^ (p - 1)) t := by
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · have hsign : Real.sign t = -1 := Real.sign_of_neg hneg
    have h1 : HasDerivAt (fun s : ℝ ↦ (-s) ^ p) (p * (-t) ^ (p - 1) * (-1)) t := by
      simpa using (HasDerivAt.rpow_const (hasDerivAt_neg t) (Or.inl (neg_pos.mpr hneg).ne'))
    have hev : (fun s : ℝ ↦ |s| ^ p) =ᶠ[𝓝 t] fun s : ℝ ↦ (-s) ^ p :=
      Filter.Eventually.mono (Iio_mem_nhds hneg) fun s hs ↦ by dsimp only; rw [abs_of_neg hs]
    rw [hsign, abs_of_neg hneg]
    refine (h1.congr_of_eventuallyEq hev).congr_deriv ?_
    ring
  · have hp0 : p ≠ 0 := by linarith
    have hp1 : p - 1 ≠ 0 := by linarith
    simp only [Real.sign_zero, mul_zero, abs_zero, Real.zero_rpow hp1]
    rw [hasDerivAt_iff_tendsto_slope]
    have hslope : (slope (fun s : ℝ ↦ |s| ^ p) 0) =ᶠ[𝓝[≠] 0]
        fun s : ℝ ↦ Real.sign s * |s| ^ (p - 1) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs_ne : s ≠ 0 := hs
      rw [slope_def_field, abs_zero, Real.zero_rpow hp0, sub_zero, sub_zero]
      have habs_pos : 0 < |s| := abs_pos.mpr hs_ne
      rw [show p = 1 + (p - 1) by ring, Real.rpow_add habs_pos, Real.rpow_one]
      rcases lt_trichotomy s 0 with hsn | hsz | hsp
      · rw [Real.sign_of_neg hsn, abs_of_neg hsn]
        field_simp [hsn.ne]
        rw [add_sub_cancel_left]
      · exact absurd hsz hs_ne
      · rw [Real.sign_of_pos hsp, abs_of_pos hsp]
        field_simp [hsp.ne']
        rw [add_sub_cancel_left]
    rw [tendsto_congr' hslope]
    have hlim : Tendsto (fun s : ℝ ↦ |s| ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have hcont : ContinuousAt (fun s : ℝ ↦ |s| ^ (p - 1)) 0 :=
        (continuous_abs.rpow_const (fun _ ↦ Or.inr (by linarith))).continuousAt
      simpa [abs_zero, Real.zero_rpow hp1] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm (f := fun s : ℝ ↦ Real.sign s * |s| ^ (p - 1))
      (a := fun s : ℝ ↦ |s| ^ (p - 1)) ?_ hlim
    intro s
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg s) _)]
    rcases lt_trichotomy s 0 with hsn | rfl | hsp
    · simp [Real.sign_of_neg hsn]
    · simp only [Real.sign_zero, abs_zero, zero_mul]; positivity
    · simp [Real.sign_of_pos hsp]
  · have hsign : Real.sign t = 1 := Real.sign_of_pos hpos
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ p) (p * t ^ (p - 1) * 1) t := by
      simpa using (HasDerivAt.rpow_const (hasDerivAt_id t) (Or.inl hpos.ne'))
    have hev : (fun s : ℝ ↦ |s| ^ p) =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ p :=
      Filter.Eventually.mono (Ioi_mem_nhds hpos) fun s hs ↦ by dsimp only; rw [abs_of_pos hs]
    rw [hsign, abs_of_pos hpos]
    refine (h1.congr_of_eventuallyEq hev).congr_deriv ?_
    ring

/-- Second derivative `t ↦ p * Real.sign t * |t|^(p - 1)` for `2 ≤ p`: differentiable everywhere
with derivative `p * (p - 1) * |t|^(p - 2)`. -/
private theorem hasDerivAt_sign_mul_abs_rpow {p : ℝ} (hp : 2 ≤ p) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ p * Real.sign s * |s| ^ (p - 1))
      (p * (p - 1) * |t| ^ (p - 2)) t := by
  rcases eq_or_lt_of_le hp with rfl | hp2
  · have hfn : (fun s : ℝ ↦ (2 : ℝ) * Real.sign s * |s| ^ ((2 : ℝ) - 1)) = fun s : ℝ ↦ 2 * s := by
      ext s
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      rcases lt_trichotomy s 0 with hsn | rfl | hsp
      · rw [Real.sign_of_neg hsn, abs_of_neg hsn]; ring
      · simp
      · rw [Real.sign_of_pos hsp, abs_of_pos hsp]; ring
    rw [hfn, show (2 : ℝ) - 2 = 0 by norm_num, Real.rpow_zero]
    exact ((hasDerivAt_id t).const_mul (2 : ℝ)).congr_deriv (by norm_num)
  · have hp1 : 1 < p - 1 := by linarith
    have hp2_ne : p - 2 ≠ 0 := by linarith
    rcases lt_trichotomy t 0 with hneg | rfl | hpos
    · let h1 := ((HasDerivAt.rpow_const (p := p - 1) (hasDerivAt_neg t)
        (Or.inl (neg_pos.mpr hneg).ne')).const_mul (-p))
      have hev : (fun s : ℝ ↦ p * Real.sign s * |s| ^ (p - 1)) =ᶠ[𝓝 t]
          fun s : ℝ ↦ -p * (-s) ^ (p - 1) :=
        Filter.Eventually.mono (Iio_mem_nhds hneg) fun s hs ↦ by
          dsimp only; rw [Real.sign_of_neg hs, abs_of_neg hs]; ring
      rw [abs_of_neg hneg]
      refine (h1.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [show p - 1 - 1 = p - 2 by ring]
      ring
    · simp only [abs_zero, Real.zero_rpow hp2_ne, mul_zero]
      rw [hasDerivAt_iff_tendsto_slope]
      have hslope : (slope (fun s : ℝ ↦ p * Real.sign s * |s| ^ (p - 1)) 0) =ᶠ[𝓝[≠] 0]
          fun s : ℝ ↦ p * |s| ^ (p - 2) := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hs_ne : s ≠ 0 := hs
        rw [slope_def_field, Real.sign_zero, mul_zero, abs_zero,
          Real.zero_rpow (by linarith : p - 1 ≠ 0), zero_mul, sub_zero, sub_zero]
        have habs_pos : 0 < |s| := abs_pos.mpr hs_ne
        rw [show p - 1 = 1 + (p - 2) by ring, Real.rpow_add habs_pos, Real.rpow_one]
        rcases lt_trichotomy s 0 with hsn | hsz | hsp
        · rw [Real.sign_of_neg hsn, abs_of_neg hsn]
          field_simp [hsn.ne]
        · exact absurd hsz hs_ne
        · rw [Real.sign_of_pos hsp, abs_of_pos hsp]
          field_simp [hsp.ne']
      rw [tendsto_congr' hslope]
      have hcont : ContinuousAt (fun s : ℝ ↦ p * |s| ^ (p - 2)) 0 :=
        continuousAt_const.mul
          (continuous_abs.rpow_const (fun _ ↦ Or.inr (by linarith))).continuousAt
      simpa [abs_zero, Real.zero_rpow hp2_ne] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · let h1 := ((HasDerivAt.rpow_const (p := p - 1) (hasDerivAt_id t)
        (Or.inl hpos.ne')).const_mul p)
      have hev : (fun s : ℝ ↦ p * Real.sign s * |s| ^ (p - 1)) =ᶠ[𝓝 t]
          fun s : ℝ ↦ p * s ^ (p - 1) :=
        Filter.Eventually.mono (Ioi_mem_nhds hpos) fun s hs ↦ by
          dsimp only; rw [Real.sign_of_pos hs, abs_of_pos hs]; ring
      rw [abs_of_pos hpos]
      refine (h1.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [show p - 1 - 1 = p - 2 by ring]
      simp only [id_eq]
      ring

end ScalarPower

/-! ### 2. `ℓ_p` potential, norm, unit sphere, and derivatives -/

section LpSpherePotential

variable {n : ℕ}

/-- The `ℓ_p` potential `φ_p(x) = ∑ i, |x_i|^p` on `ℝ^n`. -/
def lpPotential (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, |x i| ^ p

/-- Unfolding identity for `lpPotential`. -/
theorem lpPotential_def (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lpPotential p x = ∑ i : Fin n, |x i| ^ p := by
  unfold lpPotential; rfl

/-- Nonnegativity of `lpPotential`. -/
theorem lpPotential_nonneg (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ lpPotential p x :=
  Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (x i)) p

/-- The `ℓ_p` norm `‖x‖_p = (∑ i, |x_i|^p)^(1 / p)` on `ℝ^n`. -/
def lpNorm (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (lpPotential p x) ^ (1 / p)

/-- Unfolding identity for `lpNorm`. -/
theorem lpNorm_def (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lpNorm p x = (lpPotential p x) ^ (1 / p) := by
  unfold lpNorm; rfl

/-- Nonnegativity of `lpNorm`. -/
theorem lpNorm_nonneg (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ lpNorm p x :=
  Real.rpow_nonneg (lpPotential_nonneg p x) (1 / p)

/-- For `p ≠ 0`, `‖x‖_p^p = φ_p(x)`. -/
theorem lpNorm_rpow_self {p : ℝ} (hp : p ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    (lpNorm p x) ^ p = lpPotential p x := by
  rw [lpNorm_def, ← Real.rpow_mul (lpPotential_nonneg p x), one_div_mul_cancel hp, Real.rpow_one]

/-- The `(n - 1)`-dimensional `ℓ_p`-norm unit sphere `S_p^{n-1} = {x ∈ ℝ^n | ‖x‖_p = 1}`. -/
def lpUnitSphere (n : ℕ) (p : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | lpNorm p x = 1}

@[simp]
theorem mem_lpUnitSphere_iff (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ lpUnitSphere n p ↔ lpNorm p x = 1 := Iff.rfl

/-- For `0 < p`, `x ∈ S_p^{n-1}` if and only if `φ_p(x) = 1`. -/
theorem mem_lpUnitSphere_iff_lpPotential {p : ℝ} (hp : 0 < p) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ lpUnitSphere n p ↔ lpPotential p x = 1 := by
  rw [mem_lpUnitSphere_iff, lpNorm_def]
  constructor
  · intro h
    calc lpPotential p x = (lpPotential p x ^ (1 / p)) ^ p :=
          (lpNorm_rpow_self hp.ne' x).symm
      _ = 1 ^ p := by rw [h]
      _ = 1 := Real.one_rpow p
  · intro h
    rw [h, Real.one_rpow]

/-- The Euclidean gradient `∇φ_p(x)_i = p * sgn(x_i) * |x_i|^(p - 1)` of `φ_p`. -/
def lpPotentialGrad (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ p * Real.sign (x i) * |x i| ^ (p - 1))

@[simp]
theorem lpPotentialGrad_apply (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    lpPotentialGrad p x i = p * Real.sign (x i) * |x i| ^ (p - 1) := by
  unfold lpPotentialGrad; rfl

/-- Fréchet derivative of `φ_p` for `1 < p`: `d(φ_p)_x(v) = ⟪∇φ_p(x), v⟫`. -/
theorem hasFDerivAt_lpPotential {p : ℝ} (hp : 1 < p) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (lpPotential p) (innerSL ℝ (lpPotentialGrad p x)) x := by
  have hcoord : ∀ i : Fin n, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ |y i| ^ p)
      ((p * Real.sign (x i) * |x i| ^ (p - 1)) •
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i)) x := fun i ↦ by
    refine ((hasDerivAt_abs_rpow hp (x i)).comp_hasFDerivAt x
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).hasFDerivAt).congr_fderiv ?_
    ext v
    simp [smul_eq_mul, mul_comm, mul_left_comm]
  have hsum := HasFDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) ↦ hcoord i
  convert hsum using 1
  · ext y; simp [lpPotential_def]
  · ext v
    simp [PiLp.inner_apply, lpPotentialGrad_apply, mul_comm, mul_left_comm]

/-- Euler's homogeneity identity: `⟪∇φ_p(x), x⟫ = p * φ_p(x)`. -/
theorem inner_lpPotentialGrad_self (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (lpPotentialGrad p x) x = p * lpPotential p x := by
  by_cases hp0 : p = 0
  · subst hp0
    simp [PiLp.inner_apply, lpPotentialGrad_apply]
  · simp only [PiLp.inner_apply, lpPotentialGrad_apply, lpPotential_def, RCLike.inner_apply,
      conj_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases lt_trichotomy (x i) 0 with hneg | hzero | hpos
    · rw [Real.sign_of_neg hneg, abs_of_neg hneg]
      conv_rhs =>
        rw [show p = 1 + (p - 1) by ring, Real.rpow_add (neg_pos.mpr hneg), Real.rpow_one]
      ring
    · rw [hzero]; simp [Real.zero_rpow hp0]
    · rw [Real.sign_of_pos hpos, abs_of_pos hpos]
      conv_rhs =>
        rw [show p = 1 + (p - 1) by ring, Real.rpow_add hpos, Real.rpow_one]
      ring

/-- On `S_p^{n-1}` with `0 < p`, `⟪∇φ_p(x), x⟫ = p`. -/
theorem inner_lpPotentialGrad_self_of_mem {p : ℝ} (hp : 0 < p) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ lpUnitSphere n p) :
    inner ℝ (lpPotentialGrad p x) x = p := by
  rw [inner_lpPotentialGrad_self, (mem_lpUnitSphere_iff_lpPotential hp x).mp hx, mul_one]

/-- The tangent subspace `T_x S_p^{n-1} = {v ∈ ℝ^n | ⟪∇φ_p(x), v⟫ = 0}` at `x ∈ S_p^{n-1}`. -/
def lpTangentSubspace (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  (ℝ ∙ lpPotentialGrad p x)ᗮ

@[simp]
theorem mem_lpTangentSubspace_iff (p : ℝ) (x v : EuclideanSpace ℝ (Fin n)) :
    v ∈ lpTangentSubspace p x ↔ inner ℝ (lpPotentialGrad p x) v = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right

/-- Diagonal Hessian operator `Hess φ_p(x)` for `2 ≤ p`:
`(Hess φ_p(x) v)_i = p * (p - 1) * |x_i|^(p - 2) * v_i`. -/
def lpPotentialHess (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) where
  toLinearMap :=
    { toFun := fun v ↦ WithLp.toLp 2 (fun i ↦ p * (p - 1) * |x i| ^ (p - 2) * v i)
      map_add' := fun u v ↦ by ext i; simp [mul_add]
      map_smul' := fun c v ↦ by ext i; simp; ring }
  cont := by
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.continuous.comp ?_
    refine continuous_pi fun i ↦ continuous_const.mul ?_
    exact (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i)

@[simp]
theorem lpPotentialHess_apply (p : ℝ) (x v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    lpPotentialHess p x v i = p * (p - 1) * |x i| ^ (p - 2) * v i := by
  unfold lpPotentialHess; rfl

/-- Fréchet derivative of `∇φ_p` for `2 ≤ p`: `d(∇φ_p)_x = Hess φ_p(x)`. -/
theorem hasFDerivAt_lpPotentialGrad {p : ℝ} (hp : 2 ≤ p) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (lpPotentialGrad p) (lpPotentialHess p x) x := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp 2]
  intro i
  refine (((hasDerivAt_sign_mul_abs_rpow hp (x i)).comp_hasFDerivAt x
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).hasFDerivAt).hasFDerivWithinAt).congr_fderiv ?_
  ext v
  simp [lpPotentialHess_apply, smul_eq_mul]

/-- Defining map `ψ_p(x, v) = (φ_p(x), ⟪∇φ_p(x), v⟫)` cutting out `TS_p^{n-1} = ψ_p⁻¹({(1, 0)})`. -/
def lpTangentBundleDefiningMap (p : ℝ)
    (xv : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ × ℝ :=
  (lpPotential p xv.1, inner ℝ (lpPotentialGrad p xv.1) xv.2)

/-- Fréchet derivative of `ψ_p` at `(x, v)` for `2 ≤ p`:
`d(ψ_p)_{(x, v)}(δx, δv) = (⟪∇φ_p(x), δx⟫, ⟪Hess φ_p(x) v, δx⟫ + ⟪∇φ_p(x), δv⟫)`. -/
theorem hasFDerivAt_lpTangentBundleDefiningMap {p : ℝ} (hp : 2 ≤ p)
    (xv : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (lpTangentBundleDefiningMap p)
      (((innerSL ℝ (lpPotentialGrad p xv.1)).comp (ContinuousLinearMap.fst ℝ _ _)).prod
        (((innerSL ℝ (lpPotentialHess p xv.1 xv.2)).comp (ContinuousLinearMap.fst ℝ _ _)) +
          ((innerSL ℝ (lpPotentialGrad p xv.1)).comp (ContinuousLinearMap.snd ℝ _ _)))) xv := by
  have h1 : HasFDerivAt (fun p' : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      lpPotential p p'.1)
      ((innerSL ℝ (lpPotentialGrad p xv.1)).comp (ContinuousLinearMap.fst ℝ _ _)) xv :=
    (hasFDerivAt_lpPotential (by linarith) xv.1).comp xv hasFDerivAt_fst
  have hgrad_fst : HasFDerivAt
      (fun p' : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ lpPotentialGrad p p'.1)
      ((lpPotentialHess p xv.1).comp (ContinuousLinearMap.fst ℝ _ _)) xv :=
    (hasFDerivAt_lpPotentialGrad hp xv.1).comp xv hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p' : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      inner ℝ (lpPotentialGrad p p'.1) p'.2)
      (((innerSL ℝ (lpPotentialHess p xv.1 xv.2)).comp (ContinuousLinearMap.fst ℝ _ _)) +
        ((innerSL ℝ (lpPotentialGrad p xv.1)).comp (ContinuousLinearMap.snd ℝ _ _))) xv := by
    refine (hgrad_fst.inner ℝ hasFDerivAt_snd).congr_fderiv ?_
    ext w
    · simp only [ContinuousLinearMap.coe_comp, ContinuousLinearMap.prod_apply,
        Function.comp_apply, fderivInnerCLM_apply, ContinuousLinearMap.inl_apply, add_apply,
        innerSL_apply_apply, PiLp.inner_apply, lpPotentialHess_apply, RCLike.inner_apply,
        conj_trivial]
      rw [add_comm]
      congr 1
      exact Finset.sum_congr (M := ℝ) rfl fun i _ ↦ by ring
    · simp [real_inner_comm]
  exact h1.prodMk h2

end LpSpherePotential

/-! ### 3. Normalization retraction and open-hemisphere inverse -/

section NormalizationRetraction

variable {n : ℕ}

/-- Normalization retraction `R_x(v) = (x + v) / ‖x + v‖_p` on `S_p^{n-1}`. -/
def lpNormalizationRetraction (p : ℝ) (x v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (1 / lpNorm p (x + v)) • (x + v)

/-- Unfolding identity for `lpNormalizationRetraction`. -/
theorem lpNormalizationRetraction_def (p : ℝ) (x v : EuclideanSpace ℝ (Fin n)) :
    lpNormalizationRetraction p x v = (1 / lpNorm p (x + v)) • (x + v) := by
  unfold lpNormalizationRetraction; rfl

/-- Open hemisphere `D_x = {y ∈ S_p^{n-1} | 0 < ⟪∇φ_p(x), y⟫}` around `x ∈ S_p^{n-1}`. -/
def lpOpenHemisphere (n : ℕ) (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {y ∈ lpUnitSphere n p | 0 < inner ℝ (lpPotentialGrad p x) y}

@[simp]
theorem mem_lpOpenHemisphere_iff (p : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    y ∈ lpOpenHemisphere n p x ↔ y ∈ lpUnitSphere n p ∧ 0 < inner ℝ (lpPotentialGrad p x) y :=
  Iff.rfl

/-- Explicit inverse `R_x⁻¹(y) = (p / ⟪∇φ_p(x), y⟫) • y - x` of the normalization retraction on
`D_x`. -/
def lpNormalizationRetractionInv (p : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (p / inner ℝ (lpPotentialGrad p x) y) • y - x

/-- Unfolding identity for `lpNormalizationRetractionInv`. -/
theorem lpNormalizationRetractionInv_def (p : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    lpNormalizationRetractionInv p x y = (p / inner ℝ (lpPotentialGrad p x) y) • y - x := by
  unfold lpNormalizationRetractionInv; rfl

/-- For `x ∈ S_p^{n-1}` and `v ∈ T_x S_p^{n-1}` with `1 < p`, Hölder's inequality yields
`1 ≤ ‖x + v‖_p` (so `x + v ≠ 0`). -/
theorem one_le_lpNorm_add_of_mem_lpTangentSubspace {p : ℝ} (hp : 1 < p)
    {x v : EuclideanSpace ℝ (Fin n)} (hx : x ∈ lpUnitSphere n p) (hv : v ∈ lpTangentSubspace p x) :
    1 ≤ lpNorm p (x + v) := by
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  set q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩
    dsimp only [q]
    field_simp [hp1_pos.ne']
    ring
  have hpair : inner ℝ (lpPotentialGrad p x) (x + v) = p := by
    rw [inner_add_right, inner_lpPotentialGrad_self_of_mem hp_pos hx,
      (mem_lpTangentSubspace_iff p x v).mp hv, add_zero]
  let a : Fin n → ℝ := fun i ↦ |x i| ^ (p - 1)
  let b : Fin n → ℝ := fun i ↦ |x i + v i|
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ) (f := a) (g := b) hpq.symm
    (fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (fun i _ ↦ abs_nonneg _)
  have ha_sum : (∑ i : Fin n, (a i) ^ q) = 1 := by
    have h1 : ∀ i : Fin n, (a i) ^ q = |x i| ^ p := fun i ↦ by
      dsimp only [a, q]
      rw [← Real.rpow_mul (abs_nonneg _)]
      congr 1
      field_simp [hp1_pos.ne']
    simp_rw [h1]
    exact (mem_lpUnitSphere_iff_lpPotential hp_pos x).mp hx
  have hb_sum : (∑ i : Fin n, (b i) ^ p) = lpPotential p (x + v) := by
    simp [b, lpPotential_def]
  have hp_le : p ≤ p * lpNorm p (x + v) := by
    calc p = inner ℝ (lpPotentialGrad p x) (x + v) := hpair.symm
      _ = ∑ i : Fin n, p * Real.sign (x i) * |x i| ^ (p - 1) * (x i + v i) := by
          simp [PiLp.inner_apply, lpPotentialGrad_apply, mul_assoc, mul_left_comm, mul_comm]
      _ ≤ ∑ i : Fin n, p * (a i * b i) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hle : Real.sign (x i) * |x i| ^ (p - 1) * (x i + v i) ≤
              |x i| ^ (p - 1) * |x i + v i| := by
            rcases lt_trichotomy (x i) 0 with hsn | hsz | hsp
            · rw [Real.sign_of_neg hsn]
              nlinarith [Real.rpow_nonneg (abs_nonneg (x i)) (p - 1), neg_abs_le (x i + v i)]
            · rw [hsz]; simp only [Real.sign_zero, abs_zero, zero_mul, zero_add]; positivity
            · rw [Real.sign_of_pos hsp]
              nlinarith [Real.rpow_nonneg (abs_nonneg (x i)) (p - 1), le_abs_self (x i + v i)]
          dsimp only [a, b]
          nlinarith
      _ = p * ∑ i : Fin n, a i * b i := by rw [Finset.mul_sum]
      _ ≤ p * ((∑ i : Fin n, (a i) ^ q) ^ (1 / q) *
            (∑ i : Fin n, (b i) ^ p) ^ (1 / p)) := by
          gcongr
      _ = p * lpNorm p (x + v) := by
          rw [ha_sum, Real.one_rpow, one_mul, hb_sum, lpNorm_def]
  nlinarith

/-- Positive scalar scaling preserves `lpNorm` for `0 < p` and `0 < c`. -/
theorem lpNorm_smul_of_pos {p c : ℝ} (hp : 0 < p) (hc : 0 < c)
    (z : EuclideanSpace ℝ (Fin n)) :
    lpNorm p (c • z) = c * lpNorm p z := by
  have hpot : lpPotential p (c • z) = c ^ p * lpPotential p z := by
    simp only [lpPotential_def, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc,
      Real.mul_rpow hc.le (abs_nonneg _), Finset.mul_sum]
  rw [lpNorm_def, hpot, Real.mul_rpow (Real.rpow_nonneg hc.le p) (lpPotential_nonneg p z),
    ← Real.rpow_mul hc.le, mul_one_div_cancel hp.ne', Real.rpow_one, lpNorm_def]

/-- For `x ∈ S_p^{n-1}` and `v ∈ T_x S_p^{n-1}` (`1 < p`), `R_x(v)` lies in the open hemisphere
`D_x ⊆ S_p^{n-1}`. -/
theorem lpNormalizationRetraction_mem_lpOpenHemisphere {p : ℝ} (hp : 1 < p)
    {x v : EuclideanSpace ℝ (Fin n)} (hx : x ∈ lpUnitSphere n p) (hv : v ∈ lpTangentSubspace p x) :
    lpNormalizationRetraction p x v ∈ lpOpenHemisphere n p x := by
  have hp_pos : 0 < p := by linarith
  have hnorm_ge : 1 ≤ lpNorm p (x + v) := one_le_lpNorm_add_of_mem_lpTangentSubspace hp hx hv
  have hnorm_pos : 0 < lpNorm p (x + v) := by linarith
  rw [mem_lpOpenHemisphere_iff, mem_lpUnitSphere_iff, lpNormalizationRetraction_def]
  refine ⟨?_, ?_⟩
  · rw [lpNorm_smul_of_pos hp_pos (one_div_pos.mpr hnorm_pos), one_div_mul_cancel hnorm_pos.ne']
  · rw [inner_smul_right, inner_add_right, inner_lpPotentialGrad_self_of_mem hp_pos hx,
      (mem_lpTangentSubspace_iff p x v).mp hv, add_zero]
    exact mul_pos (one_div_pos.mpr hnorm_pos) hp_pos

/-- Centering property: `R_x(0) = x` for every `x ∈ S_p^{n-1}`. -/
@[simp]
theorem lpNormalizationRetraction_zero (p : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ lpUnitSphere n p) :
    lpNormalizationRetraction p x 0 = x := by
  rw [lpNormalizationRetraction_def, add_zero, (mem_lpUnitSphere_iff p x).mp hx, div_one, one_smul]

/-- Local rigidity: for `x ∈ S_p^{n-1}` and `v ∈ T_x S_p^{n-1}` (`1 < p`),
`d/dt|_{t=0} R_x(t • v) = v`. -/
theorem hasDerivAt_lpNormalizationRetraction_line_zero {p : ℝ} (hp : 1 < p)
    {x v : EuclideanSpace ℝ (Fin n)} (hx : x ∈ lpUnitSphere n p) (hv : v ∈ lpTangentSubspace p x) :
    HasDerivAt (fun t : ℝ ↦ lpNormalizationRetraction p x (t • v)) v 0 := by
  have hp_pos : 0 < p := by linarith
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hpot_deriv : HasDerivAt (fun t : ℝ ↦ lpPotential p (x + t • v)) 0 0 := by
    have hcomp := HasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (by simpa using hasFDerivAt_lpPotential hp x) hline
    simpa [Function.comp_def, (mem_lpTangentSubspace_iff p x v).mp hv] using hcomp
  have hpot0 : lpPotential p (x + (0 : ℝ) • v) = 1 := by
    simpa using (mem_lpUnitSphere_iff_lpPotential hp_pos x).mp hx
  have hnorm_deriv : HasDerivAt (fun t : ℝ ↦ lpNorm p (x + t • v)) 0 0 := by
    let hrpow := HasDerivAt.rpow_const (p := 1 / p) hpot_deriv
      (Or.inl (by rw [hpot0]; norm_num))
    convert hrpow using 1
    · ext t; simp [lpNorm_def]
    · simp
  have hnorm0 : lpNorm p (x + (0 : ℝ) • v) = 1 := by
    simpa using (mem_lpUnitSphere_iff p x).mp hx
  have hinv_deriv : HasDerivAt (fun t : ℝ ↦ 1 / lpNorm p (x + t • v)) 0 0 := by
    let h := hnorm_deriv.inv (by rw [hnorm0]; norm_num)
    convert h using 1
    · ext t; simp [one_div]
    · simp
  convert hinv_deriv.smul hline using 1
  · ext t; simp [lpNormalizationRetraction_def]
  · simp [(mem_lpUnitSphere_iff p x).mp hx]

/-- Left inverse property: `R_x⁻¹(R_x(v)) = v` for `x ∈ S_p^{n-1}` and `v ∈ T_x S_p^{n-1}`. -/
theorem lpNormalizationRetractionInv_lpNormalizationRetraction {p : ℝ} (hp : 1 < p)
    {x v : EuclideanSpace ℝ (Fin n)} (hx : x ∈ lpUnitSphere n p) (hv : v ∈ lpTangentSubspace p x) :
    lpNormalizationRetractionInv p x (lpNormalizationRetraction p x v) = v := by
  have hp_pos : 0 < p := by linarith
  have hnorm_ge : 1 ≤ lpNorm p (x + v) := one_le_lpNorm_add_of_mem_lpTangentSubspace hp hx hv
  have hnorm_pos : 0 < lpNorm p (x + v) := by linarith
  rw [lpNormalizationRetractionInv_def, lpNormalizationRetraction_def, inner_smul_right,
    inner_add_right, inner_lpPotentialGrad_self_of_mem hp_pos hx,
    (mem_lpTangentSubspace_iff p x v).mp hv, add_zero]
  have hscalar : p / (1 / lpNorm p (x + v) * p) * (1 / lpNorm p (x + v)) = 1 := by
    field_simp [hp_pos.ne', hnorm_pos.ne']
  rw [smul_smul, hscalar, one_smul, add_sub_cancel_left]

/-- Right inverse property: for `y ∈ D_x`, `R_x⁻¹(y) ∈ T_x S_p^{n-1}` and `R_x(R_x⁻¹(y)) = y`. -/
theorem lpNormalizationRetraction_lpNormalizationRetractionInv {p : ℝ} (hp : 0 < p)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ lpUnitSphere n p)
    (hy : y ∈ lpOpenHemisphere n p x) :
    lpNormalizationRetractionInv p x y ∈ lpTangentSubspace p x ∧
      lpNormalizationRetraction p x (lpNormalizationRetractionInv p x y) = y := by
  rw [mem_lpOpenHemisphere_iff] at hy
  have hinner_pos : 0 < inner ℝ (lpPotentialGrad p x) y := hy.2
  have htan : lpNormalizationRetractionInv p x y ∈ lpTangentSubspace p x := by
    rw [mem_lpTangentSubspace_iff, lpNormalizationRetractionInv_def, inner_sub_right,
      inner_smul_right, inner_lpPotentialGrad_self_of_mem hp hx]
    field_simp [hinner_pos.ne']
    ring
  refine ⟨htan, ?_⟩
  rw [lpNormalizationRetraction_def, lpNormalizationRetractionInv_def, add_sub_cancel]
  have hc_pos : 0 < p / inner ℝ (lpPotentialGrad p x) y := div_pos hp hinner_pos
  rw [lpNorm_smul_of_pos hp hc_pos y, (mem_lpUnitSphere_iff p y).mp hy.1, mul_one, smul_smul]
  have h1 : 1 / (p / inner ℝ (lpPotentialGrad p x) y) * (p / inner ℝ (lpPotentialGrad p x) y) = 1 :=
    one_div_mul_cancel hc_pos.ne'
  rw [h1, one_smul]

/-- `R_x⁻¹(x) = 0` for every `x ∈ S_p^{n-1}` (`0 < p`). -/
@[simp]
theorem lpNormalizationRetractionInv_self {p : ℝ} (hp : 0 < p)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ lpUnitSphere n p) :
    lpNormalizationRetractionInv p x x = 0 := by
  rw [lpNormalizationRetractionInv_def, inner_lpPotentialGrad_self_of_mem hp hx,
    div_self hp.ne', one_smul, sub_self]

end NormalizationRetraction

/-! ### 4. Differentiated normalization vector transport -/

section DifferentiatedTransport

variable {n : ℕ}

/-- Gradient `∇‖·‖_p(z) = ‖z‖_p^(1 - p) • (sgn(z) ⊙ |z|^(p - 1))` for `z ≠ 0`. -/
def lpNormGrad (p : ℝ) (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (lpNorm p z) ^ (1 - p) • WithLp.toLp 2 (fun i ↦ Real.sign (z i) * |z i| ^ (p - 1))

/-- Unfolding identity for `lpNormGrad`. -/
theorem lpNormGrad_def (p : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    lpNormGrad p z =
      (lpNorm p z) ^ (1 - p) • WithLp.toLp 2 (fun i ↦ Real.sign (z i) * |z i| ^ (p - 1)) := by
  unfold lpNormGrad; rfl

/-- Scaling relation between `∇φ_p(z)` and `∇‖·‖_p(z)`:
`lpPotentialGrad p z = (p * (lpNorm p z) ^ (p - 1)) • lpNormGrad p z` whenever `0 < lpNorm p z`. -/
theorem lpPotentialGrad_eq_smul_lpNormGrad (p : ℝ)
    {z : EuclideanSpace ℝ (Fin n)} (hz : 0 < lpNorm p z) :
    lpPotentialGrad p z = (p * (lpNorm p z) ^ (p - 1)) • lpNormGrad p z := by
  ext i
  simp only [lpPotentialGrad_apply, lpNormGrad_def, PiLp.smul_apply, smul_eq_mul]
  have hpow : (lpNorm p z) ^ (p - 1) * (lpNorm p z) ^ (1 - p) = 1 := by
    rw [← Real.rpow_add hz]
    norm_num
  calc p * Real.sign (z i) * |z i| ^ (p - 1)
      = 1 * (p * Real.sign (z i) * |z i| ^ (p - 1)) := (one_mul _).symm
    _ = ((lpNorm p z) ^ (p - 1) * (lpNorm p z) ^ (1 - p)) *
          (p * Real.sign (z i) * |z i| ^ (p - 1)) := by rw [hpow]
    _ = p * (lpNorm p z) ^ (p - 1) * ((lpNorm p z) ^ (1 - p) *
          (Real.sign (z i) * |z i| ^ (p - 1))) := by ring

/-- Homogeneity of `∇φ_p` under positive scalar multiplication:
`∇φ_p(c • z) = c ^ (p - 1) • ∇φ_p(z)` for `0 < c`. -/
theorem lpPotentialGrad_smul_of_pos (p : ℝ) {c : ℝ} (hc : 0 < c)
    (z : EuclideanSpace ℝ (Fin n)) :
    lpPotentialGrad p (c • z) = c ^ (p - 1) • lpPotentialGrad p z := by
  ext i
  simp only [lpPotentialGrad_apply, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc,
    Real.mul_rpow hc.le (abs_nonneg _)]
  rcases lt_trichotomy (z.ofLp i) 0 with hlt | hzero | hgt
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hc hlt), Real.sign_of_neg hlt]
    ring
  · rw [hzero]
    simp
  · rw [Real.sign_of_pos (mul_pos hc hgt), Real.sign_of_pos hgt]
    ring

/-- Positivity of `lpPotential p z` at any nonzero point `z ≠ 0`. -/
theorem lpPotential_pos_of_ne_zero (p : ℝ)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) :
    0 < lpPotential p z := by
  have hex : ∃ i : Fin n, z i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hz
    ext i
    exact hall i
  obtain ⟨i₀, hi₀⟩ := hex
  have hterm : 0 < |z i₀| ^ p := Real.rpow_pos_of_pos (abs_pos.mpr hi₀) p
  calc 0 < |z i₀| ^ p := hterm
    _ ≤ ∑ i : Fin n, |z i| ^ p :=
        Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg (abs_nonneg (z i)) p) (Finset.mem_univ i₀)
    _ = lpPotential p z := (lpPotential_def p z).symm

/-- Fréchet derivative of the `ℓ_p` norm `‖·‖_p` at any nonzero point `z ≠ 0` (`1 < p`):
`d(‖·‖_p)_z(v) = ⟪∇‖·‖_p(z), v⟫`. -/
theorem hasFDerivAt_lpNorm {p : ℝ} (hp : 1 < p)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) :
    HasFDerivAt (lpNorm p) (innerSL ℝ (lpNormGrad p z)) z := by
  have hp_pos : 0 < p := by linarith
  have hpot_pos : 0 < lpPotential p z := lpPotential_pos_of_ne_zero p hz
  have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ (1 / p))
      ((1 / p) * (lpPotential p z) ^ (1 / p - 1)) (lpPotential p z) := by
    simpa using HasDerivAt.rpow_const (p := 1 / p) (hasDerivAt_id (lpPotential p z))
      (Or.inl hpot_pos.ne')
  have hcomp := hrpow.comp_hasFDerivAt z (hasFDerivAt_lpPotential hp z)
  have hfn : ((fun t : ℝ ↦ t ^ (1 / p)) ∘ lpPotential (n := n) p) = lpNorm (n := n) p := by
    ext y
    exact (lpNorm_def p y).symm
  rw [hfn] at hcomp
  refine hcomp.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
    PiLp.inner_apply, lpNormGrad_def, lpPotentialGrad_apply, RCLike.inner_apply, conj_trivial,
    PiLp.smul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpow : (lpPotential p z) ^ (1 / p - 1) = (lpNorm p z) ^ (1 - p) := by
    rw [lpNorm_def, ← Real.rpow_mul hpot_pos.le]
    congr 1
    field_simp [hp_pos.ne']
  rw [hpow]
  have hp_ne : p ≠ 0 := hp_pos.ne'
  calc (1 / p) * (lpNorm p z) ^ (1 - p) * (v i * (p * Real.sign (z i) * |z i| ^ (p - 1)))
      = ((1 / p) * p) * (v i * ((lpNorm p z) ^ (1 - p) * (Real.sign (z i) * |z i| ^ (p - 1)))) := by
          ring
    _ = v i * ((lpNorm p z) ^ (1 - p) * (Real.sign (z i) * |z i| ^ (p - 1))) := by
          rw [one_div_mul_cancel hp_ne, one_mul]

/-- Differentiated normalization vector transport:
`T_{x, η}(ξ) = (1 / ‖x + η‖_p) • (ξ - ⟪∇‖·‖_p(x + η), ξ⟫ • R_x(η))`. -/
def lpDiffNormalizationTransport (p : ℝ) (x η ξ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (1 / lpNorm p (x + η)) •
    (ξ - inner ℝ (lpNormGrad p (x + η)) ξ • lpNormalizationRetraction p x η)

/-- Unfolding identity for `lpDiffNormalizationTransport`. -/
theorem lpDiffNormalizationTransport_def (p : ℝ) (x η ξ : EuclideanSpace ℝ (Fin n)) :
    lpDiffNormalizationTransport p x η ξ =
      (1 / lpNorm p (x + η)) •
        (ξ - inner ℝ (lpNormGrad p (x + η)) ξ • lpNormalizationRetraction p x η) := by
  unfold lpDiffNormalizationTransport; rfl

/-- Bundled continuous linear map `ξ ↦ T_{x, η}(ξ)` for the differentiated normalization vector
transport. -/
def lpDiffNormalizationTransportCLM (p : ℝ) (x η : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (1 / lpNorm p (x + η)) •
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
      (innerSL ℝ (lpNormGrad p (x + η))).smulRight (lpNormalizationRetraction p x η))

@[simp]
theorem lpDiffNormalizationTransportCLM_apply (p : ℝ) (x η ξ : EuclideanSpace ℝ (Fin n)) :
    lpDiffNormalizationTransportCLM p x η ξ = lpDiffNormalizationTransport p x η ξ := by
  simp [lpDiffNormalizationTransportCLM, lpDiffNormalizationTransport_def]

/-- **Full Fréchet derivative of the normalization retraction** (`1 < p`):
for `x ∈ S_p^{n-1}` and `η ∈ T_x S_p^{n-1}`, `(dR_x)_η(ξ) = T_{x, η}(ξ)`. -/
theorem hasFDerivAt_lpNormalizationRetraction {p : ℝ} (hp : 1 < p)
    {x η : EuclideanSpace ℝ (Fin n)} (hx : x ∈ lpUnitSphere n p)
    (hη : η ∈ lpTangentSubspace p x) :
    HasFDerivAt (lpNormalizationRetraction p x)
      (lpDiffNormalizationTransportCLM p x η) η := by
  have hnorm_ge : 1 ≤ lpNorm p (x + η) :=
    one_le_lpNorm_add_of_mem_lpTangentSubspace hp hx hη
  have hnorm_pos : 0 < lpNorm p (x + η) := by linarith
  have hsum_ne : x + η ≠ 0 := by
    intro h0
    rw [h0, lpNorm_def, lpPotential_def] at hnorm_ge
    have hp_pos : 0 < p := by linarith
    have hpot0 : (∑ i : Fin n, |(0 : EuclideanSpace ℝ (Fin n)) i| ^ p) = 0 := by
      simp [Real.zero_rpow hp_pos.ne']
    rw [hpot0, Real.zero_rpow (one_div_pos.mpr hp_pos).ne'] at hnorm_ge
    linarith
  have hadd : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin n) ↦ x + v)
      (ContinuousLinearMap.id ℝ _) η :=
    (hasFDerivAt_id η).const_add x
  have hnorm : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin n) ↦ lpNorm p (x + v))
      (innerSL ℝ (lpNormGrad p (x + η))) η :=
    (hasFDerivAt_lpNorm hp hsum_ne).comp η hadd
  have hinv : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin n) ↦ 1 / lpNorm p (x + v))
      (-((lpNorm p (x + η) ^ 2)⁻¹) • innerSL ℝ (lpNormGrad p (x + η))) η := by
    have h1 := (hasDerivAt_inv hnorm_pos.ne').comp_hasFDerivAt η hnorm
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦
      one_div (lpNorm p (x + v)))).congr_fderiv ?_
    ext ξ
    simp [smul_eq_mul]
  have hsmul := hinv.smul hadd
  have hfn : (fun v ↦ (1 / lpNorm p (x + v)) • (x + v)) = lpNormalizationRetraction p x := by
    ext v
    simp [lpNormalizationRetraction_def]
  change HasFDerivAt (fun v ↦ (1 / lpNorm p (x + v)) • (x + v)) _ η at hsmul
  rw [hfn] at hsmul
  refine hsmul.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ξ ↦ ?_
  have hnorm_ne : lpNorm p (x + η) ≠ 0 := hnorm_pos.ne'
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    lpDiffNormalizationTransportCLM_apply, lpDiffNormalizationTransport_def,
    lpNormalizationRetraction_def]
  rw [smul_eq_mul, smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 2
  ring

/-- **Directional derivative of the normalization retraction**:
`d/dt|_{t=0} R_x(η + t • ξ) = (dR_x)_η(ξ) = T_{x, η}(ξ)`. -/
theorem hasDerivAt_lpNormalizationRetraction_line {p : ℝ} (hp : 1 < p)
    {x η : EuclideanSpace ℝ (Fin n)} (hx : x ∈ lpUnitSphere n p)
    (hη : η ∈ lpTangentSubspace p x) (ξ : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun t : ℝ ↦ lpNormalizationRetraction p x (η + t • ξ))
      (lpDiffNormalizationTransport p x η ξ) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ η + t • ξ) ξ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add η
  have hbase : HasFDerivAt (lpNormalizationRetraction p x)
      (lpDiffNormalizationTransportCLM p x η) (η + (0 : ℝ) • ξ) := by
    simpa using hasFDerivAt_lpNormalizationRetraction hp hx hη
  have hcomp := hbase.comp_hasDerivAt (0 : ℝ) hline
  simpa [Function.comp_def] using hcomp

/-- **Tangent-space preservation**: for `x ∈ S_p^{n-1}` and `η ∈ T_x S_p^{n-1}` (`1 < p`),
`T_{x, η}(ξ) ∈ T_{R_x(η)} S_p^{n-1}` for every `ξ ∈ ℝ^n`. -/
theorem lpDiffNormalizationTransport_mem_lpTangentSubspace {p : ℝ} (hp : 1 < p)
    {x η : EuclideanSpace ℝ (Fin n)} (hx : x ∈ lpUnitSphere n p)
    (hη : η ∈ lpTangentSubspace p x) (ξ : EuclideanSpace ℝ (Fin n)) :
    lpDiffNormalizationTransport p x η ξ ∈
      lpTangentSubspace p (lpNormalizationRetraction p x η) := by
  have hp_pos : 0 < p := by linarith
  have hnorm_ge : 1 ≤ lpNorm p (x + η) :=
    one_le_lpNorm_add_of_mem_lpTangentSubspace hp hx hη
  have hnorm_pos : 0 < lpNorm p (x + η) := by linarith
  have hy_sphere : lpNormalizationRetraction p x η ∈ lpUnitSphere n p :=
    ((mem_lpOpenHemisphere_iff p x _).mp
      (lpNormalizationRetraction_mem_lpOpenHemisphere hp hx hη)).1
  have hy_pair : inner ℝ (lpPotentialGrad p (lpNormalizationRetraction p x η))
      (lpNormalizationRetraction p x η) = p :=
    inner_lpPotentialGrad_self_of_mem hp_pos hy_sphere
  have hgrad_rel : lpPotentialGrad p (lpNormalizationRetraction p x η) =
      p • lpNormGrad p (x + η) := by
    rw [lpNormalizationRetraction_def,
      lpPotentialGrad_smul_of_pos p (one_div_pos.mpr hnorm_pos) (x + η),
      lpPotentialGrad_eq_smul_lpNormGrad p hnorm_pos, smul_smul]
    congr 1
    rw [one_div, Real.inv_rpow hnorm_pos.le]
    have hne : (lpNorm p (x + η)) ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hnorm_pos _).ne'
    field_simp [hne]
  rw [mem_lpTangentSubspace_iff, lpDiffNormalizationTransport_def, inner_smul_right,
    inner_sub_right, inner_smul_right, hy_pair, hgrad_rel, inner_smul_left]
  simp only [starRingEnd_apply, star_trivial]
  ring

/-- **Consistency at zero**: `T_{x, 0}(ξ) = ξ` for every `x ∈ S_p^{n-1}` and
`ξ ∈ T_x S_p^{n-1}` (`1 < p`). -/
@[simp]
theorem lpDiffNormalizationTransport_zero {p : ℝ} (hp : 1 < p)
    {x ξ : EuclideanSpace ℝ (Fin n)} (hx : x ∈ lpUnitSphere n p)
    (hξ : ξ ∈ lpTangentSubspace p x) :
    lpDiffNormalizationTransport p x 0 ξ = ξ := by
  have hp_pos : 0 < p := by linarith
  rw [lpDiffNormalizationTransport_def, add_zero, (mem_lpUnitSphere_iff p x).mp hx,
    div_one, one_smul]
  have hgrad0 : lpPotentialGrad p x = p • lpNormGrad p x := by
    have h1 := lpPotentialGrad_eq_smul_lpNormGrad p (z := x)
      (by rw [(mem_lpUnitSphere_iff p x).mp hx]; norm_num)
    rw [(mem_lpUnitSphere_iff p x).mp hx, Real.one_rpow, mul_one] at h1
    exact h1
  have hinner0 : inner ℝ (lpNormGrad p x) ξ = 0 := by
    have h0 := (mem_lpTangentSubspace_iff p x ξ).mp hξ
    rw [hgrad0, inner_smul_left] at h0
    simp only [starRingEnd_apply, star_trivial, mul_eq_zero, hp_pos.ne', false_or] at h0
    exact h0
  rw [hinner0, zero_smul, sub_zero]

/-- For `p = 2`, `lpNorm 2 z = ‖z‖`. -/
theorem lpNorm_two_eq_norm (z : EuclideanSpace ℝ (Fin n)) :
    lpNorm 2 z = ‖z‖ := by
  rw [lpNorm_def, lpPotential_def, EuclideanSpace.norm_eq z, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun (i : Fin n) _ ↦ ?_
  rw [Real.rpow_two, Real.norm_eq_abs, ← sq_abs]

/-- For `p = 2`, `lpNormGrad 2 z = (1 / ‖z‖) • z`. -/
theorem lpNormGrad_two (z : EuclideanSpace ℝ (Fin n)) :
    lpNormGrad 2 z = (1 / ‖z‖) • z := by
  ext i
  simp only [lpNormGrad, PiLp.smul_apply, smul_eq_mul, lpNorm_two_eq_norm]
  rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, one_div,
    show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  congr 1
  rcases lt_trichotomy (z i) 0 with hsn | hsz | hsp
  · rw [Real.sign_of_neg hsn, abs_of_neg hsn]; ring
  · rw [hsz]; simp
  · rw [Real.sign_of_pos hsp, abs_of_pos hsp]; ring

/-- For `p = 2`, the differentiated normalization vector transport reduces to
`(1 / ‖x + η‖) • (ξ - ⟪R_x(η), ξ⟫ • R_x(η))`. -/
theorem lpDiffNormalizationTransport_two (x η ξ : EuclideanSpace ℝ (Fin n)) :
    lpDiffNormalizationTransport 2 x η ξ =
      (1 / ‖x + η‖) •
        (ξ - inner ℝ (lpNormalizationRetraction 2 x η) ξ •
          lpNormalizationRetraction 2 x η) := by
  simp only [lpDiffNormalizationTransport, lpNormGrad_two, lpNormalizationRetraction_def,
    lpNorm_two_eq_norm]

/-- For `p = 2` and `x ∈ S_2^{n-1}`, `η ∈ T_x S_2^{n-1}`, the differentiated normalization
transport equals `(1 / ‖x + η‖) • P_{R_x(η)}(ξ)`, where
`P_y = Submodule.starProjection (T_y S_2^{n-1})` is the orthogonal projection onto
`T_{R_x(η)} S_2^{n-1}`. -/
theorem lpDiffNormalizationTransport_two_eq_starProjection
    {x η : EuclideanSpace ℝ (Fin n)} (hx : x ∈ lpUnitSphere n 2)
    (hη : η ∈ lpTangentSubspace 2 x) (ξ : EuclideanSpace ℝ (Fin n)) :
    lpDiffNormalizationTransport 2 x η ξ =
      (1 / ‖x + η‖) •
        Submodule.starProjection
          (lpTangentSubspace 2 (lpNormalizationRetraction 2 x η)) ξ := by
  let y := lpNormalizationRetraction 2 x η
  have hy_sphere : y ∈ lpUnitSphere n 2 :=
    ((mem_lpOpenHemisphere_iff 2 x _).mp
      (lpNormalizationRetraction_mem_lpOpenHemisphere (by norm_num) hx hη)).1
  have hy_norm : ‖y‖ = 1 := by
    rw [← lpNorm_two_eq_norm]
    exact (mem_lpUnitSphere_iff 2 y).mp hy_sphere
  have hgrad_y : lpPotentialGrad 2 y = (2 : ℝ) • y := by
    ext i
    rw [PiLp.smul_apply, smul_eq_mul, lpPotentialGrad_apply,
      show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    rcases lt_trichotomy (y i) 0 with hlt | hzero | hgt
    · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
    · rw [hzero]; simp
    · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring
  have hspan : (ℝ ∙ lpPotentialGrad 2 y) = (ℝ ∙ y) := by
    rw [hgrad_y]
    exact Submodule.span_singleton_smul_eq (IsUnit.mk0 (2 : ℝ) (by norm_num)) y
  have hsub_eq : lpTangentSubspace 2 y = (ℝ ∙ y)ᗮ := by
    rw [lpTangentSubspace, hspan]
  have hproj : Submodule.starProjection (ℝ ∙ y)ᗮ ξ = ξ - inner ℝ y ξ • y := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (Submodule.starProjection_apply_mem (ℝ ∙ y) ξ)
    have horth_p : inner ℝ y (ξ - Submodule.starProjection (ℝ ∙ y) ξ) = 0 :=
      (Submodule.mem_orthogonal_singleton_iff_inner_right).mp
        (Submodule.sub_starProjection_mem_orthogonal ξ)
    rw [← hc, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hy_norm, one_pow, mul_one, sub_eq_zero] at horth_p
    have hsum := Submodule.starProjection_add_starProjection_orthogonal (K := (ℝ ∙ y)) ξ
    rw [← hc, ← horth_p] at hsum
    exact eq_sub_of_add_eq' hsum
  rw [lpDiffNormalizationTransport_two, hsub_eq, hproj]

end DifferentiatedTransport

end RiemannianGeometry

end
