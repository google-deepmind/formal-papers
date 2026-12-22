/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.PLaplaceDiv

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Normalized `p`-Bochner Lower Bound for `ℒ_w(‖∇w‖ ^ (2α))` Down to `α ≥ 1`

This module extends the normalized divergence-form `p`-Bochner lower bound for
`ℒ_w(‖∇w‖ ^ (2α))` (`linearizedPLaplaceDiv I p w (fun y ↦ (‖mgradient I w y‖ ^ 2) ^ α)`) on
finite-dimensional smooth Hausdorff Riemannian manifolds (`finrank ℝ E ≥ 2`, `p > 1`) from the
strict regime `α > 3 / 2` of `PaperLib.Geometry.Riemannian.PLaplaceDiv` to the full closed range
`α ≥ 1`. When `p > 1` and `α ≥ 1`, the radial coefficient `(2α + p - 3) / 4` multiplying
`‖∇(‖∇w‖²)‖² / ‖∇w‖² ≥ 4 A_w²` remains strictly positive, so combining the exact `p`-Bochner
identity `linearizedPLaplaceDiv_norm_sq_rpow`, the radial gradient bound
`four_mul_normalizedHessianGrad_sq_le`, and the adapted orthonormal-frame Hessian trace inequality
`hessianSqNorm_ge_norm_mgradient_sq_add_trace_sq` yields the sharp lower bound for every `α ≥ 1`,
including the linear-power endpoint `α = 1` (`ℒ_w(‖∇w‖²)`).

## Main declarations

* `RiemannianGeometry.div_two_mul_alpha_linearizedPLaplaceDiv_ge_of_one_le`: normalized
  divergence-form `p`-Bochner lower bound on `f(x)^(2 - α - p / 2) / (2α) * ℒ_w(f ^ α)(x)` for
  `2 ≤ Module.finrank ℝ E`, `1 < p`, and `1 ≤ α`.
* `RiemannianGeometry.div_two_linearizedPLaplaceDiv_norm_sq_ge`: endpoint specialization at `α = 1`
  bounding `f(x)^(1 - p / 2) / 2 * ℒ_w(f)(x)` from below.
* `RiemannianGeometry.div_two_linearizedPLaplaceDiv_norm_sq_ge_euclideanSpace_fin2_witness`:
  concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` at the endpoint `α = 1` with `p = 2`
  and `w(y) = ‖y‖²`.

## References

* Jie He, Youde Wang, Guodong Wei, *Gradient estimate for solutions of the equation $\Delta_p
  v+av^{q}=0$ on a complete Riemannian manifold*, arXiv:2304.08238 (2023) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Bundle CovariantDerivative Set TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold

namespace RiemannianGeometry

section OrthonormalFrameBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Normalized divergence-form `p`-Bochner lower bound for `ℒ_w(‖∇w‖ ^ (2α))` in the closed regime
`1 ≤ α`: on a smooth Hausdorff Riemannian manifold (possibly with boundary) of dimension
`finrank ℝ E ≥ 2` with smooth metric, for `1 < p` and `1 ≤ α`, at any interior point
`x ∉ I.boundary M` where `w` is `C³` and `∇w(x) ≠ 0`, setting `f(y) = ‖∇w(y)‖²` and
`A = normalizedHessianGrad I w x`:
`f(x)^(2 - α - p/2) / (2α) * ℒ_w(f ^ α)(x) ≥ (2α - 1)(p - 1) A² +`
`(1 / (finrank ℝ E - 1)) * (Δ_p w(x) f(x)^(1 - p/2) - (p - 1) A)² +`
`Ric_x(∇w(x), ∇w(x)) + f(x)^(1 - p/2) ⟪∇(Δ_p w)(x), ∇w(x)⟫`. -/
theorem div_two_mul_alpha_linearizedPLaplaceDiv_ge_of_one_le
    [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hn : 2 ≤ Module.finrank ℝ E) {p α : ℝ} (hp : 1 < p) (hα : 1 ≤ α)
    {w : M → ℝ} {x : M} (hx : x ∉ I.boundary M)
    (hw : ContMDiffAt I 𝓘(ℝ) 3 w x) (hgrad : mgradient I w x ≠ 0) :
    let f : M → ℝ := fun y ↦ ‖mgradient I w y‖ ^ 2
    let A : ℝ := normalizedHessianGrad I w x
    f x ^ (2 - α - p / 2) / (2 * α) * linearizedPLaplaceDiv I p w (fun y ↦ f y ^ α) x ≥
      (2 * α - 1) * (p - 1) * A ^ 2 +
        1 / ((Module.finrank ℝ E : ℝ) - 1) *
          (pLaplaceBeltrami I p w x * f x ^ (1 - p / 2) - (p - 1) * A) ^ 2 +
        (leviCivitaConnection I M).ricciTensor x (mgradient I w x) (mgradient I w x) +
        f x ^ (1 - p / 2) *
          inner ℝ (mgradient I (pLaplaceBeltrami I p w) x) (mgradient I w x) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  intro f A
  have hgn : 0 < ‖mgradient I w x‖ := norm_pos_iff.mpr hgrad
  have hf_pos : 0 < f x := sq_pos_of_pos hgn
  have hα_pos : 0 < α := by linarith
  have hw2 : ContMDiffAt I 𝓘(ℝ) 2 w x := hw.of_le (by norm_num)
  have hboch := linearizedPLaplaceDiv_norm_sq_rpow p α hx hw hgrad
  have hin_fg : inner ℝ (mgradient I f x) (mgradient I w x) = 2 * f x * A :=
    inner_mgradient_norm_sq_mgradient hw2 hgrad
  have hrad := four_mul_normalizedHessianGrad_sq_le hw2 hgrad
  have hhess := hessianSqNorm_ge_norm_mgradient_sq_add_trace_sq hn hw2 hgrad
  have hΔp_rel : laplaceBeltrami I w x - A =
      pLaplaceBeltrami I p w x * f x ^ (1 - p / 2) - (p - 1) * A := by
    have hpow : ‖mgradient I w x‖ ^ (p - 2) * f x ^ (1 - p / 2) = 1 := by
      dsimp only [f]
      rw [← Real.rpow_natCast ‖mgradient I w x‖ 2, ← Real.rpow_mul hgn.le,
        ← Real.rpow_add hgn]
      convert Real.rpow_zero ‖mgradient I w x‖ using 2; ring
    rw [pLaplaceBeltrami_def, ← normalizedHessianGrad_def]
    dsimp only [A]
    linear_combination -(laplaceBeltrami I w x + (p - 2) * A) * hpow
  have hr1 : f x ^ (2 - α - p / 2) * f x ^ (α + p / 2 - 3) = (f x)⁻¹ := by
    rw [← Real.rpow_add hf_pos, ← Real.rpow_neg_one (f x)]; congr 1; ring
  have hr2 : f x ^ (2 - α - p / 2) * f x ^ (α + p / 2 - 2) = 1 := by
    rw [← Real.rpow_add hf_pos]; convert Real.rpow_zero (f x) using 2; ring
  have hr3 : f x ^ (2 - α - p / 2) * f x ^ (α + p / 2 - 4) * f x ^ 2 = 1 := by
    rw [← Real.rpow_add hf_pos, ← Real.rpow_natCast (f x) 2, ← Real.rpow_add hf_pos]
    convert Real.rpow_zero (f x) using 2; push_cast; ring
  have hr4 : f x ^ (2 - α - p / 2) * f x ^ (α - 1) = f x ^ (1 - p / 2) := by
    rw [← Real.rpow_add hf_pos]; congr 1; ring
  have hnorm_eq :
      f x ^ (2 - α - p / 2) / (2 * α) * linearizedPLaplaceDiv I p w (fun y ↦ f y ^ α) x =
        ((α + p / 2 - 2) / 2) * (‖mgradient I f x‖ ^ 2 / f x) +
          hessianSqNorm I w x +
          (leviCivitaConnection I M).ricciTensor x (mgradient I w x) (mgradient I w x) +
          2 * (p - 2) * (α - 1) * A ^ 2 +
          f x ^ (1 - p / 2) *
            inner ℝ (mgradient I (pLaplaceBeltrami I p w) x) (mgradient I w x) := by
    have h2α : (2 * α : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hα_pos.ne'
    have hmul :
        f x ^ (2 - α - p / 2) * linearizedPLaplaceDiv I p w (fun y ↦ f y ^ α) x =
          (2 * α) * (((α + p / 2 - 2) / 2) * (‖mgradient I f x‖ ^ 2 / f x) +
            hessianSqNorm I w x +
            (leviCivitaConnection I M).ricciTensor x (mgradient I w x) (mgradient I w x) +
            2 * (p - 2) * (α - 1) * A ^ 2 +
            f x ^ (1 - p / 2) *
              inner ℝ (mgradient I (pLaplaceBeltrami I p w) x) (mgradient I w x)) := by
      rw [hboch, hin_fg]
      dsimp only
      rw [div_eq_mul_inv (‖mgradient I f x‖ ^ 2) (f x)]
      linear_combination
        α * (α + p / 2 - 2) * ‖mgradient I f x‖ ^ 2 * hr1 +
        2 * α * (hessianSqNorm I w x +
          (leviCivitaConnection I M).ricciTensor x (mgradient I w x) (mgradient I w x)) * hr2 +
        4 * α * (p - 2) * (α - 1) * A ^ 2 * hr3 +
        2 * α * inner ℝ (mgradient I (pLaplaceBeltrami I p w) x) (mgradient I w x) * hr4
    calc
      f x ^ (2 - α - p / 2) / (2 * α) * linearizedPLaplaceDiv I p w (fun y ↦ f y ^ α) x
          = (f x ^ (2 - α - p / 2) * linearizedPLaplaceDiv I p w (fun y ↦ f y ^ α) x) /
              (2 * α) := div_mul_eq_mul_div _ _ _
      _ = _ := by rw [hmul, mul_div_cancel_left₀ _ h2α]
  have hhess' :
      ‖mgradient I f x‖ ^ 2 / (4 * f x) +
          1 / ((Module.finrank ℝ E : ℝ) - 1) *
            (pLaplaceBeltrami I p w x * f x ^ (1 - p / 2) - (p - 1) * A) ^ 2 ≤
        hessianSqNorm I w x := by
    have h1 : ‖mgradient I f x‖ ^ 2 / (4 * f x) +
        (laplaceBeltrami I w x - A) ^ 2 / ((Module.finrank ℝ E : ℝ) - 1) ≤
        hessianSqNorm I w x := hhess
    rw [hΔp_rel] at h1
    linarith [one_div_mul_eq_div ((Module.finrank ℝ E : ℝ) - 1)
      ((pLaplaceBeltrami I p w x * f x ^ (1 - p / 2) - (p - 1) * A) ^ 2)]
  have hq_split : ‖mgradient I f x‖ ^ 2 / (4 * f x) = (1 / 4) * (‖mgradient I f x‖ ^ 2 / f x) := by
    ring
  have hrad_term :
      (2 * α - 1) * (p - 1) * A ^ 2 ≤
        ((2 * α + p - 3) / 4) * (‖mgradient I f x‖ ^ 2 / f x) +
          2 * (p - 2) * (α - 1) * A ^ 2 := by
    have hc_pos : 0 ≤ (2 * α + p - 3) / 4 := by linarith
    have hrad' : 4 * A ^ 2 ≤ ‖mgradient I f x‖ ^ 2 / f x := hrad
    have hmul_rad : ((2 * α + p - 3) / 4) * (4 * A ^ 2) ≤
        ((2 * α + p - 3) / 4) * (‖mgradient I f x‖ ^ 2 / f x) :=
      mul_le_mul_of_nonneg_left hrad' hc_pos
    linarith
  rw [hnorm_eq]
  linarith [hhess', hq_split, hrad_term]

/-- Endpoint `α = 1` specialization of `div_two_mul_alpha_linearizedPLaplaceDiv_ge_of_one_le`,
bounding `f(x)^(1 - p / 2) / 2 * ℒ_w(f)(x)` from below at any noncritical interior `C³` point. -/
theorem div_two_linearizedPLaplaceDiv_norm_sq_ge
    [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hn : 2 ≤ Module.finrank ℝ E) {p : ℝ} (hp : 1 < p)
    {w : M → ℝ} {x : M} (hx : x ∉ I.boundary M)
    (hw : ContMDiffAt I 𝓘(ℝ) 3 w x) (hgrad : mgradient I w x ≠ 0) :
    let f : M → ℝ := fun y ↦ ‖mgradient I w y‖ ^ 2
    let A : ℝ := normalizedHessianGrad I w x
    f x ^ (1 - p / 2) / 2 * linearizedPLaplaceDiv I p w f x ≥
      (p - 1) * A ^ 2 +
        1 / ((Module.finrank ℝ E : ℝ) - 1) *
          (pLaplaceBeltrami I p w x * f x ^ (1 - p / 2) - (p - 1) * A) ^ 2 +
        (leviCivitaConnection I M).ricciTensor x (mgradient I w x) (mgradient I w x) +
        f x ^ (1 - p / 2) *
          inner ℝ (mgradient I (pLaplaceBeltrami I p w) x) (mgradient I w x) := by
  intro f A
  have h := div_two_mul_alpha_linearizedPLaplaceDiv_ge_of_one_le hn hp le_rfl hx hw hgrad
  dsimp only at h
  have hf_eq : (fun y : M ↦ f y ^ (1 : ℝ)) = f := funext fun y ↦ Real.rpow_one (f y)
  have hexp : (2 : ℝ) - 1 - p / 2 = 1 - p / 2 := by ring
  rw [hf_eq, hexp, mul_one, show (2 : ℝ) - 1 = 1 by ring, one_mul] at h
  exact h

end OrthonormalFrameBounds

section Witness

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` at the endpoint `α = 1` with `p = 2`
and quadratic potential `w(y) = ‖y‖²` at `x₁ = EuclideanSpace.single 0 1`, verifying that all
hypotheses of `div_two_linearizedPLaplaceDiv_norm_sq_ge` hold simultaneously with strictly positive
`ℒ_w(‖∇w‖²)(x₁) ≥ 16`. -/
theorem div_two_linearizedPLaplaceDiv_norm_sq_ge_euclideanSpace_fin2_witness :
    let w : E₂ → ℝ := fun y ↦ ‖y‖ ^ 2
    let f : E₂ → ℝ := fun y ↦ ‖mgradient I₂ w y‖ ^ 2
    let x₁ : E₂ := EuclideanSpace.single 0 1
    Module.finrank ℝ E₂ = 2 ∧
    mgradient I₂ w x₁ ≠ 0 ∧
    8 ≤ linearizedPLaplaceDiv I₂ 2 w f x₁ / 2 := by
  intro w f x₁
  have hw_smooth : ContMDiff I₂ 𝓘(ℝ) ∞ w := (contDiff_norm_sq ℝ).contMDiff
  have hinner_gw : ∀ (y : E₂) (v : TangentSpace I₂ y),
      inner ℝ (mgradient I₂ w y) v = 2 * inner ℝ y (id (α := E₂) v) := fun y v ↦ by
    have hfd : HasFDerivAt (fun z : E₂ ↦ inner ℝ z z) ((innerSL ℝ y) + (innerSL ℝ y)) y := by
      refine ((hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)).congr_fderiv ?_
      ext u; simp [fderivInnerCLM_apply, real_inner_comm]
    have heq : w = fun z : E₂ ↦ inner ℝ z z := funext fun z ↦ (real_inner_self_eq_norm_sq z).symm
    rw [inner_mgradient, mvfderiv_eq_fderiv, heq, hfd.fderiv]
    let vE : E₂ := id (α := E₂) v
    change inner ℝ y vE + inner ℝ y vE = 2 * inner ℝ y vE; ring
  have hu_eq : ∀ y : E₂, id (α := E₂) (mgradient I₂ w y) = (2 : ℝ) • y := fun y ↦
    ext_inner_right ℝ fun (z : E₂) ↦ by
      rw [show inner ℝ (id (α := E₂) (mgradient I₂ w y)) z = 2 * inner ℝ y z from hinner_gw y z,
        real_inner_smul_left]
  have hf_eq : ∀ y : E₂, f y = 4 * ‖y‖ ^ 2 := fun y ↦ by
    dsimp only [f]
    rw [← real_inner_self_eq_norm_sq, hinner_gw y (mgradient I₂ w y), hu_eq y,
      real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have hx₁_sq : ‖x₁‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left]; simp [x₁]
  have hfx₁ : 0 < f x₁ := by rw [hf_eq x₁, hx₁_sq]; norm_num
  have hg_ne : mgradient I₂ w x₁ ≠ 0 := fun h0 ↦ by simp [f, h0] at hfx₁
  have hw3 : ContMDiffAt I₂ 𝓘(ℝ) 3 w x₁ := (hw_smooth.of_le (by simp)).contMDiffAt
  have hΔp_const : pLaplaceBeltrami I₂ 2 w = fun _ : E₂ ↦ (4 : ℝ) := by
    ext y; have hlap : laplaceBeltrami I₂ w y = 4 := by simp [w]; norm_num
    rw [pLaplaceBeltrami_def, show (2 : ℝ) - 2 = 0 by norm_num, Real.rpow_zero, zero_mul,
      add_zero, one_mul, hlap]
  have hboch := div_two_linearizedPLaplaceDiv_norm_sq_ge (I := I₂) (M := E₂)
    (by simp) one_lt_two (by simp [ModelWithCorners.Boundaryless.boundary_eq_empty]) hw3 hg_ne
  dsimp only at hboch
  rw [ricciTensor_leviCivitaConnection_model_space x₁] at hboch
  simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat, LinearMap.zero_apply, hΔp_const,
    mgradient_const, Pi.zero_apply, inner_zero_left, mul_zero, add_zero,
    show (1 : ℝ) - 2 / 2 = 0 by norm_num, Real.rpow_zero, mul_one] at hboch
  set A := normalizedHessianGrad I₂ w x₁
  have hquad : (8 : ℝ) ≤ (2 - 1) * A ^ 2 + 1 / ((2 : ℝ) - 1) * (4 - (2 - 1) * A) ^ 2 := by
    nlinarith [sq_nonneg (A - 2)]
  refine ⟨finrank_euclideanSpace_fin, hg_ne, ?_⟩
  linarith

end Witness

end RiemannianGeometry
