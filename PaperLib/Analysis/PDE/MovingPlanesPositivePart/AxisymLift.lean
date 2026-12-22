/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.WholeSpaceResolvent
public import PaperLib.Analysis.PDE.MovingPlanesPositivePart.Symmetry
public import TauCeti.Analysis.Holder.Normed

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Four-Dimensional Axisymmetric Quotient Lift and Removable-Line $C^{2,\alpha}$ Bootstrap

For $y = (y_0, y_1, y_2, y_3) \in \mathbb{R}^4$ with cylindrical radius
$r(y) = \sqrt{y_0^2 + y_1^2 + y_2^2}$ and meridional coordinates $(y_3, r(y))$, the quotient lift
$\varphi(y) = \psi(y_3, r(y)) / r(y)$ satisfies the exact off-axis identity
$\Delta_{\mathbb{R}^4} \varphi(y) = \Delta_{\mathbb{R}^2} \psi(y_3, r(y)) / r(y)$. For any bounded
globally $\alpha$-Hölder function ($0 < \alpha < 1$) on $\mathbb{R}^4$ that is $C^2$ and solves
$-\Delta \varphi + \varphi = \lambda (\varphi - W)_+$ off the axis $\{r = 0\}$, comparison against
`TauCeti.PDE.wholeSpaceResolventL` via the barrier
$B(y) = r(y)^{-1} + \sum_{i=0}^3 \cosh(y_i / 2)$ upgrades $\varphi$ to a global $C^2$ solution on
all of $\mathbb{R}^4$. Under coordinate reflection symmetries in $y_0, y_1, y_2$, the unique global
maximizer lies on the $y_3$-axis, producing an axisymmetric radial profile centered at
$(0, 0, 0, c)$.

## Main declarations

* `PDE.axisymRadius4`, `PDE.axisymCoords4`, `PDE.axisymLift4`: cylindrical
  radius, meridional coordinates, and quotient lift on $\mathbb{R}^4$.
* `PDE.laplacian_axisymLift4`: exact off-axis Laplacian identity
  $\Delta (\psi(y_3, r) / r) = (\Delta \psi)(y_3, r) / r$.
* `PDE.contDiff_two_and_pde_of_axisymLift4`: removable-line $C^2$ and PDE bootstrap across
  $\{r = 0\}$ on $\mathbb{R}^4$ via `TauCeti.PDE.wholeSpaceResolventL`.
* `PDE.exists_shift_axisym_radial_of_lift4`: global positivity, vertical-axis centering,
  and radial symmetry corollary for nonnegative axisymmetric solutions on $\mathbb{R}^4$.
* `PDE.laplacian_axisymLift4_gaussian_witness`: concrete positive witness verifying
  `laplacian_axisymLift4` on $\psi(x_0, x_1) = x_1 \exp(-\|x\|^2)$.

## References

* Shanfa Lai, Guolin Qin, Weicheng Zhan, *Existence and Stability of the Lamb Dipoles for the
  Quasi-Geostrophic Shallow-Water Equations*, arXiv:2206.02174 (2022) (source licensed under CC
  BY 4.0).
-/

public section
noncomputable section

namespace PDE

open TauCeti TauCeti.PDE

open Filter InnerProductSpace Laplacian Metric Set Topology
open scoped ContDiff InnerProductSpace Laplacian NNReal Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)

/-! ### Cylindrical radius, meridional coordinates, and quotient lift -/

section AxisymLift4

/-- Cylindrical radius $r(y) = \sqrt{y_0^2 + y_1^2 + y_2^2}$ on $\mathbb{R}^4$. -/
@[expose] def axisymRadius4 (y : ℝ^[4]) : ℝ := Real.sqrt (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)

/-- Defining formula for `axisymRadius4`. -/
theorem axisymRadius4_def (y : ℝ^[4]) :
    axisymRadius4 y = Real.sqrt (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) := rfl

/-- Meridional coordinates $(y_3, \sqrt{y_0^2 + y_1^2 + y_2^2}) \in \mathbb{R}^2$ of
$y \in \mathbb{R}^4$. -/
@[expose] def axisymCoords4 (y : ℝ^[4]) : ℝ^[2] := !₂[y 3, axisymRadius4 y]

/-- Defining formula for `axisymCoords4`. -/
theorem axisymCoords4_def (y : ℝ^[4]) :
    axisymCoords4 y = !₂[y 3, axisymRadius4 y] := rfl

@[simp, grind =]
theorem axisymCoords4_apply_zero (y : ℝ^[4]) : axisymCoords4 y 0 = y 3 := rfl

@[simp, grind =]
theorem axisymCoords4_apply_one (y : ℝ^[4]) : axisymCoords4 y 1 = axisymRadius4 y := rfl

/-- Off-axis quotient lift $y \mapsto \psi(y_3, r(y)) / r(y)$ of a meridional function
$\psi : \mathbb{R}^2 \to \mathbb{R}$ to $\mathbb{R}^4$. -/
@[expose] def axisymLift4 (ψ : ℝ^[2] → ℝ) (y : ℝ^[4]) : ℝ :=
  ψ (axisymCoords4 y) / axisymRadius4 y

/-- Defining formula for `axisymLift4`. -/
theorem axisymLift4_def (ψ : ℝ^[2] → ℝ) (y : ℝ^[4]) :
    axisymLift4 ψ y = ψ (axisymCoords4 y) / axisymRadius4 y := rfl

@[simp, grind =]
theorem axisymLift4_apply (ψ : ℝ^[2] → ℝ) (y : ℝ^[4]) :
    axisymLift4 ψ y = ψ !₂[y 3, axisymRadius4 y] / axisymRadius4 y := rfl

/-- `axisymRadius4` is nonnegative everywhere on $\mathbb{R}^4$. -/
theorem axisymRadius4_nonneg (y : ℝ^[4]) : 0 ≤ axisymRadius4 y := Real.sqrt_nonneg _

/-- Squared cylindrical radius $r(y)^2 = y_0^2 + y_1^2 + y_2^2$. -/
theorem axisymRadius4_sq (y : ℝ^[4]) :
    axisymRadius4 y ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Characterization of points off the symmetry axis $\{r(y) = 0\}$. -/
@[simp, grind =]
theorem axisymRadius4_pos_iff (y : ℝ^[4]) :
    0 < axisymRadius4 y ↔ y 0 ≠ 0 ∨ y 1 ≠ 0 ∨ y 2 ≠ 0 := by
  rw [axisymRadius4_def, Real.sqrt_pos]
  constructor
  · intro hpos; by_contra h; push Not at h
    rcases h with ⟨h0, h1, h2⟩; rw [h0, h1, h2] at hpos; norm_num at hpos
  · rintro (h0 | h1 | h2)
    · linarith [sq_pos_of_ne_zero h0, sq_nonneg (y 1), sq_nonneg (y 2)]
    · linarith [sq_nonneg (y 0), sq_pos_of_ne_zero h1, sq_nonneg (y 2)]
    · linarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_pos_of_ne_zero h2]

/-- Continuity of the cylindrical radius `axisymRadius4` on $\mathbb{R}^4$. -/
theorem continuous_axisymRadius4 : Continuous axisymRadius4 := by
  have hproj : ∀ i : Fin 4, Continuous (fun y : ℝ^[4] ↦ y i) :=
    fun i ↦ (EuclideanSpace.proj i).continuous
  exact Real.continuous_sqrt.comp ((((hproj 0).pow 2).add ((hproj 1).pow 2)).add ((hproj 2).pow 2))

/-- The off-axis domain $\{y \in \mathbb{R}^4 : 0 < r(y)\}$ is open. -/
theorem isOpen_axisymRadius4_pos : IsOpen {y : ℝ^[4] | 0 < axisymRadius4 y} :=
  isOpen_lt continuous_const continuous_axisymRadius4

/-- Coordinate projection `y ↦ !₂[y 0, y 1, y 2]` from `ℝ⁴` to `ℝ³`. -/
private def proj3 : ℝ^[4] →L[ℝ] ℝ^[3] :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ !₂[y 0, y 1, y 2]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> rfl }

private lemma norm_proj3_eq (y : ℝ^[4]) : ‖proj3 y‖ = axisymRadius4 y := by
  have hsq : ‖proj3 y‖ ^ 2 = axisymRadius4 y ^ 2 := by
    rw [axisymRadius4_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [proj3, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (proj3 y), axisymRadius4_nonneg y]

private lemma proj3_ne_zero_iff (y : ℝ^[4]) : proj3 y ≠ 0 ↔ 0 < axisymRadius4 y := by
  rw [← norm_pos_iff, norm_proj3_eq]

private lemma contDiffAt_axisymRadius4 {y : ℝ^[4]} (hy : 0 < axisymRadius4 y) :
    ContDiffAt ℝ 2 axisymRadius4 y := by
  have hfun : axisymRadius4 = fun z : ℝ^[4] ↦ ‖proj3 z‖ := funext fun z ↦ (norm_proj3_eq z).symm
  rw [hfun]
  exact (contDiffAt_norm ℝ ((proj3_ne_zero_iff y).mpr hy)).comp y proj3.contDiff.contDiffAt

/-- Diagonal Hessian entry as the second derivative along the line `t ↦ x + t • v`. -/
private lemma fderiv_fderiv_diag_eq_deriv_deriv {N : ℕ} {f : ℝ^[N] → ℝ} {x : ℝ^[N]}
    (hf : ContDiffAt ℝ 2 f x) (v : ℝ^[N]) :
    fderiv ℝ (fderiv ℝ f) x v v = deriv (deriv fun t : ℝ ↦ f (x + t • v)) 0 := by
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x + s • v) v t := fun t ↦ by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  have hfd_ev : (deriv fun s : ℝ ↦ f (x + s • v)) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ fderiv ℝ f (x + t • v) v := by
    have hcd_ev := hf.eventually (by simp : (2 : ℕ∞ω) ≠ ∞)
    have hcont0 : ContinuousAt (fun t : ℝ ↦ x + t • v) (0 : ℝ) :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have h0eq : x + (0 : ℝ) • v = x := by simp
    filter_upwards [hcont0.tendsto.eventually (h0eq.symm ▸ hcd_ev)] with t ht
    exact ((ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hline t)).deriv
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h2 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ f (x + t • v) v)
      (fderiv ℝ (fderiv ℝ f) x v v) (0 : ℝ) := by
    have hclm := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hfd_diff.hasFDerivAt
    have hline0 : HasDerivAt (fun s : ℝ ↦ x + s • v) v (0 : ℝ) := hline 0
    have h0eq : x + (0 : ℝ) • v = x := by simp
    have hcomp := (h0eq ▸ hclm).comp_hasDerivAt (0 : ℝ) hline0
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, zero_smul, add_zero] using hcomp
  rw [hfd_ev.deriv_eq, h2.deriv]

/-- The exact 4D off-axis Laplacian identity: for any function $\psi$ that is $C^2$ at
$(y_3, r(y))$ with $r(y) > 0$,
$$\Delta_{\mathbb{R}^4}\!\left(\frac{\psi(y_3, r(y))}{r(y)}\right)(y) =
  \frac{(\Delta_{\mathbb{R}^2}\psi)(y_3, r(y))}{r(y)}.$$ -/
theorem laplacian_axisymLift4 {ψ : ℝ^[2] → ℝ} {y : ℝ^[4]}
    (hy : 0 < axisymRadius4 y) (hψ : ContDiffAt ℝ 2 ψ (axisymCoords4 y)) :
    Δ (axisymLift4 ψ) y = Δ ψ (axisymCoords4 y) / axisymRadius4 y := by
  set r : ℝ := axisymRadius4 y
  have hr : 0 < r := hy
  have hproj_ne : proj3 y ≠ 0 := (proj3_ne_zero_iff y).mpr hy
  set F : ℝ → ℝ := fun s ↦ ψ !₂[y 3, s] / s
  have hslice_r : ContDiffAt ℝ 2 (fun s : ℝ ↦ (!₂[y 3, s] : ℝ^[2])) r := by
    rw [show (fun s : ℝ ↦ (!₂[y 3, s] : ℝ^[2])) = fun s ↦
        EuclideanSpace.single (0 : Fin 2) (y 3) + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) from
      funext fun s ↦ by ext i; fin_cases i <;> simp [EuclideanSpace.single]]
    exact (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt
  have hψ_s : ContDiffAt ℝ 2 (fun s : ℝ ↦ ψ !₂[y 3, s]) r :=
    hψ.comp r hslice_r
  have hF_c2 : ContDiffAt ℝ 2 F r := hψ_s.div contDiffAt_id hr.ne'
  have hF_c2_norm : ContDiffAt ℝ 2 F ‖proj3 y‖ := by rwa [norm_proj3_eq]
  have hFu_c2 : ContDiffAt ℝ 2 (fun u : ℝ^[3] ↦ F ‖u‖) (proj3 y) :=
    hF_c2_norm.comp (proj3 y) (contDiffAt_norm ℝ hproj_ne)
  have hcoord_c2 : ContDiffAt ℝ 2 axisymCoords4 y := by
    rw [show axisymCoords4 = fun z : ℝ^[4] ↦
        (EuclideanSpace.proj (3 : Fin 4) z) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (axisymRadius4 z) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) from
      funext fun z ↦ by ext i; fin_cases i <;> simp [axisymCoords4, EuclideanSpace.single]]
    exact (((EuclideanSpace.proj (3 : Fin 4) : ℝ^[4] →L[ℝ] ℝ).contDiff.contDiffAt).smul
      contDiffAt_const).add ((contDiffAt_axisymRadius4 hy).smul contDiffAt_const)
  have hlift_c2 : ContDiffAt ℝ 2 (axisymLift4 ψ) y :=
    (hψ.comp y hcoord_c2).div (contDiffAt_axisymRadius4 hy) hr.ne'
  have hmatch3 : ∀ i : Fin 3,
      (fun t : ℝ ↦ axisymLift4 ψ (y + t • EuclideanSpace.single i.castSucc 1)) =
        fun t : ℝ ↦ F ‖proj3 y + t • EuclideanSpace.single i 1‖ := fun i ↦ funext fun t ↦ by
    have h3 : (y + t • EuclideanSpace.single i.castSucc (1 : ℝ)) 3 = y 3 := by
      fin_cases i <;> simp [EuclideanSpace.single]
    have hp : proj3 (y + t • EuclideanSpace.single i.castSucc (1 : ℝ)) =
        proj3 y + t • EuclideanSpace.single i 1 := by
      ext j; fin_cases i <;> fin_cases j <;> simp [proj3, EuclideanSpace.single]
    have hrad : axisymRadius4 (y + t • EuclideanSpace.single i.castSucc (1 : ℝ)) =
        ‖proj3 y + t • EuclideanSpace.single i 1‖ := by rw [← norm_proj3_eq, hp]
    simp only [axisymLift4_apply, F, h3, hrad]
  have hmatch4 :
      (fun t : ℝ ↦ axisymLift4 ψ (y + t • EuclideanSpace.single (3 : Fin 4) 1)) =
        fun t : ℝ ↦ ψ (axisymCoords4 y + t • EuclideanSpace.single (0 : Fin 2) 1) / r :=
    funext fun t ↦ by
      have hrad : axisymRadius4 (y + t • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) = r := by
        simp only [r, axisymRadius4_def]; congr 1; simp [EuclideanSpace.single]
      have hc : axisymCoords4 (y + t • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) =
          axisymCoords4 y + t • EuclideanSpace.single (0 : Fin 2) 1 := by
        ext j; fin_cases j
        · simp [axisymCoords4, EuclideanSpace.single]
        · simp [axisymCoords4, hrad, r, EuclideanSpace.single]
      rw [axisymLift4_def, hc, hrad]
  have hΔ3_radial : Δ (fun u : ℝ^[3] ↦ F ‖u‖) (proj3 y) =
      deriv (deriv (fun s : ℝ ↦ ψ !₂[y 3, s])) r / r := by
    have hcomp := hF_c2_norm.laplacian_comp_norm hproj_ne
    rw [finrank_euclideanSpace_fin, norm_proj3_eq] at hcomp
    set g : ℝ → ℝ := fun s ↦ ψ !₂[y 3, s]
    have hg_ev : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ g s ∧ s ≠ 0 :=
      ((hψ_s.eventually (by simp : (2 : ℕ∞ω) ≠ ∞)).mono fun s hs ↦
        hs.differentiableAt (by norm_num)).and (isOpen_ne.mem_nhds hr.ne')
    have hF'_ev : deriv F =ᶠ[𝓝 r] fun s ↦ (deriv g s * s - g s) / s ^ 2 := by
      filter_upwards [hg_ev] with s ⟨hgs, hs0⟩
      have hdiv : HasDerivAt F ((deriv g s * s - g s * 1) / s ^ 2) s :=
        hgs.hasDerivAt.fun_div (hasDerivAt_id' s) hs0
      simpa only [mul_one] using hdiv.deriv
    have hF'_at : deriv F r = (deriv g r * r - g r) / r ^ 2 := hF'_ev.eq_of_nhds
    have hg'_diff : DifferentiableAt ℝ (deriv g) r :=
      (hψ_s.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hnum_deriv : HasDerivAt (fun s : ℝ ↦ deriv g s * s - g s) (deriv (deriv g) r * r) r := by
      have h1 := (hg'_diff.hasDerivAt.fun_mul (hasDerivAt_id' r)).fun_sub
        (hψ_s.differentiableAt (by norm_num)).hasDerivAt
      simpa only [mul_one, add_sub_cancel_right] using h1
    have hF''_at : deriv (deriv F) r =
        (deriv (deriv g) r * r * r ^ 2 - (deriv g r * r - g r) * (2 * r)) / (r ^ 2) ^ 2 := by
      rw [hF'_ev.deriv_eq]
      have hden : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by
        simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hasDerivAt_pow 2 r
      exact (hnum_deriv.fun_div hden (pow_ne_zero 2 hr.ne')).deriv
    rw [hcomp]
    change deriv (deriv F) r + ((3 : ℕ) - 1) * deriv F r / r = deriv (deriv g) r / r
    rw [hF''_at, hF'_at]
    have hrne : r ≠ 0 := hr.ne'
    norm_num
    field_simp [hrne]; ring
  have hshift_g : deriv (deriv (fun s : ℝ ↦ ψ !₂[y 3, s])) r =
      deriv (deriv fun t : ℝ ↦
        ψ (axisymCoords4 y + t • EuclideanSpace.single (1 : Fin 2) 1)) 0 := by
    have hfun : (fun t : ℝ ↦ ψ (axisymCoords4 y + t • EuclideanSpace.single (1 : Fin 2) 1)) =
        fun t : ℝ ↦ ψ !₂[y 3, t + r] := funext fun t ↦ by
      congr 1; ext j; fin_cases j <;> simp [axisymCoords4, r, EuclideanSpace.single, add_comm]
    rw [hfun]
    have h1 : deriv (fun t : ℝ ↦ ψ !₂[y 3, t + r]) =
        fun t : ℝ ↦ deriv (fun s : ℝ ↦ ψ !₂[y 3, s]) (t + r) :=
      funext fun t ↦ deriv_comp_add_const (fun s : ℝ ↦ ψ !₂[y 3, s]) r t
    rw [h1, deriv_comp_add_const (deriv (fun s : ℝ ↦ ψ !₂[y 3, s])) r (0 : ℝ), zero_add]
  have hterm4 :
      deriv (deriv fun t : ℝ ↦
          ψ (axisymCoords4 y + t • EuclideanSpace.single (0 : Fin 2) 1) / r) 0 =
        deriv (deriv fun t : ℝ ↦
          ψ (axisymCoords4 y + t • EuclideanSpace.single (0 : Fin 2) 1)) 0 / r := by
    have h1 : (fun t : ℝ ↦ ψ (axisymCoords4 y + t • EuclideanSpace.single (0 : Fin 2) 1) / r) =
        fun t : ℝ ↦ r⁻¹ * ψ (axisymCoords4 y + t • EuclideanSpace.single (0 : Fin 2) 1) :=
      funext fun t ↦ by ring
    rw [h1]; simp only [deriv_const_mul_field', div_eq_inv_mul]
  rw [laplacian_eq_sum_single, Fin.sum_univ_four]
  have hΔ3_sum :
      fderiv ℝ (fderiv ℝ (axisymLift4 ψ)) y
          (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
      fderiv ℝ (fderiv ℝ (axisymLift4 ψ)) y
          (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) +
      fderiv ℝ (fderiv ℝ (axisymLift4 ψ)) y
          (EuclideanSpace.single 2 1) (EuclideanSpace.single 2 1) =
      Δ (fun u : ℝ^[3] ↦ F ‖u‖) (proj3 y) := by
    rw [laplacian_eq_sum_single, Fin.sum_univ_three,
      fderiv_fderiv_diag_eq_deriv_deriv hlift_c2, fderiv_fderiv_diag_eq_deriv_deriv hlift_c2,
      fderiv_fderiv_diag_eq_deriv_deriv hlift_c2, fderiv_fderiv_diag_eq_deriv_deriv hFu_c2,
      fderiv_fderiv_diag_eq_deriv_deriv hFu_c2, fderiv_fderiv_diag_eq_deriv_deriv hFu_c2]
    have hm0 := hmatch3 0; have hm1 := hmatch3 1; have hm2 := hmatch3 2
    change
      deriv (deriv fun t ↦
          axisymLift4 ψ (y + t • EuclideanSpace.single (0 : Fin 3).castSucc 1)) 0 +
      deriv (deriv fun t ↦
          axisymLift4 ψ (y + t • EuclideanSpace.single (1 : Fin 3).castSucc 1)) 0 +
      deriv (deriv fun t ↦
          axisymLift4 ψ (y + t • EuclideanSpace.single (2 : Fin 3).castSucc 1)) 0 = _
    rw [hm0, hm1, hm2]
  have hΔ2_sum : Δ ψ (axisymCoords4 y) =
      deriv (deriv fun t : ℝ ↦
        ψ (axisymCoords4 y + t • EuclideanSpace.single (0 : Fin 2) 1)) 0 +
      deriv (deriv fun t : ℝ ↦
        ψ (axisymCoords4 y + t • EuclideanSpace.single (1 : Fin 2) 1)) 0 := by
    rw [laplacian_eq_sum_single, Fin.sum_univ_two,
      fderiv_fderiv_diag_eq_deriv_deriv hψ, fderiv_fderiv_diag_eq_deriv_deriv hψ]
  rw [hΔ3_sum, hΔ3_radial, hshift_g, fderiv_fderiv_diag_eq_deriv_deriv hlift_c2, hmatch4, hterm4,
    hΔ2_sum]
  ring

/-! ### Removable-line `C^{2,α}` upgrade on `ℝ⁴` via `wholeSpaceResolventL` -/

/-- Auxiliary barrier function `B(y) = r(y)⁻¹ + ∑ i : Fin 4, cosh (y i / 2)` on `ℝ⁴`. -/
private def axisymBarrier4 (y : ℝ^[4]) : ℝ :=
  (axisymRadius4 y)⁻¹ + ∑ i : Fin 4, Real.cosh (y i / 2)

private lemma contDiff_cosh_half_coord (i : Fin 4) :
    ContDiff ℝ 2 (fun z : ℝ^[4] ↦ Real.cosh (z i / 2)) :=
  Real.contDiff_cosh.comp (((EuclideanSpace.proj i : ℝ^[4] →L[ℝ] ℝ).contDiff).div_const (2 : ℝ))

private lemma contDiffAt_axisymBarrier4 {y : ℝ^[4]} (hy : 0 < axisymRadius4 y) :
    ContDiffAt ℝ 2 axisymBarrier4 y :=
  ((contDiffAt_axisymRadius4 hy).inv hy.ne').add
    (ContDiffAt.sum fun i _ ↦ (contDiff_cosh_half_coord i).contDiffAt)

private lemma laplacian_inv_axisymRadius4 {y : ℝ^[4]} (hy : 0 < axisymRadius4 y) :
    Δ (fun z : ℝ^[4] ↦ (axisymRadius4 z)⁻¹) y = 0 := by
  have hfun : axisymLift4 (fun _ : ℝ^[2] ↦ (1 : ℝ)) = fun z : ℝ^[4] ↦ (axisymRadius4 z)⁻¹ :=
    funext fun z ↦ by simp [one_div]
  have h := laplacian_axisymLift4 hy (contDiffAt_const (c := (1 : ℝ)))
  rw [hfun, laplacian_const, Pi.zero_apply, zero_div] at h
  exact h

private lemma laplacian_cosh_half_coord (i : Fin 4) (y : ℝ^[4]) :
    Δ (fun z : ℝ^[4] ↦ Real.cosh (z i / 2)) y = (1 / 4 : ℝ) * Real.cosh (y i / 2) := by
  set f : ℝ^[4] → ℝ := fun z ↦ Real.cosh (z i / 2)
  have hf_c2 : ContDiff ℝ 2 f := contDiff_cosh_half_coord i
  rw [laplacian_eq_sum_single]
  have hterm : ∀ j : Fin 4,
      fderiv ℝ (fderiv ℝ f) y (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) =
        if j = i then (1 / 4 : ℝ) * Real.cosh (y i / 2) else 0 := fun j ↦ by
    rw [fderiv_fderiv_diag_eq_deriv_deriv hf_c2.contDiffAt]
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte]
      have hslice : (fun t : ℝ ↦ f (y + t • EuclideanSpace.single j 1)) =
          fun t : ℝ ↦ Real.cosh ((y j + t) / 2) :=
        funext fun t ↦ by simp [f, EuclideanSpace.single]
      rw [hslice]
      have hd1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.cosh ((y j + s) / 2))
          ((1 / 2 : ℝ) * Real.sinh ((y j + t) / 2)) t := fun t ↦ by
        have hlin : HasDerivAt (fun s : ℝ ↦ (y j + s) / 2) (1 / 2 : ℝ) t := by
          simpa using ((hasDerivAt_id' t).const_add (y j)).div_const (2 : ℝ)
        simpa only [mul_comm] using hlin.cosh
      rw [show deriv (fun s : ℝ ↦ Real.cosh ((y j + s) / 2)) =
          fun t : ℝ ↦ (1 / 2 : ℝ) * Real.sinh ((y j + t) / 2) from funext fun t ↦ (hd1 t).deriv]
      have hd2 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.sinh ((y j + t) / 2))
          ((1 / 4 : ℝ) * Real.cosh (y j / 2)) 0 := by
        have hlin : HasDerivAt (fun s : ℝ ↦ (y j + s) / 2) (1 / 2 : ℝ) 0 := by
          simpa using ((hasDerivAt_id' (0 : ℝ)).const_add (y j)).div_const (2 : ℝ)
        have hcomp := hlin.sinh.const_mul (1 / 2 : ℝ)
        have hval : (1 / 2 : ℝ) * (Real.cosh ((y j + 0) / 2) * (1 / 2)) =
            (1 / 4 : ℝ) * Real.cosh (y j / 2) := by rw [add_zero]; ring
        rwa [hval] at hcomp
      exact hd2.deriv
    · simp only [hji, ↓reduceIte]
      have hslice : (fun t : ℝ ↦ f (y + t • EuclideanSpace.single j 1)) =
          fun _ ↦ Real.cosh (y i / 2) :=
        funext fun t ↦ by simp [f, EuclideanSpace.single, Ne.symm hji]
      rw [hslice]; simp
  simp_rw [hterm]; simp

private lemma laplacian_sub_axisymBarrier4_lt_zero {y : ℝ^[4]} (hy : 0 < axisymRadius4 y) :
    Δ axisymBarrier4 y - axisymBarrier4 y < 0 := by
  have hinv_c2 : ContDiffAt ℝ 2 (fun z : ℝ^[4] ↦ (axisymRadius4 z)⁻¹) y :=
    (contDiffAt_axisymRadius4 hy).inv hy.ne'
  have hc : ∀ i : Fin 4, ContDiffAt ℝ 2 (fun z : ℝ^[4] ↦ Real.cosh (z i / 2)) y :=
    fun i ↦ (contDiff_cosh_half_coord i).contDiffAt
  let f : Fin 4 → ℝ^[4] → ℝ := fun i z ↦ Real.cosh (z i / 2)
  have hsum_eq : (fun z : ℝ^[4] ↦ ∑ i : Fin 4, f i z) = ((f 0 + f 1) + f 2) + f 3 :=
    funext fun z ↦ by simp [f, Fin.sum_univ_four]
  have h01 : ContDiffAt ℝ 2 (f 0 + f 1) y := (hc 0).add (hc 1)
  have h012 : ContDiffAt ℝ 2 ((f 0 + f 1) + f 2) y := h01.add (hc 2)
  have hΔ_sum : Δ (fun z : ℝ^[4] ↦ ∑ i : Fin 4, Real.cosh (z i / 2)) y =
      ∑ i : Fin 4, Δ (fun z : ℝ^[4] ↦ Real.cosh (z i / 2)) y := by
    change Δ (fun z : ℝ^[4] ↦ ∑ i : Fin 4, f i z) y = ∑ i : Fin 4, Δ (f i) y
    rw [hsum_eq, h012.laplacian_add (hc 3), h01.laplacian_add (hc 2), (hc 0).laplacian_add (hc 1),
      Fin.sum_univ_four]
  have hΔ_add : Δ axisymBarrier4 y =
      Δ (fun z : ℝ^[4] ↦ (axisymRadius4 z)⁻¹) y +
        Δ (fun z : ℝ^[4] ↦ ∑ i : Fin 4, Real.cosh (z i / 2)) y :=
    hinv_c2.laplacian_add (ContDiffAt.sum fun i _ ↦ hc i)
  rw [hΔ_add, laplacian_inv_axisymRadius4 hy, zero_add, hΔ_sum]
  simp_rw [laplacian_cosh_half_coord]
  rw [← Finset.mul_sum]
  have hcosh_pos : 0 < ∑ i : Fin 4, Real.cosh (y i / 2) :=
    Finset.sum_pos (fun i _ ↦ Real.cosh_pos _) Finset.univ_nonempty
  dsimp only [axisymBarrier4]
  linarith [inv_pos.mpr hy]

/-- Any continuous bounded function `v : ℝ⁴ → ℝ` that is `C²` and satisfies `Δ v = v` on
`{y | 0 < axisymRadius4 y}` must vanish identically on `ℝ⁴`. -/
private lemma eq_zero_of_laplacian_eq_self_off_axis {v : ℝ^[4] → ℝ}
    (hv_cont : Continuous v) (hv_bdd : ∃ M : ℝ, ∀ y : ℝ^[4], |v y| ≤ M)
    (hv_c2 : ∀ y : ℝ^[4], 0 < axisymRadius4 y → ContDiffAt ℝ 2 v y)
    (hv_pde : ∀ y : ℝ^[4], 0 < axisymRadius4 y → Δ v y = v y) :
    ∀ y : ℝ^[4], v y = 0 := by
  obtain ⟨M₀, hM₀⟩ := hv_bdd
  set M : ℝ := max 1 M₀
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 M₀)
  have hM_le : ∀ y : ℝ^[4], |v y| ≤ M := fun y ↦ (hM₀ y).trans (le_max_right 1 M₀)
  have hle_zero_off : ∀ (w : ℝ^[4] → ℝ),
      Continuous w → (∀ y : ℝ^[4], |w y| ≤ M) →
      (∀ y : ℝ^[4], 0 < axisymRadius4 y → ContDiffAt ℝ 2 w y) →
      (∀ y : ℝ^[4], 0 < axisymRadius4 y → Δ w y = w y) →
      ∀ y : ℝ^[4], 0 < axisymRadius4 y → w y ≤ 0 := by
    intro w hw_cont hw_bdd hw_c2 hw_pde y hy
    suffices hε : ∀ ε : ℝ, 0 < ε → w y ≤ ε * axisymBarrier4 y by
      by_contra hgt; push Not at hgt
      have hB_pos : 0 < axisymBarrier4 y :=
        add_pos (inv_pos.mpr hy) (Finset.sum_pos (fun i _ ↦ Real.cosh_pos _) Finset.univ_nonempty)
      have h1 := hε (w y / (2 * axisymBarrier4 y)) (div_pos hgt (by positivity))
      have h2 : w y / (2 * axisymBarrier4 y) * axisymBarrier4 y = w y / 2 := by
        field_simp [hB_pos.ne']
      linarith
    intro ε hε
    set u : ℝ^[4] → ℝ := fun z ↦ w z - ε * axisymBarrier4 z
    set δ : ℝ := min (axisymRadius4 y / 2) (ε / (2 * M))
    have hδ_pos : 0 < δ := lt_min (half_pos hy) (div_pos hε (by positivity))
    set R : ℝ := max (‖y‖ + 1) (4 * (Real.log (4 * M / ε) + 1) + 1)
    have hR_pos : 0 < R := lt_of_lt_of_le (by linarith [norm_nonneg y]) (le_max_left _ _)
    set K : Set ℝ^[4] := closedBall (0 : ℝ^[4]) R ∩ {z : ℝ^[4] | δ ≤ axisymRadius4 z}
    have hK_comp : IsCompact K :=
      (isCompact_closedBall (0 : ℝ^[4]) R).inter_right
        (isClosed_le continuous_const continuous_axisymRadius4)
    have hy_ball : y ∈ closedBall (0 : ℝ^[4]) R :=
      mem_closedBall_zero_iff.mpr (by
        have hle := le_max_left (‖y‖ + 1) (4 * (Real.log (4 * M / ε) + 1) + 1)
        linarith)
    have hy_K : y ∈ K :=
      ⟨hy_ball, (min_le_left (axisymRadius4 y / 2) (ε / (2 * M))).trans (by linarith)⟩
    have hu_cont : ContinuousOn u K := by
      refine hw_cont.continuousOn.sub (continuousOn_const.mul ?_)
      have hinv : ContinuousOn (fun z : ℝ^[4] ↦ (axisymRadius4 z)⁻¹) K :=
        continuous_axisymRadius4.continuousOn.inv₀ fun z hz ↦ (lt_of_lt_of_le hδ_pos hz.2).ne'
      have hcosh : Continuous (fun z : ℝ^[4] ↦ ∑ i : Fin 4, Real.cosh (z i / 2)) :=
        (ContDiff.sum fun i _ ↦ contDiff_cosh_half_coord i).continuous
      exact hinv.add hcosh.continuousOn
    obtain ⟨z₀, hz₀K, hz₀max⟩ := hK_comp.exists_isMaxOn ⟨y, hy_K⟩ hu_cont
    have hz₀_rpos : 0 < axisymRadius4 z₀ := lt_of_lt_of_le hδ_pos hz₀K.2
    by_cases hu0 : u z₀ ≤ 0
    · have huy : u y ≤ 0 := (hz₀max hy_K).trans hu0
      dsimp only [u] at huy; linarith
    · push Not at hu0
      have hz₀_rgt : δ < axisymRadius4 z₀ := by
        refine lt_of_le_of_ne hz₀K.2 fun heq ↦ ?_
        have hcosh_nn : 0 ≤ ∑ i : Fin 4, Real.cosh (z₀ i / 2) :=
          Finset.sum_nonneg fun i _ ↦ (Real.cosh_pos _).le
        have hinv_ge : (2 * M) / ε ≤ (axisymRadius4 z₀)⁻¹ := by
          rw [← heq]
          have h1 := inv_anti₀ hδ_pos (min_le_right (axisymRadius4 y / 2) (ε / (2 * M)))
          rwa [inv_div] at h1
        have hB_ge : (2 * M) / ε ≤ axisymBarrier4 z₀ := by dsimp only [axisymBarrier4]; linarith
        have hεB : 2 * M ≤ ε * axisymBarrier4 z₀ := by
          have := mul_le_mul_of_nonneg_left hB_ge hε.le
          rwa [mul_div_cancel₀ _ hε.ne'] at this
        have hw_le : w z₀ ≤ M := (abs_le.mp (hw_bdd z₀)).2
        dsimp only [u] at hu0; linarith
      have hz₀_norm : ‖z₀‖ < R := by
        refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp hz₀K.1) fun heq ↦ ?_
        have hex_i : ∃ i : Fin 4, R / 2 ≤ |z₀ i| := by
          by_contra hall; push Not at hall
          have hsum : ∑ i : Fin 4, |z₀ i| ^ 2 < 4 * (R / 2) ^ 2 := by
            calc ∑ i : Fin 4, |z₀ i| ^ 2
                < ∑ _i : Fin 4, (R / 2) ^ 2 :=
                  Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
                    sq_lt_sq' (by linarith [abs_nonneg (z₀ i), hR_pos]) (hall i)
              _ = 4 * (R / 2) ^ 2 := by simp
          have hnorm_sq : ‖z₀‖ ^ 2 = ∑ i : Fin 4, |z₀ i| ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
          rw [heq] at hnorm_sq; linarith
        obtain ⟨i, hi⟩ := hex_i
        have hcosh_ge : 2 * M / ε ≤ Real.cosh (z₀ i / 2) := by
          have habs : |z₀ i / 2| = |z₀ i| / 2 := by
            rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
          have harg : Real.log (4 * M / ε) < |z₀ i / 2| := by
            have hR_ge : 4 * (Real.log (4 * M / ε) + 1) + 1 ≤ R := le_max_right _ _
            linarith
          have hexp : 4 * M / ε < Real.exp |z₀ i / 2| :=
            (Real.log_lt_iff_lt_exp (by positivity)).mp harg
          have hcosh_exp : Real.exp |z₀ i / 2| / 2 ≤ Real.cosh (z₀ i / 2) := by
            rw [Real.cosh_eq]
            rcases le_or_gt 0 (z₀ i / 2) with hnn | hneg
            · rw [abs_of_nonneg hnn]; linarith [Real.exp_pos (-(z₀ i / 2))]
            · rw [abs_of_neg hneg]; linarith [Real.exp_pos (z₀ i / 2)]
          have hdiv : 2 * M / ε = (4 * M / ε) / 2 := by ring
          linarith
        have hsum_ge : 2 * M / ε ≤ ∑ j : Fin 4, Real.cosh (z₀ j / 2) :=
          hcosh_ge.trans (Finset.single_le_sum (f := fun j : Fin 4 ↦ Real.cosh (z₀ j / 2))
            (fun j _ ↦ (Real.cosh_pos _).le) (Finset.mem_univ i))
        have hB_ge : 2 * M / ε ≤ axisymBarrier4 z₀ := by
          dsimp only [axisymBarrier4]; linarith [inv_pos.mpr hz₀_rpos]
        have hεB : 2 * M ≤ ε * axisymBarrier4 z₀ := by
          have := mul_le_mul_of_nonneg_left hB_ge hε.le
          rwa [mul_div_cancel₀ _ hε.ne'] at this
        have hw_le : w z₀ ≤ M := (abs_le.mp (hw_bdd z₀)).2
        dsimp only [u] at hu0; linarith
      have hlocMax : IsLocalMax u z₀ := by
        have hopen : IsOpen (ball (0 : ℝ^[4]) R ∩ {z : ℝ^[4] | δ < axisymRadius4 z}) :=
          isOpen_ball.inter (isOpen_lt continuous_const continuous_axisymRadius4)
        filter_upwards [hopen.mem_nhds ⟨mem_ball_zero_iff.mpr hz₀_norm, hz₀_rgt⟩] with z hz
        have hz2 : δ < axisymRadius4 z := hz.2
        exact hz₀max ⟨ball_subset_closedBall hz.1, hz2.le⟩
      have hu_c2 : ContDiffAt ℝ 2 u z₀ :=
        (hw_c2 z₀ hz₀_rpos).sub (contDiffAt_const.mul (contDiffAt_axisymBarrier4 hz₀_rpos))
      have hΔu_le : Δ u z₀ ≤ 0 := laplacian_nonpos_of_isLocalMax hu_c2 hlocMax
      have hΔu_eq : Δ u z₀ = Δ w z₀ - ε * Δ axisymBarrier4 z₀ := by
        have h1 : Δ u z₀ = Δ w z₀ - Δ (ε • axisymBarrier4) z₀ :=
          (hw_c2 z₀ hz₀_rpos).laplacian_sub
            ((contDiffAt_axisymBarrier4 hz₀_rpos).const_smul ε)
        rw [h1, laplacian_smul ε (contDiffAt_axisymBarrier4 hz₀_rpos), smul_eq_mul]
      have hB_lt := laplacian_sub_axisymBarrier4_lt_zero hz₀_rpos
      have hΔu_gt : u z₀ < Δ u z₀ := by
        rw [hΔu_eq, hw_pde z₀ hz₀_rpos]; dsimp only [u]; nlinarith
      linarith
  have hv_off : ∀ y : ℝ^[4], 0 < axisymRadius4 y → v y = 0 := fun y hy ↦ by
    have h1 := hle_zero_off v hv_cont hM_le hv_c2 hv_pde y hy
    have h2 := hle_zero_off (-v) hv_cont.neg
      (fun z ↦ by simpa only [Pi.neg_apply, abs_neg] using hM_le z)
      (fun z hz ↦ (hv_c2 z hz).neg)
      (fun z hz ↦ by rw [laplacian_neg, Pi.neg_apply, hv_pde z hz]; rfl) y hy
    simp only [Pi.neg_apply, neg_nonpos] at h2; linarith
  intro y
  have hten : Tendsto (fun k : ℕ ↦ y + (1 / ((k : ℝ) + 1)) • EuclideanSpace.single (0 : Fin 4) 1)
      atTop (𝓝 y) := by
    have h0 : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ))
        atTop (𝓝 0) := by
      simpa only [zero_smul] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const
          (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))
    simpa only [add_zero] using tendsto_const_nhds.add h0
  have hev_zero : ∀ᶠ k : ℕ in atTop,
      v (y + (1 / ((k : ℝ) + 1)) • EuclideanSpace.single (0 : Fin 4) 1) = 0 := by
    by_cases hy0 : y 0 = 0
    · refine Eventually.of_forall fun k ↦ hv_off _ ?_
      rw [axisymRadius4_pos_iff]; left
      simp only [PiLp.add_apply, PiLp.smul_apply, hy0, zero_add, smul_eq_mul,
        EuclideanSpace.single, PiLp.single_apply, ↓reduceIte, mul_one]
      positivity
    · obtain ⟨K₀, hK₀⟩ := exists_nat_one_div_lt (abs_pos.mpr hy0)
      refine eventually_atTop.mpr ⟨K₀, fun k hk ↦ hv_off _ ?_⟩
      rw [axisymRadius4_pos_iff]; left
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        EuclideanSpace.single, PiLp.single_apply, ↓reduceIte, mul_one]
      have hmono : 1 / ((k : ℝ) + 1) ≤ 1 / ((K₀ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
      intro heq
      have habs : |y 0| = 1 / ((k : ℝ) + 1) := by
        rw [show y 0 = -(1 / ((k : ℝ) + 1)) by linarith, abs_neg, abs_of_pos (by positivity)]
      linarith
  exact tendsto_nhds_unique (hv_cont.continuousAt.tendsto.comp hten)
    (tendsto_const_nhds.congr' (hev_zero.mono fun _ h ↦ h.symm))

/-- **Removable-line $C^{2,\alpha}$ upgrade on $\mathbb{R}^4$**: if $0 < \alpha < 1$,
$\varphi : \mathbb{R}^4 \to \mathbb{R}$ is bounded and globally $\alpha$-Hölder on $\mathbb{R}^4$,
is $C^2$ off the axis $\{y : r(y) = 0\}$, and solves
$-\Delta \varphi + \varphi = \lambda (\varphi - W)_+$ off the axis, then $\varphi$ is globally
$C^2$ on $\mathbb{R}^4$ and satisfies $-\Delta \varphi + \varphi = \lambda (\varphi - W)_+$
everywhere on $\mathbb{R}^4$. -/
theorem contDiff_two_and_pde_of_axisymLift4 {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {lam W : ℝ} (hlam : 0 ≤ lam) {φ : ℝ^[4] → ℝ}
    (hφ_bdd : ∃ M : ℝ, ∀ y : ℝ^[4], |φ y| ≤ M)
    (hφ_holder : MemHolder α φ)
    (hφ_c2 : ∀ y : ℝ^[4], 0 < axisymRadius4 y → ContDiffAt ℝ 2 φ y)
    (hφ_pde : ∀ y : ℝ^[4], 0 < axisymRadius4 y → -(Δ φ y) + φ y = lam * max (φ y - W) 0) :
    ContDiff ℝ 2 φ ∧ ∀ y : ℝ^[4], -(Δ φ y) + φ y = lam * max (φ y - W) 0 := by
  obtain ⟨M, hM⟩ := hφ_bdd
  set gfun : ℝ^[4] → ℝ := fun y ↦ -lam * max (φ y - W) 0
  have hlip : LipschitzWith lam.toNNReal (fun t : ℝ ↦ -lam * max (t - W) 0) := by
    refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal lam hlam,
      show (-lam * max (s - W) 0) - (-lam * max (t - W) 0) =
        -lam * (max (s - W) 0 - max (t - W) 0) by ring,
      abs_mul, abs_neg, abs_of_nonneg hlam]
    refine mul_le_mul_of_nonneg_left ?_ hlam
    rw [abs_le]
    constructor
    · rcases max_cases (t - W) (0 : ℝ) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        rcases max_cases (s - W) (0 : ℝ) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
        rw [h1, h2] <;> linarith [le_abs_self (s - t), neg_abs_le (s - t)]
    · rcases max_cases (t - W) (0 : ℝ) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        rcases max_cases (s - W) (0 : ℝ) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
        rw [h1, h2] <;> linarith [le_abs_self (s - t), neg_abs_le (s - t)]
  obtain ⟨Cφ, hCφ⟩ := hφ_holder
  have hg_holder : HolderWith (lam.toNNReal * Cφ) α gfun := by
    have h := hlip.holderWith.comp hCφ
    simpa only [NNReal.coe_one, Real.rpow_one, NNReal.rpow_one, one_mul, Function.comp_def] using h
  have hg_cont : Continuous gfun := hg_holder.continuous hα
  have hg_bdd : ∀ y : ℝ^[4], ‖gfun y‖ ≤ lam * (max 0 M + |W|) := fun y ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hlam, abs_of_nonneg (le_max_right _ _)]
    refine mul_le_mul_of_nonneg_left (max_le ?_ (by positivity)) hlam
    linarith [(abs_le.mp (hM y)).2, le_max_right (0 : ℝ) M, neg_abs_le W]
  let g : HolderSpace α ℝ^[4] ℝ :=
    HolderSpace.ofBoundedContinuousFunction
      (BoundedContinuousFunction.ofNormedAddCommGroup gfun hg_cont (lam * (max 0 M + |W|)) hg_bdd)
      (by rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup]; exact hg_holder.memHolder)
  have hg_apply : ∀ y : ℝ^[4], g y = -lam * max (φ y - W) 0 := fun y ↦ by
    rw [HolderSpace.ofBoundedContinuousFunction_apply,
      BoundedContinuousFunction.coe_ofNormedAddCommGroup]
  let u := wholeSpaceResolventL hα hα1 g
  have hu_c2 : ContDiff ℝ 2 (u : ℝ^[4] → ℝ) := u.contDiff
  have hu_pde : ∀ y : ℝ^[4], Δ (u : ℝ^[4] → ℝ) y - u y = -lam * max (φ y - W) 0 := fun y ↦ by
    rw [laplacian_sub_wholeSpaceResolventL hα hα1 g y, hg_apply y]
  set v : ℝ^[4] → ℝ := (u : ℝ^[4] → ℝ) - φ
  have hv_zero : ∀ y : ℝ^[4], v y = 0 :=
    eq_zero_of_laplacian_eq_self_off_axis
      (hu_c2.continuous.sub (hCφ.continuous hα))
      ⟨‖u‖ + max 0 M, fun y ↦ by
        have hu_le : |u y| ≤ ‖u‖ := by simpa only [Real.norm_eq_abs] using u.norm_apply_le y
        calc |u y - φ y| ≤ |u y| + |φ y| := abs_sub _ _
          _ ≤ ‖u‖ + max 0 M := add_le_add hu_le ((hM y).trans (le_max_right 0 M))⟩
      (fun y hy ↦ hu_c2.contDiffAt.sub (hφ_c2 y hy))
      (fun y hy ↦ by
        have hsub : Δ v y = Δ (u : ℝ^[4] → ℝ) y - Δ φ y :=
          hu_c2.contDiffAt.laplacian_sub (hφ_c2 y hy)
        have h1 := hu_pde y; have h2 := hφ_pde y hy
        change Δ v y = u y - φ y
        linarith)
  have hφ_eq_u : φ = (u : ℝ^[4] → ℝ) := funext fun y ↦ by
    have h0 : u y - φ y = 0 := hv_zero y
    linarith
  rw [hφ_eq_u]
  refine ⟨hu_c2, fun y ↦ ?_⟩
  have h := hu_pde y; rw [hφ_eq_u] at h; linarith

/-- **Axisymmetric radial symmetry corollary on $\mathbb{R}^4$**: let $0 < \alpha < 1$,
$\lambda > 0$, $W > 0$, and let $\varphi : \mathbb{R}^4 \to \mathbb{R}$ be nonnegative, not
identically zero, bounded, globally $\alpha$-Hölder, decaying to $0$ at infinity, invariant under
sign flips in the first three coordinates $y_0, y_1, y_2$, and a $C^2$ solution of
$-\Delta \varphi + \varphi = \lambda (\varphi - W)_+$ off the axis $\{r(y) = 0\}$. Then
$\varphi$ is globally $C^2$ and strictly positive on all of $\mathbb{R}^4$, and there exist a
vertical shift $c \in \mathbb{R}$, a $C^2$ strictly decreasing radial profile $w_{\mathrm{rad}}$,
and a unique threshold radius $a > 0$ such that
$\varphi(y) = w_{\mathrm{rad}}(\|y - (0, 0, 0, c)\|)$ for all $y \in \mathbb{R}^4$. -/
theorem exists_shift_axisym_radial_of_lift4 {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {lam W : ℝ} (hlam : 0 < lam) (hW : 0 < W) {φ : ℝ^[4] → ℝ}
    (hφ_nonneg : ∀ y : ℝ^[4], 0 ≤ φ y)
    (hφ_nontriv : ∃ y : ℝ^[4], 0 < φ y)
    (hφ_bdd : ∃ M : ℝ, ∀ y : ℝ^[4], |φ y| ≤ M)
    (hφ_holder : MemHolder α φ)
    (hφ_decay : Tendsto φ (cocompact ℝ^[4]) (𝓝 0))
    (hφ_even : ∀ (i : Fin 3) (y : ℝ^[4]),
      φ (y - (2 * y i.castSucc) • EuclideanSpace.single i.castSucc 1) = φ y)
    (hφ_c2 : ∀ y : ℝ^[4], 0 < axisymRadius4 y → ContDiffAt ℝ 2 φ y)
    (hφ_pde : ∀ y : ℝ^[4], 0 < axisymRadius4 y → -(Δ φ y) + φ y = lam * max (φ y - W) 0) :
    ContDiff ℝ 2 φ ∧
    (∀ y : ℝ^[4], 0 < φ y) ∧
    (∀ y : ℝ^[4], -(Δ φ y) + φ y = lam * max (φ y - W) 0) ∧
    ∃ (c : ℝ) (w_rad : ℝ → ℝ) (a : ℝ),
      (∀ y : ℝ^[4], φ y = w_rad ‖y - !₂[(0 : ℝ), 0, 0, c]‖) ∧
      ContDiff ℝ 2 w_rad ∧
      (∀ r : ℝ, 0 ≤ r → 0 < w_rad r) ∧
      StrictAntiOn w_rad (Ici 0) ∧
      deriv w_rad 0 = 0 ∧
      Tendsto w_rad atTop (𝓝 0) ∧
      (0 < a ∧ w_rad a = W ∧ (∀ r ∈ Ico 0 a, W < w_rad r) ∧ (∀ r ∈ Ioi a, w_rad r < W)) ∧
      (∀ r : ℝ, 0 < r →
        -(deriv (deriv w_rad) r) - (3 : ℝ) / r * deriv w_rad r + w_rad r =
          lam * max (w_rad r - W) 0) := by
  obtain ⟨hφ_c2_all, hφ_pde_all⟩ :=
    contDiff_two_and_pde_of_axisymLift4 hα hα1 hlam.le hφ_bdd hφ_holder hφ_c2 hφ_pde
  have hφ_pos : ∀ y : ℝ^[4], 0 < φ y := by
    intro y₀
    by_contra hle
    have h0 : φ y₀ = 0 := le_antisymm (not_lt.mp hle) (hφ_nonneg y₀)
    have hsuper : ∀ x ∈ (univ : Set ℝ^[4]), Δ φ x + fderiv ℝ φ x 0 ≤ (1 : ℝ) * φ x :=
      fun x _ ↦ by
        simp only [map_zero, add_zero, one_mul]
        linarith [hφ_pde_all x, mul_nonneg hlam.le (le_max_right (φ x - W) 0)]
    have hbbdd : ∀ x ∈ (univ : Set ℝ^[4]),
        (𝓝 x).IsBoundedUnder (· ≤ ·) fun _ ↦ ‖(0 : ℝ^[4])‖ := fun _ _ ↦ by
      simpa using (isBoundedUnder_const : (𝓝 _).IsBoundedUnder (· ≤ ·) fun _ ↦ (0 : ℝ))
    have heq := eqOn_const_of_laplacian_add_fderiv_le_mul_of_isMinOn
      (U := univ) (a := y₀) (b := fun _ ↦ (0 : ℝ^[4])) (c := fun _ ↦ (1 : ℝ))
      isOpen_univ (mem_univ y₀) isPreconnected_univ (fun x _ ↦ hφ_c2_all.contDiffAt)
      (fun _ _ ↦ zero_le_one) (fun _ _ ↦ isBoundedUnder_const) hbbdd hsuper h0.le
      (fun x _ ↦ by rw [h0]; exact hφ_nonneg x)
    obtain ⟨y₁, hy₁⟩ := hφ_nontriv
    have hzero : φ y₁ = 0 := by simpa [h0] using heq (mem_univ y₁)
    linarith
  obtain ⟨y₀, w_rad, a, hφ_rad, hw_c2, hw_pos, hw_anti, hw_d0, hw_dec, ha_spec, hw_ode, huniq⟩ :=
    exists_radial_profile_of_laplacian_eq_posPart (by norm_num : 1 ≤ 4) hlam hW
      hφ_c2_all hφ_pos hφ_decay hφ_pde_all
  have hy₀_coord : ∀ i : Fin 3, y₀ i.castSucc = 0 := fun i ↦ by
    have hfix : y₀ - (2 * y₀ i.castSucc) • EuclideanSpace.single i.castSucc (1 : ℝ) = y₀ :=
      huniq _ (hφ_even i y₀)
    have hcoord := congrArg (fun z : ℝ^[4] ↦ z i.castSucc) hfix
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single,
      PiLp.single_apply, ↓reduceIte, mul_one] at hcoord
    linarith
  set c : ℝ := y₀ 3
  have hy₀_eq : y₀ = !₂[(0 : ℝ), 0, 0, c] := by
    ext i; fin_cases i
    · exact hy₀_coord 0
    · exact hy₀_coord 1
    · exact hy₀_coord 2
    · rfl
  refine ⟨hφ_c2_all, hφ_pos, hφ_pde_all, c, w_rad, a, ?_, hw_c2, hw_pos, hw_anti, hw_d0,
    hw_dec, ha_spec, ?_⟩
  · intro y; rw [hφ_rad y, hy₀_eq]
  · intro r hr; simpa only [Nat.cast_ofNat, show (4 : ℝ) - 1 = 3 by norm_num] using hw_ode r hr

/-! ### Concrete positive witness for `laplacian_axisymLift4` -/

/-- Concrete positive witness for `laplacian_axisymLift4`: for the meridional function
$\psi(x_0, x_1) = x_1 \exp(-(x_0^2 + x_1^2))$, the quotient lift on $\mathbb{R}^4$ equals the
Gaussian $y \mapsto \exp(-\|y\|^2)$ off the axis, and both sides of `laplacian_axisymLift4`
evaluate explicitly to $(4 \|y\|^2 - 8) \exp(-\|y\|^2)$. -/
theorem laplacian_axisymLift4_gaussian_witness {y : ℝ^[4]} (hy : 0 < axisymRadius4 y) :
    let ψ : ℝ^[2] → ℝ := fun x ↦ x 1 * Real.exp (-(‖x‖ ^ 2))
    Δ (axisymLift4 ψ) y = Δ ψ (axisymCoords4 y) / axisymRadius4 y ∧
    Δ (axisymLift4 ψ) y = (4 * ‖y‖ ^ 2 - 8) * Real.exp (-(‖y‖ ^ 2)) := by
  intro ψ
  have hψ_c2 : ContDiff ℝ 2 ψ :=
    (EuclideanSpace.proj (1 : Fin 2)).contDiff.mul
      (Real.contDiff_exp.comp (contDiff_norm_sq ℝ).neg)
  refine ⟨laplacian_axisymLift4 hy hψ_c2.contDiffAt, ?_⟩
  have hev : axisymLift4 ψ =ᶠ[𝓝 y] fun z : ℝ^[4] ↦ Real.exp (-(‖z‖ ^ 2)) := by
    filter_upwards [isOpen_axisymRadius4_pos.mem_nhds hy] with z hz
    have hnorm : ‖axisymCoords4 z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
      simp only [axisymCoords4_apply_zero, axisymCoords4_apply_one, Real.norm_eq_abs, sq_abs,
        axisymRadius4_sq]
      ring
    simp only [axisymLift4_def, ψ, axisymCoords4_apply_one, hnorm, mul_div_cancel_left₀ _ hz.ne']
  rw [(laplacian_congr_nhds hev).eq_of_nhds]
  set ρ : ℝ → ℝ := fun s ↦ Real.exp (-s)
  have hρ_c2 : ContDiff ℝ 2 ρ := Real.contDiff_exp.comp contDiff_neg
  have hρ' : deriv ρ = fun s ↦ -Real.exp (-s) := funext fun s ↦ by
    simpa only [mul_neg, mul_one] using (hasDerivAt_neg s).exp.deriv
  have hρ'' : deriv (deriv ρ) = fun s ↦ Real.exp (-s) := funext fun s ↦ by
    rw [hρ']
    have hd : HasDerivAt (fun t : ℝ ↦ -Real.exp (-t)) (Real.exp (-s)) s := by
      simpa only [mul_neg, mul_one, neg_neg] using (hasDerivAt_neg s).exp.fun_neg
    exact hd.deriv
  have h := hρ_c2.contDiffAt.laplacian_comp_norm_sq (x := y)
  rw [finrank_euclideanSpace_fin, hρ'', hρ'] at h
  change Δ (fun z : ℝ^[4] ↦ ρ (‖z‖ ^ 2)) y = _
  rw [h]
  norm_num; ring

end AxisymLift4

end PDE
