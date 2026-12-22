/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.HilbertStiefel.Geodesics
public import Mathlib.Basic.ENNReal.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Intrinsic Riemannian Distance and Unconditional Injectivity Radius Bounds on $S_K(E)$

Intrinsic Riemannian arc-length distance, normal-ball injectivity predicates, and unconditional
injectivity radius results on the $K$-frame Hilbert–Stiefel manifold $S_K(E)$, proved
completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Intrinsic Riemannian distance and normal-ball radius**: $C^1$ Riemannian arc-length
   distance `stiefelDist E K Φ₁ Φ₂` on $S_K(E)$, lower bound by the ambient chord distance
   $\|\Phi_2 - \Phi_1\|_{E^K}$, upper bound $\|\Psi\|_{E^K}$ along radial geodesics
   $\exp_\Phi(\Psi)$, normal-ball injectivity predicate `IsNormalBallRadius`, and the canonical
   injectivity radius predicate `IsInjectivityRadius`.
2. **Unconditional rank-1 geodesics, closed-geodesic upper bound, $K = 1$ base case, and
   sharpness**: uniqueness `isInjectivityRadius_unique`, closed-form rank-1 great-circle
   geodesics `hilbertStiefelExp_rankOne`, unconditional closed-geodesic upper bound
   `not_isNormalBallRadius_of_pi_lt` showing $\exp_\Phi(\pi W) = \exp_\Phi(-\pi W)$ whenever
   $\mathrm{rank}_{\mathbb{R}}(E) \ge K + 1$, unconditional unit-sphere base case
   `isInjectivityRadius_hilbertStiefel_one_pi` for $K = 1$, and sharpness counterexamples at
   $K = 0$ and $\dim E = K = 1$.

## Main declarations

* `HilbertStiefel.stiefelDist`, `HilbertStiefel.stiefelDist_def`,
  `HilbertStiefel.IsNormalBallRadius`, `HilbertStiefel.isNormalBallRadius_def`,
  `HilbertStiefel.IsInjectivityRadius`, `HilbertStiefel.isInjectivityRadius_def`,
  `HilbertStiefel.isInjectivityRadius_unique`, `HilbertStiefel.norm_sub_le_stiefelDist`,
  `HilbertStiefel.stiefelDist_exp_le`.
* `HilbertStiefel.hilbertStiefelExpCurve_rankOne`, `HilbertStiefel.hilbertStiefelExp_rankOne`,
  `HilbertStiefel.hilbertStiefelExp_two_real_pi_eq_neg`,
  `HilbertStiefel.not_isNormalBallRadius_of_pi_lt`,
  `HilbertStiefel.not_isInjectivityRadius_of_pi_lt`,
  `HilbertStiefel.isInjectivityRadius_hilbertStiefel_one_pi`,
  `HilbertStiefel.isNormalBallRadius_hilbertStiefel_zero`,
  `HilbertStiefel.not_isInjectivityRadius_hilbertStiefel_zero_pi`,
  `HilbertStiefel.isNormalBallRadius_hilbertStiefel_one_real`,
  `HilbertStiefel.not_isInjectivityRadius_hilbertStiefel_one_real_pi`.

## References

* Harshwardhan Praveen, Jacob Brown, Christopher Earls, *chebgreen: Learning and Interpolating
  Continuous Empirical Green's Functions from Data*, arXiv:2501.18715 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Topology
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold Matrix
open scoped Matrix.Norms.Frobenius

namespace HilbertStiefel

universe u

private lemma eq_of_sq_eq_sq_nonneg {a b : ℝ} (h : a ^ 2 = b ^ 2) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a = b :=
  le_antisymm (le_of_sq_le_sq h.le hb) (le_of_sq_le_sq h.symm.le ha)

/-! ### 1. Intrinsic Riemannian Distance and Injectivity Radius on $S_K(E)$ -/

section DistanceAndInjectivityRadius

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (K : ℕ)

/-- Intrinsic Riemannian arc-length distance $d_{S_K(E)}(\Phi_1, \Phi_2) \in [0, \infty]$ on
$S_K(E)$ induced by the ambient Hilbert metric on $E^K$:
$$d_{S_K(E)}(\Phi_1, \Phi_2) = \inf \Bigl\{ \int_0^1 \|\gamma'(t)\|_{E^K}\,dt \;\Big|\;
\gamma \in C^1(\mathbb{R}, E^K),\; \gamma([0, 1]) \subseteq S_K(E),\;
\gamma(0) = \Phi_1,\; \gamma(1) = \Phi_2 \Bigr\}.$$ -/
noncomputable def stiefelDist (Φ₁ Φ₂ : PiLp 2 (fun _ : Fin K ↦ E)) : ℝ≥0∞ :=
  sInf { d : ℝ≥0∞ | ∃ γ : ℝ → PiLp 2 (fun _ : Fin K ↦ E),
    ContDiff ℝ 1 γ ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ stiefelSet E K) ∧
      γ 0 = Φ₁ ∧ γ 1 = Φ₂ ∧
      d = ENNReal.ofReal (∫ t in (0 : ℝ)..1, ‖deriv γ t‖) }

/-- Definitional expansion of `HilbertStiefel.stiefelDist`. -/
theorem stiefelDist_def (Φ₁ Φ₂ : PiLp 2 (fun _ : Fin K ↦ E)) :
    stiefelDist E K Φ₁ Φ₂ =
      sInf { d : ℝ≥0∞ | ∃ γ : ℝ → PiLp 2 (fun _ : Fin K ↦ E),
        ContDiff ℝ 1 γ ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ stiefelSet E K) ∧
          γ 0 = Φ₁ ∧ γ 1 = Φ₂ ∧
          d = ENNReal.ofReal (∫ t in (0 : ℝ)..1, ‖deriv γ t‖) } := rfl

/-- A nonnegative radius $r \ge 0$ is a *normal-ball radius* on $S_K(E)$ if at every basepoint
$\Phi \in S_K(E)$:
1. the Riemannian exponential map $\exp_\Phi$ is injective on the open tangent ball
   $B_r(0) \subset T_\Phi S_K(E)$;
2. every radial geodesic $\gamma_{\Phi, \Psi}$ with $\Psi \in T_\Phi S_K(E)$ and $\|\Psi\| < r$ is
   distance-minimizing: $d_{S_K(E)}(\Phi, \exp_\Phi(\Psi)) = \|\Psi\|$; and
3. the differential $D\exp_\Phi(\Psi)$ is injective on $T_\Phi S_K(E)$ for every
   $\Psi \in T_\Phi S_K(E)$ with $\|\Psi\| < r$ (no conjugate points inside radius $r$). -/
def IsNormalBallRadius (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ Φ ∈ stiefelSet E K,
    (∀ Ψ₁ ∈ tangentSubmodule E K Φ, ∀ Ψ₂ ∈ tangentSubmodule E K Φ,
      ‖Ψ₁‖ < r → ‖Ψ₂‖ < r → hilbertStiefelExp Φ Ψ₁ = hilbertStiefelExp Φ Ψ₂ → Ψ₁ = Ψ₂) ∧
    (∀ Ψ ∈ tangentSubmodule E K Φ, ‖Ψ‖ < r →
      stiefelDist E K Φ (hilbertStiefelExp Φ Ψ) = ENNReal.ofReal ‖Ψ‖) ∧
    (∀ Ψ ∈ tangentSubmodule E K Φ, ‖Ψ‖ < r →
      ∀ v ∈ tangentSubmodule E K Φ, fderiv ℝ (hilbertStiefelExp Φ) Ψ v = 0 → v = 0)

/-- Definitional expansion of `HilbertStiefel.IsNormalBallRadius`. -/
theorem isNormalBallRadius_def (r : ℝ) :
    IsNormalBallRadius E K r ↔
      0 ≤ r ∧ ∀ Φ ∈ stiefelSet E K,
        (∀ Ψ₁ ∈ tangentSubmodule E K Φ, ∀ Ψ₂ ∈ tangentSubmodule E K Φ,
          ‖Ψ₁‖ < r → ‖Ψ₂‖ < r → hilbertStiefelExp Φ Ψ₁ = hilbertStiefelExp Φ Ψ₂ → Ψ₁ = Ψ₂) ∧
        (∀ Ψ ∈ tangentSubmodule E K Φ, ‖Ψ‖ < r →
          stiefelDist E K Φ (hilbertStiefelExp Φ Ψ) = ENNReal.ofReal ‖Ψ‖) ∧
        (∀ Ψ ∈ tangentSubmodule E K Φ, ‖Ψ‖ < r →
          ∀ v ∈ tangentSubmodule E K Φ, fderiv ℝ (hilbertStiefelExp Φ) Ψ v = 0 → v = 0) :=
  Iff.rfl

/-- The intrinsic Riemannian injectivity radius $r_{\mathrm{inj}}(S_K(E))$ equals
$r \in \mathbb{R}_{\ge 0}$ iff $r$ is a normal-ball radius of $S_K(E)$ and is the supremum of all
normal-ball radii of $S_K(E)$ (every strictly larger $R > r$ fails to be a normal-ball radius). -/
def IsInjectivityRadius (r : ℝ) : Prop :=
  IsNormalBallRadius E K r ∧ ∀ R : ℝ, IsNormalBallRadius E K R → R ≤ r

/-- Definitional expansion of `HilbertStiefel.IsInjectivityRadius`. -/
theorem isInjectivityRadius_def (r : ℝ) :
    IsInjectivityRadius E K r ↔
      IsNormalBallRadius E K r ∧ ∀ R : ℝ, IsNormalBallRadius E K R → R ≤ r := Iff.rfl

@[simp, grind =]
theorem isInjectivityRadius_iff (r : ℝ) :
    IsInjectivityRadius E K r ↔
      IsNormalBallRadius E K r ∧ ∀ R : ℝ, IsNormalBallRadius E K R → R ≤ r := Iff.rfl

/-- Uniqueness of the Riemannian injectivity radius of $S_K(E)$. -/
theorem isInjectivityRadius_unique {r₁ r₂ : ℝ}
    (h₁ : IsInjectivityRadius E K r₁) (h₂ : IsInjectivityRadius E K r₂) :
    r₁ = r₂ :=
  le_antisymm (h₂.2 r₁ h₁.1) (h₁.2 r₂ h₂.1)

end DistanceAndInjectivityRadius

section DistanceBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : ℕ}

/-- Every $C^1$ curve $\gamma$ from $\Phi_1$ to $\Phi_2$ has arc length at least the ambient
Hilbert chord distance $\|\Phi_2 - \Phi_1\|_{E^K}$. -/
theorem norm_sub_le_stiefelDist (Φ₁ Φ₂ : PiLp 2 (fun _ : Fin K ↦ E)) :
    ENNReal.ofReal ‖Φ₂ - Φ₁‖ ≤ stiefelDist E K Φ₁ Φ₂ := by
  refine le_sInf ?_
  rintro _ ⟨γ, hsm, _, h0, h1, rfl⟩
  refine ENNReal.ofReal_le_ofReal ?_
  let u : PiLp 2 (fun _ : Fin K ↦ E) := Φ₂ - Φ₁
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ ⟪u, γ s⟫_ℝ) ⟪u, deriv γ t⟫_ℝ t := fun t _ ↦
    (HasDerivAt.inner ℝ (hasDerivAt_const t u)
      ((hsm.differentiable one_ne_zero).differentiableAt).hasDerivAt).congr_deriv (by simp)
  have hcont_deriv : Continuous fun t : ℝ ↦ deriv γ t :=
    hsm.continuous_deriv (by norm_num : (1 : ℕ∞ω) ≤ 1)
  have hint_inner : IntervalIntegrable (fun t : ℝ ↦ ⟪u, deriv γ t⟫_ℝ)
      MeasureTheory.volume 0 1 :=
    (continuous_const.inner hcont_deriv).intervalIntegrable 0 1
  have hftc : ∫ t in (0 : ℝ)..1, ⟪u, deriv γ t⟫_ℝ = ‖u‖ ^ 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_inner, h1, h0,
      ← inner_sub_right, real_inner_self_eq_norm_sq]
  have hint_norm : IntervalIntegrable (fun t : ℝ ↦ ‖u‖ * ‖deriv γ t‖)
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul hcont_deriv.norm).intervalIntegrable 0 1
  have hmono : ∫ t in (0 : ℝ)..1, ⟪u, deriv γ t⟫_ℝ ≤
      ∫ t in (0 : ℝ)..1, ‖u‖ * ‖deriv γ t‖ :=
    intervalIntegral.integral_mono_on zero_le_one hint_inner hint_norm
      fun t _ ↦ real_inner_le_norm u (deriv γ t)
  rw [hftc, intervalIntegral.integral_const_mul] at hmono
  by_cases hu : ‖u‖ = 0
  · rw [hu]; exact intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
    rw [sq] at hmono; exact le_of_mul_le_mul_left hmono hu_pos

/-- Radial geodesic distance upper bound: for any $\Phi \in S_K(E)$ and
$\Psi \in T_\Phi S_K(E)$, $d_{S_K(E)}(\Phi, \exp_\Phi(\Psi)) \le \|\Psi\|_{E^K}$. -/
theorem stiefelDist_exp_le {Φ Ψ : PiLp 2 (fun _ : Fin K ↦ E)}
    (hΦ : Φ ∈ stiefelSet E K) (hΨ : Ψ ∈ tangentSubmodule E K Φ) :
    stiefelDist E K Φ (hilbertStiefelExp Φ Ψ) ≤ ENNReal.ofReal ‖Ψ‖ := by
  refine sInf_le ⟨hilbertStiefelExpCurve Φ Ψ, ?_, fun t _ ↦ hilbertStiefelExpCurve_mem hΦ hΨ t,
    hilbertStiefelExpCurve_zero Φ Ψ, (hilbertStiefelExp_def Φ Ψ).symm, ?_⟩
  · have hcurve : hilbertStiefelExpCurve Φ Ψ = fun t : ℝ ↦ hilbertStiefelExp Φ (t • Ψ) :=
      funext fun t ↦ (hilbertStiefelExp_smul_eq_curve Φ Ψ t).symm
    rw [hcurve]; exact (contDiff_hilbertStiefelExp_right Φ).comp (contDiff_id.smul contDiff_const)
  · have hspeed : ∀ t : ℝ, ‖deriv (hilbertStiefelExpCurve Φ Ψ) t‖ = ‖Ψ‖ := fun t ↦ by
      rw [(hasDerivAt_hilbertStiefelExpCurve Φ Ψ t).deriv]; exact norm_hilbertStiefelExpVel hΦ hΨ t
    simp only [hspeed, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]

end DistanceBounds

/-! ### 2. Unconditional Rank-1 Geodesics, Closed-Geodesic Upper Bound, Base Case, and Sharpness -/

section UnconditionalResults

private lemma rect_exp_intertwine {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (D : Matrix m n ℝ) (X : Matrix n n ℝ) (Y : Matrix m m ℝ)
    (h : D * X = Y * D) :
    D * NormedSpace.exp X = NormedSpace.exp Y * D := by
  have hpow : ∀ k : ℕ, D * X ^ k = Y ^ k * D := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ← pow_succ]
  let L : Matrix n n ℝ →L[ℝ] Matrix m n ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ D * M, map_add' := Matrix.mul_add D, map_smul' := Matrix.mul_smul D }
  let R : Matrix m m ℝ →L[ℝ] Matrix m n ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M * D, map_add' := fun A B ↦ Matrix.add_mul A B D,
      map_smul' := fun c A ↦ Matrix.smul_mul c A D }
  rw [NormedSpace.exp_eq_tsum ℝ, NormedSpace.exp_eq_tsum ℝ]
  change L (∑' k : ℕ, (Nat.factorial k : ℝ)⁻¹ • X ^ k) =
    R (∑' k : ℕ, (Nat.factorial k : ℝ)⁻¹ • Y ^ k)
  rw [L.map_tsum (NormedSpace.expSeries_summable' X),
    R.map_tsum (NormedSpace.expSeries_summable' Y)]
  refine tsum_congr fun k ↦ ?_
  simp only [L, R, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    map_smul, hpow k]

private lemma exp_rotMat (t : ℝ) :
    NormedSpace.exp (t • (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)) =
      !![Real.cos t, -Real.sin t; Real.sin t, Real.cos t] := by
  let B₀ : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
  let rotMat : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun u ↦ Real.cos u • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin u • B₀
  have hrot_eq : ∀ u : ℝ, rotMat u = !![Real.cos u, -Real.sin u; Real.sin u, Real.cos u] :=
    fun u ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [rotMat, B₀]
  have hcomm : ∀ u : ℝ, B₀ * rotMat u = rotMat u * B₀ := fun u ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rotMat, B₀, Matrix.mul_apply]
  have hderiv_rot : ∀ u : ℝ, HasDerivAt rotMat (rotMat u * B₀) u := fun u ↦ by
    have h1 := (Real.hasDerivAt_cos u).smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)
    have h2 := (Real.hasDerivAt_sin u).smul_const B₀
    refine (h1.add h2).congr_deriv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [rotMat, B₀, Matrix.mul_apply]
  let H : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ NormedSpace.exp (s • B₀) * rotMat (t - s)
  have hderiv_H : ∀ s : ℝ, HasDerivAt H 0 s := fun s ↦ by
    have hF := hasDerivAt_exp_smul_const (𝕂 := ℝ) B₀ s
    have hcos : HasDerivAt (fun u : ℝ ↦ Real.cos (t - u) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        ((-Real.sin (t - s) * (-1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) s :=
      ((Real.hasDerivAt_cos (t - s)).comp s ((hasDerivAt_id s).const_sub t)).smul_const _
    have hsin : HasDerivAt (fun u : ℝ ↦ Real.sin (t - u) • B₀)
        ((Real.cos (t - s) * (-1)) • B₀) s :=
      ((Real.hasDerivAt_sin (t - s)).comp s ((hasDerivAt_id s).const_sub t)).smul_const _
    have hG : HasDerivAt (fun u : ℝ ↦ rotMat (t - u)) (-(rotMat (t - s) * B₀)) s := by
      refine (hcos.add hsin).congr_deriv ?_
      ext i j; fin_cases i <;> fin_cases j <;> simp [rotMat, B₀, Matrix.mul_apply]
    refine (hF.mul hG).congr_deriv ?_
    rw [Matrix.mul_neg, Matrix.mul_assoc, ← hcomm (t - s), ← Matrix.mul_assoc, add_neg_cancel]
  have hconst : H t = H 0 := is_const_of_deriv_eq_zero
    (fun s ↦ (hderiv_H s).differentiableAt) (fun s ↦ (hderiv_H s).deriv) t 0
  have hrot0 : rotMat 0 = 1 := by rw [hrot_eq 0]; ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [← hrot_eq t]
  simpa only [H, sub_self, hrot0, Matrix.mul_one, zero_smul, NormedSpace.exp_zero,
    Matrix.one_mul, sub_zero] using hconst

/-- Exact closed-form geodesic along any rank-1 unit tangent direction: for $\Phi \in S_K(E)$,
$k_0 \in \mathrm{Fin}\ K$, and a unit vector $u \in E$ orthogonal to all columns of $\Phi$,
$$\gamma_{\Phi, W}(t)_k = \begin{cases}
\cos(t)\,\Phi_{k_0} + \sin(t)\,u, & k = k_0, \\
\Phi_k, & k \ne k_0,
\end{cases}$$
where $W_k = u$ if $k = k_0$ and $0$ otherwise. -/
theorem hilbertStiefelExpCurve_rankOne {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} {Φ : PiLp 2 (fun _ : Fin K ↦ E)}
    (_hΦ : Φ ∈ stiefelSet E K) (k₀ : Fin K) {u : E}
    (hu_norm : ‖u‖ = 1) (hu_orth : ∀ i : Fin K, ⟪Φ i, u⟫_ℝ = 0) (t : ℝ) :
    let W : PiLp 2 (fun _ : Fin K ↦ E) := WithLp.toLp 2 fun j : Fin K ↦ if j = k₀ then u else 0
    hilbertStiefelExpCurve Φ W t =
      WithLp.toLp 2 fun k : Fin K ↦
        if k = k₀ then Real.cos t • Φ k₀ + Real.sin t • u else Φ k := by
  intro W
  have hΦW : outerProd Φ W = 0 := by
    ext i j; by_cases hj : j = k₀ <;> simp [outerProd_apply, W, hj, hu_orth i]
  have hWW : outerProd W W = Matrix.of fun i j : Fin K ↦ if i = k₀ ∧ j = k₀ then 1 else 0 := by
    ext i j
    by_cases hi : i = k₀ <;> by_cases hj : j = k₀ <;> simp [outerProd_apply, W, hi, hj, hu_norm]
  let B₀ : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
  let D : Matrix (Fin K ⊕ Fin K) (Fin 2) ℝ := Matrix.of fun r c ↦ match r, c with
    | Sum.inl i, 0 => if i = k₀ then 1 else 0
    | Sum.inr i, 1 => if i = k₀ then 1 else 0
    | _, _ => 0
  have hinter₀ : geodesicBlock Φ W * D = D * B₀ := by
    rw [geodesicBlock_def]
    ext (i | i) c <;> fin_cases c <;>
      simp [D, B₀, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, hΦW, hWW]
  have hexp₀ := rect_exp_intertwine D (t • B₀) (t • geodesicBlock Φ W)
    (by rw [Matrix.smul_mul, Matrix.mul_smul, hinter₀])
  rw [exp_rotMat] at hexp₀
  have hcol_k₀_1 : ∀ i : Fin K,
      (NormedSpace.exp (t • geodesicBlock Φ W)).toBlocks₁₁ i k₀ =
        if i = k₀ then Real.cos t else 0 := fun i ↦ by
    have hij := congrFun (congrFun hexp₀ (Sum.inl i)) 0
    have hmul : (NormedSpace.exp (t • geodesicBlock Φ W) * D) (Sum.inl i) 0 =
        NormedSpace.exp (t • geodesicBlock Φ W) (Sum.inl i) (Sum.inl k₀) := by
      simp [D, Matrix.mul_apply, Fintype.sum_sum_type]
    rw [hmul] at hij
    have hrhs : (D * !![Real.cos t, -Real.sin t; Real.sin t, Real.cos t]) (Sum.inl i) 0 =
        if i = k₀ then Real.cos t else 0 := by
      simp [D, Matrix.mul_apply, Fin.sum_univ_two]
    exact hij.symm.trans hrhs
  have hcol_k₀_2 : ∀ i : Fin K,
      (NormedSpace.exp (t • geodesicBlock Φ W)).toBlocks₂₁ i k₀ =
        if i = k₀ then Real.sin t else 0 := fun i ↦ by
    have hij := congrFun (congrFun hexp₀ (Sum.inr i)) 0
    have hmul : (NormedSpace.exp (t • geodesicBlock Φ W) * D) (Sum.inr i) 0 =
        NormedSpace.exp (t • geodesicBlock Φ W) (Sum.inr i) (Sum.inl k₀) := by
      simp [D, Matrix.mul_apply, Fintype.sum_sum_type]
    rw [hmul] at hij
    have hrhs : (D * !![Real.cos t, -Real.sin t; Real.sin t, Real.cos t]) (Sum.inr i) 0 =
        if i = k₀ then Real.sin t else 0 := by
      simp [D, Matrix.mul_apply, Fin.sum_univ_two]
    exact hij.symm.trans hrhs
  have hcol_ne : ∀ j : Fin K, j ≠ k₀ →
      (∀ i : Fin K, (NormedSpace.exp (t • geodesicBlock Φ W)).toBlocks₁₁ i j =
        if i = j then 1 else 0) ∧
      (∀ i : Fin K, (NormedSpace.exp (t • geodesicBlock Φ W)).toBlocks₂₁ i j =
        if i = j then t else 0) := fun j hj ↦ by
    let N₀ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
    let E_j : Matrix (Fin K ⊕ Fin K) (Fin 2) ℝ := Matrix.of fun r c ↦ match r, c with
      | Sum.inl i, 0 => if i = j then 1 else 0
      | Sum.inr i, 1 => if i = j then 1 else 0
      | _, _ => 0
    have hinter_j : geodesicBlock Φ W * E_j = E_j * N₀ := by
      rw [geodesicBlock_def]
      ext (i | i) c <;> fin_cases c <;>
        simp [E_j, N₀, Matrix.mul_apply, Fintype.sum_sum_type, hΦW, hWW, hj,
          Matrix.one_apply, Fin.sum_univ_two]
    have hN₀sq : (t • N₀) ^ 2 = 0 := by
      rw [sq]; ext a b; fin_cases a <;> fin_cases b <;> simp [N₀, Matrix.mul_apply]
    have hexpN₀ : NormedSpace.exp (t • N₀) = 1 + t • N₀ := by
      rw [NormedSpace.exp_eq_tsum ℝ]
      have hfin : (∑' m : ℕ, (Nat.factorial m : ℝ)⁻¹ • (t • N₀) ^ m) =
          ∑ m ∈ Finset.range 2, (Nat.factorial m : ℝ)⁻¹ • (t • N₀) ^ m := by
        refine tsum_eq_sum fun m hm ↦ ?_
        obtain ⟨q, rfl⟩ : ∃ q, m = 2 + q :=
          ⟨m - 2, by simp only [Finset.mem_range, not_lt] at hm; omega⟩
        rw [pow_add, hN₀sq, Matrix.zero_mul, smul_zero]
      dsimp only; rw [hfin, Finset.sum_range_succ, Finset.sum_range_one]; simp
    have hexp_j := rect_exp_intertwine E_j (t • N₀) (t • geodesicBlock Φ W)
      (by rw [Matrix.smul_mul, Matrix.mul_smul, hinter_j])
    rw [hexpN₀] at hexp_j
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have hij := congrFun (congrFun hexp_j (Sum.inl i)) 0
      have hmul : (NormedSpace.exp (t • geodesicBlock Φ W) * E_j) (Sum.inl i) 0 =
          NormedSpace.exp (t • geodesicBlock Φ W) (Sum.inl i) (Sum.inl j) := by
        simp [E_j, Matrix.mul_apply, Fintype.sum_sum_type]
      rw [hmul] at hij
      have hrhs : (E_j * ((1 : Matrix (Fin 2) (Fin 2) ℝ) + t • N₀)) (Sum.inl i) 0 =
          if i = j then 1 else 0 := by
        simp [E_j, N₀, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
      exact hij.symm.trans hrhs
    · have hij := congrFun (congrFun hexp_j (Sum.inr i)) 0
      have hmul : (NormedSpace.exp (t • geodesicBlock Φ W) * E_j) (Sum.inr i) 0 =
          NormedSpace.exp (t • geodesicBlock Φ W) (Sum.inr i) (Sum.inl j) := by
        simp [E_j, Matrix.mul_apply, Fintype.sum_sum_type]
      rw [hmul] at hij
      have hrhs : (E_j * ((1 : Matrix (Fin 2) (Fin 2) ℝ) + t • N₀)) (Sum.inr i) 0 =
          if i = j then t else 0 := by
        simp [E_j, N₀, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
      exact hij.symm.trans hrhs
  rw [hilbertStiefelExpCurve_def]; dsimp only
  rw [hΦW, smul_zero, neg_zero, NormedSpace.exp_zero, rightMatMul_one]
  ext k; simp only [PiLp.add_apply, rightMatMul_apply]
  by_cases hk : k = k₀
  · subst hk; simp [hcol_k₀_1, hcol_k₀_2, W]
  · obtain ⟨h1, h2⟩ := hcol_ne k hk; simp [h1, h2, W, hk, Ne.symm hk]

/-- Exact closed-form exponential map along any rank-1 unit tangent direction. -/
theorem hilbertStiefelExp_rankOne {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} {Φ : PiLp 2 (fun _ : Fin K ↦ E)}
    (hΦ : Φ ∈ stiefelSet E K) (k₀ : Fin K) {u : E}
    (hu_norm : ‖u‖ = 1) (hu_orth : ∀ i : Fin K, ⟪Φ i, u⟫_ℝ = 0) (t : ℝ) :
    let W : PiLp 2 (fun _ : Fin K ↦ E) := WithLp.toLp 2 fun j : Fin K ↦ if j = k₀ then u else 0
    hilbertStiefelExp Φ (t • W) =
      WithLp.toLp 2 fun k : Fin K ↦
        if k = k₀ then Real.cos t • Φ k₀ + Real.sin t • u else Φ k := by
  intro W; rw [hilbertStiefelExp_smul_eq_curve]
  exact hilbertStiefelExpCurve_rankOne hΦ k₀ hu_norm hu_orth t

/-- Explicit antipodal geodesic witness on $S_1(\mathbb{R}^2)$: for $\Phi = (e_0)$ and unit tangent
vector $W = (e_1)$, $\exp_\Phi(\pi W) = -\Phi$ and $\exp_\Phi(\pi W) = \exp_\Phi(-\pi W)$. -/
theorem hilbertStiefelExp_two_real_pi_eq_neg :
    let E₂ := EuclideanSpace ℝ (Fin 2)
    let Φ : PiLp 2 (fun _ : Fin 1 ↦ E₂) :=
      WithLp.toLp 2 fun _ : Fin 1 ↦ EuclideanSpace.basisFun (Fin 2) ℝ 0
    let W : PiLp 2 (fun _ : Fin 1 ↦ E₂) :=
      WithLp.toLp 2 fun _ : Fin 1 ↦ EuclideanSpace.basisFun (Fin 2) ℝ 1
    hilbertStiefelExp Φ (Real.pi • W) = -Φ ∧
      hilbertStiefelExp Φ (Real.pi • W) = hilbertStiefelExp Φ ((-Real.pi) • W) := by
  intro E₂ Φ W
  have hΦ : Φ ∈ stiefelSet E₂ 1 := by
    rw [mem_stiefelSet_iff]; ext i j; fin_cases i; fin_cases j
    have h00 : ⟪Φ 0, Φ 0⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq,
        (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one 0, one_pow]
    simpa [outerProd_apply, Matrix.one_apply] using h00
  let u : E₂ := EuclideanSpace.basisFun (Fin 2) ℝ 1
  have hu_norm : ‖u‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one 1
  have hu_orth : ∀ i : Fin 1, ⟪Φ i, u⟫_ℝ = 0 := fun i ↦ by
    fin_cases i
    exact (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.inner_eq_zero
      (by decide : (0 : Fin 2) ≠ 1)
  have hW_eq : W = WithLp.toLp 2 fun j : Fin 1 ↦ if j = 0 then u else 0 := by
    ext j; fin_cases j; rfl
  have hpos := hilbertStiefelExp_rankOne hΦ 0 hu_norm hu_orth Real.pi
  have hneg := hilbertStiefelExp_rankOne hΦ 0 hu_norm hu_orth (-Real.pi)
  rw [← hW_eq] at hpos hneg
  have hpi : hilbertStiefelExp Φ (Real.pi • W) = -Φ := by rw [hpos]; ext j; fin_cases j; simp
  have hnpi : hilbertStiefelExp Φ ((-Real.pi) • W) = -Φ := by rw [hneg]; ext j; fin_cases j; simp
  exact ⟨hpi, hpi.trans hnpi.symm⟩

private lemma exists_stiefel_and_ortho_of_rank {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : ℕ) (hrank : (K + 1 : Cardinal) ≤ Module.rank ℝ E) :
    ∃ (Φ : PiLp 2 (fun _ : Fin K ↦ E)) (u : E),
      Φ ∈ stiefelSet E K ∧ ‖u‖ = 1 ∧ ∀ i : Fin K, ⟪Φ i, u⟫_ℝ = 0 := by
  obtain ⟨b, -, hb_span, hb_lin⟩ := exists_linearIndependent ℝ (Set.univ : Set E)
  have hcard : (K + 1 : Cardinal) ≤ Cardinal.mk b := by
    have hrank_eq : Module.rank ℝ E = Cardinal.mk b := by
      rw [← rank_top ℝ E, ← Submodule.span_univ, ← hb_span, rank_span_set hb_lin]
    rwa [← hrank_eq]
  have hle : Cardinal.lift.{u, 0} (Cardinal.mk (Fin (K + 1))) ≤
      Cardinal.lift.{0, u} (Cardinal.mk b) := by
    rw [Cardinal.mk_fin, Cardinal.lift_natCast]; simpa using hcard
  obtain ⟨f⟩ := Cardinal.lift_mk_le'.mp hle
  let v : Fin (K + 1) → E := fun j ↦ (f j : E)
  have hv_lin : LinearIndependent ℝ v := hb_lin.comp f f.injective
  let V : Submodule ℝ E := Submodule.span ℝ (Set.range v)
  have hV_fin : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
  have hV_rank : Module.finrank ℝ V = K + 1 := by rw [finrank_span_eq_card hv_lin, Fintype.card_fin]
  let ob := (stdOrthonormalBasis ℝ V).reindex (finCongr hV_rank)
  let Φ : PiLp 2 (fun _ : Fin K ↦ E) := WithLp.toLp 2 fun j : Fin K ↦ (ob j.castSucc : E)
  let u : E := (ob (Fin.last K) : E)
  refine ⟨Φ, u, ?_, ob.orthonormal.norm_eq_one (Fin.last K), fun i ↦ ?_⟩
  · rw [mem_stiefelSet_iff]; ext i j; simp only [outerProd_apply, Φ]
    change ⟪(ob i.castSucc : V), (ob j.castSucc : V)⟫_ℝ = _
    rw [orthonormal_iff_ite.mp ob.orthonormal i.castSucc j.castSucc]
    simp [Fin.ext_iff, Matrix.one_apply]
  · simp only [Φ, u]
    change ⟪(ob i.castSucc : V), (ob (Fin.last K) : V)⟫_ℝ = 0
    rw [orthonormal_iff_ite.mp ob.orthonormal i.castSucc (Fin.last K)]
    simp [Fin.castSucc_ne_last i]

/-- **Unconditional Closed-Geodesic Upper Bound $r_{\mathrm{inj}}(S_K(E)) \le \pi$**: for every
real inner product space $E$, every $K \ge 1$ (`[NeZero K]`), and every rank
$(K + 1 : \mathrm{Cardinal}) \le \mathrm{Module.rank}\ \mathbb{R}\ E$, no radius $R > \pi$ can be
a normal-ball radius of $S_K(E)$, because unit-speed rank-1 great circles satisfy
$\exp_\Phi(\pi W) = \exp_\Phi(-\pi W)$ with $\|\pi W\|_{E^K} = \|-\pi W\|_{E^K} = \pi < R$. -/
theorem not_isNormalBallRadius_of_pi_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : ℕ) [NeZero K]
    (hrank : (K + 1 : Cardinal) ≤ Module.rank ℝ E) {R : ℝ} (hR : Real.pi < R) :
    ¬ IsNormalBallRadius E K R := by
  intro ⟨_, hball⟩
  obtain ⟨Φ, u, hΦ, hu_norm, hu_orth⟩ := exists_stiefel_and_ortho_of_rank K hrank
  let k₀ : Fin K := ⟨0, Nat.pos_of_ne_zero (NeZero.ne K)⟩
  let W : PiLp 2 (fun _ : Fin K ↦ E) := WithLp.toLp 2 fun j : Fin K ↦ if j = k₀ then u else 0
  have hu_orth' : ∀ i : Fin K, ⟪u, Φ i⟫_ℝ = 0 := fun i ↦ by rw [real_inner_comm]; exact hu_orth i
  have hW_tan : W ∈ tangentSubmodule E K Φ := by
    rw [mem_tangentSubmodule_iff]; ext i j
    by_cases hi : i = k₀ <;> by_cases hj : j = k₀ <;>
      simp [outerProd_apply, W, hi, hj, hu_orth, hu_orth']
  have hW_norm : ‖W‖ = 1 := by
    have hsq : ‖W‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [W, apply_ite norm, hu_norm, ite_pow]
    exact eq_of_sq_eq_sq_nonneg (by simpa using hsq) (norm_nonneg W) zero_le_one
  have hpos_norm : ‖Real.pi • W‖ < R := by
    rw [norm_smul, Real.norm_of_nonneg Real.pi_pos.le, hW_norm, mul_one]; exact hR
  have hneg_norm : ‖(-Real.pi) • W‖ < R := by
    rw [norm_smul, norm_neg, Real.norm_of_nonneg Real.pi_pos.le, hW_norm, mul_one]; exact hR
  have hexp_eq : hilbertStiefelExp Φ (Real.pi • W) = hilbertStiefelExp Φ ((-Real.pi) • W) := by
    have h1 := hilbertStiefelExp_rankOne hΦ k₀ hu_norm hu_orth Real.pi
    have h2 := hilbertStiefelExp_rankOne hΦ k₀ hu_norm hu_orth (-Real.pi)
    change hilbertStiefelExp Φ (Real.pi • W) = _ at h1
    change hilbertStiefelExp Φ ((-Real.pi) • W) = _ at h2
    rw [h1, h2]; ext k; by_cases hk : k = k₀ <;> simp [hk]
  have heq := (hball Φ hΦ).1 (Real.pi • W) ((tangentSubmodule E K Φ).smul_mem Real.pi hW_tan)
    ((-Real.pi) • W) ((tangentSubmodule E K Φ).smul_mem (-Real.pi) hW_tan)
    hpos_norm hneg_norm hexp_eq
  have hk₀ := congrArg (fun z ↦ z k₀) heq
  simp only [PiLp.smul_apply, W, ↓reduceIte] at hk₀
  have hdiff : (2 * Real.pi) • u = 0 := by
    calc (2 * Real.pi) • u = Real.pi • u - (-Real.pi) • u := by module
      _ = 0 := sub_eq_zero.mpr hk₀
  rcases smul_eq_zero.mp hdiff with hpi0 | hu0
  · linarith [Real.pi_pos]
  · rw [hu0, norm_zero] at hu_norm; norm_num at hu_norm

/-- Whenever $K \ge 1$ and $(K + 1 : \mathrm{Cardinal}) \le \mathrm{Module.rank}\ \mathbb{R}\ E$,
any injectivity radius $r$ of $S_K(E)$ satisfies $r \le \pi$ (unconditional in Lean with standard
axioms). -/
theorem not_isInjectivityRadius_of_pi_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : ℕ) [NeZero K]
    (hrank : (K + 1 : Cardinal) ≤ Module.rank ℝ E) {r : ℝ} (hr : Real.pi < r) :
    ¬ IsInjectivityRadius E K r :=
  fun h ↦ not_isNormalBallRadius_of_pi_lt K hrank hr h.1

private lemma inner_zero_of_mem_tangentSubmodule_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Φ Ψ : PiLp 2 (fun _ : Fin 1 ↦ E)}
    (hΨ : Ψ ∈ tangentSubmodule E 1 Φ) : ⟪Φ 0, Ψ 0⟫_ℝ = 0 := by
  have hsym := (mem_tangentSubmodule_iff_symPart_eq_zero Φ Ψ).mp hΨ
  have h00 := congrFun (congrFun hsym 0) 0
  simp only [Matrix.symPart_apply, outerProd_apply, Matrix.zero_apply] at h00
  linarith

private lemma exists_lt_of_hasDerivAt_pos {f : ℝ → ℝ} {d x : ℝ}
    (hf : HasDerivAt f d x) (hd : 0 < d) :
    ∃ δ > 0, ∀ y : ℝ, |y - x| < δ → y < x → f y < f x := by
  have ht := (hasDerivAt_iff_tendsto_slope.mp hf).eventually (Ioi_mem_nhds hd)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at ht
  obtain ⟨δ, hδ_pos, hball⟩ := ht
  refine ⟨δ, hδ_pos, fun y hy_dist hy_lt ↦ ?_⟩
  have hpos : 0 < (y - x)⁻¹ * (f y - f x) := by
    simpa [slope_def_field, div_eq_inv_mul] using
      hball (by simpa [Real.dist_eq] using hy_dist) hy_lt.ne
  exact sub_neg.mp (by nlinarith [inv_neg_iff.mpr (sub_neg.mpr hy_lt)])

private lemma hilbertStiefelExp_rankOne_formula {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Φ : PiLp 2 (fun _ : Fin 1 ↦ E)}
    (hΦ : Φ ∈ stiefelSet E 1) {Ψ : PiLp 2 (fun _ : Fin 1 ↦ E)}
    (hΨ : Ψ ∈ tangentSubmodule E 1 Φ) :
    (hilbertStiefelExp Φ Ψ) 0 =
      Real.cos ‖Ψ‖ • Φ 0 +
        (if ‖Ψ‖ = 0 then (0 : ℝ) else Real.sin ‖Ψ‖ / ‖Ψ‖) • Ψ 0 := by
  by_cases h0 : Ψ = 0
  · subst h0; simp
  · have hnorm_pos : 0 < ‖Ψ‖ := norm_pos_iff.mpr h0
    have hnorm0_eq : ‖Ψ 0‖ = ‖Ψ‖ := by
      have hsq : ‖Ψ‖ ^ 2 = ‖Ψ 0‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]; simp
      exact (eq_of_sq_eq_sq_nonneg hsq (norm_nonneg Ψ) (norm_nonneg (Ψ 0))).symm
    let u : E := ‖Ψ‖⁻¹ • Ψ 0
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg Ψ)), hnorm0_eq,
        inv_mul_cancel₀ hnorm_pos.ne']
    have hu_orth : ∀ i : Fin 1, ⟪Φ i, u⟫_ℝ = 0 := fun i ↦ by
      fin_cases i; simp [u, real_inner_smul_right, inner_zero_of_mem_tangentSubmodule_one hΨ]
    let W : PiLp 2 (fun _ : Fin 1 ↦ E) := WithLp.toLp 2 fun j : Fin 1 ↦ if j = 0 then u else 0
    have hΨ_eq : Ψ = ‖Ψ‖ • W := by
      ext j; fin_cases j; simp [W, u, smul_smul, mul_inv_cancel₀ hnorm_pos.ne']
    have hexp := hilbertStiefelExp_rankOne hΦ 0 hu_norm hu_orth ‖Ψ‖
    change hilbertStiefelExp Φ (‖Ψ‖ • W) = _ at hexp
    rw [← hΨ_eq] at hexp
    have hk0 := congrArg (fun z ↦ z 0) hexp
    simp only [↓reduceIte, u, smul_smul, mul_comm (Real.sin ‖Ψ‖) (‖Ψ‖⁻¹)] at hk0
    simpa only [hnorm_pos.ne', ↓reduceIte, div_eq_mul_inv, mul_comm] using hk0

/-- **Unconditional Unit-Sphere Injectivity Radius Base Case ($K = 1$)**: For every real inner
product space $E$ with $(2 : \mathrm{Cardinal}) \le \mathrm{Module.rank}\ \mathbb{R}\ E$, the
intrinsic Riemannian injectivity radius of $S_1(E)$ equals $\pi$, proved completely in Lean with
standard axioms. -/
theorem isInjectivityRadius_hilbertStiefel_one_pi (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hrank : (2 : Cardinal) ≤ Module.rank ℝ E) :
    IsInjectivityRadius E 1 Real.pi := by
  refine ⟨⟨Real.pi_pos.le, fun Φ hΦ ↦ ⟨?_, ?_, ?_⟩⟩, fun R hR ↦ ?_⟩
  · intro Ψ₁ hΨ₁ Ψ₂ hΨ₂ hn₁ hn₂ hexp
    have hΦ0 : ‖Φ 0‖ = 1 := ((mem_stiefelSet_iff_orthonormal (Φ := Φ)).mp hΦ).norm_eq_one 0
    have h1 := hilbertStiefelExp_rankOne_formula hΦ hΨ₁
    have h2 := hilbertStiefelExp_rankOne_formula hΦ hΨ₂
    rw [hexp] at h1
    have hinner1 : ⟪Φ 0, (hilbertStiefelExp Φ Ψ₂) 0⟫_ℝ = Real.cos ‖Ψ₁‖ := by
      rw [h1, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hΦ0,
        one_pow, mul_one]
      have h0 := inner_zero_of_mem_tangentSubmodule_one hΨ₁
      by_cases hz₁ : ‖Ψ₁‖ = 0 <;> simp [hz₁, real_inner_smul_right, h0]
    have hinner2 : ⟪Φ 0, (hilbertStiefelExp Φ Ψ₂) 0⟫_ℝ = Real.cos ‖Ψ₂‖ := by
      rw [h2, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hΦ0,
        one_pow, mul_one]
      have h0 := inner_zero_of_mem_tangentSubmodule_one hΨ₂
      by_cases hz₂ : ‖Ψ₂‖ = 0 <;> simp [hz₂, real_inner_smul_right, h0]
    have hnorm_eq : ‖Ψ₁‖ = ‖Ψ₂‖ := Real.strictAntiOn_cos.injOn
      ⟨norm_nonneg Ψ₁, hn₁.le⟩ ⟨norm_nonneg Ψ₂, hn₂.le⟩ (hinner1.symm.trans hinner2)
    by_cases hz : ‖Ψ₁‖ = 0
    · exact (norm_eq_zero.mp hz).trans (norm_eq_zero.mp (hnorm_eq ▸ hz)).symm
    · have hpos : 0 < ‖Ψ₁‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      have hsin : 0 < Real.sin ‖Ψ₁‖ / ‖Ψ₁‖ := div_pos (Real.sin_pos_of_pos_of_lt_pi hpos hn₁) hpos
      have hcoeff : (Real.sin ‖Ψ₁‖ / ‖Ψ₁‖) • Ψ₁ 0 = (Real.sin ‖Ψ₁‖ / ‖Ψ₁‖) • Ψ₂ 0 := by
        have h12 := h1.symm.trans h2; rw [← hnorm_eq] at h12; simp only [hz, ↓reduceIte] at h12
        exact add_left_cancel h12
      have h0_eq : Ψ₁ 0 = Ψ₂ 0 := by
        simpa only [smul_smul, inv_mul_cancel₀ hsin.ne', one_smul] using
          congrArg ((Real.sin ‖Ψ₁‖ / ‖Ψ₁‖)⁻¹ • ·) hcoeff
      ext j; fin_cases j; exact h0_eq
  · intro Ψ hΨ hn
    refine le_antisymm (stiefelDist_exp_le hΦ hΨ) (le_sInf ?_)
    rintro _ ⟨γ, hsm, hmem, h0, h1, rfl⟩
    refine ENNReal.ofReal_le_ofReal ?_
    let L : ℝ := ∫ t in (0 : ℝ)..1, ‖deriv γ t‖
    by_cases hL_ge : Real.pi ≤ L
    · exact hn.le.trans hL_ge
    · push Not at hL_ge
      have hL_nonneg : 0 ≤ L := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _
      have hcos_le : ∀ ε : ℝ, 0 < ε → L + 2 * ε < Real.pi →
          Real.cos (L + 2 * ε) ≤ ⟪Φ 0, (hilbertStiefelExp Φ Ψ) 0⟫_ℝ := by
        intro ε hε_pos hε_pi
        let α : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, ‖deriv γ s‖
        have hspeed_cont : Continuous fun s : ℝ ↦ ‖deriv γ s‖ :=
          (hsm.continuous_deriv le_rfl).norm
        have hα_deriv : ∀ t : ℝ, HasDerivAt α ‖deriv γ t‖ t := fun t ↦
          intervalIntegral.integral_hasDerivAt_right (hspeed_cont.intervalIntegrable 0 t)
            (hspeed_cont.stronglyMeasurableAtFilter _ _) hspeed_cont.continuousAt
        let β : ℝ → ℝ := fun t ↦ α t + ε * (t + 1)
        have hβ_deriv : ∀ t : ℝ, HasDerivAt β (‖deriv γ t‖ + ε) t := fun t ↦ by
          have hlin : HasDerivAt (fun s : ℝ ↦ ε * (s + 1)) ε t := by
            simpa using ((hasDerivAt_id t).add_const (1 : ℝ)).const_mul ε
          exact (hα_deriv t).add hlin
        have hγ0_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ γ s 0) (deriv γ t 0) t := fun t ↦ by
          let ev : PiLp 2 (fun _ : Fin 1 ↦ E) →L[ℝ] E :=
            (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ E) 0).comp
              (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ E)).toContinuousLinearMap
          exact ev.hasFDerivAt.comp_hasDerivAt t
            ((hsm.differentiable one_ne_zero).differentiableAt).hasDerivAt
        let φ : ℝ → ℝ := fun t ↦ ⟪Φ 0, γ t 0⟫_ℝ - Real.cos (β t)
        have hφ_deriv : ∀ t : ℝ,
            HasDerivAt φ (⟪Φ 0, deriv γ t 0⟫_ℝ + Real.sin (β t) * (‖deriv γ t‖ + ε)) t :=
          fun t ↦ by
            have h1' := (HasDerivAt.inner ℝ (hasDerivAt_const t (Φ 0)) (hγ0_deriv t)).congr_deriv
              (by simp : ⟪Φ 0, deriv γ t 0⟫_ℝ + ⟪(0 : E), γ t 0⟫_ℝ = ⟪Φ 0, deriv γ t 0⟫_ℝ)
            have h2' := (Real.hasDerivAt_cos (β t)).comp t (hβ_deriv t)
            exact (h1'.sub h2').congr_deriv (by ring)
        have hφ_cont : Continuous φ :=
          (continuous_const.inner
            (continuous_iff_continuousAt.mpr fun t ↦ (hγ0_deriv t).continuousAt)).sub
            (Real.continuous_cos.comp
              (continuous_iff_continuousAt.mpr fun t ↦ (hβ_deriv t).continuousAt))
        have hΦ0_norm : ‖Φ 0‖ = 1 := ((mem_stiefelSet_iff_orthonormal (Φ := Φ)).mp hΦ).norm_eq_one 0
        have hφ0_pos : 0 < φ 0 := by
          have hcos_lt : Real.cos ε < 1 := by
            rw [← Real.cos_zero]
            exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hε_pos.le, by linarith⟩ hε_pos
          have hγ00 : ⟪Φ 0, γ 0 0⟫_ℝ = 1 := by
            rw [h0, real_inner_self_eq_norm_sq, hΦ0_norm, one_pow]
          simp only [φ, hγ00, β, α, intervalIntegral.integral_same, zero_add, mul_one, sub_pos]
          exact hcos_lt
        rw [← h1]; by_contra hlt_cos; push Not at hlt_cos
        have hφ1_neg : φ 1 < 0 := by
          have hβ1 : β 1 = L + 2 * ε := by simp only [β, α, L]; ring
          simpa only [φ, hβ1, sub_neg] using hlt_cos
        let S : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ {t : ℝ | φ t ≤ 0}
        have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_Iic.preimage hφ_cont)
        have hS_ne : S.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, hφ1_neg.le⟩
        have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
        let t₀ : ℝ := sInf S
        have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
        have ht₀_icc : t₀ ∈ Set.Icc (0 : ℝ) 1 := ht₀_mem.1
        have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_icc.1 fun ht0 ↦ by
          have hle0 : φ 0 ≤ 0 := ht0 ▸ ht₀_mem.2; linarith
        have hφ_pos_lt : ∀ t ∈ Set.Ico (0 : ℝ) t₀, 0 < φ t := fun t ht ↦ by
          by_contra hle; push Not at hle
          exact not_lt_of_ge (csInf_le hS_bdd ⟨⟨ht.1, ht.2.le.trans ht₀_icc.2⟩, hle⟩) ht.2
        have hφt₀_zero : φ t₀ = 0 := by
          refine le_antisymm ht₀_mem.2 (ge_of_tendsto
            (hφ_cont.continuousAt.tendsto.mono_left
              (nhdsWithin_le_nhds (s := Set.Iio t₀))) ?_)
          rw [eventually_nhdsWithin_iff]
          filter_upwards [Ioi_mem_nhds ht₀_pos] with t ht_pos ht_lt
          exact (hφ_pos_lt t ⟨ht_pos.le, ht_lt⟩).le
        have hβt₀_bounds : 0 < β t₀ ∧ β t₀ < Real.pi := by
          have hα_ge : 0 ≤ α t₀ :=
            intervalIntegral.integral_nonneg ht₀_icc.1 fun _ _ ↦ norm_nonneg _
          have hα_le : α t₀ ≤ L :=
            intervalIntegral.integral_mono_interval le_rfl ht₀_icc.1 ht₀_icc.2
              (Eventually.of_forall fun _ ↦ norm_nonneg _) (hspeed_cont.intervalIntegrable 0 1)
          have hmul_le : ε * t₀ ≤ ε := by nlinarith [ht₀_icc.2, hε_pos]
          exact ⟨by dsimp [β]; nlinarith, by dsimp [β]; linarith⟩
        have hsin_pos : 0 < Real.sin (β t₀) :=
          Real.sin_pos_of_pos_of_lt_pi hβt₀_bounds.1 hβt₀_bounds.2
        have hγt₀_norm : ‖γ t₀ 0‖ = 1 :=
          ((mem_stiefelSet_iff_orthonormal (Φ := γ t₀)).mp (hmem t₀ ht₀_icc)).norm_eq_one 0
        have hγt₀_orth : ⟪γ t₀ 0, deriv γ t₀ 0⟫_ℝ = 0 := by
          have hsq_deriv : HasDerivAt (fun t : ℝ ↦ ⟪γ t 0, γ t 0⟫_ℝ)
              (2 * ⟪γ t₀ 0, deriv γ t₀ 0⟫_ℝ) t₀ := by
            refine (HasDerivAt.inner ℝ (hγ0_deriv t₀) (hγ0_deriv t₀)).congr_deriv ?_
            rw [real_inner_comm (deriv γ t₀ 0) (γ t₀ 0), two_mul]
          have hconst_on : Set.EqOn (fun t : ℝ ↦ ⟪γ t 0, γ t 0⟫_ℝ) (fun _ ↦ (1 : ℝ))
              (Set.Icc (0 : ℝ) 1) := fun t ht ↦ by
            dsimp only; rw [real_inner_self_eq_norm_sq,
              ((mem_stiefelSet_iff_orthonormal (Φ := γ t)).mp (hmem t ht)).norm_eq_one 0, one_pow]
          have huniq := (uniqueDiffOn_Icc (zero_lt_one' ℝ) t₀ ht₀_icc).eq_deriv _
            hsq_deriv.hasDerivWithinAt
            ((hasDerivWithinAt_const t₀ (Set.Icc (0 : ℝ) 1) (1 : ℝ)).congr
              hconst_on (hconst_on ht₀_icc))
          linarith
        have hinner_bound : |⟪Φ 0, deriv γ t₀ 0⟫_ℝ| ≤ Real.sin (β t₀) * ‖deriv γ t₀‖ := by
          let c : ℝ := ⟪γ t₀ 0, Φ 0⟫_ℝ
          let w : E := Φ 0 - c • γ t₀ 0
          have hw_inner : ⟪Φ 0, deriv γ t₀ 0⟫_ℝ = ⟪w, deriv γ t₀ 0⟫_ℝ := by
            simp only [w, inner_sub_left, real_inner_smul_left, hγt₀_orth, mul_zero, sub_zero]
          have hw_sq : ‖w‖ ^ 2 = Real.sin (β t₀) ^ 2 := by
            have hc_eq : c = Real.cos (β t₀) := by
              dsimp only [c]; rw [real_inner_comm]; exact sub_eq_zero.mp hφt₀_zero
            rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
              real_inner_self_eq_norm_sq, hΦ0_norm, one_pow]
            simp_rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
              hγt₀_norm, one_pow, mul_one, real_inner_comm (γ t₀ 0) (Φ 0)]
            have hc_def : ⟪γ t₀ 0, Φ 0⟫_ℝ = c := rfl
            rw [hc_def, hc_eq]; linarith [Real.sin_sq_add_cos_sq (β t₀)]
          have hw_norm : ‖w‖ = Real.sin (β t₀) :=
            eq_of_sq_eq_sq_nonneg hw_sq (norm_nonneg w) hsin_pos.le
          have hderiv_norm : ‖deriv γ t₀ 0‖ = ‖deriv γ t₀‖ := by
            have hsq : ‖deriv γ t₀‖ ^ 2 = ‖deriv γ t₀ 0‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]; simp
            exact (eq_of_sq_eq_sq_nonneg hsq (norm_nonneg _) (norm_nonneg _)).symm
          rw [hw_inner, ← hw_norm, ← hderiv_norm]; exact abs_real_inner_le_norm w (deriv γ t₀ 0)
        have hderiv_pos : 0 < ⟪Φ 0, deriv γ t₀ 0⟫_ℝ + Real.sin (β t₀) * (‖deriv γ t₀‖ + ε) := by
          have hge := (neg_le_abs _).trans hinner_bound; nlinarith
        obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := exists_lt_of_hasDerivAt_pos (hφ_deriv t₀) hderiv_pos
        let t₁ := max (t₀ / 2) (t₀ - δ₀ / 2)
        have ht₁_pos : 0 < t₁ := lt_max_of_lt_left (half_pos ht₀_pos)
        have ht₁_lt : t₁ < t₀ := max_lt (half_lt_self ht₀_pos) (sub_lt_self t₀ (half_pos hδ₀_pos))
        have ht₁_near : |t₁ - t₀| < δ₀ := by
          rw [abs_sub_lt_iff]; constructor <;> linarith [le_max_right (t₀ / 2) (t₀ - δ₀ / 2)]
        have hφ_t₁_neg : φ t₁ < 0 := hφt₀_zero ▸ (hδ₀ t₁ ht₁_near ht₁_lt)
        exact absurd (hφ_pos_lt t₁ ⟨ht₁_pos.le, ht₁_lt⟩) (not_lt.mpr hφ_t₁_neg.le)
      have hcos_lim : Real.cos L ≤ ⟪Φ 0, (hilbertStiefelExp Φ Ψ) 0⟫_ℝ := by
        have hcont : Continuous fun ε : ℝ ↦ Real.cos (L + 2 * ε) :=
          Real.continuous_cos.comp (continuous_const.add (continuous_const.mul continuous_id))
        have h0 : Real.cos (L + 2 * 0) = Real.cos L := by ring_nf
        refine le_of_tendsto (h0 ▸ hcont.continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
        rw [eventually_nhdsWithin_iff]
        filter_upwards [Iio_mem_nhds (half_pos (sub_pos.mpr hL_ge))] with ε hε_lt hε_pos
        rw [Set.mem_Iio] at hε_lt; rw [Set.mem_Ioi] at hε_pos
        exact hcos_le ε hε_pos (by linarith)
      have hinner_Ψ : ⟪Φ 0, (hilbertStiefelExp Φ Ψ) 0⟫_ℝ = Real.cos ‖Ψ‖ := by
        have hΦ0 : ‖Φ 0‖ = 1 := ((mem_stiefelSet_iff_orthonormal (Φ := Φ)).mp hΦ).norm_eq_one 0
        rw [hilbertStiefelExp_rankOne_formula hΦ hΨ, inner_add_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hΦ0, one_pow, mul_one, real_inner_smul_right,
          inner_zero_of_mem_tangentSubmodule_one hΨ, mul_zero, add_zero]
      rw [hinner_Ψ] at hcos_lim; by_contra hlt; push Not at hlt
      exact absurd hcos_lim
        (not_le.mpr (Real.strictAntiOn_cos ⟨hL_nonneg, hL_ge.le⟩ ⟨norm_nonneg Ψ, hn.le⟩ hlt))
  · intro Ψ hΨ hn v hv_tan hfd
    by_cases hΨ0 : Ψ = 0
    · subst hΨ0; rw [fderiv_hilbertStiefelExp_zero, ContinuousLinearMap.id_apply] at hfd; exact hfd
    · have hΨ_pos : 0 < ‖Ψ‖ := norm_pos_iff.mpr hΨ0
      have hcurve_tan : ∀ t : ℝ, (hilbertStiefelExp Φ (Ψ + t • v)) 0 =
          Real.cos ‖Ψ + t • v‖ • Φ 0 +
            (if ‖Ψ + t • v‖ = 0 then (0 : ℝ) else Real.sin ‖Ψ + t • v‖ / ‖Ψ + t • v‖) •
              (Ψ 0 + t • v 0) := fun t ↦ by
        simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
          hilbertStiefelExp_rankOne_formula hΦ
            ((tangentSubmodule E 1 Φ).add_mem hΨ ((tangentSubmodule E 1 Φ).smul_mem t hv_tan))
      have hline : HasDerivAt (fun t : ℝ ↦ Ψ + t • v) v 0 := by
        have h2 := (hasDerivAt_id (0 : ℝ)).smul_const v; rw [one_smul] at h2
        exact ((hasDerivAt_const 0 Ψ).add h2).congr_deriv (zero_add v)
      have hderiv_at0 : HasDerivAt (fun t : ℝ ↦ (hilbertStiefelExp Φ (Ψ + t • v)) 0) 0 0 := by
        let ev : PiLp 2 (fun _ : Fin 1 ↦ E) →L[ℝ] E :=
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ E) 0).comp
            (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ E)).toContinuousLinearMap
        have hexp_d :=
          ((contDiff_hilbertStiefelExp_right (n := ∞) Φ).differentiable (by simp) Ψ).hasFDerivAt
        have h0pt : Ψ = ((fun _ : ℝ ↦ Ψ) + fun t : ℝ ↦ t • v) 0 := by simp
        rw [h0pt] at hexp_d
        exact (ev.hasFDerivAt.comp_hasDerivAt 0 (hexp_d.comp_hasDerivAt 0 hline)).congr_deriv
          (by simp [hfd])
      have hvec : HasDerivAt (fun t : ℝ ↦ Ψ 0 + t • v 0) (v 0) 0 := by
        have hs := (hasDerivAt_id (0 : ℝ)).smul_const (v 0); rw [one_smul] at hs
        exact hs.const_add (Ψ 0)
      let n : ℝ → ℝ := fun t ↦ ‖Ψ + t • v‖
      have hn_eq : ∀ t : ℝ, n t = √(⟪Ψ 0 + t • v 0, Ψ 0 + t • v 0⟫_ℝ) := fun t ↦ by
        have hsq : ‖Ψ + t • v‖ ^ 2 = ‖Ψ 0 + t • v 0‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]; simp
        rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
        exact eq_of_sq_eq_sq_nonneg hsq (norm_nonneg _) (norm_nonneg _)
      have hn0 : n 0 = ‖Ψ‖ := by simp [n]
      have hinner_eq0 : ⟪Ψ 0, v 0⟫_ℝ = ⟪Ψ, v⟫_ℝ := by rw [PiLp.inner_apply]; simp
      have hn_deriv : HasDerivAt n (⟪Ψ, v⟫_ℝ / ‖Ψ‖) 0 := by
        have hsq_deriv : HasDerivAt (fun t : ℝ ↦ ⟪Ψ 0 + t • v 0, Ψ 0 + t • v 0⟫_ℝ)
            (2 * ⟪Ψ, v⟫_ℝ) 0 := by
          refine (HasDerivAt.inner ℝ hvec hvec).congr_deriv ?_
          rw [zero_smul, add_zero]
          linarith [real_inner_comm (v 0) (Ψ 0), hinner_eq0]
        have hnorm0_eq : ‖Ψ 0‖ = ‖Ψ‖ := by
          have hsq : ‖Ψ‖ ^ 2 = ‖Ψ 0‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]; simp
          exact (eq_of_sq_eq_sq_nonneg hsq (norm_nonneg Ψ) (norm_nonneg (Ψ 0))).symm
        have hsq0 : ⟪Ψ 0 + (0 : ℝ) • v 0, Ψ 0 + (0 : ℝ) • v 0⟫_ℝ = ‖Ψ‖ ^ 2 := by
          rw [zero_smul, add_zero, real_inner_self_eq_norm_sq, hnorm0_eq]
        have hsqrt_at :=
          (Real.hasDerivAt_sqrt (by rw [hsq0]; positivity)).comp 0 hsq_deriv
        refine (hsqrt_at.congr_of_eventuallyEq (Eventually.of_forall hn_eq)).congr_deriv ?_
        rw [hsq0, Real.sqrt_sq (norm_nonneg Ψ)]; field_simp
      have hderiv_rhs : HasDerivAt
          (fun t : ℝ ↦ Real.cos (n t) • Φ 0 + (Real.sin (n t) / n t) • (Ψ 0 + t • v 0))
          ((-Real.sin ‖Ψ‖ * (⟪Ψ, v⟫_ℝ / ‖Ψ‖)) • Φ 0 +
            (((Real.cos ‖Ψ‖ * ‖Ψ‖ - Real.sin ‖Ψ‖) / ‖Ψ‖ ^ 2) * (⟪Ψ, v⟫_ℝ / ‖Ψ‖)) • Ψ 0 +
            (Real.sin ‖Ψ‖ / ‖Ψ‖) • v 0) 0 := by
        have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (n t) • Φ 0)
            ((-Real.sin ‖Ψ‖ * (⟪Ψ, v⟫_ℝ / ‖Ψ‖)) • Φ 0) 0 := by
          have h := (Real.hasDerivAt_cos (n 0)).comp 0 hn_deriv; rw [hn0] at h; exact h.smul_const _
        have hdiv : HasDerivAt (fun t : ℝ ↦ Real.sin (n t) / n t)
            (((Real.cos ‖Ψ‖ * ‖Ψ‖ - Real.sin ‖Ψ‖) / ‖Ψ‖ ^ 2) * (⟪Ψ, v⟫_ℝ / ‖Ψ‖)) 0 := by
          have h1 := (Real.hasDerivAt_sin (n 0)).comp 0 hn_deriv; rw [hn0] at h1
          have h2 := h1.div hn_deriv (by rw [hn0]; exact hΨ_pos.ne')
          simp only [Function.comp_apply, hn0] at h2
          exact h2.congr_deriv (by ring)
        have hprod := hdiv.smul hvec; simp only [zero_smul, add_zero, hn0] at hprod
        exact (hcos.add hprod).congr_deriv (by module)
      have heq_near :
          (fun t : ℝ ↦ Real.cos (n t) • Φ 0 + (Real.sin (n t) / n t) • (Ψ 0 + t • v 0))
            =ᶠ[𝓝 0] fun t : ℝ ↦ (hilbertStiefelExp Φ (Ψ + t • v)) 0 := by
        have hcont : Continuous n :=
          (continuous_const.add (continuous_id.smul continuous_const)).norm
        filter_upwards [hcont.continuousAt.eventually_ne (by rw [hn0]; exact hΨ_pos.ne')] with t ht
        rw [hcurve_tan t]; simp only [n] at ht ⊢; simp [ht]
      have hderiv_eq := hderiv_at0.unique (hderiv_rhs.congr_of_eventuallyEq heq_near.symm)
      have hΦ0 : ‖Φ 0‖ = 1 := ((mem_stiefelSet_iff_orthonormal (Φ := Φ)).mp hΦ).norm_eq_one 0
      have hinner_Φ0 : ⟪Φ 0, (-Real.sin ‖Ψ‖ * (⟪Ψ, v⟫_ℝ / ‖Ψ‖)) • Φ 0 +
          (((Real.cos ‖Ψ‖ * ‖Ψ‖ - Real.sin ‖Ψ‖) / ‖Ψ‖ ^ 2) * (⟪Ψ, v⟫_ℝ / ‖Ψ‖)) • Ψ 0 +
          (Real.sin ‖Ψ‖ / ‖Ψ‖) • v 0⟫_ℝ = 0 := by rw [← hderiv_eq, inner_zero_right]
      simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hΦ0,
        one_pow, mul_one, inner_zero_of_mem_tangentSubmodule_one hΨ,
        inner_zero_of_mem_tangentSubmodule_one hv_tan, mul_zero, add_zero] at hinner_Φ0
      have hsin_pos : 0 < Real.sin ‖Ψ‖ := Real.sin_pos_of_pos_of_lt_pi hΨ_pos hn
      have hinner_Ψv : ⟪Ψ, v⟫_ℝ = 0 := by
        have h1 : ⟪Ψ, v⟫_ℝ / ‖Ψ‖ = 0 := by
          rcases mul_eq_zero.mp hinner_Φ0 with hsin0 | hdiv0
          · linarith
          · exact hdiv0
        exact (div_eq_zero_iff.mp h1).resolve_right hΨ_pos.ne'
      rw [hinner_Ψv, zero_div, mul_zero, mul_zero, zero_smul, zero_add, zero_smul,
        zero_add] at hderiv_eq
      have hv0_eq : v 0 = 0 :=
        (smul_eq_zero.mp hderiv_eq.symm).resolve_left (div_pos hsin_pos hΨ_pos).ne'
      ext j; fin_cases j; exact hv0_eq
  · exact not_lt.mp fun hpi_lt ↦
      not_isNormalBallRadius_of_pi_lt 1 (by norm_num; exact hrank) hpi_lt hR

/-- **Sharpness Counterexample at $K = 0$**: When $K = 0$, $S_0(E) = \{0\}$ is a singleton with
trivial tangent space $\{0\}$, so every $R \ge 0$ is a normal-ball radius and
$r_{\mathrm{inj}}(S_0(E)) \ne \pi$. -/
theorem isNormalBallRadius_hilbertStiefel_zero (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {R : ℝ} (hR : 0 ≤ R) :
    IsNormalBallRadius E 0 R := by
  refine ⟨hR, fun Φ _ ↦ ⟨fun _ _ _ _ _ _ _ ↦ by ext k; exact Fin.elim0 k,
    fun Ψ _ _ ↦ ?_, fun _ _ _ _ _ _ ↦ by ext k; exact Fin.elim0 k⟩⟩
  have hΨ0 : Ψ = 0 := by ext k; exact Fin.elim0 k
  subst hΨ0; simp only [hilbertStiefelExp_zero, norm_zero, ENNReal.ofReal_zero]
  exact le_antisymm (sInf_le ⟨fun _ ↦ Φ, contDiff_const, fun _ _ ↦ by
    rw [mem_stiefelSet_iff]; ext i; exact Fin.elim0 i, rfl, rfl, by simp⟩) bot_le

/-- At $K = 0$, $\pi$ is not the injectivity radius of $S_0(E)$ because $\pi + 1$ is also a
normal-ball radius. -/
theorem not_isInjectivityRadius_hilbertStiefel_zero_pi (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    ¬ IsInjectivityRadius E 0 Real.pi := fun ⟨_, hmax⟩ ↦ by
  linarith [hmax (Real.pi + 1) (isNormalBallRadius_hilbertStiefel_zero E (by positivity))]

/-- **Sharpness Counterexample at $\dim_{\mathbb{R}} E = K = 1$**: On
$S_1(\mathbb{R}) = \{+1, -1\}$, every tangent space is $\{0\}$, so every $R \ge 0$ is a
normal-ball radius and $r_{\mathrm{inj}}(S_1(\mathbb{R})) \ne \pi$. -/
theorem isNormalBallRadius_hilbertStiefel_one_real {R : ℝ} (hR : 0 ≤ R) :
    IsNormalBallRadius ℝ 1 R := by
  have htan_zero : ∀ Φ ∈ stiefelSet ℝ 1, ∀ Ψ ∈ tangentSubmodule ℝ 1 Φ, Ψ = 0 := by
    intro Φ hΦ Ψ hΨ
    have h1 : (Φ 0) * (Φ 0) = 1 := by
      have h := congrFun (congrFun (mem_stiefelSet_iff.mp hΦ) 0) 0
      simpa only [outerProd_apply, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs,
        Matrix.one_apply, ↓reduceIte, ← sq] using h
    have h2 : (Φ 0) * (Ψ 0) = -((Ψ 0) * (Φ 0)) := by
      have h := congrFun (congrFun ((mem_tangentSubmodule_iff (Φ := Φ) (Ψ := Ψ)).mp hΨ) 0) 0
      simpa only [outerProd_apply, Matrix.neg_apply, RCLike.inner_apply, conj_trivial] using h
    have hΨ0 : Ψ 0 = 0 := by
      have hsq : Ψ 0 = -Ψ 0 := by
        calc Ψ 0 = Ψ 0 * (Φ 0 * Φ 0) := by rw [h1, mul_one]
          _ = ((Φ 0) * (Ψ 0)) * Φ 0 := by ring
          _ = -((Ψ 0) * (Φ 0)) * Φ 0 := by rw [h2]
          _ = -(Ψ 0 * (Φ 0 * Φ 0)) := by ring
          _ = -Ψ 0 := by rw [h1, mul_one]
      linarith
    ext k; fin_cases k; exact hΨ0
  refine ⟨hR, fun Φ hΦ ↦ ⟨fun Ψ₁ hΨ₁ Ψ₂ hΨ₂ _ _ _ ↦
    (htan_zero Φ hΦ Ψ₁ hΨ₁).trans (htan_zero Φ hΦ Ψ₂ hΨ₂).symm, fun Ψ hΨ _ ↦ ?_,
    fun _ _ _ v hv _ ↦ htan_zero Φ hΦ v hv⟩⟩
  have hΨ0 := htan_zero Φ hΦ Ψ hΨ; subst hΨ0
  simp only [hilbertStiefelExp_zero, norm_zero, ENNReal.ofReal_zero]
  exact le_antisymm (sInf_le ⟨fun _ ↦ Φ, contDiff_const, fun _ _ ↦ hΦ, rfl, rfl, by simp⟩) bot_le

/-- At $\dim_{\mathbb{R}} E = K = 1$, $\pi$ is not the injectivity radius of $S_1(\mathbb{R})$. -/
theorem not_isInjectivityRadius_hilbertStiefel_one_real_pi :
    ¬ IsInjectivityRadius ℝ 1 Real.pi := fun ⟨_, hmax⟩ ↦ by
  linarith [hmax (Real.pi + 1) (isNormalBallRadius_hilbertStiefel_one_real (by positivity))]

end UnconditionalResults

end HilbertStiefel
