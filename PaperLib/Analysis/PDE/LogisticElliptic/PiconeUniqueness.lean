module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient

/-!
# Regularized Picone Identity and Uniqueness for Semilinear Logistic Elliptic Equations

This module develops the regularized Picone log-ratio identity, algebraic reaction splitting,
dominated-convergence passage to the singular limit, and global uniqueness of positive solutions
to heterogeneous semilinear logistic elliptic equations
$$-d \Delta \psi = m(x)\psi - b\psi^2$$
on bounded open $C^1$ Gauss--Green domains $\Omega \subset \mathbb{R}^n$ ($d > 0$, $b > 0$,
$m \in C(\overline{\Omega})$) under homogeneous Dirichlet, Neumann, and Robin ($\sigma > 0$)
boundary conditions, proved under standard Lean axioms:

1. **Regularized Picone identity and reaction algebra**: Fréchet-gradient formula for
   $u_1 - u_2^2 / u_1$ on real Hilbert spaces (`hasGradientAt_sub_sq_div`,
   `picone_identity_general`, `picone_regularized_identity`), algebraic and PDE reaction
   splittings (`picone_reaction_identity`, `picone_pde_reaction_identity`), uniform remainder
   domination (`picone_dominating_bound`), Robin boundary dissipation
   (`picone_robin_boundary_nonpos`), and measure-theoretic dominated convergence as
   $\varepsilon \to 0^+$ (`picone_dominated_convergence_le_zero`).
2. **Elliptic uniqueness on Gauss--Green domains**: global uniqueness of positive $C^2$ solutions
   on bounded open Gauss--Green domains under homogeneous Dirichlet
   (`unique_pos_dirichlet_logistic_elliptic`), Neumann (`unique_pos_neumann_logistic_elliptic`),
   and Robin (`unique_pos_robin_logistic_elliptic`) boundary conditions.
3. **Concrete 3D ball witness**: verification on the unit ball $B(0, 1) \subset \mathbb{R}^3$
   comparing the unique positive Neumann steady state $\psi \equiv 1$ against the trivial
   nonnegative solution $\psi \equiv 0$ (`logistic_ball3_witness`).

## Main declarations

* `SemilinearElliptic.hasGradientAt_sub_sq_div`, `SemilinearElliptic.picone_identity_general`,
  `SemilinearElliptic.picone_regularized_identity`.
* `SemilinearElliptic.picone_reaction_identity`,
  `SemilinearElliptic.picone_pde_reaction_identity`,
  `SemilinearElliptic.picone_dominating_bound`,
  `SemilinearElliptic.picone_robin_boundary_nonpos`,
  `SemilinearElliptic.picone_dominated_convergence_le_zero`.
* `SemilinearElliptic.unique_pos_dirichlet_logistic_elliptic`,
  `SemilinearElliptic.unique_pos_neumann_logistic_elliptic`,
  `SemilinearElliptic.unique_pos_robin_logistic_elliptic`.
* `SemilinearElliptic.logistic_ball3_witness`.

## References

* Yurij Salmaniw, Alexander P Browning, *Structural identifiability of linear-in-parameter
  parabolic PDEs through auxiliary elliptic operators*, arXiv:2411.17553 (2025) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace

namespace SemilinearElliptic

/-! ### Section 1: Regularized Picone Identity and Reaction Estimates -/

section PiconeIdentity

/-- **Gradient of the Picone rational test expression.** On any real Hilbert space $E$, if $u_1$
and $u_2$ have gradients $g_1$ and $g_2$ at $x$ with $u_1(x) \neq 0$, then $y \mapsto u_1(y) -
u_2(y)^2 / u_1(y)$ has gradient $g_1 - (2 u_2(x) / u_1(x)) g_2 + (u_2(x)^2 / u_1(x)^2) g_1$ at
$x$. -/
theorem hasGradientAt_sub_sq_div {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {u₁ u₂ : E → ℝ} {g₁ g₂ : E} {x : E}
    (hu₁ : HasGradientAt u₁ g₁ x) (hu₂ : HasGradientAt u₂ g₂ x) (hne : u₁ x ≠ 0) :
    HasGradientAt (fun y ↦ u₁ y - u₂ y ^ 2 / u₁ y)
      (g₁ - (2 * u₂ x / u₁ x) • g₂ + (u₂ x ^ 2 / u₁ x ^ 2) • g₁) x := by
  have hf₁ : HasFDerivAt u₁ (InnerProductSpace.toDual ℝ E g₁) x := hu₁.hasFDerivAt
  have hf₂ : HasFDerivAt u₂ (InnerProductSpace.toDual ℝ E g₂) x := hu₂.hasFDerivAt
  have hsq : HasFDerivAt (fun y ↦ u₂ y ^ 2)
      (((2 : ℕ) • u₂ x ^ (2 - 1)) • InnerProductSpace.toDual ℝ E g₂) x := hf₂.pow 2
  have hinv : HasFDerivAt (fun y ↦ (u₁ y)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-(u₁ x ^ 2)⁻¹)).comp
        (InnerProductSpace.toDual ℝ E g₁)) x :=
    (hasFDerivAt_inv hne).comp x hf₁
  have hmul : HasFDerivAt (fun y ↦ u₂ y ^ 2 * (u₁ y)⁻¹)
      (u₂ x ^ 2 • ((ContinuousLinearMap.toSpanSingleton ℝ (-(u₁ x ^ 2)⁻¹)).comp
        (InnerProductSpace.toDual ℝ E g₁)) +
        (u₁ x)⁻¹ • (((2 : ℕ) • u₂ x ^ (2 - 1)) • InnerProductSpace.toDual ℝ E g₂)) x :=
    hsq.fun_mul hinv
  have hsub : HasFDerivAt (fun y ↦ u₁ y - u₂ y ^ 2 / u₁ y)
      (InnerProductSpace.toDual ℝ E
        (g₁ - (2 * u₂ x / u₁ x) • g₂ + (u₂ x ^ 2 / u₁ x ^ 2) • g₁)) x := by
    simp_rw [div_eq_mul_inv]
    refine (hf₁.sub hmul).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      sub_apply, add_apply, smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, inner_add_left,
      inner_sub_left, real_inner_smul_left]
    field_simp
    ring
  simpa using hsub.hasGradientAt

/-- **Hilbert-space regularized Picone identity.** For functions $\psi_1, \psi_2 : E \to
\mathbb{R}$ that are $C^2$ at $x$ on a real Hilbert space $E$ and $\varepsilon \in \mathbb{R}$
with $u_i(x) = \psi_i(x) + \varepsilon \neq 0$, the regularized test functions
$\varphi_1 = u_1 - u_2^2 / u_1$ and $\varphi_2 = u_2 - u_1^2 / u_2$ are $C^2$ at $x$ and satisfy
$$\langle \nabla \psi_1(x), \nabla \varphi_1(x) \rangle
  + \langle \nabla \psi_2(x), \nabla \varphi_2(x) \rangle
  = \Bigl\|\nabla \psi_1(x) - \frac{u_1(x)}{u_2(x)} \nabla \psi_2(x)\Bigr\|^2
    + \Bigl\|\nabla \psi_2(x) - \frac{u_2(x)}{u_1(x)} \nabla \psi_1(x)\Bigr\|^2.$$ -/
theorem picone_identity_general {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ψ₁ ψ₂ : E → ℝ} {x : E}
    (hψ₁ : ContDiffAt ℝ 2 ψ₁ x) (hψ₂ : ContDiffAt ℝ 2 ψ₂ x)
    (ε : ℝ) (hu₁ : ψ₁ x + ε ≠ 0) (hu₂ : ψ₂ x + ε ≠ 0) :
    let u₁ : E → ℝ := fun y ↦ ψ₁ y + ε
    let u₂ : E → ℝ := fun y ↦ ψ₂ y + ε
    let φ₁ : E → ℝ := fun y ↦ u₁ y - u₂ y ^ 2 / u₁ y
    let φ₂ : E → ℝ := fun y ↦ u₂ y - u₁ y ^ 2 / u₂ y
    ContDiffAt ℝ 2 φ₁ x ∧ ContDiffAt ℝ 2 φ₂ x ∧
      ⟪∇ ψ₁ x, ∇ φ₁ x⟫_ℝ + ⟪∇ ψ₂ x, ∇ φ₂ x⟫_ℝ =
        ‖∇ ψ₁ x - (u₁ x / u₂ x) • ∇ ψ₂ x‖ ^ 2 +
          ‖∇ ψ₂ x - (u₂ x / u₁ x) • ∇ ψ₁ x‖ ^ 2 := by
  intro u₁ u₂ φ₁ φ₂
  have hu₁_cd : ContDiffAt ℝ 2 u₁ x := hψ₁.add contDiffAt_const
  have hu₂_cd : ContDiffAt ℝ 2 u₂ x := hψ₂.add contDiffAt_const
  refine ⟨hu₁_cd.sub ((hu₂_cd.pow 2).div hu₁_cd hu₁),
    hu₂_cd.sub ((hu₁_cd.pow 2).div hu₂_cd hu₂), ?_⟩
  set g₁ := ∇ ψ₁ x
  set g₂ := ∇ ψ₂ x
  have hg₁ : HasGradientAt u₁ g₁ x :=
    ((hψ₁.differentiableAt (by norm_num)).hasFDerivAt.add_const ε).hasGradientAt
  have hg₂ : HasGradientAt u₂ g₂ x :=
    ((hψ₂.differentiableAt (by norm_num)).hasFDerivAt.add_const ε).hasGradientAt
  have hφ₁ : ∇ φ₁ x = g₁ - (2 * u₂ x / u₁ x) • g₂ + (u₂ x ^ 2 / u₁ x ^ 2) • g₁ :=
    (hasGradientAt_sub_sq_div hg₁ hg₂ hu₁).gradient
  have hφ₂ : ∇ φ₂ x = g₂ - (2 * u₁ x / u₂ x) • g₁ + (u₁ x ^ 2 / u₂ x ^ 2) • g₂ :=
    (hasGradientAt_sub_sq_div hg₂ hg₁ hu₂).gradient
  rw [hφ₁, hφ₂]
  simp only [inner_add_right, inner_sub_right, inner_smul_right, norm_sub_sq_real, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, real_inner_self_eq_norm_sq, real_inner_comm g₂ g₁]
  field_simp
  ring

/-- **Regularized Picone identity on Euclidean space.** For $C^2$ functions $\psi_1, \psi_2$ on
$\mathbb{R}^n$ and $\varepsilon \in \mathbb{R}$, wherever $u_i(x) = \psi_i(x) + \varepsilon \neq
0$, the regularized test functions $\varphi_1 = u_1 - u_2^2 / u_1$ and
$\varphi_2 = u_2 - u_1^2 / u_2$ are $C^2$ near $x$ and satisfy
$$\langle \nabla \psi_1(x), \nabla \varphi_1(x) \rangle
  + \langle \nabla \psi_2(x), \nabla \varphi_2(x) \rangle
  = \Bigl\|\nabla \psi_1(x) - \frac{u_1(x)}{u_2(x)} \nabla \psi_2(x)\Bigr\|^2
    + \Bigl\|\nabla \psi_2(x) - \frac{u_2(x)}{u_1(x)} \nabla \psi_1(x)\Bigr\|^2.$$ -/
theorem picone_regularized_identity {n : ℕ}
    {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ₁ : ContDiff ℝ 2 ψ₁) (hψ₂ : ContDiff ℝ 2 ψ₂)
    (ε : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hu₁ : ψ₁ x + ε ≠ 0) (hu₂ : ψ₂ x + ε ≠ 0) :
    let u₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ψ₁ y + ε
    let u₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ψ₂ y + ε
    let φ₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ u₁ y - u₂ y ^ 2 / u₁ y
    let φ₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ u₂ y - u₁ y ^ 2 / u₂ y
    ContDiffAt ℝ 2 φ₁ x ∧ ContDiffAt ℝ 2 φ₂ x ∧
      ⟪∇ ψ₁ x, ∇ φ₁ x⟫_ℝ + ⟪∇ ψ₂ x, ∇ φ₂ x⟫_ℝ =
        ‖∇ ψ₁ x - (u₁ x / u₂ x) • ∇ ψ₂ x‖ ^ 2 +
          ‖∇ ψ₂ x - (u₂ x / u₁ x) • ∇ ψ₁ x‖ ^ 2 :=
  picone_identity_general hψ₁.contDiffAt hψ₂.contDiffAt ε hu₁ hu₂

/-- **Algebraic reaction identity for the regularized Picone test functions.** For
$u_i = \psi_i + \varepsilon \neq 0$ and $\varphi_i = u_i - u_j^2 / u_i$, the reaction pairing
splits into an $O(\varepsilon)$ linear growth remainder and a logistic damping term. -/
theorem picone_reaction_identity (ψ₁ ψ₂ ε m b : ℝ)
    (hu₁ : ψ₁ + ε ≠ 0) (hu₂ : ψ₂ + ε ≠ 0) :
    let u₁ := ψ₁ + ε
    let u₂ := ψ₂ + ε
    let φ₁ := u₁ - u₂ ^ 2 / u₁
    let φ₂ := u₂ - u₁ ^ 2 / u₂
    φ₁ * (m * ψ₁ - b * ψ₁ ^ 2) + φ₂ * (m * ψ₂ - b * ψ₂ ^ 2) =
      ε * m * ((u₁ + u₂) * (u₁ - u₂) ^ 2 / (u₁ * u₂)) -
        b * (u₁ + u₂) * (u₁ - u₂) ^ 2 * (1 - ε ^ 2 / (u₁ * u₂)) := by
  dsimp only
  field_simp
  ring

/-- **PDE reaction identity for solutions of `-d * Δ ψᵢ = m * ψᵢ - b * ψᵢ²`.** -/
theorem picone_pde_reaction_identity {n : ℕ}
    {ψ₁ ψ₂ m : EuclideanSpace ℝ (Fin n) → ℝ} {d b ε : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu₁ : ψ₁ x + ε ≠ 0) (hu₂ : ψ₂ x + ε ≠ 0)
    (hpde₁ : -d * Δ ψ₁ x = m x * ψ₁ x - b * ψ₁ x ^ 2)
    (hpde₂ : -d * Δ ψ₂ x = m x * ψ₂ x - b * ψ₂ x ^ 2) :
    let u₁ := ψ₁ x + ε
    let u₂ := ψ₂ x + ε
    let φ₁ := u₁ - u₂ ^ 2 / u₁
    let φ₂ := u₂ - u₁ ^ 2 / u₂
    φ₁ * (-d * Δ ψ₁ x) + φ₂ * (-d * Δ ψ₂ x) =
      ε * m x * ((u₁ + u₂) * (u₁ - u₂) ^ 2 / (u₁ * u₂)) -
        b * (u₁ + u₂) * (u₁ - u₂) ^ 2 * (1 - ε ^ 2 / (u₁ * u₂)) := by
  rw [hpde₁, hpde₂]
  exact picone_reaction_identity (ψ₁ x) (ψ₂ x) ε (m x) b hu₁ hu₂

/-- **Uniform dominating bound for the regularized Picone remainder.** When $\psi_1, \psi_2 \ge 0$
and $\varepsilon > 0$, the remainder factor $\varepsilon (u_1 + u_2)(u_1 - u_2)^2 / (u_1 u_2)$
lies in $[0, 2(\psi_1 - \psi_2)^2]$ uniformly in $\varepsilon > 0$. -/
theorem picone_dominating_bound {ψ₁ ψ₂ ε : ℝ}
    (hψ₁ : 0 ≤ ψ₁) (hψ₂ : 0 ≤ ψ₂) (hε : 0 < ε) :
    let u₁ := ψ₁ + ε
    let u₂ := ψ₂ + ε
    0 ≤ ε * ((u₁ + u₂) * (u₁ - u₂) ^ 2 / (u₁ * u₂)) ∧
      ε * ((u₁ + u₂) * (u₁ - u₂) ^ 2 / (u₁ * u₂)) ≤ 2 * (ψ₁ - ψ₂) ^ 2 := by
  dsimp only
  have hu₁ : ε ≤ ψ₁ + ε := le_add_of_nonneg_left hψ₁
  have hu₂ : ε ≤ ψ₂ + ε := le_add_of_nonneg_left hψ₂
  have hu₁_pos : 0 < ψ₁ + ε := hε.trans_le hu₁
  have hu₂_pos : 0 < ψ₂ + ε := hε.trans_le hu₂
  refine ⟨by positivity, ?_⟩
  have hid : ε * (((ψ₁ + ε) + (ψ₂ + ε)) * ((ψ₁ + ε) - (ψ₂ + ε)) ^ 2 /
      ((ψ₁ + ε) * (ψ₂ + ε))) =
      (ε / (ψ₂ + ε) + ε / (ψ₁ + ε)) * (ψ₁ - ψ₂) ^ 2 := by
    field_simp
    ring
  rw [hid]
  have h1 : ε / (ψ₂ + ε) ≤ 1 := div_le_one_of_le₀ hu₂ hu₂_pos.le
  have h2 : ε / (ψ₁ + ε) ≤ 1 := div_le_one_of_le₀ hu₁ hu₁_pos.le
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- **Nonpositivity of the Robin boundary pairing for regularized Picone test functions.** When
$\psi_1, \psi_2 \ge 0$, $\varepsilon > 0$, $\sigma > 0$, and $\psi_i + \sigma g_i = 0$, the
boundary flux $(u_1 - u_2^2 / u_1) g_1 + (u_2 - u_1^2 / u_2) g_2$ is nonpositive. -/
theorem picone_robin_boundary_nonpos {ψ₁ ψ₂ g₁ g₂ ε σ : ℝ}
    (hψ₁ : 0 ≤ ψ₁) (hψ₂ : 0 ≤ ψ₂) (hε : 0 < ε) (hσ : 0 < σ)
    (hbc₁ : ψ₁ + σ * g₁ = 0) (hbc₂ : ψ₂ + σ * g₂ = 0) :
    let u₁ := ψ₁ + ε
    let u₂ := ψ₂ + ε
    (u₁ - u₂ ^ 2 / u₁) * g₁ + (u₂ - u₁ ^ 2 / u₂) * g₂ ≤ 0 := by
  dsimp only
  have hu₁_pos : 0 < ψ₁ + ε := by linarith
  have hu₂_pos : 0 < ψ₂ + ε := by linarith
  have hg₁ : g₁ = -ψ₁ / σ := by rw [eq_div_iff hσ.ne']; linarith
  have hg₂ : g₂ = -ψ₂ / σ := by rw [eq_div_iff hσ.ne']; linarith
  rw [hg₁, hg₂]
  have hid : ((ψ₁ + ε) - (ψ₂ + ε) ^ 2 / (ψ₁ + ε)) * (-ψ₁ / σ) +
      ((ψ₂ + ε) - (ψ₁ + ε) ^ 2 / (ψ₂ + ε)) * (-ψ₂ / σ) =
      -(ε / σ * (((ψ₁ + ε) + (ψ₂ + ε)) * ((ψ₁ + ε) - (ψ₂ + ε)) ^ 2 /
        ((ψ₁ + ε) * (ψ₂ + ε)))) := by
    field_simp
    ring
  rw [hid]
  exact neg_nonpos.mpr (by positivity)

/-- **Dominated-convergence passage to $\varepsilon \to 0^+$ in the regularized Picone integral
inequality.** On any measure space $(X, \mu)$ with $b > 0$ and $\mu$-almost everywhere positive
functions $\psi_1, \psi_2$, if the regularized logistic damping integral is bounded by the
$O(\varepsilon)$ linear growth integral for all $\varepsilon > 0$ under integrable dominating
bounds, then $\int (\psi_1 + \psi_2)(\psi_1 - \psi_2)^2 \,\mathrm{d}\mu \le 0$. -/
theorem picone_dominated_convergence_le_zero {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {b : ℝ} (hb : 0 < b) {m ψ₁ ψ₂ : X → ℝ}
    (hψ₁_meas : AEStronglyMeasurable ψ₁ μ) (hψ₂_meas : AEStronglyMeasurable ψ₂ μ)
    (hm_meas : AEStronglyMeasurable m μ)
    (h_nonneg : ∀ᵐ x ∂μ, 0 ≤ ψ₁ x ∧ 0 ≤ ψ₂ x)
    (h_pos : ∀ᵐ x ∂μ, 0 < ψ₁ x ∧ 0 < ψ₂ x)
    (hboundF : Integrable (fun x ↦ b * (ψ₁ x + ψ₂ x + 2) * (ψ₁ x - ψ₂ x) ^ 2) μ)
    (hboundG : Integrable (fun x ↦ 2 * |m x| * (ψ₁ x - ψ₂ x) ^ 2) μ)
    (h_eps : ∀ ε > 0,
      ∫ x, b * ((ψ₁ x + ε) + (ψ₂ x + ε)) * ((ψ₁ x + ε) - (ψ₂ x + ε)) ^ 2 *
        (1 - ε ^ 2 / ((ψ₁ x + ε) * (ψ₂ x + ε))) ∂μ ≤
      ∫ x, ε * m x * (((ψ₁ x + ε) + (ψ₂ x + ε)) * ((ψ₁ x + ε) - (ψ₂ x + ε)) ^ 2 /
        ((ψ₁ x + ε) * (ψ₂ x + ε))) ∂μ) :
    ∫ x, (ψ₁ x + ψ₂ x) * (ψ₁ x - ψ₂ x) ^ 2 ∂μ ≤ 0 := by
  let F : ℕ → X → ℝ := fun k x ↦
    let ε : ℝ := 1 / ((k : ℝ) + 1)
    b * ((ψ₁ x + ε) + (ψ₂ x + ε)) * ((ψ₁ x + ε) - (ψ₂ x + ε)) ^ 2 *
      (1 - ε ^ 2 / ((ψ₁ x + ε) * (ψ₂ x + ε)))
  let G : ℕ → X → ℝ := fun k x ↦
    let ε : ℝ := 1 / ((k : ℝ) + 1)
    ε * m x * (((ψ₁ x + ε) + (ψ₂ x + ε)) * ((ψ₁ x + ε) - (ψ₂ x + ε)) ^ 2 /
      ((ψ₁ x + ε) * (ψ₂ x + ε)))
  let F_lim : X → ℝ := fun x ↦ b * (ψ₁ x + ψ₂ x) * (ψ₁ x - ψ₂ x) ^ 2
  let boundF : X → ℝ := fun x ↦ b * (ψ₁ x + ψ₂ x + 2) * (ψ₁ x - ψ₂ x) ^ 2
  let boundG : X → ℝ := fun x ↦ 2 * |m x| * (ψ₁ x - ψ₂ x) ^ 2
  have hε_pos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k ↦ by positivity
  have hε_le_one : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ≤ 1 := fun k ↦
    div_le_one_of_le₀ (by linarith) (by positivity)
  have hε_tendsto : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) μ := by
    intro k
    have hu1 : AEStronglyMeasurable (fun x ↦ ψ₁ x + 1 / ((k : ℝ) + 1)) μ :=
      hψ₁_meas.add aestronglyMeasurable_const
    have hu2 : AEStronglyMeasurable (fun x ↦ ψ₂ x + 1 / ((k : ℝ) + 1)) μ :=
      hψ₂_meas.add aestronglyMeasurable_const
    exact ((aestronglyMeasurable_const.mul (hu1.add hu2)).mul ((hu1.sub hu2).pow 2)).mul
      (aestronglyMeasurable_const.sub (aestronglyMeasurable_const.div₀ (hu1.mul hu2)))
  have hG_meas : ∀ k : ℕ, AEStronglyMeasurable (G k) μ := by
    intro k
    have hu1 : AEStronglyMeasurable (fun x ↦ ψ₁ x + 1 / ((k : ℝ) + 1)) μ :=
      hψ₁_meas.add aestronglyMeasurable_const
    have hu2 : AEStronglyMeasurable (fun x ↦ ψ₂ x + 1 / ((k : ℝ) + 1)) μ :=
      hψ₂_meas.add aestronglyMeasurable_const
    exact (aestronglyMeasurable_const.mul hm_meas).mul
      (((hu1.add hu2).mul ((hu1.sub hu2).pow 2)).div₀ (hu1.mul hu2))
  have hF_dom : ∀ k : ℕ, ∀ᵐ x ∂μ, ‖F k x‖ ≤ boundF x := by
    intro k
    filter_upwards [h_nonneg] with x ⟨h1, h2⟩
    set ε : ℝ := 1 / ((k : ℝ) + 1)
    have hεk : 0 < ε := hε_pos k
    have hε1 : ε ≤ 1 := hε_le_one k
    have hu1 : ε ≤ ψ₁ x + ε := le_add_of_nonneg_left h1
    have hu2 : ε ≤ ψ₂ x + ε := le_add_of_nonneg_left h2
    have hprod : ε ^ 2 ≤ (ψ₁ x + ε) * (ψ₂ x + ε) := by
      rw [sq]
      exact mul_le_mul hu1 hu2 hεk.le (hεk.trans_le hu1).le
    have hfac_nn : 0 ≤ 1 - ε ^ 2 / ((ψ₁ x + ε) * (ψ₂ x + ε)) :=
      sub_nonneg.mpr (div_le_one_of_le₀ hprod (by positivity))
    have hfac_le : 1 - ε ^ 2 / ((ψ₁ x + ε) * (ψ₂ x + ε)) ≤ 1 := by
      have : 0 ≤ ε ^ 2 / ((ψ₁ x + ε) * (ψ₂ x + ε)) := by positivity
      linarith
    have hF_nn : 0 ≤ F k x := by
      dsimp [F]
      exact mul_nonneg (mul_nonneg (mul_nonneg hb.le (by linarith)) (sq_nonneg _)) hfac_nn
    rw [Real.norm_eq_abs, abs_of_nonneg hF_nn]
    dsimp only [F, boundF]
    have hdiff_eq : (ψ₁ x + ε) - (ψ₂ x + ε) = ψ₁ x - ψ₂ x := by ring
    rw [hdiff_eq]
    calc b * ((ψ₁ x + ε) + (ψ₂ x + ε)) * (ψ₁ x - ψ₂ x) ^ 2 *
          (1 - ε ^ 2 / ((ψ₁ x + ε) * (ψ₂ x + ε)))
      _ ≤ b * ((ψ₁ x + ε) + (ψ₂ x + ε)) * (ψ₁ x - ψ₂ x) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hfac_le
            (mul_nonneg (mul_nonneg hb.le (by linarith)) (sq_nonneg _))
      _ ≤ b * (ψ₁ x + ψ₂ x + 2) * (ψ₁ x - ψ₂ x) ^ 2 := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hb.le)
            (sq_nonneg _)
  have hG_dom : ∀ k : ℕ, ∀ᵐ x ∂μ, ‖G k x‖ ≤ boundG x := by
    intro k
    filter_upwards [h_nonneg] with x ⟨h1, h2⟩
    set ε : ℝ := 1 / ((k : ℝ) + 1)
    obtain ⟨hdom_nn, hdom_le⟩ := picone_dominating_bound h1 h2 (hε_pos k)
    have hG_eq : G k x = m x * (ε * (((ψ₁ x + ε) + (ψ₂ x + ε)) *
        ((ψ₁ x + ε) - (ψ₂ x + ε)) ^ 2 / ((ψ₁ x + ε) * (ψ₂ x + ε)))) := by
      dsimp only [G]
      ring
    rw [hG_eq, Real.norm_eq_abs, abs_mul, abs_of_nonneg hdom_nn]
    calc |m x| * (ε * (((ψ₁ x + ε) + (ψ₂ x + ε)) * ((ψ₁ x + ε) - (ψ₂ x + ε)) ^ 2 /
          ((ψ₁ x + ε) * (ψ₂ x + ε))))
      _ ≤ |m x| * (2 * (ψ₁ x - ψ₂ x) ^ 2) := mul_le_mul_of_nonneg_left hdom_le (abs_nonneg _)
      _ = boundG x := by dsimp [boundG]; ring
  have hF_lim : ∀ᵐ x ∂μ, Tendsto (fun k ↦ F k x) atTop (𝓝 (F_lim x)) := by
    filter_upwards [h_pos] with x ⟨h1, h2⟩
    have hprod_ne : ψ₁ x * ψ₂ x ≠ 0 := mul_ne_zero h1.ne' h2.ne'
    have hu1_t : Tendsto (fun k : ℕ ↦ ψ₁ x + 1 / ((k : ℝ) + 1)) atTop (𝓝 (ψ₁ x)) := by
      simpa using tendsto_const_nhds.add hε_tendsto
    have hu2_t : Tendsto (fun k : ℕ ↦ ψ₂ x + 1 / ((k : ℝ) + 1)) atTop (𝓝 (ψ₂ x)) := by
      simpa using tendsto_const_nhds.add hε_tendsto
    have hfac_t : Tendsto (fun k : ℕ ↦
        1 - (1 / ((k : ℝ) + 1)) ^ 2 /
          ((ψ₁ x + 1 / ((k : ℝ) + 1)) * (ψ₂ x + 1 / ((k : ℝ) + 1)))) atTop (𝓝 1) := by
      have hnum : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
        simpa using hε_tendsto.pow 2
      have hden : Tendsto (fun k : ℕ ↦
          (ψ₁ x + 1 / ((k : ℝ) + 1)) * (ψ₂ x + 1 / ((k : ℝ) + 1))) atTop (𝓝 (ψ₁ x * ψ₂ x)) :=
        hu1_t.mul hu2_t
      have hdiv : Tendsto (fun k : ℕ ↦
          (1 / ((k : ℝ) + 1)) ^ 2 /
            ((ψ₁ x + 1 / ((k : ℝ) + 1)) * (ψ₂ x + 1 / ((k : ℝ) + 1)))) atTop (𝓝 0) := by
        simpa only [Pi.div_def, zero_div] using hnum.div hden hprod_ne
      simpa using tendsto_const_nhds.sub hdiv
    have hmain : Tendsto (fun k : ℕ ↦
        b * ((ψ₁ x + 1 / ((k : ℝ) + 1)) + (ψ₂ x + 1 / ((k : ℝ) + 1))) *
          ((ψ₁ x + 1 / ((k : ℝ) + 1)) - (ψ₂ x + 1 / ((k : ℝ) + 1))) ^ 2)
        atTop (𝓝 (b * (ψ₁ x + ψ₂ x) * (ψ₁ x - ψ₂ x) ^ 2)) :=
      ((tendsto_const_nhds.mul (hu1_t.add hu2_t)).mul ((hu1_t.sub hu2_t).pow 2))
    simpa [F, F_lim] using hmain.mul hfac_t
  have hG_lim : ∀ᵐ x ∂μ, Tendsto (fun k ↦ G k x) atTop (𝓝 0) := by
    filter_upwards [h_pos] with x ⟨h1, h2⟩
    have hprod_ne : ψ₁ x * ψ₂ x ≠ 0 := mul_ne_zero h1.ne' h2.ne'
    have hu1_t : Tendsto (fun k : ℕ ↦ ψ₁ x + 1 / ((k : ℝ) + 1)) atTop (𝓝 (ψ₁ x)) := by
      simpa using tendsto_const_nhds.add hε_tendsto
    have hu2_t : Tendsto (fun k : ℕ ↦ ψ₂ x + 1 / ((k : ℝ) + 1)) atTop (𝓝 (ψ₂ x)) := by
      simpa using tendsto_const_nhds.add hε_tendsto
    have hq_t : Tendsto (fun k : ℕ ↦
        ((ψ₁ x + 1 / ((k : ℝ) + 1)) + (ψ₂ x + 1 / ((k : ℝ) + 1))) *
          ((ψ₁ x + 1 / ((k : ℝ) + 1)) - (ψ₂ x + 1 / ((k : ℝ) + 1))) ^ 2 /
          ((ψ₁ x + 1 / ((k : ℝ) + 1)) * (ψ₂ x + 1 / ((k : ℝ) + 1))))
        atTop (𝓝 ((ψ₁ x + ψ₂ x) * (ψ₁ x - ψ₂ x) ^ 2 / (ψ₁ x * ψ₂ x))) :=
      ((hu1_t.add hu2_t).mul ((hu1_t.sub hu2_t).pow 2)).div (hu1_t.mul hu2_t) hprod_ne
    simpa [G] using (hε_tendsto.mul tendsto_const_nhds).mul hq_t
  have hF_int_lim : Tendsto (fun k ↦ ∫ x, F k x ∂μ) atTop (𝓝 (∫ x, F_lim x ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence boundF (.of_forall hF_meas)
      (.of_forall hF_dom) hboundF hF_lim
  have hG_int_lim : Tendsto (fun k ↦ ∫ x, G k x ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_integral_filter_of_dominated_convergence boundG (.of_forall hG_meas)
      (.of_forall hG_dom) hboundG hG_lim
  have hlim_le : ∫ x, F_lim x ∂μ ≤ 0 :=
    le_of_tendsto_of_tendsto hF_int_lim hG_int_lim
      (Eventually.of_forall fun k ↦ h_eps (1 / ((k : ℝ) + 1)) (hε_pos k))
  have hmul : b * ∫ x, (ψ₁ x + ψ₂ x) * (ψ₁ x - ψ₂ x) ^ 2 ∂μ ≤ 0 := by
    rw [← integral_const_mul]
    simpa [F_lim, mul_assoc] using hlim_le
  exact nonpos_of_mul_nonpos_right hmul hb

end PiconeIdentity

/-! ### Section 2: Uniqueness of Positive Solutions on Gauss--Green Domains -/

section EllipticUniqueness

private lemma integral_mul_laplacian_add_inner_gradient {n : ℕ}
    {D : GaussGreenBundle n} (hD : IsGaussGreenBoundaryDomain D.interiorSet D)
    {f u : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f) (hu : ContDiff ℝ 2 u) :
    IntegrableOn (fun x ↦ f x * Δ u x + ⟪∇ f x, ∇ u x⟫_ℝ) D.interiorSet volume ∧
      ∫ x in D.interiorSet, (f x * Δ u x + ⟪∇ f x, ∇ u x⟫_ℝ) =
        ∫ y in D.boundarySet, f y * ⟪∇ u y, D.outwardNormal y⟫_ℝ ∂D.boundaryMeasure := by
  obtain ⟨-, hBnd, -, -, -, -, -, hDiv⟩ := isGaussGreenBoundaryDomain_iff.mp hD
  have hu_grad : ContDiff ℝ 1 (∇ u) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp
      (hu.fderiv_right (m := 1) (by norm_num))
  let V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ f y • ∇ u y
  have hV : ContDiff ℝ 1 V := hf.smul hu_grad
  have hdiv_eq : fderivDivergence V = fun x ↦ f x * Δ u x + ⟪∇ f x, ∇ u x⟫_ℝ := by
    ext x
    have hfd : DifferentiableAt ℝ f x := hf.differentiable one_ne_zero x
    have hterm : ∀ j : Fin n,
        fderiv ℝ (fun y ↦ f y * (∇ u y) j) x (EuclideanSpace.single j 1) =
          f x * fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1)) x
            (EuclideanSpace.single j 1) +
            fderiv ℝ f x (EuclideanSpace.single j 1) * (∇ u x) j := by
      intro j
      have hproj_eq : ∀ y, (∇ u y) j = fderiv ℝ u y (EuclideanSpace.single j 1) := by
        intro y
        have h1 : ⟪∇ u y, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = (∇ u y) j := by
          rw [EuclideanSpace.inner_single_right]
          simp
        rw [← h1, inner_gradient_left]
      simp_rw [hproj_eq]
      have huj : DifferentiableAt ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1)) x :=
        ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable
          one_ne_zero x
      rw [(hfd.hasFDerivAt.fun_mul huj.hasFDerivAt).fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    have hΔ : Δ u x = ∑ j : Fin n,
        fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1)) x
          (EuclideanSpace.single j 1) := by
      have hb := TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin n) ℝ)
        ((hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)
      rw [hb]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hbj : EuclideanSpace.basisFun (Fin n) ℝ j = EuclideanSpace.single j (1 : ℝ) := by
        ext k
        simp [EuclideanSpace.basisFun_apply, PiLp.single_apply]
      rw [hbj]
    have hgrad : ∑ j : Fin n, fderiv ℝ f x (EuclideanSpace.single j 1) * (∇ u x) j =
        ⟪∇ f x, ∇ u x⟫_ℝ := by
      have hdecom : ∇ u x = ∑ j : Fin n, (∇ u x) j • EuclideanSpace.single j (1 : ℝ) := by
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hdecom, inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_right, inner_gradient_left, mul_comm]
    simp only [fderivDivergence_apply, V, PiLp.smul_apply, smul_eq_mul, hterm,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← hΔ, hgrad]
  obtain ⟨hint, -, heq⟩ := hDiv V hV
  rw [hdiv_eq] at hint heq
  refine ⟨hint, heq.trans ?_⟩
  rw [hBnd]
  refine setIntegral_congr_fun isClosed_frontier.measurableSet fun y _ ↦ ?_
  simp only [V, real_inner_smul_left]

private lemma picone_gaussGreen_eps_ineq {n : ℕ} {D : GaussGreenBundle n}
    (hΩ_open : IsOpen D.interiorSet) (hΩ_bdd : Bornology.IsBounded D.interiorSet)
    (hD : IsGaussGreenBoundaryDomain D.interiorSet D)
    {d b : ℝ} (hd : 0 < d)
    {m : EuclideanSpace ℝ (Fin n) → ℝ} (hm : ContinuousOn m (closure D.interiorSet))
    {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ₁ : ContDiff ℝ 2 ψ₁) (hψ₂ : ContDiff ℝ 2 ψ₂)
    (hψ_nonneg : ∀ x ∈ closure D.interiorSet, 0 ≤ ψ₁ x ∧ 0 ≤ ψ₂ x)
    (hpde₁ : ∀ x ∈ D.interiorSet, -d * Δ ψ₁ x = m x * ψ₁ x - b * ψ₁ x ^ 2)
    (hpde₂ : ∀ x ∈ D.interiorSet, -d * Δ ψ₂ x = m x * ψ₂ x - b * ψ₂ x ^ 2)
    (hbc : ∀ ε > 0, ∀ x ∈ D.boundarySet,
      let u₁ := ψ₁ x + ε
      let u₂ := ψ₂ x + ε
      (u₁ - u₂ ^ 2 / u₁) * ⟪∇ ψ₁ x, D.outwardNormal x⟫_ℝ +
        (u₂ - u₁ ^ 2 / u₂) * ⟪∇ ψ₂ x, D.outwardNormal x⟫_ℝ ≤ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ x in D.interiorSet,
      b * ((ψ₁ x + ε) + (ψ₂ x + ε)) * ((ψ₁ x + ε) - (ψ₂ x + ε)) ^ 2 *
        (1 - ε ^ 2 / ((ψ₁ x + ε) * (ψ₂ x + ε))) ≤
    ∫ x in D.interiorSet,
      ε * m x * (((ψ₁ x + ε) + (ψ₂ x + ε)) * ((ψ₁ x + ε) - (ψ₂ x + ε)) ^ 2 /
        ((ψ₁ x + ε) * (ψ₂ x + ε))) := by
  set Ω := D.interiorSet
  obtain ⟨-, hBnd, -, -, -, -, -, -⟩ := isGaussGreenBoundaryDomain_iff.mp hD
  let U : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | -(ε / 2) < ψ₁ x} ∩ {x | -(ε / 2) < ψ₂ x}
  have hU_open : IsOpen U :=
    (isOpen_Ioi.preimage hψ₁.continuous).inter (isOpen_Ioi.preimage hψ₂.continuous)
  have hclU : closure Ω ⊆ U := by
    intro x hx
    simp only [U, mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨by linarith [(hψ_nonneg x hx).1], by linarith [(hψ_nonneg x hx).2]⟩
  obtain ⟨χ, hχ_cd, hχ_range, hχ_one, -, hχ_tsupp⟩ :=
    hΩ_bdd.isCompact_closure.exists_contDiff_cutoff_eventuallyEq_one hU_open hclU
  let u₁t : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ χ y * ψ₁ y + ε
  let u₂t : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ χ y * ψ₂ y + ε
  have hu_pos : ∀ y : EuclideanSpace ℝ (Fin n), ε / 2 < u₁t y ∧ ε / 2 < u₂t y := by
    intro y
    have hχ0 : 0 ≤ χ y := (hχ_range (mem_range_self y)).1
    have hχ1 : χ y ≤ 1 := (hχ_range (mem_range_self y)).2
    by_cases hy : y ∈ tsupport χ
    · obtain ⟨hy1, hy2⟩ := hχ_tsupp hy
      simp only [Set.mem_ofPred_eq] at hy1 hy2
      constructor
      · by_cases hpos : 0 ≤ ψ₁ y
        · have : 0 ≤ χ y * ψ₁ y := mul_nonneg hχ0 hpos
          dsimp [u₁t]; linarith
        · push Not at hpos
          have : ψ₁ y ≤ χ y * ψ₁ y := by nlinarith
          dsimp [u₁t]; linarith
      · by_cases hpos : 0 ≤ ψ₂ y
        · have : 0 ≤ χ y * ψ₂ y := mul_nonneg hχ0 hpos
          dsimp [u₂t]; linarith
        · push Not at hpos
          have : ψ₂ y ≤ χ y * ψ₂ y := by nlinarith
          dsimp [u₂t]; linarith
    · have h0 : χ y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp only [u₁t, u₂t, h0, zero_mul, zero_add]
      constructor <;> linarith
  have hu₁t_cd : ContDiff ℝ 1 u₁t :=
    ((hχ_cd.of_le (by simp)).mul (hψ₁.of_le (by norm_num))).add contDiff_const
  have hu₂t_cd : ContDiff ℝ 1 u₂t :=
    ((hχ_cd.of_le (by simp)).mul (hψ₂.of_le (by norm_num))).add contDiff_const
  let φ₁t : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ u₁t y - u₂t y ^ 2 / u₁t y
  let φ₂t : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ u₂t y - u₁t y ^ 2 / u₂t y
  have hφ₁t_cd : ContDiff ℝ 1 φ₁t :=
    hu₁t_cd.sub ((hu₂t_cd.pow 2).div hu₁t_cd fun y ↦ ((half_pos hε).trans (hu_pos y).1).ne')
  have hφ₂t_cd : ContDiff ℝ 1 φ₂t :=
    hu₂t_cd.sub ((hu₁t_cd.pow 2).div hu₂t_cd fun y ↦ ((half_pos hε).trans (hu_pos y).2).ne')
  obtain ⟨hint1, heq1⟩ := integral_mul_laplacian_add_inner_gradient hD hφ₁t_cd hψ₁
  obtain ⟨hint2, heq2⟩ := integral_mul_laplacian_add_inner_gradient hD hφ₂t_cd hψ₂
  have hbd_le :
      (∫ y in D.boundarySet, φ₁t y * ⟪∇ ψ₁ y, D.outwardNormal y⟫_ℝ ∂D.boundaryMeasure) +
        (∫ y in D.boundarySet, φ₂t y * ⟪∇ ψ₂ y, D.outwardNormal y⟫_ℝ ∂D.boundaryMeasure) ≤
        0 := by
    have hmeas_bd : MeasurableSet D.boundarySet := hBnd ▸ isClosed_frontier.measurableSet
    have hi1 : IntegrableOn (fun y ↦ φ₁t y * ⟪∇ ψ₁ y, D.outwardNormal y⟫_ℝ)
        D.boundarySet D.boundaryMeasure := by
      obtain ⟨-, hi, -⟩ := (isGaussGreenBoundaryDomain_iff.mp hD).2.2.2.2.2.2.2
        (fun y ↦ φ₁t y • ∇ ψ₁ y)
        (hφ₁t_cd.smul ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp
          (hψ₁.fderiv_right (m := 1) (by norm_num))))
      rw [hBnd]
      simpa only [real_inner_smul_left] using hi
    have hi2 : IntegrableOn (fun y ↦ φ₂t y * ⟪∇ ψ₂ y, D.outwardNormal y⟫_ℝ)
        D.boundarySet D.boundaryMeasure := by
      obtain ⟨-, hi, -⟩ := (isGaussGreenBoundaryDomain_iff.mp hD).2.2.2.2.2.2.2
        (fun y ↦ φ₂t y • ∇ ψ₂ y)
        (hφ₂t_cd.smul ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp
          (hψ₂.fderiv_right (m := 1) (by norm_num))))
      rw [hBnd]
      simpa only [real_inner_smul_left] using hi
    rw [← integral_add hi1 hi2]
    refine setIntegral_nonpos hmeas_bd fun y hy ↦ ?_
    have hy_cl : y ∈ closure Ω := frontier_subset_closure (hBnd ▸ hy)
    have hχy : χ y = 1 := (hχ_one y hy_cl).self_of_nhds
    have hφ1_eq : φ₁t y = (ψ₁ y + ε) - (ψ₂ y + ε) ^ 2 / (ψ₁ y + ε) := by
      simp [φ₁t, u₁t, u₂t, hχy]
    have hφ2_eq : φ₂t y = (ψ₂ y + ε) - (ψ₁ y + ε) ^ 2 / (ψ₂ y + ε) := by
      simp [φ₂t, u₁t, u₂t, hχy]
    rw [hφ1_eq, hφ2_eq]
    exact hbc ε hε y hy
  have hvol_le : ∫ x in Ω, d * ((φ₁t x * Δ ψ₁ x + ⟪∇ φ₁t x, ∇ ψ₁ x⟫_ℝ) +
      (φ₂t x * Δ ψ₂ x + ⟪∇ φ₂t x, ∇ ψ₂ x⟫_ℝ)) ≤ 0 := by
    rw [integral_const_mul, integral_add hint1 hint2, heq1, heq2]
    exact mul_nonpos_of_nonneg_of_nonpos hd.le hbd_le
  let lhsFn : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    b * ((ψ₁ x + ε) + (ψ₂ x + ε)) * ((ψ₁ x + ε) - (ψ₂ x + ε)) ^ 2 *
      (1 - ε ^ 2 / ((ψ₁ x + ε) * (ψ₂ x + ε)))
  let rhsFn : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    ε * m x * (((ψ₁ x + ε) + (ψ₂ x + ε)) * ((ψ₁ x + ε) - (ψ₂ x + ε)) ^ 2 /
      ((ψ₁ x + ε) * (ψ₂ x + ε)))
  have h_u_cl_pos : ∀ x ∈ closure Ω, 0 < ψ₁ x + ε ∧ 0 < ψ₂ x + ε := fun x hx ↦
    ⟨by linarith [(hψ_nonneg x hx).1], by linarith [(hψ_nonneg x hx).2]⟩
  have hlhs_cont : ContinuousOn lhsFn (closure Ω) := by
    refine ContinuousOn.mul ?_ (continuousOn_const.sub (continuousOn_const.div ?_ ?_))
    · exact ((continuousOn_const.mul ((hψ₁.continuous.continuousOn.add continuousOn_const).add
        (hψ₂.continuous.continuousOn.add continuousOn_const))).mul
        (((hψ₁.continuous.continuousOn.add continuousOn_const).sub
        (hψ₂.continuous.continuousOn.add continuousOn_const)).pow 2))
    · exact (hψ₁.continuous.continuousOn.add continuousOn_const).mul
        (hψ₂.continuous.continuousOn.add continuousOn_const)
    · intro x hx
      exact mul_ne_zero (h_u_cl_pos x hx).1.ne' (h_u_cl_pos x hx).2.ne'
  have hrhs_cont : ContinuousOn rhsFn (closure Ω) := by
    refine (continuousOn_const.mul hm).mul (ContinuousOn.div ?_ ?_ ?_)
    · exact ((hψ₁.continuous.continuousOn.add continuousOn_const).add
        (hψ₂.continuous.continuousOn.add continuousOn_const)).mul
        (((hψ₁.continuous.continuousOn.add continuousOn_const).sub
        (hψ₂.continuous.continuousOn.add continuousOn_const)).pow 2)
    · exact (hψ₁.continuous.continuousOn.add continuousOn_const).mul
        (hψ₂.continuous.continuousOn.add continuousOn_const)
    · intro x hx
      exact mul_ne_zero (h_u_cl_pos x hx).1.ne' (h_u_cl_pos x hx).2.ne'
  have hlhs_int : IntegrableOn lhsFn Ω volume :=
    (hlhs_cont.integrableOn_compact hΩ_bdd.isCompact_closure).mono_set subset_closure
  have hrhs_int : IntegrableOn rhsFn Ω volume :=
    (hrhs_cont.integrableOn_compact hΩ_bdd.isCompact_closure).mono_set subset_closure
  have hpt_le : ∀ x ∈ Ω, lhsFn x - rhsFn x ≤
      d * ((φ₁t x * Δ ψ₁ x + ⟪∇ φ₁t x, ∇ ψ₁ x⟫_ℝ) +
        (φ₂t x * Δ ψ₂ x + ⟪∇ φ₂t x, ∇ ψ₂ x⟫_ℝ)) := by
    intro x hx
    have hx_cl : x ∈ closure Ω := subset_closure hx
    have hu1x : ψ₁ x + ε ≠ 0 := (h_u_cl_pos x hx_cl).1.ne'
    have hu2x : ψ₂ x + ε ≠ 0 := (h_u_cl_pos x hx_cl).2.ne'
    have hev1 : φ₁t =ᶠ[𝓝 x] fun y ↦ (ψ₁ y + ε) - (ψ₂ y + ε) ^ 2 / (ψ₁ y + ε) := by
      filter_upwards [hχ_one x hx_cl] with y hy
      simp [φ₁t, u₁t, u₂t, hy]
    have hev2 : φ₂t =ᶠ[𝓝 x] fun y ↦ (ψ₂ y + ε) - (ψ₁ y + ε) ^ 2 / (ψ₂ y + ε) := by
      filter_upwards [hχ_one x hx_cl] with y hy
      simp [φ₂t, u₁t, u₂t, hy]
    have hφ1x : φ₁t x = (ψ₁ x + ε) - (ψ₂ x + ε) ^ 2 / (ψ₁ x + ε) := hev1.eq_of_nhds
    have hφ2x : φ₂t x = (ψ₂ x + ε) - (ψ₁ x + ε) ^ 2 / (ψ₂ x + ε) := hev2.eq_of_nhds
    have hg1x : ∇ φ₁t x = ∇ (fun y ↦ (ψ₁ y + ε) - (ψ₂ y + ε) ^ 2 / (ψ₁ y + ε)) x :=
      hev1.gradient_eq
    have hg2x : ∇ φ₂t x = ∇ (fun y ↦ (ψ₂ y + ε) - (ψ₁ y + ε) ^ 2 / (ψ₂ y + ε)) x :=
      hev2.gradient_eq
    obtain ⟨-, -, hpic⟩ := picone_regularized_identity hψ₁ hψ₂ ε hu1x hu2x
    have hpic_nn : 0 ≤ ⟪∇ ψ₁ x, ∇ φ₁t x⟫_ℝ + ⟪∇ ψ₂ x, ∇ φ₂t x⟫_ℝ := by
      rw [hg1x, hg2x, hpic]
      positivity
    have hreact := picone_pde_reaction_identity hu1x hu2x (hpde₁ x hx) (hpde₂ x hx)
    have hd_eq : d * ((φ₁t x * Δ ψ₁ x + ⟪∇ φ₁t x, ∇ ψ₁ x⟫_ℝ) +
        (φ₂t x * Δ ψ₂ x + ⟪∇ φ₂t x, ∇ ψ₂ x⟫_ℝ)) =
        d * (⟪∇ ψ₁ x, ∇ φ₁t x⟫_ℝ + ⟪∇ ψ₂ x, ∇ φ₂t x⟫_ℝ) -
          (φ₁t x * (-d * Δ ψ₁ x) + φ₂t x * (-d * Δ ψ₂ x)) := by
      rw [real_inner_comm (∇ φ₁t x), real_inner_comm (∇ φ₂t x)]
      ring
    rw [hd_eq, hφ1x, hφ2x, hreact]
    dsimp only [lhsFn, rhsFn]
    nlinarith [mul_nonneg hd.le hpic_nn]
  have hsub_le : (∫ x in Ω, lhsFn x) - (∫ x in Ω, rhsFn x) ≤ 0 := by
    rw [← integral_sub hlhs_int hrhs_int]
    exact (setIntegral_mono_on (hlhs_int.sub hrhs_int) ((hint1.add hint2).const_mul d)
      hΩ_open.measurableSet hpt_le).trans hvol_le
  linarith

private lemma unique_pos_logistic_elliptic_core {n : ℕ} {D : GaussGreenBundle n}
    (hΩ_open : IsOpen D.interiorSet) (hΩ_bdd : Bornology.IsBounded D.interiorSet)
    (hD : IsGaussGreenBoundaryDomain D.interiorSet D)
    {d b : ℝ} (hd : 0 < d) (hb : 0 < b)
    {m : EuclideanSpace ℝ (Fin n) → ℝ} (hm : ContinuousOn m (closure D.interiorSet))
    {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ₁ : ContDiff ℝ 2 ψ₁) (hψ₂ : ContDiff ℝ 2 ψ₂)
    (hψ_nonneg : ∀ x ∈ closure D.interiorSet, 0 ≤ ψ₁ x ∧ 0 ≤ ψ₂ x)
    (hψ_pos : ∀ x ∈ D.interiorSet, 0 < ψ₁ x ∧ 0 < ψ₂ x)
    (hpde₁ : ∀ x ∈ D.interiorSet, -d * Δ ψ₁ x = m x * ψ₁ x - b * ψ₁ x ^ 2)
    (hpde₂ : ∀ x ∈ D.interiorSet, -d * Δ ψ₂ x = m x * ψ₂ x - b * ψ₂ x ^ 2)
    (hbc : ∀ ε > 0, ∀ x ∈ D.boundarySet,
      let u₁ := ψ₁ x + ε
      let u₂ := ψ₂ x + ε
      (u₁ - u₂ ^ 2 / u₁) * ⟪∇ ψ₁ x, D.outwardNormal x⟫_ℝ +
        (u₂ - u₁ ^ 2 / u₂) * ⟪∇ ψ₂ x, D.outwardNormal x⟫_ℝ ≤ 0) :
    ∀ x ∈ D.interiorSet, ψ₁ x = ψ₂ x := by
  set Ω := D.interiorSet
  have h_eps_ineq : ∀ ε > 0,
      ∫ x in Ω, b * ((ψ₁ x + ε) + (ψ₂ x + ε)) * ((ψ₁ x + ε) - (ψ₂ x + ε)) ^ 2 *
        (1 - ε ^ 2 / ((ψ₁ x + ε) * (ψ₂ x + ε))) ≤
      ∫ x in Ω, ε * m x * (((ψ₁ x + ε) + (ψ₂ x + ε)) * ((ψ₁ x + ε) - (ψ₂ x + ε)) ^ 2 /
        ((ψ₁ x + ε) * (ψ₂ x + ε))) :=
    fun _ hε ↦ picone_gaussGreen_eps_ineq hΩ_open hΩ_bdd hD hd hm hψ₁ hψ₂ hψ_nonneg
      hpde₁ hpde₂ hbc hε
  have hboundF : Integrable (fun x ↦ b * (ψ₁ x + ψ₂ x + 2) * (ψ₁ x - ψ₂ x) ^ 2)
      (volume.restrict Ω) := by
    have hc : Continuous fun x ↦ b * (ψ₁ x + ψ₂ x + 2) * (ψ₁ x - ψ₂ x) ^ 2 :=
      (continuous_const.mul ((hψ₁.continuous.add hψ₂.continuous).add continuous_const)).mul
        ((hψ₁.continuous.sub hψ₂.continuous).pow 2)
    exact (hc.continuousOn.integrableOn_compact hΩ_bdd.isCompact_closure).mono_set subset_closure
  have hboundG : Integrable (fun x ↦ 2 * |m x| * (ψ₁ x - ψ₂ x) ^ 2) (volume.restrict Ω) := by
    have hc : ContinuousOn (fun x ↦ 2 * |m x| * (ψ₁ x - ψ₂ x) ^ 2) (closure Ω) :=
      (continuousOn_const.mul hm.norm).mul
        ((hψ₁.continuous.continuousOn.sub hψ₂.continuous.continuousOn).pow 2)
    exact (hc.integrableOn_compact hΩ_bdd.isCompact_closure).mono_set subset_closure
  have h_unweighted_le : ∫ x in Ω, (ψ₁ x + ψ₂ x) * (ψ₁ x - ψ₂ x) ^ 2 ≤ 0 :=
    picone_dominated_convergence_le_zero (volume.restrict Ω) hb
      hψ₁.continuous.aestronglyMeasurable hψ₂.continuous.aestronglyMeasurable
      ((hm.mono subset_closure).aestronglyMeasurable hΩ_open.measurableSet)
      (ae_restrict_of_forall_mem hΩ_open.measurableSet fun x hx ↦ hψ_nonneg x (subset_closure hx))
      (ae_restrict_of_forall_mem hΩ_open.measurableSet hψ_pos)
      hboundF hboundG h_eps_ineq
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (ψ₁ x + ψ₂ x) * (ψ₁ x - ψ₂ x) ^ 2
  have hg_cont : Continuous g :=
    (hψ₁.continuous.add hψ₂.continuous).mul ((hψ₁.continuous.sub hψ₂.continuous).pow 2)
  have hg_int : IntegrableOn g Ω volume :=
    (hg_cont.continuousOn.integrableOn_compact hΩ_bdd.isCompact_closure).mono_set subset_closure
  have hg_nn : ∀ x ∈ Ω, 0 ≤ g x := fun x hx ↦
    mul_nonneg (by linarith [(hψ_pos x hx).1, (hψ_pos x hx).2]) (sq_nonneg _)
  have hg_eq0 : ∫ x in Ω, g x = 0 :=
    le_antisymm h_unweighted_le (setIntegral_nonneg hΩ_open.measurableSet hg_nn)
  have hg_ae0 : g =ᵐ[volume.restrict Ω] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem hΩ_open.measurableSet hg_nn) hg_int).mp hg_eq0
  have hg_zero : ∀ x ∈ Ω, g x = 0 :=
    Measure.eqOn_open_of_ae_eq hg_ae0 hΩ_open hg_cont.continuousOn continuousOn_const
  intro x hx
  rcases mul_eq_zero.mp (hg_zero x hx) with hsum | hdiff
  · linarith [(hψ_pos x hx).1, (hψ_pos x hx).2]
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff)

/-- **Uniqueness of positive solutions to heterogeneous logistic Dirichlet problems.** On a
bounded open $C^1$ Gauss--Green domain $\Omega \subset \mathbb{R}^n$ with $d > 0$, $b > 0$, and
$m \in C(\overline{\Omega})$, any two $C^2$ solutions $\psi_1, \psi_2$ of
$-d\Delta\psi_i = m(x)\psi_i - b\psi_i^2$ in $\Omega$ that are nonnegative on $\overline{\Omega}$,
strictly positive in $\Omega$, and vanish on $\partial\Omega$ coincide throughout $\Omega$. -/
theorem unique_pos_dirichlet_logistic_elliptic {n : ℕ} {D : GaussGreenBundle n}
    (hΩ_open : IsOpen D.interiorSet) (hΩ_bdd : Bornology.IsBounded D.interiorSet)
    (hD : IsGaussGreenBoundaryDomain D.interiorSet D)
    {d b : ℝ} (hd : 0 < d) (hb : 0 < b)
    {m : EuclideanSpace ℝ (Fin n) → ℝ} (hm : ContinuousOn m (closure D.interiorSet))
    {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ₁ : ContDiff ℝ 2 ψ₁) (hψ₂ : ContDiff ℝ 2 ψ₂)
    (hψ_nonneg : ∀ x ∈ closure D.interiorSet, 0 ≤ ψ₁ x ∧ 0 ≤ ψ₂ x)
    (hψ_pos : ∀ x ∈ D.interiorSet, 0 < ψ₁ x ∧ 0 < ψ₂ x)
    (hpde₁ : ∀ x ∈ D.interiorSet, -d * Δ ψ₁ x = m x * ψ₁ x - b * ψ₁ x ^ 2)
    (hpde₂ : ∀ x ∈ D.interiorSet, -d * Δ ψ₂ x = m x * ψ₂ x - b * ψ₂ x ^ 2)
    (hbc : ∀ x ∈ D.boundarySet, ψ₁ x = 0 ∧ ψ₂ x = 0) :
    ∀ x ∈ D.interiorSet, ψ₁ x = ψ₂ x := by
  refine unique_pos_logistic_elliptic_core hΩ_open hΩ_bdd hD hd hb hm hψ₁ hψ₂
    hψ_nonneg hψ_pos hpde₁ hpde₂ fun ε hε x hx ↦ ?_
  dsimp only
  obtain ⟨h1, h2⟩ := hbc x hx
  have h1' : (ψ₁ x + ε) - (ψ₂ x + ε) ^ 2 / (ψ₁ x + ε) = 0 := by
    rw [h1, h2]; field_simp; ring
  have h2' : (ψ₂ x + ε) - (ψ₁ x + ε) ^ 2 / (ψ₂ x + ε) = 0 := by
    rw [h1, h2]; field_simp; ring
  rw [h1', h2', zero_mul, zero_mul, add_zero]

/-- **Uniqueness of positive solutions to heterogeneous logistic Neumann problems.** On a
bounded open $C^1$ Gauss--Green domain $\Omega \subset \mathbb{R}^n$ with $d > 0$, $b > 0$, and
$m \in C(\overline{\Omega})$, any two $C^2$ solutions $\psi_1, \psi_2$ of
$-d\Delta\psi_i = m(x)\psi_i - b\psi_i^2$ in $\Omega$ that are nonnegative on $\overline{\Omega}$,
strictly positive in $\Omega$, and satisfy $\partial_\nu \psi_i = 0$ on $\partial\Omega$ coincide
throughout $\Omega$. -/
theorem unique_pos_neumann_logistic_elliptic {n : ℕ} {D : GaussGreenBundle n}
    (hΩ_open : IsOpen D.interiorSet) (hΩ_bdd : Bornology.IsBounded D.interiorSet)
    (hD : IsGaussGreenBoundaryDomain D.interiorSet D)
    {d b : ℝ} (hd : 0 < d) (hb : 0 < b)
    {m : EuclideanSpace ℝ (Fin n) → ℝ} (hm : ContinuousOn m (closure D.interiorSet))
    {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ₁ : ContDiff ℝ 2 ψ₁) (hψ₂ : ContDiff ℝ 2 ψ₂)
    (hψ_nonneg : ∀ x ∈ closure D.interiorSet, 0 ≤ ψ₁ x ∧ 0 ≤ ψ₂ x)
    (hψ_pos : ∀ x ∈ D.interiorSet, 0 < ψ₁ x ∧ 0 < ψ₂ x)
    (hpde₁ : ∀ x ∈ D.interiorSet, -d * Δ ψ₁ x = m x * ψ₁ x - b * ψ₁ x ^ 2)
    (hpde₂ : ∀ x ∈ D.interiorSet, -d * Δ ψ₂ x = m x * ψ₂ x - b * ψ₂ x ^ 2)
    (hbc : ∀ x ∈ D.boundarySet,
      ⟪∇ ψ₁ x, D.outwardNormal x⟫_ℝ = 0 ∧ ⟪∇ ψ₂ x, D.outwardNormal x⟫_ℝ = 0) :
    ∀ x ∈ D.interiorSet, ψ₁ x = ψ₂ x := by
  refine unique_pos_logistic_elliptic_core hΩ_open hΩ_bdd hD hd hb hm hψ₁ hψ₂
    hψ_nonneg hψ_pos hpde₁ hpde₂ fun ε _ x hx ↦ ?_
  dsimp only
  obtain ⟨h1, h2⟩ := hbc x hx
  rw [h1, h2, mul_zero, mul_zero, add_zero]

/-- **Uniqueness of positive solutions to heterogeneous logistic Robin problems.** On a
bounded open $C^1$ Gauss--Green domain $\Omega \subset \mathbb{R}^n$ with $d > 0$, $b > 0$,
$\sigma > 0$, and $m \in C(\overline{\Omega})$, any two $C^2$ solutions $\psi_1, \psi_2$ of
$-d\Delta\psi_i = m(x)\psi_i - b\psi_i^2$ in $\Omega$ that are nonnegative on $\overline{\Omega}$,
strictly positive in $\Omega$, and satisfy $\psi_i + \sigma \partial_\nu \psi_i = 0$ on
$\partial\Omega$ coincide throughout $\Omega$. -/
theorem unique_pos_robin_logistic_elliptic {n : ℕ} {D : GaussGreenBundle n}
    (hΩ_open : IsOpen D.interiorSet) (hΩ_bdd : Bornology.IsBounded D.interiorSet)
    (hD : IsGaussGreenBoundaryDomain D.interiorSet D)
    {d b σ : ℝ} (hd : 0 < d) (hb : 0 < b) (hσ : 0 < σ)
    {m : EuclideanSpace ℝ (Fin n) → ℝ} (hm : ContinuousOn m (closure D.interiorSet))
    {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hψ₁ : ContDiff ℝ 2 ψ₁) (hψ₂ : ContDiff ℝ 2 ψ₂)
    (hψ_nonneg : ∀ x ∈ closure D.interiorSet, 0 ≤ ψ₁ x ∧ 0 ≤ ψ₂ x)
    (hψ_pos : ∀ x ∈ D.interiorSet, 0 < ψ₁ x ∧ 0 < ψ₂ x)
    (hpde₁ : ∀ x ∈ D.interiorSet, -d * Δ ψ₁ x = m x * ψ₁ x - b * ψ₁ x ^ 2)
    (hpde₂ : ∀ x ∈ D.interiorSet, -d * Δ ψ₂ x = m x * ψ₂ x - b * ψ₂ x ^ 2)
    (hbc : ∀ x ∈ D.boundarySet,
      ψ₁ x + σ * ⟪∇ ψ₁ x, D.outwardNormal x⟫_ℝ = 0 ∧
        ψ₂ x + σ * ⟪∇ ψ₂ x, D.outwardNormal x⟫_ℝ = 0) :
    ∀ x ∈ D.interiorSet, ψ₁ x = ψ₂ x := by
  obtain ⟨-, hBnd, -, -, -, -, -, -⟩ := isGaussGreenBoundaryDomain_iff.mp hD
  refine unique_pos_logistic_elliptic_core hΩ_open hΩ_bdd hD hd hb hm hψ₁ hψ₂
    hψ_nonneg hψ_pos hpde₁ hpde₂ fun ε hε x hx ↦ ?_
  have hx_cl : x ∈ closure D.interiorSet := frontier_subset_closure (hBnd ▸ hx)
  exact picone_robin_boundary_nonpos (hψ_nonneg x hx_cl).1 (hψ_nonneg x hx_cl).2
    hε hσ (hbc x hx).1 (hbc x hx).2

end EllipticUniqueness

/-! ### Section 3: Concrete 3D Euclidean Ball Witness -/

section Witness

/-- **Concrete 3D Euclidean ball witness.** On the unit ball $B(0, 1) \subset \mathbb{R}^3$
equipped with `ballGaussGreenBundle3 0 1` and parameters $d = 1$, $b = 1$, $m(x) \equiv 1$:
1. the constant function $\psi \equiv 1$ solves the homogeneous Neumann problem;
2. every positive $C^2$ solution of the homogeneous Neumann problem coincides with $1$ on
   $B(0, 1)$;
3. the trivial solution $\psi \equiv 0$ also satisfies the PDE and Neumann boundary condition
   while taking value $0 \neq 1$ at the origin. -/
theorem logistic_ball3_witness :
    let D := ballGaussGreenBundle3 (0 : EuclideanSpace ℝ (Fin 3)) 1
    let ψ₁ : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 1
    let ψ₀ : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 0
    (ContDiff ℝ 2 ψ₁ ∧
      (∀ x ∈ closure D.interiorSet, 0 ≤ ψ₁ x) ∧
      (∀ x ∈ D.interiorSet, 0 < ψ₁ x) ∧
      (∀ x ∈ D.interiorSet, -(1 : ℝ) * Δ ψ₁ x = (1 : ℝ) * ψ₁ x - (1 : ℝ) * ψ₁ x ^ 2) ∧
      (∀ x ∈ D.boundarySet, ⟪∇ ψ₁ x, D.outwardNormal x⟫_ℝ = 0)) ∧
    (∀ ψ : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ 2 ψ →
      (∀ x ∈ closure D.interiorSet, 0 ≤ ψ x) →
      (∀ x ∈ D.interiorSet, 0 < ψ x) →
      (∀ x ∈ D.interiorSet, -(1 : ℝ) * Δ ψ x = (1 : ℝ) * ψ x - (1 : ℝ) * ψ x ^ 2) →
      (∀ x ∈ D.boundarySet, ⟪∇ ψ x, D.outwardNormal x⟫_ℝ = 0) →
      ∀ x ∈ D.interiorSet, ψ x = 1) ∧
    (ContDiff ℝ 2 ψ₀ ∧
      (∀ x ∈ closure D.interiorSet, 0 ≤ ψ₀ x) ∧
      (∀ x ∈ D.interiorSet, -(1 : ℝ) * Δ ψ₀ x = (1 : ℝ) * ψ₀ x - (1 : ℝ) * ψ₀ x ^ 2) ∧
      (∀ x ∈ D.boundarySet, ⟪∇ ψ₀ x, D.outwardNormal x⟫_ℝ = 0) ∧
      (0 : EuclideanSpace ℝ (Fin 3)) ∈ D.interiorSet ∧ ψ₀ 0 ≠ 1) := by
  dsimp only
  set D := ballGaussGreenBundle3 (0 : EuclideanSpace ℝ (Fin 3)) 1
  have hGG : IsGaussGreenBoundaryDomain D.interiorSet D := by
    rw [ballGaussGreenBundle3_interiorSet]
    exact isGaussGreenBoundaryDomain_ball3 0 zero_lt_one
  have hopen : IsOpen D.interiorSet := by
    rw [ballGaussGreenBundle3_interiorSet]
    exact isOpen_ball
  have hbdd : Bornology.IsBounded D.interiorSet := by
    rw [ballGaussGreenBundle3_interiorSet]
    exact isBounded_ball
  have h1_pde : ∀ x ∈ D.interiorSet,
      -(1 : ℝ) * Δ (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)) x =
        (1 : ℝ) * 1 - (1 : ℝ) * (1 : ℝ) ^ 2 := fun x _ ↦ by
    simp [laplacian_const]
  have h0_pde : ∀ x ∈ D.interiorSet,
      -(1 : ℝ) * Δ (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ)) x =
        (1 : ℝ) * 0 - (1 : ℝ) * (0 : ℝ) ^ 2 := fun x _ ↦ by
    simp
  have h1_bc : ∀ x ∈ D.boundarySet,
      ⟪∇ (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)) x, D.outwardNormal x⟫_ℝ = 0 :=
    fun x _ ↦ by simp only [gradient_fun_const, inner_zero_left]
  refine ⟨⟨contDiff_const, fun _ _ ↦ zero_le_one, fun _ _ ↦ zero_lt_one, h1_pde, h1_bc⟩,
    ?_, ⟨contDiff_const, fun _ _ ↦ le_rfl, h0_pde,
      fun x _ ↦ by simp only [gradient_fun_const, inner_zero_left],
      by rw [ballGaussGreenBundle3_interiorSet]; exact mem_ball_self zero_lt_one,
      zero_ne_one⟩⟩
  intro ψ hψ hψ_nn hψ_pos hpde hbc
  exact unique_pos_neumann_logistic_elliptic hopen hbdd hGG zero_lt_one zero_lt_one
    continuousOn_const hψ contDiff_const
    (fun x hx ↦ ⟨hψ_nn x hx, zero_le_one⟩)
    (fun x hx ↦ ⟨hψ_pos x hx, zero_lt_one⟩)
    hpde h1_pde fun x hx ↦ ⟨hbc x hx, h1_bc x hx⟩

end Witness

end SemilinearElliptic

end
