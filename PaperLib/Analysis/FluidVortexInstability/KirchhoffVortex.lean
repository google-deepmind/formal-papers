module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Gradient

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Integral.CircleIntegral
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Planar Biot–Savart Kernel and Kirchhoff–Routh Point-Vortex Hamiltonian Dynamics

This module develops the planar Biot–Savart velocity kernel $K(z) = \frac{i z}{2 \pi |z|^2}$ on the
complex plane $\mathbb{C}$ (identified with $\mathbb{R}^2$ via $\langle z, w \rangle =
\mathrm{Re}(z \overline{w})$) together with Kirchhoff's finite-dimensional Hamiltonian point-vortex
system, symplectic gradient structure, exact conservation laws, and two-vortex relative equilibria.

## Main declarations

* `TauCeti.PDE.planarBiotSavartKernel`: the planar Biot–Savart velocity kernel
  $K(z) = \frac{i z}{2 \pi |z|^2}$ on $\mathbb{C}$, vanishing at $0$.
* `TauCeti.PDE.kirchhoffVelocity`: Kirchhoff point-vortex velocity
  $V_\Gamma(z)_j = \sum_k \Gamma_k K(z_j - z_k)$ for circulations $\Gamma : \iota \to \mathbb{R}$.
* `TauCeti.PDE.IsKirchhoffVortexTrajectoryOn`: collision-free trajectories
  $z : \mathbb{R} \to \iota \to \mathbb{C}$ solving $z_j'(t) = V_\Gamma(z(t))_j$ within $J$.
* `TauCeti.PDE.totalCirculation`, `TauCeti.PDE.linearImpulse`, `TauCeti.PDE.angularImpulse`,
  `TauCeti.PDE.vortexVirial`, `TauCeti.PDE.kirchhoffHamiltonian`: circulation
  $\Gamma_{\mathrm{tot}}$, impulses $M_\Gamma(z), L_\Gamma(z)$, virial $W_\Gamma(z)$, and
  Kirchhoff Hamiltonian $H_\Gamma(z)$.
* `TauCeti.PDE.fderiv_planarNewtonianKernel_eq_inner_I_mul_planarBiotSavartKernel`,
  `TauCeti.PDE.pointwiseDiv_planarBiotSavartKernel`,
  `TauCeti.PDE.isClassicalDivergenceFreeOn_planarBiotSavartKernel`,
  `TauCeti.PDE.scalarCurl_planarBiotSavartKernel`,
  `TauCeti.PDE.intervalIntegral_planarBiotSavartKernel_circleMap`: perpendicular Newtonian gradient
  duality, pointwise incompressibility and irrotationality off the pole, and unit circular
  circulation $\oint_{|z - a| = r} K(z - a) \cdot d\ell = 1$.
* `TauCeti.PDE.hasFDerivAt_kirchhoffHamiltonian`,
  `TauCeti.PDE.fderiv_kirchhoffHamiltonian_apply`: symplectic gradient representation
  $D H_\Gamma(z)(\dot{z}) = \sum_j \Gamma_j \langle i V_\Gamma(z)_j, \dot{z}_j \rangle$.
* `TauCeti.PDE.IsKirchhoffVortexTrajectoryOn.linearImpulse_eq`,
  `TauCeti.PDE.IsKirchhoffVortexTrajectoryOn.angularImpulse_eq`,
  `TauCeti.PDE.IsKirchhoffVortexTrajectoryOn.kirchhoffHamiltonian_eq`,
  `TauCeti.PDE.IsKirchhoffVortexTrajectoryOn.vortexVirial_eq`,
  `TauCeti.PDE.IsKirchhoffVortexTrajectoryOn.norm_sq_le_inv_mul_angularImpulse`: conservation of
  first integrals along Kirchhoff trajectories on convex time sets and individual vortex radius
  confinement for non-negative circulations.
* `TauCeti.PDE.twoVortexPair`, `TauCeti.PDE.twoVortexDipole`,
  `TauCeti.PDE.isKirchhoffVortexTrajectoryOn_twoVortexPair`,
  `TauCeti.PDE.isKirchhoffVortexTrajectoryOn_twoVortexDipole`,
  `TauCeti.PDE.not_isKirchhoffVortexTrajectoryOn_const_antipodal`: co-rotating antipodal pair and
  translating dipole trajectories on `Fin 2`, contrasted with static distinct configurations.

## References

* Boris Khesin, Hanchun Wang, *The Golden Ratio and Hydrodynamics*, arXiv:2104.02225 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open InnerProductSpace Set
open scoped ContDiff InnerProductSpace Interval

/-! ### Planar Biot–Savart kernel: algebraic, differential, and circulation properties -/

section BiotSavartKernel

/-- The planar Biot–Savart velocity kernel $K(z) = \frac{i z}{2 \pi |z|^2}$ on $\mathbb{C}$,
taking the value $0$ at the origin. -/
def planarBiotSavartKernel (z : ℂ) : ℂ :=
  (Complex.I * z) / (2 * Real.pi * ‖z‖ ^ 2)

/-- Definitional unfolding of the planar Biot–Savart kernel `planarBiotSavartKernel`. -/
theorem planarBiotSavartKernel_def (z : ℂ) :
    planarBiotSavartKernel z = (Complex.I * z) / (2 * Real.pi * ‖z‖ ^ 2) := rfl

/-- Real scalar-multiple representation $K(z) = (2 \pi \|z\|^2)^{-1} \cdot (i z)$ of the planar
Biot–Savart kernel. -/
theorem planarBiotSavartKernel_eq_smul (z : ℂ) :
    planarBiotSavartKernel z = (2 * Real.pi * ‖z‖ ^ 2)⁻¹ • (Complex.I * z) := by
  simp [planarBiotSavartKernel, Complex.real_smul, div_eq_inv_mul]

/-- The planar Biot–Savart kernel vanishes at the origin $z = 0$. -/
@[simp, grind =]
theorem planarBiotSavartKernel_zero : planarBiotSavartKernel 0 = 0 := by
  simp [planarBiotSavartKernel]

/-- The planar Biot–Savart kernel $K(z)$ vanishes if and only if $z = 0$. -/
@[simp, grind =]
theorem planarBiotSavartKernel_eq_zero_iff {z : ℂ} :
    planarBiotSavartKernel z = 0 ↔ z = 0 := by
  rw [planarBiotSavartKernel_eq_smul, smul_eq_zero]
  refine ⟨fun h ↦ ?_, fun hz ↦ by simp [hz]⟩
  rcases h with hinv | hIz
  · rw [inv_eq_zero, mul_eq_zero] at hinv
    rcases hinv with h2pi | hnorm
    · exfalso; linarith [Real.pi_pos]
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  · exact (mul_eq_zero.mp hIz).resolve_left Complex.I_ne_zero

/-- **Oddness of the planar Biot–Savart kernel.** For every $z \in \mathbb{C}$,
$K(-z) = -K(z)$. -/
@[simp, grind =]
theorem planarBiotSavartKernel_neg (z : ℂ) :
    planarBiotSavartKernel (-z) = -planarBiotSavartKernel z := by
  simp [planarBiotSavartKernel, neg_div]

/-- Skew-symmetry of the difference kernel: $K(z - w) = -K(w - z)$ for all $z, w \in \mathbb{C}$. -/
theorem planarBiotSavartKernel_sub_comm (z w : ℂ) :
    planarBiotSavartKernel (z - w) = -planarBiotSavartKernel (w - z) := by
  rw [← neg_sub w z, planarBiotSavartKernel_neg]

/-- **Real homogeneity of degree $-1$.** For all $r \in \mathbb{R}$ and $z \in \mathbb{C}$,
$K(r \cdot z) = r^{-1} \cdot K(z)$ (including $r = 0$ via $0^{-1} = 0$). -/
theorem planarBiotSavartKernel_smul (r : ℝ) (z : ℂ) :
    planarBiotSavartKernel (r • z) = r⁻¹ • planarBiotSavartKernel z := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp [planarBiotSavartKernel]
  · rw [planarBiotSavartKernel_eq_smul, planarBiotSavartKernel_eq_smul, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, mul_smul_comm, smul_smul, smul_smul]
    congr 1; field_simp

/-- **Radial orthogonality.** At every $z \in \mathbb{C}$, the Biot–Savart velocity $K(z)$ is
orthogonal to the position vector $z$ with respect to the real Euclidean inner product. -/
theorem inner_self_planarBiotSavartKernel (z : ℂ) :
    ⟪z, planarBiotSavartKernel z⟫_ℝ = 0 := by
  rw [planarBiotSavartKernel_eq_smul, real_inner_smul_right]
  exact mul_eq_zero_of_right _ (real_inner_I_smul_self ℂ z)

/-- **Euclidean norm of the planar Biot–Savart kernel.** For all $z \in \mathbb{C}$,
$\|K(z)\| = (2 \pi \|z\|)^{-1}$ (reducing to $0 = 0$ at $z = 0$). -/
@[simp, grind =]
theorem norm_planarBiotSavartKernel (z : ℂ) :
    ‖planarBiotSavartKernel z‖ = (2 * Real.pi * ‖z‖)⁻¹ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [planarBiotSavartKernel]
  · rw [planarBiotSavartKernel_eq_smul, norm_smul, norm_mul, Complex.norm_I, one_mul,
      Real.norm_eq_abs, abs_inv, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
      abs_pow, abs_norm]
    have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp

/-- Quarter-turn relation $i K(z) = -(2 \pi \|z\|^2)^{-1} \cdot z$ on $\mathbb{C}$. -/
theorem I_mul_planarBiotSavartKernel (z : ℂ) :
    Complex.I * planarBiotSavartKernel z = (-(2 * Real.pi * ‖z‖ ^ 2)⁻¹) • z := by
  rw [planarBiotSavartKernel_eq_smul, mul_smul_comm, ← mul_assoc, Complex.I_mul_I, neg_one_mul,
    smul_neg, neg_smul]

/-- **Perpendicular Newtonian gradient representation (first form).** For all $z, w \in \mathbb{C}$,
the Fréchet derivative of the planar Newtonian kernel $G(z) = -\frac{1}{2 \pi} \log \|z\|$ satisfies
$D G(z)(w) = \langle i K(z), w \rangle_{\mathbb{R}}$ (with both sides equal to $0$ at $z = 0$). -/
theorem fderiv_planarNewtonianKernel_eq_inner_I_mul_planarBiotSavartKernel (z w : ℂ) :
    fderiv ℝ TauCeti.planarNewtonianKernel z w =
      ⟪Complex.I * planarBiotSavartKernel z, w⟫_ℝ := by
  rw [TauCeti.fderiv_planarNewtonianKernel_apply, I_mul_planarBiotSavartKernel,
    real_inner_smul_left]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    field_simp

/-- **Perpendicular Newtonian gradient representation (skew-transpose form).** For all
$z, w \in \mathbb{C}$, $D G(z)(w) = -\langle K(z), i w \rangle_{\mathbb{R}}$. -/
theorem fderiv_planarNewtonianKernel_eq_neg_inner_planarBiotSavartKernel_I_mul (z w : ℂ) :
    fderiv ℝ TauCeti.planarNewtonianKernel z w =
      -⟪planarBiotSavartKernel z, Complex.I * w⟫_ℝ := by
  rw [fderiv_planarNewtonianKernel_eq_inner_I_mul_planarBiotSavartKernel]
  simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.I_re, Complex.I_im]
  ring

/-- **Smoothness off the pole.** Away from $0$, the planar Biot–Savart kernel is $C^n$ over
$\mathbb{R}$ for every smoothness order $n$. -/
theorem contDiffAt_planarBiotSavartKernel {n : WithTop ℕ∞} {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ n planarBiotSavartKernel z := by
  have hdenom : ContDiffAt ℝ n (fun w : ℂ ↦ 2 * Real.pi * ‖w‖ ^ 2) z :=
    contDiffAt_const.mul ((contDiffAt_id.norm ℝ hz).pow 2)
  have hd_ne : 2 * Real.pi * ‖z‖ ^ 2 ≠ 0 := by
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    positivity
  rw [funext planarBiotSavartKernel_eq_smul]
  exact (hdenom.inv hd_ne).smul (contDiffAt_const.mul contDiffAt_id)

/-- **Exact Fréchet derivative of the planar Biot–Savart kernel off $0$.** For $z \neq 0$,
$D K(z)(w) = \frac{i w}{2 \pi \|z\|^2} - \frac{\langle z, w \rangle i z}{\pi \|z\|^4}$. -/
theorem hasFDerivAt_planarBiotSavartKernel {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt planarBiotSavartKernel
      ((2 * Real.pi * ‖z‖ ^ 2)⁻¹ • (ContinuousLinearMap.mul ℝ ℂ Complex.I) -
        ((Real.pi * ‖z‖ ^ 4)⁻¹ • innerSL ℝ z).smulRight (Complex.I * z)) z := by
  have hnorm2 : HasFDerivAt (fun w : ℂ ↦ ‖w‖ ^ 2) (2 • innerSL ℝ z) z := by
    simpa only [id_eq, one_apply_eq_self, one_smul, ContinuousLinearMap.comp_id] using
      (hasFDerivAt_id z).norm_sq
  have hzn : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have hinv_norm2 : HasFDerivAt (fun w : ℂ ↦ (‖w‖ ^ 2)⁻¹)
      (-((‖z‖ ^ 2) ^ 2)⁻¹ • (2 • innerSL ℝ z)) z := by
    simpa only [Function.comp_def] using (hasDerivAt_inv hzn).comp_hasFDerivAt z hnorm2
  have hcoeff : HasFDerivAt (fun w : ℂ ↦ (2 * Real.pi * ‖w‖ ^ 2)⁻¹)
      ((2 * Real.pi)⁻¹ • (-((‖z‖ ^ 2) ^ 2)⁻¹ • (2 • innerSL ℝ z))) z := by
    simpa only [mul_inv_rev, mul_comm (‖_‖ ^ 2)⁻¹] using hinv_norm2.const_mul (2 * Real.pi)⁻¹
  have hsmul := hcoeff.smul (ContinuousLinearMap.mul ℝ ℂ Complex.I).hasFDerivAt
  rw [funext planarBiotSavartKernel_eq_smul]
  refine hsmul.congr_fderiv ?_
  ext w
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.mul_apply', innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  have hsc : (2 * Real.pi)⁻¹ * (-((‖z‖ ^ 2) ^ 2)⁻¹ * (2 * ⟪z, w⟫_ℝ)) =
      -((Real.pi * ‖z‖ ^ 4)⁻¹ * ⟪z, w⟫_ℝ) := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  rw [hsc, neg_smul, ← sub_eq_add_neg, mul_smul]

/-- Away from $0$, the planar Biot–Savart kernel is Fréchet differentiable over $\mathbb{R}$. -/
theorem differentiableAt_planarBiotSavartKernel {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℝ planarBiotSavartKernel z :=
  (hasFDerivAt_planarBiotSavartKernel hz).differentiableAt

/-- Directional evaluation formula for `fderiv ℝ planarBiotSavartKernel` away from $0$. -/
theorem fderiv_planarBiotSavartKernel_apply {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    fderiv ℝ planarBiotSavartKernel z w =
      (2 * Real.pi * ‖z‖ ^ 2)⁻¹ • (Complex.I * w) -
        (Real.pi * ‖z‖ ^ 4)⁻¹ • (⟪z, w⟫_ℝ • (Complex.I * z)) := by
  rw [(hasFDerivAt_planarBiotSavartKernel hz).fderiv]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.mul_apply',
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul, mul_smul]

/-- **Pointwise incompressibility off the pole.** The real trace $\mathrm{tr}_{\mathbb{R}}(D K(z))$
vanishes at every nonzero $z \in \mathbb{C}$. -/
theorem pointwiseDiv_planarBiotSavartKernel {z : ℂ} (hz : z ≠ 0) :
    pointwiseDiv planarBiotSavartKernel z = 0 := by
  rw [pointwiseDiv_apply, LinearMap.trace_eq_sum_inner _ Complex.orthonormalBasisOneI]
  simp only [Fin.sum_univ_two, Complex.coe_orthonormalBasisOneI, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, ContinuousLinearMap.coe_coe,
    fderiv_planarBiotSavartKernel_apply hz, inner_sub_right, real_inner_smul_right]
  simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_mul,
    add_zero, zero_add]
  ring

/-- **Classical divergence-freeness on the punctured plane.** The planar Biot–Savart kernel is
classically divergence-free on $\mathbb{C} \setminus \{0\}$. -/
theorem isClassicalDivergenceFreeOn_planarBiotSavartKernel :
    IsClassicalDivergenceFreeOn ({0}ᶜ : Set ℂ) planarBiotSavartKernel :=
  isClassicalDivergenceFreeOn_iff.mpr
    ⟨fun _ hz ↦ (differentiableAt_planarBiotSavartKernel
        (mem_compl_singleton_iff.mp hz)).differentiableWithinAt,
      fun _ hz ↦ pointwiseDiv_planarBiotSavartKernel (mem_compl_singleton_iff.mp hz)⟩

/-- **Pointwise irrotationality off the pole.** The two-dimensional scalar curl
$\langle D K(z)(1), i \rangle_{\mathbb{R}} - \langle D K(z)(i), 1 \rangle_{\mathbb{R}}$ vanishes at
every $z \neq 0$. -/
theorem scalarCurl_planarBiotSavartKernel {z : ℂ} (hz : z ≠ 0) :
    ⟪fderiv ℝ planarBiotSavartKernel z 1, Complex.I⟫_ℝ -
      ⟪fderiv ℝ planarBiotSavartKernel z Complex.I, 1⟫_ℝ = 0 := by
  simp only [fderiv_planarBiotSavartKernel_apply hz, inner_sub_left, real_inner_smul_left]
  simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_mul,
    add_zero, zero_add]
  have hsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  field_simp; linear_combination -2 * hsq

/-- **Constant tangential integrand along any positively oriented circle.** For every center
$a \in \mathbb{C}$, radius $r > 0$, and angle $\theta \in \mathbb{R}$,
$\langle K(\gamma(\theta) - a), \gamma'(\theta) \rangle_{\mathbb{R}} = (2 \pi)^{-1}$ where
$\gamma = \mathrm{circleMap}\,a\,r$. -/
theorem inner_planarBiotSavartKernel_deriv_circleMap {a : ℂ} {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    ⟪planarBiotSavartKernel (circleMap a r θ - a), deriv (circleMap a r) θ⟫_ℝ =
      (2 * Real.pi)⁻¹ := by
  rw [circleMap_sub_center, deriv_circleMap, mul_comm (circleMap 0 r θ) Complex.I]
  have hnorm : ‖circleMap 0 r θ‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr]
  rw [planarBiotSavartKernel_eq_smul, hnorm, real_inner_smul_left, real_inner_self_eq_norm_sq,
    norm_mul, Complex.norm_I, one_mul, hnorm]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hr' : r ≠ 0 := hr.ne'
  field_simp

/-- **Unit circulation integral around any circle.** Integrating the tangential component of the
planar Biot–Savart kernel around any positively oriented circle of radius $r > 0$ centered at $a$
yields $1$. -/
theorem intervalIntegral_planarBiotSavartKernel_circleMap (a : ℂ) {r : ℝ} (hr : 0 < r) :
    (∫ θ in (0 : ℝ)..2 * Real.pi,
      ⟪planarBiotSavartKernel (circleMap a r θ - a), deriv (circleMap a r) θ⟫_ℝ) = 1 := by
  simp_rw [inner_planarBiotSavartKernel_deriv_circleMap hr]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

end BiotSavartKernel

/-! ### Kirchhoff point-vortex velocity, trajectories, impulses, virial, and Hamiltonian -/

section KirchhoffDefs

variable {ι : Type*} [Fintype ι]

/-- The Kirchhoff point-vortex velocity field at index $j \in \iota$ induced by circulations
$\Gamma : \iota \to \mathbb{R}$ and vortex positions $z : \iota \to \mathbb{C}$:
$V_\Gamma(z)_j = \sum_{k \in \iota} \Gamma_k K(z_j - z_k)$, where the self-interaction term $k = j$
vanishes identically because $K(0) = 0$. -/
def kirchhoffVelocity (Γ : ι → ℝ) (z : ι → ℂ) (j : ι) : ℂ :=
  ∑ k, Γ k • planarBiotSavartKernel (z j - z k)

/-- Unfolding formula for the Kirchhoff point-vortex velocity `kirchhoffVelocity`. -/
@[simp, grind =]
theorem kirchhoffVelocity_apply (Γ : ι → ℝ) (z : ι → ℂ) (j : ι) :
    kirchhoffVelocity Γ z j = ∑ k, Γ k • planarBiotSavartKernel (z j - z k) := rfl

/-- Off-diagonal summation formula $V_\Gamma(z)_j = \sum_{k \neq j} \Gamma_k K(z_j - z_k)$
confirming absence of vortex self-advection. -/
theorem kirchhoffVelocity_eq_sum_erase [DecidableEq ι] (Γ : ι → ℝ) (z : ι → ℂ) (j : ι) :
    kirchhoffVelocity Γ z j =
      ∑ k ∈ Finset.univ.erase j, Γ k • planarBiotSavartKernel (z j - z k) := by
  rw [kirchhoffVelocity_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]; simp

/-- A time-indexed configuration $z : \mathbb{R} \to \iota \to \mathbb{C}$ is a Kirchhoff
point-vortex trajectory on $J \subseteq \mathbb{R}$ if at every $t \in J$ the vortex positions are
pairwise distinct and each coordinate $s \mapsto z_j(s)$ has derivative $V_\Gamma(z(t))_j$ within
$J$ at $t$. -/
def IsKirchhoffVortexTrajectoryOn (Γ : ι → ℝ) (J : Set ℝ) (z : ℝ → ι → ℂ) : Prop :=
  (∀ t ∈ J, Pairwise fun j k ↦ z t j ≠ z t k) ∧
    ∀ t ∈ J, ∀ j : ι, HasDerivWithinAt (fun s ↦ z s j) (kirchhoffVelocity Γ (z t) j) J t

/-- Pointwise characterization of the Kirchhoff point-vortex trajectory predicate
`IsKirchhoffVortexTrajectoryOn`. -/
@[simp, grind =]
theorem isKirchhoffVortexTrajectoryOn_iff {Γ : ι → ℝ} {J : Set ℝ} {z : ℝ → ι → ℂ} :
    IsKirchhoffVortexTrajectoryOn Γ J z ↔
      (∀ t ∈ J, Pairwise fun j k ↦ z t j ≠ z t k) ∧
        ∀ t ∈ J, ∀ j : ι, HasDerivWithinAt (fun s ↦ z s j) (kirchhoffVelocity Γ (z t) j) J t :=
  Iff.rfl

/-- Characterization of global Kirchhoff point-vortex trajectories on $\mathbb{R}$ (`Set.univ`) via
`HasDerivAt`. -/
theorem isKirchhoffVortexTrajectoryOn_univ_iff {Γ : ι → ℝ} {z : ℝ → ι → ℂ} :
    IsKirchhoffVortexTrajectoryOn Γ univ z ↔
      (∀ t : ℝ, Pairwise fun j k ↦ z t j ≠ z t k) ∧
        ∀ t : ℝ, ∀ j : ι, HasDerivAt (fun s ↦ z s j) (kirchhoffVelocity Γ (z t) j) t := by
  simp [IsKirchhoffVortexTrajectoryOn]

/-- Pairwise distinctness of vortex positions at any time $t \in J$ along a Kirchhoff trajectory. -/
theorem IsKirchhoffVortexTrajectoryOn.pairwise_ne {Γ : ι → ℝ} {J : Set ℝ} {z : ℝ → ι → ℂ}
    (hz : IsKirchhoffVortexTrajectoryOn Γ J z) {t : ℝ} (ht : t ∈ J) :
    Pairwise fun j k ↦ z t j ≠ z t k := hz.1 t ht

/-- Pointwise differential equation $z_j'(t) = V_\Gamma(z(t))_j$ within $J$ along a Kirchhoff
trajectory. -/
theorem IsKirchhoffVortexTrajectoryOn.hasDerivWithinAt {Γ : ι → ℝ} {J : Set ℝ} {z : ℝ → ι → ℂ}
    (hz : IsKirchhoffVortexTrajectoryOn Γ J z) {t : ℝ} (ht : t ∈ J) (j : ι) :
    HasDerivWithinAt (fun s ↦ z s j) (kirchhoffVelocity Γ (z t) j) J t := hz.2 t ht j

/-- Restriction of a Kirchhoff point-vortex trajectory from $J_2$ to any subset $J_1 \subseteq J_2$.
-/
theorem IsKirchhoffVortexTrajectoryOn.mono {Γ : ι → ℝ} {J₁ J₂ : Set ℝ} {z : ℝ → ι → ℂ}
    (hz : IsKirchhoffVortexTrajectoryOn Γ J₂ z) (hJ : J₁ ⊆ J₂) :
    IsKirchhoffVortexTrajectoryOn Γ J₁ z :=
  ⟨fun t ht ↦ hz.1 t (hJ ht), fun t ht j ↦ (hz.2 t (hJ ht) j).mono hJ⟩

/-- Total circulation $\Gamma_{\mathrm{tot}} = \sum_{j \in \iota} \Gamma_j$ of an indexed vortex
system. -/
def totalCirculation (Γ : ι → ℝ) : ℝ := ∑ j, Γ j

/-- Unfolding formula for the total circulation `totalCirculation`. -/
@[simp, grind =]
theorem totalCirculation_apply (Γ : ι → ℝ) : totalCirculation Γ = ∑ j, Γ j := rfl

/-- Complex linear impulse $M_\Gamma(z) = \sum_{j \in \iota} \Gamma_j z_j \in \mathbb{C}$. -/
def linearImpulse (Γ : ι → ℝ) (z : ι → ℂ) : ℂ := ∑ j, Γ j • z j

/-- Unfolding formula for the complex linear impulse `linearImpulse`. -/
@[simp, grind =]
theorem linearImpulse_apply (Γ : ι → ℝ) (z : ι → ℂ) : linearImpulse Γ z = ∑ j, Γ j • z j := rfl

/-- Angular impulse $L_\Gamma(z) = \sum_{j \in \iota} \Gamma_j \|z_j\|^2 \in \mathbb{R}$. -/
def angularImpulse (Γ : ι → ℝ) (z : ι → ℂ) : ℝ := ∑ j, Γ j * ‖z j‖ ^ 2

/-- Unfolding formula for the angular impulse `angularImpulse`. -/
@[simp, grind =]
theorem angularImpulse_apply (Γ : ι → ℝ) (z : ι → ℂ) :
    angularImpulse Γ z = ∑ j, Γ j * ‖z j‖ ^ 2 := rfl

/-- Inter-vortex virial $W_\Gamma(z) = \sum_j \sum_k \Gamma_j \Gamma_k \|z_j - z_k\|^2$. -/
def vortexVirial (Γ : ι → ℝ) (z : ι → ℂ) : ℝ := ∑ j, ∑ k, Γ j * Γ k * ‖z j - z k‖ ^ 2

/-- Unfolding formula for the inter-vortex virial `vortexVirial`. -/
@[simp, grind =]
theorem vortexVirial_apply (Γ : ι → ℝ) (z : ι → ℂ) :
    vortexVirial Γ z = ∑ j, ∑ k, Γ j * Γ k * ‖z j - z k‖ ^ 2 := rfl

/-- Off-diagonal summation formula for `vortexVirial`, since $\|z_j - z_j\|^2 = 0$. -/
theorem vortexVirial_eq_sum_erase [DecidableEq ι] (Γ : ι → ℝ) (z : ι → ℂ) :
    vortexVirial Γ z = ∑ j, ∑ k ∈ Finset.univ.erase j, Γ j * Γ k * ‖z j - z k‖ ^ 2 := by
  rw [vortexVirial_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]; simp

/-- The Kirchhoff point-vortex interaction Hamiltonian
$H_\Gamma(z) = \frac{1}{2} \sum_{j \in \iota} \sum_{k \in \iota} \Gamma_j \Gamma_k G(z_j - z_k)$,
where $G$ is `TauCeti.planarNewtonianKernel` ($G(0) = 0$ eliminates diagonal terms). -/
def kirchhoffHamiltonian (Γ : ι → ℝ) (z : ι → ℂ) : ℝ :=
  (1 / 2 : ℝ) * ∑ j, ∑ k, Γ j * Γ k * TauCeti.planarNewtonianKernel (z j - z k)

/-- Unfolding formula for the Kirchhoff interaction Hamiltonian `kirchhoffHamiltonian`. -/
@[simp, grind =]
theorem kirchhoffHamiltonian_apply (Γ : ι → ℝ) (z : ι → ℂ) :
    kirchhoffHamiltonian Γ z =
      (1 / 2 : ℝ) * ∑ j, ∑ k, Γ j * Γ k * TauCeti.planarNewtonianKernel (z j - z k) := rfl

/-- Off-diagonal summation formula
$H_\Gamma(z) = \frac{1}{2} \sum_{j} \sum_{k \neq j} \Gamma_j \Gamma_k G(z_j - z_k)$
confirming that self-energy terms vanish because `TauCeti.planarNewtonianKernel 0 = 0`. -/
theorem kirchhoffHamiltonian_eq_sum_erase [DecidableEq ι] (Γ : ι → ℝ) (z : ι → ℂ) :
    kirchhoffHamiltonian Γ z =
      (1 / 2 : ℝ) *
        ∑ j, ∑ k ∈ Finset.univ.erase j, Γ j * Γ k * TauCeti.planarNewtonianKernel (z j - z k) := by
  rw [kirchhoffHamiltonian_apply]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]; simp

end KirchhoffDefs

/-! ### Algebraic invariants, symplectic gradient, and conservation along trajectories -/

section ConservationLaws

variable {ι : Type*} [Fintype ι]

/-- **Pointwise linear-impulse cancellation.** Skew-symmetry of $K(z_j - z_k)$ implies
$\sum_{j \in \iota} \Gamma_j V_\Gamma(z)_j = 0$ for every $z : \iota \to \mathbb{C}$. -/
theorem sum_smul_kirchhoffVelocity_eq_zero (Γ : ι → ℝ) (z : ι → ℂ) :
    ∑ j, Γ j • kirchhoffVelocity Γ z j = 0 := by
  have hskew :
      (∑ j, ∑ k, (Γ j * Γ k) • planarBiotSavartKernel (z j - z k)) =
        -(∑ j, ∑ k, (Γ j * Γ k) • planarBiotSavartKernel (z j - z k)) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm (Γ k) (Γ j), planarBiotSavartKernel_sub_comm (z k) (z j), smul_neg]
  have hsum : ∑ j, Γ j • kirchhoffVelocity Γ z j =
      ∑ j, ∑ k, (Γ j * Γ k) • planarBiotSavartKernel (z j - z k) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [kirchhoffVelocity_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ smul_smul _ _ _
  rw [hsum]; exact CharZero.eq_neg_self_iff.mp hskew

/-- **Pointwise angular-impulse cancellation.** Skew-symmetry and radial orthogonality of $K$ imply
$\sum_{j \in \iota} \Gamma_j \langle z_j, V_\Gamma(z)_j \rangle_{\mathbb{R}} = 0$ for every
configuration $z : \iota \to \mathbb{C}$. -/
theorem sum_mul_inner_kirchhoffVelocity_eq_zero (Γ : ι → ℝ) (z : ι → ℂ) :
    ∑ j, Γ j * ⟪z j, kirchhoffVelocity Γ z j⟫_ℝ = 0 := by
  have hexp : ∑ j, Γ j * ⟪z j, kirchhoffVelocity Γ z j⟫_ℝ =
      ∑ j, ∑ k, Γ j * Γ k * ⟪z j, planarBiotSavartKernel (z j - z k)⟫_ℝ := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [kirchhoffVelocity_apply, inner_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_smul_right]; ring
  have hswap :
      (∑ j, ∑ k, Γ j * Γ k * ⟪z j, planarBiotSavartKernel (z j - z k)⟫_ℝ) =
      ∑ j, ∑ k, Γ j * Γ k * (-⟪z k, planarBiotSavartKernel (z j - z k)⟫_ℝ) := by
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [planarBiotSavartKernel_sub_comm (z k) (z j), inner_neg_right]; ring
  have h2 :
      2 * (∑ j, Γ j * ⟪z j, kirchhoffVelocity Γ z j⟫_ℝ) =
        ∑ j, ∑ k, Γ j * Γ k * ⟪z j - z k, planarBiotSavartKernel (z j - z k)⟫_ℝ := by
    rw [hexp, two_mul]; conv_lhs => rhs; rw [hswap]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [inner_sub_left]; ring
  have hzero : ∑ j, ∑ k, Γ j * Γ k * ⟪z j - z k, planarBiotSavartKernel (z j - z k)⟫_ℝ = 0 := by
    simp only [inner_self_planarBiotSavartKernel, mul_zero, Finset.sum_const_zero]
  linarith

/-- **Exact algebraic virial identity.** For every circulation tuple $\Gamma : \iota \to \mathbb{R}$
and configuration $z : \iota \to \mathbb{C}$,
$W_\Gamma(z) = 2 \Gamma_{\mathrm{tot}} L_\Gamma(z) - 2 \|M_\Gamma(z)\|^2$. -/
theorem vortexVirial_eq_two_mul_totalCirculation_angularImpulse_sub (Γ : ι → ℝ) (z : ι → ℂ) :
    vortexVirial Γ z =
      2 * totalCirculation Γ * angularImpulse Γ z - 2 * ‖linearImpulse Γ z‖ ^ 2 := by
  have hnorm_sum : ‖linearImpulse Γ z‖ ^ 2 = ∑ j, ∑ k, Γ j * Γ k * ⟪z j, z k⟫_ℝ := by
    rw [linearImpulse_apply, ← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [inner_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_smul_left, real_inner_smul_right]; ring
  have hexpand : ∀ j k : ι, Γ j * Γ k * ‖z j - z k‖ ^ 2 =
      Γ j * Γ k * ‖z j‖ ^ 2 + Γ j * Γ k * ‖z k‖ ^ 2 - Γ j * Γ k * (2 * ⟪z j, z k⟫_ℝ) := by
    intro j k; rw [norm_sub_sq_real]; ring
  rw [vortexVirial_apply, totalCirculation_apply, angularImpulse_apply, hnorm_sum]
  simp_rw [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : (∑ j, ∑ k, Γ j * Γ k * ‖z j‖ ^ 2) = (∑ k, Γ k) * ∑ j, Γ j * ‖z j‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have h2 : (∑ j, ∑ k, Γ j * Γ k * ‖z k‖ ^ 2) = (∑ j, Γ j) * ∑ k, Γ k * ‖z k‖ ^ 2 := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have h3 : (∑ j, ∑ k, Γ j * Γ k * (2 * ⟪z j, z k⟫_ℝ)) =
      2 * ∑ j, ∑ k, Γ j * Γ k * ⟪z j, z k⟫_ℝ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h1, h2, h3]; ring

/-- **Symplectic Fréchet derivative of the Kirchhoff Hamiltonian.** At any collision-free
configuration $z : \iota \to \mathbb{C}$ (`Pairwise fun j k ↦ z j ≠ z k`), $H_\Gamma$ is Fréchet
differentiable with derivative $\dot{z} \mapsto \sum_j \Gamma_j \langle i V_\Gamma(z)_j,
\dot{z}_j \rangle_{\mathbb{R}}$. -/
theorem hasFDerivAt_kirchhoffHamiltonian (Γ : ι → ℝ) {z : ι → ℂ}
    (hz : Pairwise fun j k ↦ z j ≠ z k) :
    HasFDerivAt (kirchhoffHamiltonian Γ)
      (∑ j, Γ j • (innerSL ℝ (Complex.I * kirchhoffVelocity Γ z j)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ) j)) z := by
  classical
  let P : ι → (ι → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℂ)
  rw [funext (kirchhoffHamiltonian_eq_sum_erase Γ)]
  have hpair : ∀ j : ι, ∀ k ∈ Finset.univ.erase j,
      HasFDerivAt (fun w : ι → ℂ ↦ (Γ j * Γ k) * TauCeti.planarNewtonianKernel (w j - w k))
        ((Γ j * Γ k) • (((-(2 * Real.pi)⁻¹ * (‖z j - z k‖ ^ 2)⁻¹) • innerSL ℝ (z j - z k)).comp
          (P j - P k))) z := fun j k hk ↦
    ((TauCeti.hasFDerivAt_planarNewtonianKernel
      (sub_ne_zero.mpr (hz (Finset.ne_of_mem_erase hk).symm))).comp z
      ((P j).hasFDerivAt.sub (P k).hasFDerivAt)).const_mul (Γ j * Γ k)
  have hsum2 := (HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
    HasFDerivAt.fun_sum fun k hk ↦ hpair j k hk).const_mul (1 / 2 : ℝ)
  refine hsum2.congr_fderiv ?_; ext dz
  simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    sub_apply, P, ContinuousLinearMap.proj_apply, innerSL_apply_apply, smul_eq_mul, Finset.mul_sum]
  have hfull : ∀ j : ι,
      ∑ k ∈ Finset.univ.erase j, (1 / 2 : ℝ) * ((Γ j * Γ k) *
          ((-(2 * Real.pi)⁻¹ * (‖z j - z k‖ ^ 2)⁻¹) * ⟪z j - z k, dz j - dz k⟫_ℝ)) =
      ∑ k : ι, (1 / 2 : ℝ) * ((Γ j * Γ k) *
          (⟪Complex.I * planarBiotSavartKernel (z j - z k), dz j⟫_ℝ +
            ⟪Complex.I * planarBiotSavartKernel (z k - z j), dz k⟫_ℝ)) := fun j ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [sub_self, planarBiotSavartKernel_zero, mul_zero, inner_zero_left, add_zero, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 2
    rw [← TauCeti.fderiv_planarNewtonianKernel_apply,
      fderiv_planarNewtonianKernel_eq_inner_I_mul_planarBiotSavartKernel, inner_sub_right]
    conv_lhs => rhs; rw [planarBiotSavartKernel_sub_comm (z j) (z k), mul_neg, inner_neg_left]
    ring
  simp_rw [hfull, mul_add, Finset.sum_add_distrib]
  have hswap : (∑ x, ∑ k, (1 / 2 : ℝ) * (Γ x * Γ k *
        ⟪Complex.I * planarBiotSavartKernel (z k - z x), dz k⟫_ℝ)) =
      ∑ j, ∑ k, (1 / 2 : ℝ) * (Γ j * Γ k *
        ⟪Complex.I * planarBiotSavartKernel (z j - z k), dz j⟫_ℝ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hswap, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_add_distrib, kirchhoffVelocity_apply, Finset.mul_sum, sum_inner, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_smul_comm, real_inner_smul_left]; ring

/-- At pairwise distinct configurations, `kirchhoffHamiltonian Γ` is Fréchet differentiable. -/
theorem differentiableAt_kirchhoffHamiltonian (Γ : ι → ℝ) {z : ι → ℂ}
    (hz : Pairwise fun j k ↦ z j ≠ z k) :
    DifferentiableAt ℝ (kirchhoffHamiltonian Γ) z :=
  (hasFDerivAt_kirchhoffHamiltonian Γ hz).differentiableAt

/-- **Symplectic gradient representation (first form).** For pairwise distinct vortex positions $z$,
$D H_\Gamma(z)(\dot{z}) = \sum_{j \in \iota} \Gamma_j \langle i V_\Gamma(z)_j,
\dot{z}_j \rangle_{\mathbb{R}}$. -/
theorem fderiv_kirchhoffHamiltonian_apply (Γ : ι → ℝ) {z : ι → ℂ}
    (hz : Pairwise fun j k ↦ z j ≠ z k) (dz : ι → ℂ) :
    fderiv ℝ (kirchhoffHamiltonian Γ) z dz =
      ∑ j, Γ j * ⟪Complex.I * kirchhoffVelocity Γ z j, dz j⟫_ℝ := by
  rw [(hasFDerivAt_kirchhoffHamiltonian Γ hz).fderiv]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, innerSL_apply_apply, smul_eq_mul]

/-- **Symplectic gradient representation (skew-transpose form).** For pairwise distinct vortex
positions $z$, $D H_\Gamma(z)(\dot{z}) = -\sum_{j \in \iota} \Gamma_j \langle V_\Gamma(z)_j,
i \dot{z}_j \rangle_{\mathbb{R}}$. -/
theorem fderiv_kirchhoffHamiltonian_apply_eq_neg_sum (Γ : ι → ℝ) {z : ι → ℂ}
    (hz : Pairwise fun j k ↦ z j ≠ z k) (dz : ι → ℂ) :
    fderiv ℝ (kirchhoffHamiltonian Γ) z dz =
      -∑ j, Γ j * ⟪kirchhoffVelocity Γ z j, Complex.I * dz j⟫_ℝ := by
  rw [fderiv_kirchhoffHamiltonian_apply Γ hz dz, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hskew : ⟪Complex.I * kirchhoffVelocity Γ z j, dz j⟫_ℝ =
      -⟪kirchhoffVelocity Γ z j, Complex.I * dz j⟫_ℝ := by
    simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [hskew, mul_neg]

/-- Along any Kirchhoff trajectory on $J$, the complex linear impulse $t \mapsto M_\Gamma(z(t))$
has zero derivative within $J$. -/
theorem IsKirchhoffVortexTrajectoryOn.hasDerivWithinAt_linearImpulse
    {Γ : ι → ℝ} {J : Set ℝ} {z : ℝ → ι → ℂ}
    (hz : IsKirchhoffVortexTrajectoryOn Γ J z) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (fun s ↦ linearImpulse Γ (z s)) 0 J t := by
  have hsum : HasDerivWithinAt (fun s ↦ ∑ j, Γ j • z s j)
      (∑ j, Γ j • kirchhoffVelocity Γ (z t) j) J t :=
    HasDerivWithinAt.fun_sum fun j _ ↦ (hz.hasDerivWithinAt ht j).const_smul (Γ j)
  simpa only [linearImpulse_apply, sum_smul_kirchhoffVelocity_eq_zero] using hsum

/-- Along any Kirchhoff trajectory on $J$, the angular impulse $t \mapsto L_\Gamma(z(t))$ has zero
derivative within $J$. -/
theorem IsKirchhoffVortexTrajectoryOn.hasDerivWithinAt_angularImpulse
    {Γ : ι → ℝ} {J : Set ℝ} {z : ℝ → ι → ℂ}
    (hz : IsKirchhoffVortexTrajectoryOn Γ J z) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (fun s ↦ angularImpulse Γ (z s)) 0 J t := by
  have hterm : ∀ j : ι, HasDerivWithinAt (fun s ↦ Γ j * ‖z s j‖ ^ 2)
      (Γ j * (2 * ⟪z t j, kirchhoffVelocity Γ (z t) j⟫_ℝ)) J t := fun j ↦ by
    have hnorm2 : HasFDerivAt (fun w : ℂ ↦ ‖w‖ ^ 2) (2 • innerSL ℝ (z t j)) (z t j) := by
      simpa only [id_eq, one_apply_eq_self, one_smul, ContinuousLinearMap.comp_id] using
        (hasFDerivAt_id (z t j)).norm_sq
    have hcomp : HasDerivWithinAt (fun s ↦ ‖z s j‖ ^ 2)
        (2 * ⟪z t j, kirchhoffVelocity Γ (z t) j⟫_ℝ) J t := by
      simpa only [Function.comp_def, smul_apply, innerSL_apply_apply, nsmul_eq_mul,
        Nat.cast_ofNat] using hnorm2.comp_hasDerivWithinAt t (hz.hasDerivWithinAt ht j)
    exact hcomp.const_mul (Γ j)
  have hsum := HasDerivWithinAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
  have hzero : (∑ j, Γ j * (2 * ⟪z t j, kirchhoffVelocity Γ (z t) j⟫_ℝ)) = 0 := by
    have hpull : (∑ j, Γ j * (2 * ⟪z t j, kirchhoffVelocity Γ (z t) j⟫_ℝ)) =
        2 * ∑ j, Γ j * ⟪z t j, kirchhoffVelocity Γ (z t) j⟫_ℝ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpull, sum_mul_inner_kirchhoffVelocity_eq_zero, mul_zero]
  simpa only [angularImpulse_apply, hzero] using hsum

/-- Along any Kirchhoff trajectory on $J$, the Hamiltonian $t \mapsto H_\Gamma(z(t))$ has zero
derivative within $J$. -/
theorem IsKirchhoffVortexTrajectoryOn.hasDerivWithinAt_kirchhoffHamiltonian
    {Γ : ι → ℝ} {J : Set ℝ} {z : ℝ → ι → ℂ}
    (hz : IsKirchhoffVortexTrajectoryOn Γ J z) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (fun s ↦ kirchhoffHamiltonian Γ (z s)) 0 J t := by
  refine ((hasFDerivAt_kirchhoffHamiltonian Γ (hz.pairwise_ne ht)).comp_hasDerivWithinAt t
    (hasDerivWithinAt_pi.mpr (hz.hasDerivWithinAt ht))).congr_deriv ?_
  simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, innerSL_apply_apply, smul_eq_mul]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [real_inner_comm]
    exact mul_eq_zero_of_right (Γ j) (real_inner_I_smul_self ℂ (kirchhoffVelocity Γ (z t) j))

/-- **Conservation of complex linear impulse.** Along a Kirchhoff trajectory on a convex set
$J \subseteq \mathbb{R}$, $M_\Gamma(z(t_1)) = M_\Gamma(z(t_2))$ for all $t_1, t_2 \in J$. -/
theorem IsKirchhoffVortexTrajectoryOn.linearImpulse_eq
    {Γ : ι → ℝ} {J : Set ℝ} {z : ℝ → ι → ℂ}
    (hz : IsKirchhoffVortexTrajectoryOn Γ J z) (hJ : Convex ℝ J)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) :
    linearImpulse Γ (z t₁) = linearImpulse Γ (z t₂) :=
  hJ.isPreconnected.eq_of_hasDerivWithinAt_zero
    (fun _ ht ↦ hz.hasDerivWithinAt_linearImpulse ht) ht₁ ht₂

/-- **Conservation of angular impulse.** Along a Kirchhoff trajectory on a convex set
$J \subseteq \mathbb{R}$, $L_\Gamma(z(t_1)) = L_\Gamma(z(t_2))$ for all $t_1, t_2 \in J$. -/
theorem IsKirchhoffVortexTrajectoryOn.angularImpulse_eq
    {Γ : ι → ℝ} {J : Set ℝ} {z : ℝ → ι → ℂ}
    (hz : IsKirchhoffVortexTrajectoryOn Γ J z) (hJ : Convex ℝ J)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) :
    angularImpulse Γ (z t₁) = angularImpulse Γ (z t₂) :=
  hJ.isPreconnected.eq_of_hasDerivWithinAt_zero
    (fun _ ht ↦ hz.hasDerivWithinAt_angularImpulse ht) ht₁ ht₂

/-- **Conservation of the Kirchhoff Hamiltonian.** Along a Kirchhoff trajectory on a convex set
$J \subseteq \mathbb{R}$, $H_\Gamma(z(t_1)) = H_\Gamma(z(t_2))$ for all $t_1, t_2 \in J$. -/
theorem IsKirchhoffVortexTrajectoryOn.kirchhoffHamiltonian_eq
    {Γ : ι → ℝ} {J : Set ℝ} {z : ℝ → ι → ℂ}
    (hz : IsKirchhoffVortexTrajectoryOn Γ J z) (hJ : Convex ℝ J)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) :
    kirchhoffHamiltonian Γ (z t₁) = kirchhoffHamiltonian Γ (z t₂) :=
  hJ.isPreconnected.eq_of_hasDerivWithinAt_zero
    (fun _ ht ↦ hz.hasDerivWithinAt_kirchhoffHamiltonian ht) ht₁ ht₂

/-- **Conservation of the inter-vortex virial.** Along a Kirchhoff trajectory on a convex set
$J \subseteq \mathbb{R}$, $W_\Gamma(z(t_1)) = W_\Gamma(z(t_2))$ for all $t_1, t_2 \in J$. -/
theorem IsKirchhoffVortexTrajectoryOn.vortexVirial_eq
    {Γ : ι → ℝ} {J : Set ℝ} {z : ℝ → ι → ℂ}
    (hz : IsKirchhoffVortexTrajectoryOn Γ J z) (hJ : Convex ℝ J)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) :
    vortexVirial Γ (z t₁) = vortexVirial Γ (z t₂) := by
  rw [vortexVirial_eq_two_mul_totalCirculation_angularImpulse_sub,
    vortexVirial_eq_two_mul_totalCirculation_angularImpulse_sub,
    hz.angularImpulse_eq hJ ht₁ ht₂, hz.linearImpulse_eq hJ ht₁ ht₂]

/-- **Individual vortex radius confinement for non-negative circulations.** If $\Gamma_k \ge 0$ for
all $k \in \iota$ and $\Gamma_j > 0$ at index $j$, then along any Kirchhoff trajectory on a convex
set $J$, $\|z_j(t)\|^2 \le \Gamma_j^{-1} L_\Gamma(z(t_0))$ for all $t, t_0 \in J$. -/
theorem IsKirchhoffVortexTrajectoryOn.norm_sq_le_inv_mul_angularImpulse
    {Γ : ι → ℝ} {J : Set ℝ} {z : ℝ → ι → ℂ}
    (hz : IsKirchhoffVortexTrajectoryOn Γ J z) (hJ : Convex ℝ J)
    (hΓ : ∀ k : ι, 0 ≤ Γ k) {j : ι} (hΓj : 0 < Γ j)
    {t t₀ : ℝ} (ht : t ∈ J) (ht₀ : t₀ ∈ J) :
    ‖z t j‖ ^ 2 ≤ (Γ j)⁻¹ * angularImpulse Γ (z t₀) := by
  have hsingle : Γ j * ‖z t j‖ ^ 2 ≤ angularImpulse Γ (z t) := by
    rw [angularImpulse_apply]
    exact Finset.single_le_sum (f := fun k ↦ Γ k * ‖z t k‖ ^ 2)
      (fun k _ ↦ mul_nonneg (hΓ k) (sq_nonneg _)) (Finset.mem_univ j)
  rw [hz.angularImpulse_eq hJ ht ht₀] at hsingle
  exact (le_inv_mul_iff₀ hΓj).mpr hsingle

end ConservationLaws

/-! ### Explicit two-vortex relative equilibria and non-stationary witnesses on `Fin 2` -/

section TwoVortexEquilibria

/-- Antipodal co-rotating two-vortex configuration on `Fin 2` with circulation $\gamma \in
\mathbb{R}$, orbital radius $R$, and angular speed $\omega = \frac{\gamma}{4 \pi R^2}$:
$z_0(t) = R e^{i \omega t}$ and $z_1(t) = -R e^{i \omega t}$. -/
def twoVortexPair (γ R t : ℝ) : Fin 2 → ℂ :=
  ![circleMap 0 R (γ / (4 * Real.pi * R ^ 2) * t),
    -circleMap 0 R (γ / (4 * Real.pi * R ^ 2) * t)]

/-- Definitional unfolding of the co-rotating antipodal two-vortex pair `twoVortexPair`. -/
theorem twoVortexPair_def (γ R t : ℝ) :
    twoVortexPair γ R t = ![circleMap 0 R (γ / (4 * Real.pi * R ^ 2) * t),
      -circleMap 0 R (γ / (4 * Real.pi * R ^ 2) * t)] := rfl

/-- Position of vortex `0` in the co-rotating antipodal pair `twoVortexPair`. -/
@[simp, grind =]
theorem twoVortexPair_apply_zero (γ R t : ℝ) :
    twoVortexPair γ R t 0 = circleMap 0 R (γ / (4 * Real.pi * R ^ 2) * t) := rfl

/-- Position of vortex `1` in the co-rotating antipodal pair `twoVortexPair`. -/
@[simp, grind =]
theorem twoVortexPair_apply_one (γ R t : ℝ) :
    twoVortexPair γ R t 1 = -circleMap 0 R (γ / (4 * Real.pi * R ^ 2) * t) := rfl

/-- Counter-rotating translating vortex dipole on `Fin 2` with circulations $(\gamma, -\gamma)$,
half-separation $R$, and translation velocity $\frac{\gamma}{4 \pi R}$:
$z_0(t) = \frac{\gamma t}{4 \pi R} + i R$ and $z_1(t) = \frac{\gamma t}{4 \pi R} - i R$. -/
def twoVortexDipole (γ R t : ℝ) : Fin 2 → ℂ :=
  ![Complex.ofReal (γ * t / (4 * Real.pi * R)) + Complex.ofReal R * Complex.I,
    Complex.ofReal (γ * t / (4 * Real.pi * R)) - Complex.ofReal R * Complex.I]

/-- Definitional unfolding of the translating counter-rotating vortex dipole `twoVortexDipole`. -/
theorem twoVortexDipole_def (γ R t : ℝ) :
    twoVortexDipole γ R t =
      ![Complex.ofReal (γ * t / (4 * Real.pi * R)) + Complex.ofReal R * Complex.I,
        Complex.ofReal (γ * t / (4 * Real.pi * R)) - Complex.ofReal R * Complex.I] := rfl

/-- Position of vortex `0` in the translating vortex dipole `twoVortexDipole`. -/
@[simp, grind =]
theorem twoVortexDipole_apply_zero (γ R t : ℝ) :
    twoVortexDipole γ R t 0 =
      Complex.ofReal (γ * t / (4 * Real.pi * R)) + Complex.ofReal R * Complex.I := rfl

/-- Position of vortex `1` in the translating vortex dipole `twoVortexDipole`. -/
@[simp, grind =]
theorem twoVortexDipole_apply_one (γ R t : ℝ) :
    twoVortexDipole γ R t 1 =
      Complex.ofReal (γ * t / (4 * Real.pi * R)) - Complex.ofReal R * Complex.I := rfl

private lemma two_vortex_pair_pairwise_ne {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    Pairwise fun j k : Fin 2 ↦ (![circleMap 0 R θ, -circleMap 0 R θ] : Fin 2 → ℂ) j ≠
      (![circleMap 0 R θ, -circleMap 0 R θ] : Fin 2 → ℂ) k := by
  have hne0 : circleMap 0 R θ ≠ 0 := by simpa using circleMap_ne_center (c := 0) hR.ne' (θ := θ)
  intro j k hjk; fin_cases j <;> fin_cases k
  · exact absurd rfl hjk
  · change circleMap 0 R θ ≠ -circleMap 0 R θ
    exact fun h ↦ mul_ne_zero two_ne_zero hne0 (by linear_combination h)
  · change -circleMap 0 R θ ≠ circleMap 0 R θ
    exact fun h ↦ mul_ne_zero two_ne_zero hne0 (by linear_combination -h)
  · exact absurd rfl hjk

/-- **Global Kirchhoff trajectory of the co-rotating antipodal pair.** For every circulation
$\gamma \in \mathbb{R}$ and radius $R > 0$, `twoVortexPair γ R` solves the Kirchhoff point-vortex
system with equal circulations $\Gamma = (\gamma, \gamma)$ on all of $\mathbb{R}$. -/
theorem isKirchhoffVortexTrajectoryOn_twoVortexPair (γ : ℝ) {R : ℝ} (hR : 0 < R) :
    IsKirchhoffVortexTrajectoryOn (fun _ : Fin 2 ↦ γ) univ (twoVortexPair γ R) := by
  let omega := γ / (4 * Real.pi * R ^ 2)
  refine ⟨fun t _ ↦ two_vortex_pair_pairwise_ne hR (omega * t), fun t _ j ↦ ?_⟩
  rw [hasDerivWithinAt_univ]
  have hlin : HasDerivAt (fun s : ℝ ↦ omega * s) omega t := by
    simpa using (hasDerivAt_id t).const_mul omega
  have hcirc := (hasDerivAt_circleMap 0 R (omega * t)).scomp t hlin
  have hnorm : ‖circleMap 0 R (omega * t)‖ = R := by rw [norm_circleMap_zero, abs_of_pos hR]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hR' : R ≠ 0 := hR.ne'
  fin_cases j
  · change HasDerivAt (fun s ↦ twoVortexPair γ R s 0)
      (kirchhoffVelocity (fun _ ↦ γ) (twoVortexPair γ R t) 0) t
    simp only [twoVortexPair_apply_zero]; refine hcirc.congr_deriv ?_
    simp only [kirchhoffVelocity_apply, Fin.sum_univ_two, twoVortexPair_apply_zero,
      twoVortexPair_apply_one, sub_self, sub_neg_eq_add, planarBiotSavartKernel_zero,
      smul_zero, zero_add]
    rw [(two_smul ℝ (circleMap 0 R (omega * t))).symm, planarBiotSavartKernel_eq_smul, norm_smul,
      Real.norm_of_nonneg (by positivity), hnorm, mul_smul_comm, smul_smul, smul_smul,
      mul_comm (circleMap 0 R (omega * t)) Complex.I]
    congr 1; simp only [omega]; field_simp; ring
  · change HasDerivAt (fun s ↦ twoVortexPair γ R s 1)
      (kirchhoffVelocity (fun _ ↦ γ) (twoVortexPair γ R t) 1) t
    simp only [twoVortexPair_apply_one]; refine hcirc.neg.congr_deriv ?_
    simp only [kirchhoffVelocity_apply, Fin.sum_univ_two, twoVortexPair_apply_zero,
      twoVortexPair_apply_one, sub_self, planarBiotSavartKernel_zero, smul_zero, add_zero]
    have h2 : -circleMap 0 R (omega * t) - circleMap 0 R (omega * t) =
        -((2 : ℝ) • circleMap 0 R (omega * t)) := by rw [two_smul]; abel
    rw [h2, planarBiotSavartKernel_neg, smul_neg, planarBiotSavartKernel_eq_smul, norm_smul,
      Real.norm_of_nonneg (by positivity), hnorm, mul_smul_comm, smul_smul, smul_smul,
      mul_comm (circleMap 0 R (omega * t)) Complex.I]
    congr 2; simp only [omega]; field_simp; ring

/-- **Strict non-stationarity of the co-rotating antipodal pair.** Whenever $\gamma \neq 0$ and
$R > 0$, `twoVortexPair γ R` is non-stationary
(`∃ t, twoVortexPair γ R t ≠ twoVortexPair γ R 0`). -/
theorem twoVortexPair_ne_of_ne_zero {γ R : ℝ} (hγ : γ ≠ 0) (hR : 0 < R) :
    ∃ t : ℝ, twoVortexPair γ R t ≠ twoVortexPair γ R 0 := by
  let t : ℝ := 4 * Real.pi ^ 2 * R ^ 2 / γ
  refine ⟨t, fun h ↦ ?_⟩
  have h0 := congr_fun h 0
  rw [twoVortexPair_apply_zero, twoVortexPair_apply_zero] at h0
  have hangle : γ / (4 * Real.pi * R ^ 2) * t = Real.pi := by
    simp only [t]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hR' : R ≠ 0 := hR.ne'
    field_simp
  rw [hangle, mul_zero, circleMap_zero, circleMap_zero, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, mul_one, Complex.exp_pi_mul_I, mul_neg_one] at h0
  exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (by linear_combination -h0)

/-- **Global Kirchhoff trajectory of the translating counter-rotating dipole.** For every
$\gamma \in \mathbb{R}$ and $R > 0$, `twoVortexDipole γ R` solves the Kirchhoff point-vortex system
with opposite circulations $\Gamma = (\gamma, -\gamma)$ on all of $\mathbb{R}$. -/
theorem isKirchhoffVortexTrajectoryOn_twoVortexDipole (γ : ℝ) {R : ℝ} (hR : 0 < R) :
    IsKirchhoffVortexTrajectoryOn ![γ, -γ] univ (twoVortexDipole γ R) := by
  let v := γ / (4 * Real.pi * R)
  have hne : (2 : ℂ) * Complex.ofReal R * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne')) Complex.I_ne_zero
  refine ⟨fun t _ j k hjk ↦ ?_, fun t _ j ↦ ?_⟩
  · fin_cases j <;> fin_cases k
    · exact absurd rfl hjk
    · change twoVortexDipole γ R t 0 ≠ twoVortexDipole γ R t 1
      rw [twoVortexDipole_apply_zero, twoVortexDipole_apply_one]
      exact fun h ↦ hne (by linear_combination h)
    · change twoVortexDipole γ R t 1 ≠ twoVortexDipole γ R t 0
      rw [twoVortexDipole_apply_zero, twoVortexDipole_apply_one]
      exact fun h ↦ hne (by linear_combination -h)
    · exact absurd rfl hjk
  · rw [hasDerivWithinAt_univ]
    have hlin : HasDerivAt (fun s : ℝ ↦ Complex.ofReal (γ * s / (4 * Real.pi * R)))
        (Complex.ofReal v) t := by
      simpa only [v, id_eq, mul_one, div_mul_eq_mul_div] using
        ((hasDerivAt_id t).const_mul v).ofReal_comp
    have hK2iR : planarBiotSavartKernel ((2 : ℂ) * Complex.ofReal R * Complex.I) =
        Complex.ofReal (-(4 * Real.pi * R)⁻¹) := by
      have hnorm : ‖(2 : ℂ) * Complex.ofReal R * Complex.I‖ = 2 * R := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hR.le,
          Complex.norm_I, mul_one]
      have hI2 : Complex.I * ((2 : ℂ) * Complex.ofReal R * Complex.I) =
          -(2 : ℂ) * Complex.ofReal R := by
        calc Complex.I * ((2 : ℂ) * Complex.ofReal R * Complex.I)
            = (2 : ℂ) * Complex.ofReal R * Complex.I ^ 2 := by ring
          _ = -(2 : ℂ) * Complex.ofReal R := by rw [Complex.I_sq]; ring
      rw [planarBiotSavartKernel_eq_smul, hnorm, Complex.real_smul, hI2]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hRc : Complex.ofReal R ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
      push_cast; field_simp; ring
    fin_cases j
    · change HasDerivAt (fun s ↦ twoVortexDipole γ R s 0)
        (kirchhoffVelocity ![γ, -γ] (twoVortexDipole γ R t) 0) t
      simp only [twoVortexDipole_apply_zero]; refine (hlin.add_const _).congr_deriv ?_
      simp only [kirchhoffVelocity_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, twoVortexDipole_apply_zero, twoVortexDipole_apply_one, sub_self,
        planarBiotSavartKernel_zero, smul_zero, zero_add]
      have hdiff : Complex.ofReal (γ * t / (4 * Real.pi * R)) + Complex.ofReal R * Complex.I -
          (Complex.ofReal (γ * t / (4 * Real.pi * R)) - Complex.ofReal R * Complex.I) =
          (2 : ℂ) * Complex.ofReal R * Complex.I := by ring
      rw [hdiff, hK2iR, Complex.real_smul]; simp only [v, div_eq_mul_inv]; push_cast; ring
    · change HasDerivAt (fun s ↦ twoVortexDipole γ R s 1)
        (kirchhoffVelocity ![γ, -γ] (twoVortexDipole γ R t) 1) t
      simp only [twoVortexDipole_apply_one]; refine (hlin.sub_const _).congr_deriv ?_
      simp only [kirchhoffVelocity_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, twoVortexDipole_apply_zero, twoVortexDipole_apply_one, sub_self,
        planarBiotSavartKernel_zero, smul_zero, add_zero]
      have hdiff : Complex.ofReal (γ * t / (4 * Real.pi * R)) - Complex.ofReal R * Complex.I -
          (Complex.ofReal (γ * t / (4 * Real.pi * R)) + Complex.ofReal R * Complex.I) =
          -((2 : ℂ) * Complex.ofReal R * Complex.I) := by ring
      rw [hdiff, planarBiotSavartKernel_neg, smul_neg, hK2iR, Complex.real_smul]
      simp only [v, div_eq_mul_inv]; push_cast; ring

/-- **Translation speed of the counter-rotating dipole.** For $R > 0$, each component of
`twoVortexDipole γ R` translates at constant Euclidean speed $\frac{|\gamma|}{4 \pi R}$. -/
theorem norm_deriv_twoVortexDipole (γ : ℝ) {R : ℝ} (hR : 0 < R) (t : ℝ) (j : Fin 2) :
    ‖deriv (fun s ↦ twoVortexDipole γ R s j) t‖ = |γ| / (4 * Real.pi * R) := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Complex.ofReal (γ * s / (4 * Real.pi * R)))
      (Complex.ofReal (γ / (4 * Real.pi * R))) t := by
    simpa only [id_eq, mul_one, div_mul_eq_mul_div] using
      ((hasDerivAt_id t).const_mul (γ / (4 * Real.pi * R))).ofReal_comp
  fin_cases j
  · change ‖deriv (fun s ↦ twoVortexDipole γ R s 0) t‖ = |γ| / (4 * Real.pi * R)
    simp only [twoVortexDipole_apply_zero]
    rw [(hlin.add_const _).deriv, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi * R)]
  · change ‖deriv (fun s ↦ twoVortexDipole γ R s 1) t‖ = |γ| / (4 * Real.pi * R)
    simp only [twoVortexDipole_apply_one]
    rw [(hlin.sub_const _).deriv, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi * R)]

/-- **Negative witness: stationary distinct vortices cannot remain at rest with nonzero
circulation.** For $\gamma \neq 0$ and $R > 0$, the stationary antipodal configuration
$t \mapsto (R, -R)$ on `Fin 2` is not a Kirchhoff point-vortex trajectory on $\mathbb{R}$. -/
theorem not_isKirchhoffVortexTrajectoryOn_const_antipodal
    {γ R : ℝ} (hγ : γ ≠ 0) (hR : 0 < R) :
    ¬ IsKirchhoffVortexTrajectoryOn (fun _ : Fin 2 ↦ γ) univ
        (fun _ : ℝ ↦ ![Complex.ofReal R, -Complex.ofReal R]) := by
  intro hz
  have hd0 := (isKirchhoffVortexTrajectoryOn_univ_iff.mp hz).2 0 0
  have hv0 : kirchhoffVelocity (fun _ : Fin 2 ↦ γ) ![Complex.ofReal R, -Complex.ofReal R] 0 = 0 :=
    hd0.unique (hasDerivAt_const 0 _)
  simp only [kirchhoffVelocity_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    sub_self, sub_neg_eq_add, planarBiotSavartKernel_zero, smul_zero, zero_add,
    smul_eq_zero] at hv0
  rcases hv0 with hγ0 | hK0
  · exact hγ hγ0
  · rw [planarBiotSavartKernel_eq_zero_iff] at hK0
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (by linear_combination hK0)

end TwoVortexEquilibria

end TauCeti.PDE

end
