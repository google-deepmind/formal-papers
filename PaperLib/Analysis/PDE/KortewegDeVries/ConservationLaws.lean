module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.MeasureTheory.Integral.Cosh

/-!
# Conservation Laws and Exact Solitons for the Korteweg–de Vries Equation

This module develops the Korteweg–de Vries (KdV) spatial operator, classical solution predicates,
the first four Lax–Miura–Gardner–Kruskal conserved functionals (mass, $L^2$ momentum, $H^1$
Hamiltonian, and the Gardner $H^2$ invariant), local jet flux identities, Schwartz variational
orthogonality, periodic time-invariance, and the exact $\mathrm{sech}^2$ solitary wave.

## Main declarations

- `PaperLib.SchwartzMap.kdvOp`, `PaperLib.SchwartzMap.kdvMass`,
  `PaperLib.SchwartzMap.kdvMomentum`, `PaperLib.SchwartzMap.kdvHamiltonian`,
  `PaperLib.SchwartzMap.kdvGardnerInvariant`, and variational identities
  `PaperLib.SchwartzMap.integral_kdvOp_eq_zero`,
  `PaperLib.SchwartzMap.integral_mul_kdvOp_eq_zero`,
  `PaperLib.SchwartzMap.hamiltonianVariation_kdvOp_eq_zero`,
  `PaperLib.SchwartzMap.gardnerVariation_kdvOp_eq_zero`.
- `PaperLib.PDE.IsKdVSolutionOn`, `PaperLib.PDE.IsKdVSolution`, periodic invariants
  `PaperLib.PDE.periodicKdVMass`, `PaperLib.PDE.periodicKdVMomentum`,
  `PaperLib.PDE.periodicKdVHamiltonian`, `PaperLib.PDE.periodicKdVGardnerInvariant`,
  local flux identities `PaperLib.PDE.hasDerivAt_kdvMassFlux`,
  `PaperLib.PDE.hasDerivAt_kdvMomentumFlux`, `PaperLib.PDE.hasDerivAt_kdvHamiltonianFlux`,
  `PaperLib.PDE.hasDerivAt_kdvGardnerFlux`, and periodic conservation theorems
  `PaperLib.PDE.periodicKdVMass_eq`, `PaperLib.PDE.periodicKdVMomentum_eq`,
  `PaperLib.PDE.periodicKdVHamiltonian_eq`, `PaperLib.PDE.periodicKdVGardnerInvariant_eq`.
- `PaperLib.PDE.kdvSoliton`, `PaperLib.PDE.contDiff_kdvSoliton`,
  `PaperLib.PDE.isKdVSolution_kdvSoliton`, witnesses `PaperLib.PDE.kdvSoliton_nonconstant`,
  `PaperLib.PDE.exists_nonconstant_isKdVSolution`, `PaperLib.PDE.not_isKdVSolution_add`,
  `PaperLib.PDE.not_isKdVSolutionOn_add_Ioo`,
  `PaperLib.PDE.exists_contDiff_not_isKdVSolution`, and exact integrals
  `PaperLib.PDE.integral_inv_cosh_sq`, `PaperLib.PDE.integral_inv_cosh_pow_four`,
  `PaperLib.PDE.integral_inv_cosh_pow_six`, `PaperLib.PDE.integral_kdvSoliton`,
  `PaperLib.PDE.integral_kdvSoliton_sq`, `PaperLib.PDE.integral_kdvSoliton_hamiltonian`.

## References

- R. M. Miura, C. S. Gardner, and M. D. Kruskal, *Korteweg–de Vries Equation and
  Generalizations. II. Existence of Conservation Laws and Constants of Motion*,
  J. Math. Phys. 9 (1968), no. 8, 1204–1209, DOI `10.1063/1.1664701`.
- R. M. Miura, *Korteweg–de Vries Equation and Generalizations. I. A Remarkable Explicit
  Nonlinear Transformation*, J. Math. Phys. 9 (1968), no. 8, 1202–1204,
  DOI `10.1063/1.1664700`.
- P. D. Lax, *Integrals of nonlinear equations of evolution and solitary waves*,
  Comm. Pure Appl. Math. 21 (1968), no. 5, 467–490, DOI `10.1002/cpa.3160210503`.
- V. E. Zakharov and L. D. Faddeev, *Korteweg–de Vries equation: A completely integrable
  Hamiltonian system*, Funct. Anal. Appl. 5 (1971), no. 4, 280–287,
  DOI `10.1007/bf01086739`.
- F. Linares and G. Ponce, *Introduction to Nonlinear Dispersive Equations*,
  Springer, 2014, DOI `10.1007/978-1-4939-2181-2`.
* Kumar Abhinav, Partha Guha, *On Quasi-integrable Deformation Scheme of The KdV System*,
  arXiv:2102.09881 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped SchwartzMap LineDeriv ContDiff Topology

/-! ### Schwartz-space KdV operator and conserved functionals -/

namespace PaperLib.SchwartzMap

open _root_.SchwartzMap

private lemma lineDerivOp_one_apply (f : 𝓢(ℝ, ℝ)) (x : ℝ) : ∂_{(1 : ℝ)} f x = deriv f x := by
  rw [lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv]

private lemma iterate_lineDerivOp_one_apply (n : ℕ) (f : 𝓢(ℝ, ℝ)) (x : ℝ) :
    ((∂_{(1 : ℝ)})^[n] f) x = iteratedDeriv n f x := by
  induction n generalizing f x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, iteratedDeriv_succ',
      show ((∂_{(1 : ℝ)} f : 𝓢(ℝ, ℝ)) : ℝ → ℝ) = deriv f from funext (lineDerivOp_one_apply f)]

/-- The spatial Korteweg–de Vries vector field
$f \mapsto -(\beta \partial_x^3 f + \alpha f \partial_x f)$ on the Schwartz space `𝓢(ℝ, ℝ)`. -/
def kdvOp (β α : ℝ) (f : 𝓢(ℝ, ℝ)) : 𝓢(ℝ, ℝ) :=
  -(β • (∂_{(1 : ℝ)})^[3] f + α • pairing (ContinuousLinearMap.mul ℝ ℝ) f (∂_{(1 : ℝ)} f))

/-- Definitional formula for `PaperLib.SchwartzMap.kdvOp`. -/
lemma kdvOp_def (β α : ℝ) (f : 𝓢(ℝ, ℝ)) : kdvOp β α f =
    -(β • (∂_{(1 : ℝ)})^[3] f + α • pairing (ContinuousLinearMap.mul ℝ ℝ) f (∂_{(1 : ℝ)} f)) := by
  rfl

/-- Pointwise evaluation of `PaperLib.SchwartzMap.kdvOp`. -/
@[simp, grind =] lemma kdvOp_apply (β α : ℝ) (f : 𝓢(ℝ, ℝ)) (x : ℝ) :
    kdvOp β α f x = -(β * (∂_{(1 : ℝ)})^[3] f x + α * f x * ∂_{(1 : ℝ)} f x) := by
  simp [kdvOp_def, mul_assoc]

/-- `PaperLib.SchwartzMap.kdvOp` maps `0` to `0`. -/
@[simp] lemma kdvOp_zero (β α : ℝ) : kdvOp β α 0 = 0 := by ext x; simp

/-- The KdV mass functional $M(f) = \int_{\mathbb{R}} f(x)\,dx$ on `𝓢(ℝ, ℝ)`. -/
def kdvMass (f : 𝓢(ℝ, ℝ)) : ℝ := ∫ x : ℝ, f x

/-- Definitional formula for `PaperLib.SchwartzMap.kdvMass`. -/
lemma kdvMass_def (f : 𝓢(ℝ, ℝ)) : kdvMass f = ∫ x : ℝ, f x := by rfl

/-- The KdV mass of `0` vanishes. -/
@[simp] lemma kdvMass_zero : kdvMass 0 = 0 := by simp [kdvMass_def]

/-- The KdV $L^2$ momentum $P(f) = \frac{1}{2} \int_{\mathbb{R}} f(x)^2\,dx$ on `𝓢(ℝ, ℝ)`. -/
def kdvMomentum (f : 𝓢(ℝ, ℝ)) : ℝ := (1 / 2) * ∫ x : ℝ, (f x) ^ 2

/-- Definitional formula for `PaperLib.SchwartzMap.kdvMomentum`. -/
lemma kdvMomentum_def (f : 𝓢(ℝ, ℝ)) : kdvMomentum f = (1 / 2) * ∫ x : ℝ, (f x) ^ 2 := by rfl

/-- The KdV momentum of `0` vanishes. -/
@[simp] lemma kdvMomentum_zero : kdvMomentum 0 = 0 := by simp [kdvMomentum_def]

/-- The KdV $L^2$ momentum functional is nonnegative for every `f : 𝓢(ℝ, ℝ)`. -/
lemma kdvMomentum_nonneg (f : 𝓢(ℝ, ℝ)) : 0 ≤ kdvMomentum f :=
  mul_nonneg (by positivity) (integral_nonneg fun x ↦ sq_nonneg (f x))

/-- The KdV $H^1$ Hamiltonian functional
$\int_{\mathbb{R}} (\frac{\beta}{2}(\partial_x f)^2 - \frac{\alpha}{6} f^3)\,dx$ on `𝓢(ℝ, ℝ)`. -/
def kdvHamiltonian (β α : ℝ) (f : 𝓢(ℝ, ℝ)) : ℝ :=
  ∫ x : ℝ, ((β / 2) * (∂_{(1 : ℝ)} f x) ^ 2 - (α / 6) * (f x) ^ 3)

/-- Definitional formula for `PaperLib.SchwartzMap.kdvHamiltonian`. -/
lemma kdvHamiltonian_def (β α : ℝ) (f : 𝓢(ℝ, ℝ)) : kdvHamiltonian β α f =
    ∫ x : ℝ, ((β / 2) * (∂_{(1 : ℝ)} f x) ^ 2 - (α / 6) * (f x) ^ 3) := by rfl

/-- The KdV Hamiltonian of `0` vanishes. -/
@[simp] lemma kdvHamiltonian_zero (β α : ℝ) : kdvHamiltonian β α 0 = 0 := by
  simp [kdvHamiltonian_def]

/-- The Gardner $H^2$ KdV conserved functional
$\int_{\mathbb{R}} (\frac{\beta^2}{2}(\partial_x^2 f)^2 - \frac{5}{6}\beta\alpha f(\partial_x f)^2
+ \frac{5}{72}\alpha^2 f^4)\,dx$. -/
def kdvGardnerInvariant (β α : ℝ) (f : 𝓢(ℝ, ℝ)) : ℝ :=
  ∫ x : ℝ, ((β ^ 2 / 2) * ((∂_{(1 : ℝ)})^[2] f x) ^ 2 -
    (5 / 6) * β * α * f x * (∂_{(1 : ℝ)} f x) ^ 2 + (5 / 72) * α ^ 2 * (f x) ^ 4)

/-- Definitional formula for `PaperLib.SchwartzMap.kdvGardnerInvariant`. -/
lemma kdvGardnerInvariant_def (β α : ℝ) (f : 𝓢(ℝ, ℝ)) :
    kdvGardnerInvariant β α f = ∫ x : ℝ, ((β ^ 2 / 2) * ((∂_{(1 : ℝ)})^[2] f x) ^ 2 -
      (5 / 6) * β * α * f x * (∂_{(1 : ℝ)} f x) ^ 2 + (5 / 72) * α ^ 2 * (f x) ^ 4) := by rfl

/-- The Gardner $H^2$ invariant of `0` vanishes. -/
@[simp] lemma kdvGardnerInvariant_zero (β α : ℝ) : kdvGardnerInvariant β α 0 = 0 := by
  simp [kdvGardnerInvariant_def]

end PaperLib.SchwartzMap

/-! ### Classical KdV solutions, periodic functionals, and local spatial flux identities -/

namespace PaperLib.PDE

/-- Classical solution of $\partial_t u + \beta \partial_x^3 u + \alpha u \partial_x u = 0$
on `I × ℝ` with temporal differentiability and spatial $C^3$ regularity guards. -/
def IsKdVSolutionOn (β α : ℝ) (u : ℝ → ℝ → ℝ) (I : Set ℝ) : Prop :=
  (∀ t ∈ I, ∀ x : ℝ, DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
    (∀ t ∈ I, ContDiff ℝ 3 (u t)) ∧
    (∀ t ∈ I, ∀ x : ℝ,
      deriv (fun s ↦ u s x) t + β * iteratedDeriv 3 (u t) x + α * u t x * deriv (u t) x = 0)

/-- Definitional characterization of `PaperLib.PDE.IsKdVSolutionOn`. -/
lemma isKdVSolutionOn_def (β α : ℝ) (u : ℝ → ℝ → ℝ) (I : Set ℝ) : IsKdVSolutionOn β α u I =
    ((∀ t ∈ I, ∀ x : ℝ, DifferentiableAt ℝ (fun s ↦ u s x) t) ∧ (∀ t ∈ I, ContDiff ℝ 3 (u t)) ∧
      ∀ t ∈ I, ∀ x : ℝ,
        deriv (fun s ↦ u s x) t + β * iteratedDeriv 3 (u t) x + α * u t x * deriv (u t) x = 0) := by
  rfl

/-- Logical characterization of `PaperLib.PDE.IsKdVSolutionOn`. -/
@[grind =] lemma isKdVSolutionOn_iff {β α : ℝ} {u : ℝ → ℝ → ℝ} {I : Set ℝ} :
    IsKdVSolutionOn β α u I ↔ (∀ t ∈ I, ∀ x : ℝ, DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
      (∀ t ∈ I, ContDiff ℝ 3 (u t)) ∧ ∀ t ∈ I, ∀ x : ℝ,
        deriv (fun s ↦ u s x) t + β * iteratedDeriv 3 (u t) x + α * u t x * deriv (u t) x = 0 := by
  rfl

/-- Predicate asserting that `u : ℝ → ℝ → ℝ` is a global classical solution of the Korteweg–de
Vries equation $\partial_t u + \beta \partial_x^3 u + \alpha u \partial_x u = 0$ on `ℝ × ℝ`. -/
def IsKdVSolution (β α : ℝ) (u : ℝ → ℝ → ℝ) : Prop := IsKdVSolutionOn β α u Set.univ

/-- Definitional characterization of `PaperLib.PDE.IsKdVSolution`. -/
lemma isKdVSolution_def (β α : ℝ) (u : ℝ → ℝ → ℝ) :
    IsKdVSolution β α u = IsKdVSolutionOn β α u Set.univ := by rfl

/-- Logical characterization of `PaperLib.PDE.IsKdVSolution` on `ℝ × ℝ`. -/
@[grind =] lemma isKdVSolution_iff {β α : ℝ} {u : ℝ → ℝ → ℝ} :
    IsKdVSolution β α u ↔ (∀ t x : ℝ, DifferentiableAt ℝ (fun s ↦ u s x) t) ∧
      (∀ t : ℝ, ContDiff ℝ 3 (u t)) ∧ (∀ t x : ℝ,
        deriv (fun s ↦ u s x) t + β * iteratedDeriv 3 (u t) x + α * u t x * deriv (u t) x = 0) := by
  simp [isKdVSolution_def, isKdVSolutionOn_iff]

/-- Restriction of a classical KdV solution from a time set `J` to a subset `I ⊆ J`. -/
lemma IsKdVSolutionOn.mono {β α : ℝ} {u : ℝ → ℝ → ℝ} {I J : Set ℝ}
    (h : IsKdVSolutionOn β α u J) (hIJ : I ⊆ J) : IsKdVSolutionOn β α u I :=
  ⟨fun t ht ↦ h.1 t (hIJ ht), fun t ht ↦ h.2.1 t (hIJ ht), fun t ht ↦ h.2.2 t (hIJ ht)⟩

/-- Every global classical KdV solution restricts to a classical solution on any time set `I`. -/
lemma IsKdVSolution.isKdVSolutionOn {β α : ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsKdVSolution β α u) (I : Set ℝ) : IsKdVSolutionOn β α u I :=
  h.mono (subset_univ I)

/-- Pointwise time-derivative formula along a classical KdV solution on `I` at `t ∈ I`. -/
lemma IsKdVSolutionOn.hasDerivAt_timeSlice {β α : ℝ} {u : ℝ → ℝ → ℝ} {I : Set ℝ}
    (hsol : IsKdVSolutionOn β α u I) {t : ℝ} (ht : t ∈ I) (x : ℝ) :
    HasDerivAt (fun s ↦ u s x)
      (-(β * iteratedDeriv 3 (u t) x + α * u t x * deriv (u t) x)) t := by
  obtain ⟨hdiff, _, hpde⟩ := isKdVSolutionOn_iff.mp hsol
  exact (show deriv (fun s ↦ u s x) t =
      -(β * iteratedDeriv 3 (u t) x + α * u t x * deriv (u t) x) by linarith [hpde t ht x]) ▸
    (hdiff t ht x).hasDerivAt

/-- Pointwise time-derivative formula along a global classical KdV solution. -/
lemma IsKdVSolution.hasDerivAt_timeSlice {β α : ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsKdVSolution β α u) (t x : ℝ) :
    HasDerivAt (fun s ↦ u s x)
      (-(β * iteratedDeriv 3 (u t) x + α * u t x * deriv (u t) x)) t :=
  (hsol.isKdVSolutionOn univ).hasDerivAt_timeSlice (mem_univ t) x

/-- Every spatially and temporally constant profile solves the Korteweg–de Vries equation. -/
lemma isKdVSolution_const (β α c : ℝ) : IsKdVSolution β α (fun _ _ ↦ c) := by
  refine isKdVSolution_iff.mpr ⟨fun _ _ ↦ differentiableAt_const c, fun _ ↦ contDiff_const, ?_⟩
  intro t x; rw [iteratedDeriv_succ']; simp

/-- The periodic KdV mass functional $\int_0^T f(x)\,dx$ over `[0, T]`. -/
def periodicKdVMass (T : ℝ) (f : ℝ → ℝ) : ℝ := ∫ x in (0 : ℝ)..T, f x

/-- Definitional formula for `PaperLib.PDE.periodicKdVMass`. -/
lemma periodicKdVMass_def (T : ℝ) (f : ℝ → ℝ) :
    periodicKdVMass T f = ∫ x in (0 : ℝ)..T, f x := by rfl

/-- The periodic KdV mass of the zero profile vanishes. -/
@[simp] lemma periodicKdVMass_zero (T : ℝ) : periodicKdVMass T 0 = 0 := by
  simp [periodicKdVMass_def]

/-- The periodic KdV $L^2$ momentum functional $\frac{1}{2} \int_0^T f(x)^2\,dx$ over `[0, T]`. -/
def periodicKdVMomentum (T : ℝ) (f : ℝ → ℝ) : ℝ := (1 / 2) * ∫ x in (0 : ℝ)..T, (f x) ^ 2

/-- Definitional formula for `PaperLib.PDE.periodicKdVMomentum`. -/
lemma periodicKdVMomentum_def (T : ℝ) (f : ℝ → ℝ) :
    periodicKdVMomentum T f = (1 / 2) * ∫ x in (0 : ℝ)..T, (f x) ^ 2 := by rfl

/-- The periodic KdV momentum of the zero profile vanishes. -/
@[simp] lemma periodicKdVMomentum_zero (T : ℝ) : periodicKdVMomentum T 0 = 0 := by
  simp [periodicKdVMomentum_def]

/-- For `0 ≤ T`, the periodic KdV $L^2$ momentum functional is nonnegative. -/
lemma periodicKdVMomentum_nonneg {T : ℝ} (hT : 0 ≤ T) (f : ℝ → ℝ) :
    0 ≤ periodicKdVMomentum T f :=
  mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hT fun x _ ↦ sq_nonneg (f x))

/-- The periodic KdV $H^1$ Hamiltonian functional
$\int_0^T \bigl(\frac{\beta}{2}(f'(x))^2 - \frac{\alpha}{6} f(x)^3\bigr)\,dx$ over `[0, T]`. -/
def periodicKdVHamiltonian (T β α : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..T, ((β / 2) * (deriv f x) ^ 2 - (α / 6) * (f x) ^ 3)

/-- Definitional formula for `PaperLib.PDE.periodicKdVHamiltonian`. -/
lemma periodicKdVHamiltonian_def (T β α : ℝ) (f : ℝ → ℝ) : periodicKdVHamiltonian T β α f =
    ∫ x in (0 : ℝ)..T, ((β / 2) * (deriv f x) ^ 2 - (α / 6) * (f x) ^ 3) := by rfl

/-- The periodic KdV Hamiltonian of the zero profile vanishes. -/
@[simp] lemma periodicKdVHamiltonian_zero (T β α : ℝ) : periodicKdVHamiltonian T β α 0 = 0 := by
  simp [periodicKdVHamiltonian_def]

/-- The periodic Gardner $H^2$ KdV invariant
$\int_0^T \bigl(\frac{\beta^2}{2}(f''(x))^2 - \frac{5}{6}\beta\alpha f(x)(f'(x))^2
+ \frac{5}{72}\alpha^2 f(x)^4\bigr)\,dx$ over `[0, T]`. -/
def periodicKdVGardnerInvariant (T β α : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..T, ((β ^ 2 / 2) * (iteratedDeriv 2 f x) ^ 2 -
    (5 / 6) * β * α * f x * (deriv f x) ^ 2 + (5 / 72) * α ^ 2 * (f x) ^ 4)

/-- Definitional formula for `PaperLib.PDE.periodicKdVGardnerInvariant`. -/
lemma periodicKdVGardnerInvariant_def (T β α : ℝ) (f : ℝ → ℝ) :
    periodicKdVGardnerInvariant T β α f = ∫ x in (0 : ℝ)..T, ((β ^ 2 / 2) *
      (iteratedDeriv 2 f x) ^ 2 - (5 / 6) * β * α * f x * (deriv f x) ^ 2 +
      (5 / 72) * α ^ 2 * (f x) ^ 4) := by rfl

/-- The periodic Gardner $H^2$ invariant of the zero profile vanishes. -/
@[simp] lemma periodicKdVGardnerInvariant_zero (T β α : ℝ) :
    periodicKdVGardnerInvariant T β α 0 = 0 := by simp [periodicKdVGardnerInvariant_def]

/-! #### Pointwise spatial flux derivative identities -/

private lemma hasDerivAt_iteratedDeriv_of_contDiff {n : WithTop ℕ∞} {k : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ n f) (hk : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ n) (x : ℝ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
  rw [iteratedDeriv_succ]
  exact (hf.differentiable_iteratedDeriv k
    (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self k) hk) x).hasDerivAt

private lemma hasDerivAt_self_of_contDiff {n : WithTop ℕ∞} {f : ℝ → ℝ} (hf : ContDiff ℝ n f)
    (hn : (1 : WithTop ℕ∞) ≤ n) (x : ℝ) : HasDerivAt f (deriv f x) x := by
  simpa only [Nat.zero_add, iteratedDeriv_zero, iteratedDeriv_one] using
    hasDerivAt_iteratedDeriv_of_contDiff (k := 0) hf hn x

private lemma hasDerivAt_deriv_of_contDiff {n : WithTop ℕ∞} {f : ℝ → ℝ} (hf : ContDiff ℝ n f)
    (hn : (2 : WithTop ℕ∞) ≤ n) (x : ℝ) : HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
  simpa only [iteratedDeriv_one] using hasDerivAt_iteratedDeriv_of_contDiff (k := 1) hf hn x

/-- **Local mass conservation flux identity.** For any `C^3` profile `f : ℝ → ℝ`,
$-(\beta f''' + \alpha f f')$ is the derivative of $-(\beta f'' + \frac{\alpha}{2} f^2)$. -/
theorem hasDerivAt_kdvMassFlux (β α : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (x : ℝ) :
    HasDerivAt (fun y ↦ -(β * iteratedDeriv 2 f y + (α / 2) * f y ^ 2))
      (-(β * iteratedDeriv 3 f x + α * f x * deriv f x)) x :=
  ((((hasDerivAt_iteratedDeriv_of_contDiff (k := 2) hf (by norm_num) x).const_mul β).add
    (((hasDerivAt_self_of_contDiff hf (by norm_num) x).pow 2).const_mul (α / 2))).neg).congr_deriv
    (by ring)

/-- **Local momentum conservation flux identity.** For any `C^3` profile `f : ℝ → ℝ`, $f v$ along
$v = -(\beta f''' + \alpha f f')$ is the derivative of
$-(\beta f f'' - \frac{\beta}{2}(f')^2 + \frac{\alpha}{3} f^3)$. -/
theorem hasDerivAt_kdvMomentumFlux (β α : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (x : ℝ) :
    HasDerivAt
      (fun y ↦ -(β * f y * iteratedDeriv 2 f y - (β / 2) * deriv f y ^ 2 + (α / 3) * f y ^ 3))
      (f x * -(β * iteratedDeriv 3 f x + α * f x * deriv f x)) x := by
  have hd0 := hasDerivAt_self_of_contDiff hf (by norm_num) x
  have hd1 := hasDerivAt_deriv_of_contDiff hf (by norm_num) x
  have hd2 := hasDerivAt_iteratedDeriv_of_contDiff (k := 2) hf (by norm_num) x
  exact (((((hd0.const_mul β).mul hd2).sub ((hd1.pow 2).const_mul (β / 2))).add
    ((hd0.pow 3).const_mul (α / 3))).neg).congr_deriv (by ring)

private lemma hasDerivAt_kdvVelocity {n : WithTop ℕ∞} (β α : ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ n f) (hn : (4 : WithTop ℕ∞) ≤ n) (x : ℝ) :
    HasDerivAt (fun y ↦ -(β * iteratedDeriv 3 f y + α * f y * deriv f y))
      (-(β * iteratedDeriv 4 f x +
        ((α * deriv f x) * deriv f x + (α * f x) * iteratedDeriv 2 f x))) x :=
  (((hasDerivAt_iteratedDeriv_of_contDiff (k := 3) hf hn x).const_mul β).add
    (((hasDerivAt_self_of_contDiff hf (le_trans (by norm_num) hn) x).const_mul α).mul
      (hasDerivAt_deriv_of_contDiff hf (le_trans (by norm_num) hn) x))).neg

/-- **Local Hamiltonian conservation flux identity.** For any `C^4` profile `f : ℝ → ℝ`,
$\beta f' v' - \frac{\alpha}{2} f^2 v$ along $v = -(\beta f''' + \alpha f f')$ is the derivative of
$\beta f' v + \frac{1}{2}(\beta f'' + \frac{\alpha}{2} f^2)^2$. -/
theorem hasDerivAt_kdvHamiltonianFlux (β α : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (x : ℝ) :
    let v : ℝ → ℝ := fun y ↦ -(β * iteratedDeriv 3 f y + α * f y * deriv f y)
    HasDerivAt
      (fun y ↦ β * deriv f y * v y + (1 / 2) * (β * iteratedDeriv 2 f y + (α / 2) * f y ^ 2) ^ 2)
      (β * deriv f x * deriv v x - (α / 2) * f x ^ 2 * v x) x := by
  intro v
  have hd0 := hasDerivAt_self_of_contDiff hf (by norm_num) x
  have hd1 := hasDerivAt_deriv_of_contDiff hf (by norm_num) x
  have hd2 := hasDerivAt_iteratedDeriv_of_contDiff (k := 2) hf (by norm_num) x
  have hdv := hasDerivAt_kdvVelocity β α hf le_rfl x
  refine ((((hd1.const_mul β).mul hdv).add ((((hd2.const_mul β).add
    ((hd0.pow 2).const_mul (α / 2))).pow 2).const_mul (1 / 2)))).congr_deriv ?_
  rw [hdv.deriv]; simp only [v, Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat]; ring

/-- **Local Gardner $H^2$ conservation flux identity.** For any `C^5` spatial profile `f : ℝ → ℝ`,
the directional variation of the Gardner $H^2$ density along $v = -(\beta f''' + \alpha f f')$ is
the exact derivative of the explicit fifth-order polynomial jet flux $q_3$. -/
theorem hasDerivAt_kdvGardnerFlux (β α : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 5 f) (x : ℝ) :
    let v : ℝ → ℝ := fun y ↦ -(β * iteratedDeriv 3 f y + α * f y * deriv f y)
    HasDerivAt
      (fun y ↦
        β ^ 3 * (-iteratedDeriv 2 f y * iteratedDeriv 4 f y + (1 / 2) * iteratedDeriv 3 f y ^ 2) +
          β ^ 2 * α * ((5 / 3) * f y * deriv f y * iteratedDeriv 3 f y -
            (4 / 3) * f y * iteratedDeriv 2 f y ^ 2 -
            (5 / 6) * deriv f y ^ 2 * iteratedDeriv 2 f y) +
          β * α ^ 2 * (-(5 / 18) * f y ^ 3 * iteratedDeriv 2 f y +
            (5 / 4) * f y ^ 2 * deriv f y ^ 2) -
          (1 / 18) * α ^ 3 * f y ^ 5)
      (β ^ 2 * iteratedDeriv 2 f x * iteratedDeriv 2 v x -
        (5 / 6) * β * α * (v x * deriv f x ^ 2 + 2 * f x * deriv f x * deriv v x) +
        (5 / 18) * α ^ 2 * f x ^ 3 * v x) x := by
  intro v
  have hd0 := hasDerivAt_self_of_contDiff hf (by norm_num) x
  have hd1 := hasDerivAt_deriv_of_contDiff hf (by norm_num) x
  have hd2 := hasDerivAt_iteratedDeriv_of_contDiff (k := 2) hf (by norm_num) x
  have hd3 := hasDerivAt_iteratedDeriv_of_contDiff (k := 3) hf (by norm_num) x
  have hd4 := hasDerivAt_iteratedDeriv_of_contDiff (k := 4) hf (by norm_num) x
  have hdv_all := fun y ↦ hasDerivAt_kdvVelocity β α hf (by norm_num) y
  have hd2v : HasDerivAt (deriv v)
      (-(β * iteratedDeriv 5 f x +
        (((α * iteratedDeriv 2 f x) * deriv f x + (α * deriv f x) * iteratedDeriv 2 f x) +
          ((α * deriv f x) * iteratedDeriv 2 f x + (α * f x) * iteratedDeriv 3 f x)))) x := by
    rw [show deriv v = _ from funext fun y ↦ (hdv_all y).deriv]
    exact ((hd4.const_mul β).add
      ((((hd1.const_mul α).mul hd1).add ((hd0.const_mul α).mul hd2)))).neg
  have hA := (((hd2.neg.mul hd4).add ((hd3.pow 2).const_mul (1 / 2)))).const_mul (β ^ 3)
  have hB := (((((hd0.const_mul (5 / 3)).mul hd1).mul hd3).sub
    (((hd0.const_mul (4 / 3)).mul (hd2.pow 2)))).sub
      ((((hd1.pow 2).const_mul (5 / 6)).mul hd2))).const_mul (β ^ 2 * α)
  have hC := (((((hd0.pow 3).const_mul (-(5 / 18))).mul hd2).add
    ((((hd0.pow 2).const_mul (5 / 4)).mul (hd1.pow 2))))).const_mul (β * α ^ 2)
  refine (((hA.add hB).add hC).sub ((hd0.pow 5).const_mul ((1 / 18) * α ^ 3))).congr_deriv ?_
  rw [congr_fun (iteratedDeriv_succ (n := 1) (f := v)) x, iteratedDeriv_one, hd2v.deriv,
    (hdv_all x).deriv]
  simp only [v, Pi.mul_apply, Pi.neg_apply, Pi.pow_apply, Nat.cast_ofNat]
  ring

end PaperLib.PDE

/-! ### Schwartz-space variational orthogonality -/

namespace PaperLib.SchwartzMap

open _root_.SchwartzMap

private lemma integral_eq_zero_of_schwartz_flux {Q V : 𝓢(ℝ, ℝ)} {q w u : ℝ → ℝ}
    (hu : ∀ x, u x = w x) (hQ : ∀ x, Q x = q x) (hV : ∀ x, V x = w x)
    (hderiv : ∀ x : ℝ, HasDerivAt q (w x) x) : (∫ x : ℝ, u x) = 0 := by
  rw [funext hu]
  exact MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable hderiv
    (funext hV ▸ V.integrable) (funext hQ ▸ Q.integrable)

private lemma coe_kdvOp_eq (β α : ℝ) (f : 𝓢(ℝ, ℝ)) : ((kdvOp β α f : 𝓢(ℝ, ℝ)) : ℝ → ℝ) =
    fun y ↦ -(β * iteratedDeriv 3 f y + α * f y * deriv f y) := by
  ext y; rw [kdvOp_apply, iterate_lineDerivOp_one_apply, lineDerivOp_one_apply]

/-- **Schwartz mass variational orthogonality.** `∫ x, kdvOp β α f x = 0` on `𝓢(ℝ, ℝ)`. -/
theorem integral_kdvOp_eq_zero (β α : ℝ) (f : 𝓢(ℝ, ℝ)) : ∫ x : ℝ, kdvOp β α f x = 0 := by
  let m : 𝓢(ℝ, ℝ) →ₗ[ℝ] 𝓢(ℝ, ℝ) →L[ℝ] 𝓢(ℝ, ℝ) := pairing (ContinuousLinearMap.mul ℝ ℝ)
  let Q : 𝓢(ℝ, ℝ) := -(β • (∂_{(1 : ℝ)})^[2] f + (α / 2 : ℝ) • m f f)
  refine integral_eq_zero_of_schwartz_flux (Q := Q) (V := kdvOp β α f)
    (fun y ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_)
    (fun x ↦ PaperLib.PDE.hasDerivAt_kdvMassFlux β α ((f.smooth ⊤).of_le (by simp)) x)
  · rw [kdvOp_apply, iterate_lineDerivOp_one_apply, lineDerivOp_one_apply]
  · simp only [Q, m, neg_apply, add_apply, smul_apply, smul_eq_mul, pairing_apply_apply,
      ContinuousLinearMap.mul_apply', iterate_lineDerivOp_one_apply]; ring
  · rw [kdvOp_apply, iterate_lineDerivOp_one_apply, lineDerivOp_one_apply]

/-- **Schwartz momentum variational orthogonality.** `∫ x, f x * kdvOp β α f x = 0` on `𝓢(ℝ, ℝ)`. -/
theorem integral_mul_kdvOp_eq_zero (β α : ℝ) (f : 𝓢(ℝ, ℝ)) : ∫ x : ℝ, f x * kdvOp β α f x = 0 := by
  let m : 𝓢(ℝ, ℝ) →ₗ[ℝ] 𝓢(ℝ, ℝ) →L[ℝ] 𝓢(ℝ, ℝ) := pairing (ContinuousLinearMap.mul ℝ ℝ)
  let d1 : 𝓢(ℝ, ℝ) := ∂_{(1 : ℝ)} f; let d2 : 𝓢(ℝ, ℝ) := (∂_{(1 : ℝ)})^[2] f
  let Q : 𝓢(ℝ, ℝ) :=
    -(β • m f d2 - (β / 2 : ℝ) • m d1 d1 + (α / 3 : ℝ) • m f (m f f))
  refine integral_eq_zero_of_schwartz_flux (Q := Q) (V := m f (kdvOp β α f))
    (fun y ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_)
    (fun x ↦ PaperLib.PDE.hasDerivAt_kdvMomentumFlux β α ((f.smooth ⊤).of_le (by simp)) x)
  · simp only [kdvOp_apply, iterate_lineDerivOp_one_apply, lineDerivOp_one_apply]
  · simp only [Q, m, d1, d2, neg_apply, add_apply, sub_apply, smul_apply, smul_eq_mul,
      pairing_apply_apply, ContinuousLinearMap.mul_apply', iterate_lineDerivOp_one_apply,
      lineDerivOp_one_apply]; ring
  · simp only [m, pairing_apply_apply, ContinuousLinearMap.mul_apply', kdvOp_apply,
      iterate_lineDerivOp_one_apply, lineDerivOp_one_apply]

/-- **Schwartz Hamiltonian variational orthogonality.** The directional variation of the KdV
Hamiltonian along `kdvOp β α f` vanishes for every `f : 𝓢(ℝ, ℝ)`. -/
theorem hamiltonianVariation_kdvOp_eq_zero (β α : ℝ) (f : 𝓢(ℝ, ℝ)) :
    ∫ x : ℝ,
      (β * ∂_{(1 : ℝ)} f x * ∂_{(1 : ℝ)} (kdvOp β α f) x -
        (α / 2) * (f x) ^ 2 * kdvOp β α f x) = 0 := by
  let m : 𝓢(ℝ, ℝ) →ₗ[ℝ] 𝓢(ℝ, ℝ) →L[ℝ] 𝓢(ℝ, ℝ) := pairing (ContinuousLinearMap.mul ℝ ℝ)
  let v : 𝓢(ℝ, ℝ) := kdvOp β α f; let d1 : 𝓢(ℝ, ℝ) := ∂_{(1 : ℝ)} f
  let w : 𝓢(ℝ, ℝ) := β • (∂_{(1 : ℝ)})^[2] f + (α / 2 : ℝ) • m f f
  let Q : 𝓢(ℝ, ℝ) := β • m d1 v + (1 / 2 : ℝ) • m w w
  let V : 𝓢(ℝ, ℝ) := β • m d1 (∂_{(1 : ℝ)} v) - (α / 2 : ℝ) • m (m f f) v
  have hv : (v : ℝ → ℝ) = _ := coe_kdvOp_eq β α f
  refine integral_eq_zero_of_schwartz_flux (Q := Q) (V := V)
    (fun y ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_)
    (fun x ↦ PaperLib.PDE.hasDerivAt_kdvHamiltonianFlux β α ((f.smooth ⊤).of_le (by simp)) x)
  · simp only [v, lineDerivOp_one_apply, hv]
  · simp only [Q, m, d1, w, add_apply, smul_apply, smul_eq_mul, pairing_apply_apply,
      ContinuousLinearMap.mul_apply', iterate_lineDerivOp_one_apply, lineDerivOp_one_apply, hv]
    ring
  · simp only [V, m, d1, sub_apply, smul_apply, smul_eq_mul, pairing_apply_apply,
      ContinuousLinearMap.mul_apply', lineDerivOp_one_apply]
    rw [hv]; ring

/-- **Schwartz Gardner $H^2$ variational orthogonality.** The directional variation of the Gardner
$H^2$ invariant along `kdvOp β α f` vanishes for every `f : 𝓢(ℝ, ℝ)`. -/
theorem gardnerVariation_kdvOp_eq_zero (β α : ℝ) (f : 𝓢(ℝ, ℝ)) :
    ∫ x : ℝ,
      (β ^ 2 * (∂_{(1 : ℝ)})^[2] f x * (∂_{(1 : ℝ)})^[2] (kdvOp β α f) x -
        (5 / 6) * β * α *
          (kdvOp β α f x * (∂_{(1 : ℝ)} f x) ^ 2 +
            2 * f x * ∂_{(1 : ℝ)} f x * ∂_{(1 : ℝ)} (kdvOp β α f) x) +
        (5 / 18) * α ^ 2 * (f x) ^ 3 * kdvOp β α f x) = 0 := by
  let m : 𝓢(ℝ, ℝ) →ₗ[ℝ] 𝓢(ℝ, ℝ) →L[ℝ] 𝓢(ℝ, ℝ) := pairing (ContinuousLinearMap.mul ℝ ℝ)
  let v : 𝓢(ℝ, ℝ) := kdvOp β α f
  let d1 : 𝓢(ℝ, ℝ) := ∂_{(1 : ℝ)} f; let d2 : 𝓢(ℝ, ℝ) := (∂_{(1 : ℝ)})^[2] f
  let d3 : 𝓢(ℝ, ℝ) := (∂_{(1 : ℝ)})^[3] f; let d4 : 𝓢(ℝ, ℝ) := (∂_{(1 : ℝ)})^[4] f
  let f2 : 𝓢(ℝ, ℝ) := m f f; let f3 : 𝓢(ℝ, ℝ) := m f f2
  let Q : 𝓢(ℝ, ℝ) :=
    (β ^ 3) • (-m d2 d4 + (1 / 2 : ℝ) • m d3 d3) +
      (β ^ 2 * α) • ((5 / 3 : ℝ) • m (m f d1) d3 -
        (4 / 3 : ℝ) • m f (m d2 d2) - (5 / 6 : ℝ) • m (m d1 d1) d2) +
      (β * α ^ 2) • (-(5 / 18 : ℝ) • m f3 d2 + (5 / 4 : ℝ) • m f2 (m d1 d1)) -
      ((1 / 18 : ℝ) * α ^ 3) • m f2 f3
  let V : 𝓢(ℝ, ℝ) :=
    (β ^ 2) • m d2 ((∂_{(1 : ℝ)})^[2] v) -
      ((5 / 6 : ℝ) * β * α) • (m v (m d1 d1) +
        (2 : ℝ) • m (m f d1) (∂_{(1 : ℝ)} v)) +
      ((5 / 18 : ℝ) * α ^ 2) • m f3 v
  have hv : (v : ℝ → ℝ) = _ := coe_kdvOp_eq β α f
  refine integral_eq_zero_of_schwartz_flux (Q := Q) (V := V)
    (fun y ↦ ?_) (fun y ↦ ?_) (fun y ↦ ?_)
    (fun x ↦ PaperLib.PDE.hasDerivAt_kdvGardnerFlux β α ((f.smooth ⊤).of_le (by simp)) x)
  · simp only [v, iterate_lineDerivOp_one_apply, lineDerivOp_one_apply, hv]
  · simp only [Q, m, d1, d2, d3, d4, f2, f3, add_apply, sub_apply, neg_apply, smul_apply,
      smul_eq_mul, pairing_apply_apply, ContinuousLinearMap.mul_apply',
      iterate_lineDerivOp_one_apply, lineDerivOp_one_apply]; ring
  · simp only [V, m, d1, d2, f2, f3, add_apply, sub_apply, smul_apply, smul_eq_mul,
      pairing_apply_apply, ContinuousLinearMap.mul_apply', iterate_lineDerivOp_one_apply,
      lineDerivOp_one_apply]
    rw [hv]; ring

end PaperLib.SchwartzMap

/-! ### Time-invariance along smooth spatially periodic KdV flows -/

namespace PaperLib.PDE

private lemma contDiff_deriv_uncurry {n : ℕ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ (n + 1) (Function.uncurry u)) :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) := by
  have h1 : ContDiff ℝ ((n : WithTop ℕ∞) + 1)
      (fun q : (ℝ × ℝ) × ℝ ↦ Function.uncurry u (q.1.1, q.2)) :=
    (by exact_mod_cast hu : ContDiff ℝ ((n : WithTop ℕ∞) + 1) (Function.uncurry u)).comp
      ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  have h2 : ContDiff ℝ n (fun p : ℝ × ℝ ↦ fderiv ℝ (u p.1) p.2 1) :=
    (ContDiff.fderiv (f := fun (p : ℝ × ℝ) (y : ℝ) ↦ u p.1 y) h1 contDiff_snd le_rfl).clm_apply
      contDiff_const
  simpa only [fderiv_apply_one_eq_deriv] using h2

private lemma hasDerivAt_deriv_uncurry {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (t x : ℝ) :
    HasDerivAt (fun s ↦ deriv (u s) x) (deriv (fun y ↦ deriv (fun s ↦ u s y) t) x) t :=
  deriv_deriv_comm (g := Function.uncurry u) (hu.contDiffAt.of_le (by simp)) ▸
    hu.contDiffAt.differentiableAt_deriv_snd.hasDerivAt

private lemma hasDerivAt_iteratedDeriv_two_uncurry {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 3 (Function.uncurry u)) (t x : ℝ) :
    HasDerivAt (fun s ↦ iteratedDeriv 2 (u s) x)
      (iteratedDeriv 2 (fun y ↦ deriv (fun s ↦ u s y) t) x) t := by
  have hu1 : ContDiff ℝ 2 (Function.uncurry fun s y ↦ deriv (u s) y) :=
    contDiff_deriv_uncurry (n := 2) (by exact_mod_cast hu)
  have hd := hasDerivAt_deriv_uncurry hu1 t x
  have hcomm : (fun y ↦ deriv (fun s ↦ deriv (u s) y) t) =
      fun y ↦ deriv (fun r ↦ deriv (fun s ↦ u s r) t) y := funext fun _ ↦
    deriv_deriv_comm (g := Function.uncurry u)
      ((hu.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt.of_le (by simp))
  simp_rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
  rwa [hcomm] at hd

private lemma hasDerivAt_intervalIntegral_zero_of_periodic_flux
    {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 1 G) {Q var : ℝ → ℝ} {T t : ℝ}
    (hflux : ∀ x : ℝ, HasDerivAt Q (var x) x)
    (hpart : ∀ x : ℝ, HasDerivAt (fun s ↦ G (s, x)) (var x) t)
    (hper : Function.Periodic Q T) :
    HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..T, G (s, x)) 0 t := by
  obtain ⟨hint, hd⟩ := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ
    hG.contDiffOn (x₀ := t) (a := 0) (b := T) (subset_univ _)
  have hfeq : ∀ x : ℝ, fderiv ℝ G (t, x) (1, 0) = var x := fun x ↦ by
    have h1 : HasDerivAt (fun s ↦ G (s, x)) (fderiv ℝ G (t, x) (1, 0)) t :=
      ((hG.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt).comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
    exact h1.unique (hpart x)
  have hint_eq : (∫ x in (0 : ℝ)..T, fderiv ℝ G (t, x) (1, 0)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ (hfeq x).symm ▸ hflux x) hint]
    simpa using sub_eq_zero.mpr (hper 0)
  rwa [hint_eq] at hd

private lemma eq_of_forall_hasDerivAt_zero {Φ : ℝ → ℝ}
    (hΦ : ∀ t : ℝ, HasDerivAt Φ 0 t) (t₁ t₂ : ℝ) : Φ t₁ = Φ t₂ :=
  is_const_of_deriv_eq_zero (fun t ↦ (hΦ t).differentiableAt) (fun t ↦ (hΦ t).deriv) t₁ t₂

/-- **Time derivative of periodic KdV mass** along a jointly `C^1`, spatially `T`-periodic
classical KdV solution `u`. -/
theorem hasDerivAt_periodicKdVMass_eq_zero {T β α : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (hper : ∀ t : ℝ, Function.Periodic (u t) T)
    (hsol : IsKdVSolution β α u) (t : ℝ) :
    HasDerivAt (fun s ↦ periodicKdVMass T (u s)) 0 t := by
  obtain ⟨_, hsmooth, _⟩ := isKdVSolution_iff.mp hsol
  refine hasDerivAt_intervalIntegral_zero_of_periodic_flux hu
    (fun x ↦ hasDerivAt_kdvMassFlux β α (hsmooth t) x)
    (fun x ↦ hsol.hasDerivAt_timeSlice t x) fun x ↦ ?_
  simp only [(hper t) x, ((hper t).iteratedDeriv 2) x]

/-- **Global conservation of periodic KdV mass** along any jointly `C^1`, spatially `T`-periodic
classical KdV solution `u`. -/
theorem periodicKdVMass_eq {T β α : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (hper : ∀ t : ℝ, Function.Periodic (u t) T)
    (hsol : IsKdVSolution β α u) (t₁ t₂ : ℝ) :
    periodicKdVMass T (u t₁) = periodicKdVMass T (u t₂) :=
  eq_of_forall_hasDerivAt_zero (hasDerivAt_periodicKdVMass_eq_zero hu hper hsol) t₁ t₂

/-- **Time derivative of periodic KdV momentum** along a jointly `C^1`, spatially `T`-periodic
classical KdV solution `u`. -/
theorem hasDerivAt_periodicKdVMomentum_eq_zero {T β α : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (hper : ∀ t : ℝ, Function.Periodic (u t) T)
    (hsol : IsKdVSolution β α u) (t : ℝ) :
    HasDerivAt (fun s ↦ periodicKdVMomentum T (u s)) 0 t := by
  obtain ⟨_, hsmooth, _⟩ := isKdVSolution_iff.mp hsol
  have hsq : HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..T, (u s x) ^ 2) 0 t := by
    refine hasDerivAt_intervalIntegral_zero_of_periodic_flux (hu.pow 2)
      (var := fun x ↦ 2 * u t x * -(β * iteratedDeriv 3 (u t) x + α * u t x * deriv (u t) x))
      (fun x ↦ ((hasDerivAt_kdvMomentumFlux β α (hsmooth t) x).const_mul 2).congr_deriv (by ring))
      (fun x ↦ ((hsol.hasDerivAt_timeSlice t x).pow 2).congr_deriv (by simp [mul_assoc]))
      fun x ↦ ?_
    simp only [(hper t) x, (hper t).deriv x, ((hper t).iteratedDeriv 2) x]
  simpa only [periodicKdVMomentum_def, mul_zero] using hsq.const_mul (1 / 2)

/-- **Global conservation of periodic KdV momentum** along any jointly `C^1`, `T`-periodic
classical KdV solution `u`. -/
theorem periodicKdVMomentum_eq {T β α : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (hper : ∀ t : ℝ, Function.Periodic (u t) T)
    (hsol : IsKdVSolution β α u) (t₁ t₂ : ℝ) :
    periodicKdVMomentum T (u t₁) = periodicKdVMomentum T (u t₂) :=
  eq_of_forall_hasDerivAt_zero (hasDerivAt_periodicKdVMomentum_eq_zero hu hper hsol) t₁ t₂

/-- **Time derivative of periodic KdV Hamiltonian** along a jointly `C^4`, spatially `T`-periodic
classical KdV solution `u`. -/
theorem hasDerivAt_periodicKdVHamiltonian_eq_zero {T β α : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 4 (Function.uncurry u)) (hper : ∀ t : ℝ, Function.Periodic (u t) T)
    (hsol : IsKdVSolution β α u) (t : ℝ) :
    HasDerivAt (fun s ↦ periodicKdVHamiltonian T β α (u s)) 0 t := by
  let v : ℝ → ℝ := fun x ↦ -(β * iteratedDeriv 3 (u t) x + α * u t x * deriv (u t) x)
  have hv_eq : (fun y ↦ deriv (fun s ↦ u s y) t) = v :=
    funext fun y ↦ (hsol.hasDerivAt_timeSlice t y).deriv
  have hux_cont := contDiff_deriv_uncurry (n := 1) (hu.of_le (by norm_num))
  have hG : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦
      (β / 2) * (deriv (u p.1) p.2) ^ 2 - (α / 6) * (u p.1 p.2) ^ 3) :=
    (contDiff_const.mul (hux_cont.pow 2)).sub (contDiff_const.mul ((hu.of_le (by norm_num)).pow 3))
  refine hasDerivAt_intervalIntegral_zero_of_periodic_flux hG
    (fun x ↦ hasDerivAt_kdvHamiltonianFlux β α
      (f := u t) (hu.comp ((contDiff_const (c := t)).prodMk contDiff_id)) x)
    (fun x ↦ ?_) (fun x ↦ ?_)
  · have hdux : HasDerivAt (fun s ↦ deriv (u s) x) (deriv v x) t :=
      hv_eq ▸ hasDerivAt_deriv_uncurry (hu.of_le (by norm_num)) t x
    exact ((((hdux.pow 2).const_mul (β / 2)).sub
      (((hsol.hasDerivAt_timeSlice t x).pow 3).const_mul (α / 6)))).congr_deriv (by ring)
  · simp only [(hper t) x, (hper t).deriv x, ((hper t).iteratedDeriv 2) x,
      ((hper t).iteratedDeriv 3) x]

/-- **Global conservation of periodic KdV Hamiltonian** along any jointly `C^4`, `T`-periodic
classical KdV solution `u`. -/
theorem periodicKdVHamiltonian_eq {T β α : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 4 (Function.uncurry u)) (hper : ∀ t : ℝ, Function.Periodic (u t) T)
    (hsol : IsKdVSolution β α u) (t₁ t₂ : ℝ) :
    periodicKdVHamiltonian T β α (u t₁) = periodicKdVHamiltonian T β α (u t₂) :=
  eq_of_forall_hasDerivAt_zero (hasDerivAt_periodicKdVHamiltonian_eq_zero hu hper hsol) t₁ t₂

/-- **Time derivative of periodic Gardner $H^2$ invariant** along a jointly `C^5`, spatially
`T`-periodic classical KdV solution `u`. -/
theorem hasDerivAt_periodicKdVGardnerInvariant_eq_zero {T β α : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 5 (Function.uncurry u)) (hper : ∀ t : ℝ, Function.Periodic (u t) T)
    (hsol : IsKdVSolution β α u) (t : ℝ) :
    HasDerivAt (fun s ↦ periodicKdVGardnerInvariant T β α (u s)) 0 t := by
  let v : ℝ → ℝ := fun x ↦ -(β * iteratedDeriv 3 (u t) x + α * u t x * deriv (u t) x)
  have hv_eq : (fun y ↦ deriv (fun s ↦ u s y) t) = v :=
    funext fun y ↦ (hsol.hasDerivAt_timeSlice t y).deriv
  have hux_cont2 : ContDiff ℝ 2 (Function.uncurry fun s y ↦ deriv (u s) y) :=
    contDiff_deriv_uncurry (n := 2) (hu.of_le (by norm_num))
  have huxx_cont : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ iteratedDeriv 2 (u p.1) p.2) := by
    have h1 := contDiff_deriv_uncurry (n := 1) hux_cont2
    rwa [show (fun p : ℝ × ℝ ↦ deriv (fun y ↦ deriv (u p.1) y) p.2) =
      fun p : ℝ × ℝ ↦ iteratedDeriv 2 (u p.1) p.2 from
        funext fun p ↦ by rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]] at h1
  have hu1 : ContDiff ℝ 1 (Function.uncurry u) := hu.of_le (by norm_num)
  have hG : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (β ^ 2 / 2) * (iteratedDeriv 2 (u p.1) p.2) ^ 2 -
      (5 / 6) * β * α * u p.1 p.2 * (deriv (u p.1) p.2) ^ 2 + (5 / 72) * α ^ 2 * (u p.1 p.2) ^ 4) :=
    ((contDiff_const.mul (huxx_cont.pow 2)).sub ((contDiff_const.mul hu1).mul
      ((hux_cont2.of_le (by norm_num)).pow 2))).add (contDiff_const.mul (hu1.pow 4))
  refine hasDerivAt_intervalIntegral_zero_of_periodic_flux hG
    (fun x ↦ hasDerivAt_kdvGardnerFlux β α
      (f := u t) (hu.comp ((contDiff_const (c := t)).prodMk contDiff_id)) x)
    (fun x ↦ ?_) (fun x ↦ ?_)
  · have hdu : HasDerivAt (fun s ↦ u s x) (v x) t := hsol.hasDerivAt_timeSlice t x
    have hdux : HasDerivAt (fun s ↦ deriv (u s) x) (deriv v x) t :=
      hv_eq ▸ hasDerivAt_deriv_uncurry (hu.of_le (by norm_num)) t x
    have hduxx : HasDerivAt (fun s ↦ iteratedDeriv 2 (u s) x) (iteratedDeriv 2 v x) t :=
      hv_eq ▸ hasDerivAt_iteratedDeriv_two_uncurry (hu.of_le (by norm_num)) t x
    exact (((((hduxx.pow 2).const_mul (β ^ 2 / 2)).sub
      (((hdu.const_mul ((5 / 6) * β * α)).mul (hdux.pow 2)))).add
        ((hdu.pow 4).const_mul ((5 / 72) * α ^ 2)))).congr_deriv
      (by simp only [v, Pi.pow_apply, Nat.cast_ofNat]; ring)
  · simp only [(hper t) x, (hper t).deriv x, ((hper t).iteratedDeriv 2) x,
      ((hper t).iteratedDeriv 3) x, ((hper t).iteratedDeriv 4) x]

/-- **Global conservation of periodic Gardner $H^2$ invariant** along any jointly `C^5`,
`T`-periodic classical KdV solution `u`. -/
theorem periodicKdVGardnerInvariant_eq {T β α : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 5 (Function.uncurry u)) (hper : ∀ t : ℝ, Function.Periodic (u t) T)
    (hsol : IsKdVSolution β α u) (t₁ t₂ : ℝ) :
    periodicKdVGardnerInvariant T β α (u t₁) = periodicKdVGardnerInvariant T β α (u t₂) :=
  eq_of_forall_hasDerivAt_zero (hasDerivAt_periodicKdVGardnerInvariant_eq_zero hu hper hsol) t₁ t₂

/-! ### Exact nonlinear $\mathrm{sech}^2$ solitary wave and closed-form invariants -/

/-- The exact traveling $\mathrm{sech}^2$ solitary-wave profile
$\frac{12 \beta \kappa^2}{\alpha} \mathrm{sech}^2(\kappa(x - 4 \beta \kappa^2 t - x_0))$ of the
Korteweg–de Vries equation $\partial_t u + \beta \partial_x^3 u + \alpha u \partial_x u = 0$. -/
def kdvSoliton (β α κ x₀ t x : ℝ) : ℝ :=
  (12 * β * κ ^ 2 / α) * (Real.cosh (κ * (x - 4 * β * κ ^ 2 * t - x₀)))⁻¹ ^ 2

/-- Uncurried definitional formula for `PaperLib.PDE.kdvSoliton`. -/
lemma kdvSoliton_def (β α κ x₀ : ℝ) : kdvSoliton β α κ x₀ = fun t x ↦
    (12 * β * κ ^ 2 / α) * (Real.cosh (κ * (x - 4 * β * κ ^ 2 * t - x₀)))⁻¹ ^ 2 := by rfl

/-- Pointwise evaluation of `PaperLib.PDE.kdvSoliton`. -/
@[grind =] lemma kdvSoliton_apply (β α κ x₀ t x : ℝ) : kdvSoliton β α κ x₀ t x =
    (12 * β * κ ^ 2 / α) * (Real.cosh (κ * (x - 4 * β * κ ^ 2 * t - x₀)))⁻¹ ^ 2 := by rfl

/-- The traveling KdV soliton profile is jointly $C^\infty$ on $\mathbb{R} \times \mathbb{R}$. -/
theorem contDiff_kdvSoliton (β α κ x₀ : ℝ) :
    ContDiff ℝ ⊤ (Function.uncurry (kdvSoliton β α κ x₀)) := by
  have hθ : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ κ * (p.2 - 4 * β * κ ^ 2 * p.1 - x₀)) := by fun_prop
  exact contDiff_const.mul
    (((Real.contDiff_cosh.comp hθ).inv fun _ ↦ (Real.cosh_pos _).ne').pow 2)

private lemma hasDerivAt_inv_cosh_sq (z : ℝ) :
    HasDerivAt (fun y ↦ (Real.cosh y)⁻¹ ^ 2) (-2 * Real.tanh z * (Real.cosh z)⁻¹ ^ 2) z :=
  (((Real.hasDerivAt_inv_cosh z).pow 2)).congr_deriv (by ring)

private lemma hasDerivAt_kdvSoliton_x (β α κ x₀ t x : ℝ) :
    let θ := κ * (x - 4 * β * κ ^ 2 * t - x₀)
    HasDerivAt (kdvSoliton β α κ x₀ t)
      (-(2 * (12 * β * κ ^ 2 / α) * κ) * Real.tanh θ * (Real.cosh θ)⁻¹ ^ 2) x := by
  intro θ
  have hθ : HasDerivAt (fun y : ℝ ↦ κ * (y - 4 * β * κ ^ 2 * t - x₀)) κ x := by
    simpa using (((hasDerivAt_id x).sub_const (4 * β * κ ^ 2 * t)).sub_const x₀).const_mul κ
  have hd : HasDerivAt (fun y ↦ (12 * β * κ ^ 2 / α) *
      (Real.cosh (κ * (y - 4 * β * κ ^ 2 * t - x₀)))⁻¹ ^ 2)
      ((12 * β * κ ^ 2 / α) * ((-2 * Real.tanh θ * (Real.cosh θ)⁻¹ ^ 2) * κ)) x :=
    (((hasDerivAt_inv_cosh_sq θ).comp x hθ)).const_mul (12 * β * κ ^ 2 / α)
  exact hd.congr_deriv (by ring)

/-- For every nonzero nonlinearity coefficient `α ≠ 0`, `kdvSoliton β α κ x₀` is a global classical
solution of $\partial_t u + \beta \partial_x^3 u + \alpha u \partial_x u = 0$. -/
theorem isKdVSolution_kdvSoliton {β α κ x₀ : ℝ} (hα : α ≠ 0) :
    IsKdVSolution β α (kdvSoliton β α κ x₀) := by
  let A : ℝ := 12 * β * κ ^ 2 / α
  let φ (t x : ℝ) : ℝ := κ * (x - 4 * β * κ ^ 2 * t - x₀)
  have hsmooth : ∀ t : ℝ, ContDiff ℝ 3 (kdvSoliton β α κ x₀ t) := fun t ↦ by
    have hθ : ContDiff ℝ 3 (fun x : ℝ ↦ κ * (x - 4 * β * κ ^ 2 * t - x₀)) := by fun_prop
    exact contDiff_const.mul
      (((Real.contDiff_cosh.of_le le_top).comp hθ).inv (fun _ ↦ (Real.cosh_pos _).ne') |>.pow 2)
  have hφ_x (t x : ℝ) : HasDerivAt (φ t) κ x := by
    simpa [φ] using (((hasDerivAt_id x).sub_const (4 * β * κ ^ 2 * t)).sub_const x₀).const_mul κ
  have hφ_t (t x : ℝ) : HasDerivAt (fun s ↦ φ s x) (-4 * β * κ ^ 3) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ x - 4 * β * κ ^ 2 * s - x₀) (-(4 * β * κ ^ 2)) t := by
      simpa using
        ((hasDerivAt_const t x).sub ((hasDerivAt_id t).const_mul (4 * β * κ ^ 2))).sub_const x₀
    exact (h1.const_mul κ).congr_deriv (by ring)
  have hdt (t x : ℝ) : HasDerivAt (fun s ↦ kdvSoliton β α κ x₀ s x)
      (8 * A * β * κ ^ 3 * Real.tanh (φ t x) * (Real.cosh (φ t x))⁻¹ ^ 2) t := by
    have hd : HasDerivAt (fun s ↦ A * (Real.cosh (φ s x))⁻¹ ^ 2)
        (A * ((-2 * Real.tanh (φ t x) * (Real.cosh (φ t x))⁻¹ ^ 2) * (-4 * β * κ ^ 3))) t := by
      simpa only [Function.comp_def] using
        (((hasDerivAt_inv_cosh_sq (φ t x)).comp t (hφ_t t x))).const_mul A
    exact hd.congr_deriv (by ring)
  have hdx1 (t : ℝ) : deriv (kdvSoliton β α κ x₀ t) = fun x ↦
      -(2 * A * κ) * Real.tanh (φ t x) * (Real.cosh (φ t x))⁻¹ ^ 2 :=
    funext fun x ↦ (hasDerivAt_kdvSoliton_x β α κ x₀ t x).deriv
  have hdx2 (t x : ℝ) : HasDerivAt (deriv (kdvSoliton β α κ x₀ t))
      (A * κ ^ 2 * (4 * (Real.cosh (φ t x))⁻¹ ^ 2 - 6 * (Real.cosh (φ t x))⁻¹ ^ 4)) x := by
    have hT : HasDerivAt (fun y ↦ Real.tanh (φ t y)) ((1 / Real.cosh (φ t x) ^ 2) * κ) x := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_tanh (φ t x)).comp x (hφ_x t x)
    have hS2 : HasDerivAt (fun y ↦ (Real.cosh (φ t y))⁻¹ ^ 2)
        ((-2 * Real.tanh (φ t x) * (Real.cosh (φ t x))⁻¹ ^ 2) * κ) x := by
      simpa only [Function.comp_def] using (hasDerivAt_inv_cosh_sq (φ t x)).comp x (hφ_x t x)
    rw [hdx1 t]
    refine ((hT.const_mul (-(2 * A * κ))).mul hS2).congr_deriv ?_
    have hsq := Real.one_sub_tanh_sq (φ t x)
    rw [one_div, ← inv_pow] at hsq ⊢
    change -(2 * A * κ) * ((Real.cosh (φ t x))⁻¹ ^ 2 * κ) * (Real.cosh (φ t x))⁻¹ ^ 2 +
        -(2 * A * κ) * Real.tanh (φ t x) *
          ((-2 * Real.tanh (φ t x) * (Real.cosh (φ t x))⁻¹ ^ 2) * κ) = _
    linear_combination -4 * A * κ ^ 2 * (Real.cosh (φ t x))⁻¹ ^ 2 * hsq
  have hdx2_eq (t : ℝ) : iteratedDeriv 2 (kdvSoliton β α κ x₀ t) = fun x ↦
      A * κ ^ 2 * (4 * (Real.cosh (φ t x))⁻¹ ^ 2 - 6 * (Real.cosh (φ t x))⁻¹ ^ 4) := by
    ext x
    rw [congr_fun (iteratedDeriv_succ (n := 1)) x, iteratedDeriv_one, (hdx2 t x).deriv]
  have hdx3 (t x : ℝ) : HasDerivAt (iteratedDeriv 2 (kdvSoliton β α κ x₀ t))
      (A * κ ^ 3 * (-8 * Real.tanh (φ t x) * (Real.cosh (φ t x))⁻¹ ^ 2 +
        24 * Real.tanh (φ t x) * (Real.cosh (φ t x))⁻¹ ^ 4)) x := by
    have hS : HasDerivAt (fun y ↦ (Real.cosh (φ t y))⁻¹)
        ((-Real.tanh (φ t x) * (Real.cosh (φ t x))⁻¹) * κ) x := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_inv_cosh (φ t x)).comp x (hφ_x t x)
    rw [hdx2_eq t]
    exact (((((hS.pow 2).const_mul 4).sub ((hS.pow 4).const_mul 6))).const_mul
      (A * κ ^ 2)).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
  refine isKdVSolution_iff.mpr ⟨fun t x ↦ (hdt t x).differentiableAt, hsmooth, fun t x ↦ ?_⟩
  rw [(hdt t x).deriv, congr_fun (iteratedDeriv_succ (n := 2)) x, (hdx3 t x).deriv,
    hdx1 t, kdvSoliton_apply]
  have hαA : α * A = 12 * β * κ ^ 2 := mul_div_cancel₀ _ hα
  dsimp only [A, φ] at *
  linear_combination
    -2 * A * κ * Real.tanh (κ * (x - 4 * β * κ ^ 2 * t - x₀)) *
      (Real.cosh (κ * (x - 4 * β * κ ^ 2 * t - x₀)))⁻¹ ^ 4 * hαA

/-- **Strict spatial and temporal non-constancy of the KdV soliton.** For `β ≠ 0`, `α ≠ 0`, and
`κ ≠ 0`, `kdvSoliton β α κ x₀` solves `IsKdVSolution β α` and is non-constant in `x` and `t`. -/
theorem kdvSoliton_nonconstant {β α κ : ℝ} (hβ : β ≠ 0) (hα : α ≠ 0) (hκ : κ ≠ 0) (x₀ : ℝ) :
    IsKdVSolution β α (kdvSoliton β α κ x₀) ∧
      (∀ t : ℝ, ∃ x₁ x₂ : ℝ, kdvSoliton β α κ x₀ t x₁ ≠ kdvSoliton β α κ x₀ t x₂) ∧
      (∀ x : ℝ, ∃ t₁ t₂ : ℝ, kdvSoliton β α κ x₀ t₁ x ≠ kdvSoliton β α κ x₀ t₂ x) := by
  have hA := div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (12 : ℝ) ≠ 0) hβ)
    (pow_ne_zero 2 hκ)) hα
  have hcosh1 : (Real.cosh 1)⁻¹ ^ 2 ≠ 1 := by
    have hinv_lt : (Real.cosh 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_cosh.mpr one_ne_zero)
    have hinv_pos : 0 ≤ (Real.cosh 1)⁻¹ := inv_nonneg.mpr (Real.cosh_pos 1).le
    exact (by nlinarith : (Real.cosh 1)⁻¹ ^ 2 < 1).ne
  have hne {t₁ x₁ t₂ x₂ : ℝ} (h0 : κ * (x₁ - 4 * β * κ ^ 2 * t₁ - x₀) = 0)
      (h1 : κ * (x₂ - 4 * β * κ ^ 2 * t₂ - x₀) = 1) :
      kdvSoliton β α κ x₀ t₁ x₁ ≠ kdvSoliton β α κ x₀ t₂ x₂ := fun heq ↦ by
    simp only [kdvSoliton_apply, h0, h1, Real.cosh_zero, inv_one, one_pow, mul_one] at heq
    nth_rw 1 [← mul_one (12 * β * κ ^ 2 / α)] at heq
    exact hcosh1 ((mul_right_inj' hA).mp heq).symm
  refine ⟨isKdVSolution_kdvSoliton hα, fun t ↦ ?_, fun x ↦ ?_⟩
  · exact ⟨4 * β * κ ^ 2 * t + x₀, 4 * β * κ ^ 2 * t + x₀ + κ⁻¹,
      hne (by ring) (by field_simp; ring)⟩
  · have h4 := mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hβ) (pow_ne_zero 2 hκ)
    exact ⟨(x - x₀) / (4 * β * κ ^ 2), (x - x₀ - κ⁻¹) / (4 * β * κ ^ 2),
      hne (by rw [mul_div_cancel₀ _ h4]; ring) (by rw [mul_div_cancel₀ _ h4]; field_simp; ring)⟩

/-- **Non-vacuity witness for non-constant classical KdV solutions** whenever `β ≠ 0` and
`α ≠ 0`, witnessed by `kdvSoliton β α 1 0`. -/
theorem exists_nonconstant_isKdVSolution {β α : ℝ} (hβ : β ≠ 0) (hα : α ≠ 0) :
    ∃ u : ℝ → ℝ → ℝ, IsKdVSolution β α u ∧
      (∀ t : ℝ, ∃ x₁ x₂ : ℝ, u t x₁ ≠ u t x₂) ∧
      (∀ x : ℝ, ∃ t₁ t₂ : ℝ, u t₁ x ≠ u t₂ x) :=
  ⟨kdvSoliton β α 1 0, kdvSoliton_nonconstant hβ hα one_ne_zero 0⟩

/-- **Negative witness for `IsKdVSolution`.** The smooth affine function `(t, x) ↦ t + x` is not a
classical solution of the KdV equation $\partial_t u + \partial_x^3 u + 6 u \partial_x u = 0$. -/
theorem not_isKdVSolution_add : ¬ IsKdVSolution 1 6 (fun t x ↦ t + x) := fun h ↦ by
  have hpde := (isKdVSolution_iff.mp h).2.2 0 0
  have hdx1 : deriv (fun y : ℝ ↦ (0 : ℝ) + y) = fun _ ↦ 1 := funext fun _ ↦ by simp
  have hdx3 : iteratedDeriv 3 (fun y : ℝ ↦ (0 : ℝ) + y) 0 = 0 := by
    rw [iteratedDeriv_succ', hdx1, iteratedDeriv_succ']; simp
  rw [show deriv (fun s : ℝ ↦ s + (0 : ℝ)) 0 = 1 by simp, hdx3, hdx1] at hpde; norm_num at hpde

/-- **Negative separation witness for `PaperLib.PDE.IsKdVSolutionOn`.** For all `β, α : ℝ` and
every nonempty open time interval `Set.Ioo a b` (`a < b`), the smooth non-stationary, spatially
non-constant profile `(t, x) ↦ t + x` fails to satisfy `IsKdVSolutionOn β α _ (Set.Ioo a b)`. -/
theorem not_isKdVSolutionOn_add_Ioo (β α : ℝ) {a b : ℝ} (hab : a < b) :
    ¬ IsKdVSolutionOn β α (fun t x ↦ t + x) (Set.Ioo a b) := fun h ↦ by
  set t₀ : ℝ := (a + b) / 2 with ht₀_def
  have ht₀ : t₀ ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hpde := (isKdVSolutionOn_iff.mp h).2.2 t₀ ht₀ (-t₀)
  have hdx1 : deriv (fun y : ℝ ↦ t₀ + y) = fun _ ↦ 1 := funext fun _ ↦ by simp
  have hdx3 : iteratedDeriv 3 (fun y : ℝ ↦ t₀ + y) (-t₀) = 0 := by
    rw [iteratedDeriv_succ', hdx1, iteratedDeriv_succ']; simp
  have hdt : deriv (fun s : ℝ ↦ s + -t₀) t₀ = 1 := by simp
  rw [hdt, hdx3, hdx1] at hpde
  norm_num at hpde

/-- **Non-tautology witness for `IsKdVSolution`.** For all `β α : ℝ`, there exists a jointly
$C^\infty$ function on $\mathbb{R} \times \mathbb{R}$ not satisfying `IsKdVSolution β α`. -/
theorem exists_contDiff_not_isKdVSolution (β α : ℝ) :
    ∃ u : ℝ → ℝ → ℝ, ContDiff ℝ ⊤ (Function.uncurry u) ∧ ¬ IsKdVSolution β α u := by
  refine ⟨fun t _ ↦ t, contDiff_fst, fun h ↦ ?_⟩
  have hpde := (isKdVSolution_iff.mp h).2.2 0 0
  have hdx3 : iteratedDeriv 3 (fun _ : ℝ ↦ (0 : ℝ)) 0 = 0 := by rw [iteratedDeriv_succ']; simp
  have hdt : deriv (fun s : ℝ ↦ s) 0 = 1 := (hasDerivAt_id (0 : ℝ)).deriv
  rw [hdt, hdx3, deriv_const] at hpde; norm_num at hpde

/-! #### Closed-form improper integrals of hyperbolic secant powers and soliton invariants -/

private lemma integrable_inv_cosh_pow (n : ℕ) (hn : 2 ≤ n) :
    Integrable (fun z : ℝ ↦ (Real.cosh z)⁻¹ ^ n) := by
  refine TauCeti.integrable_one_div_cosh_sq.mono'
    ((Real.continuous_cosh.inv₀ fun _ ↦ (Real.cosh_pos _).ne').pow n).aestronglyMeasurable
    (.of_forall fun z ↦ ?_)
  have h0 : 0 ≤ (Real.cosh z)⁻¹ := inv_nonneg.mpr (Real.cosh_pos z).le
  have h1 : (Real.cosh z)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh z)
  rw [Real.norm_of_nonneg (pow_nonneg h0 n), one_div, ← inv_pow]
  exact pow_le_pow_of_le_one h0 h1 hn

/-- The improper integral $\int_{\mathbb{R}} \mathrm{sech}^2(z)\,dz$ equals $2$. -/
theorem integral_inv_cosh_sq : (∫ z : ℝ, (Real.cosh z)⁻¹ ^ 2) = 2 := by
  simpa only [one_div, inv_pow] using TauCeti.integral_one_div_cosh_sq

/-- The improper integral $\int_{\mathbb{R}} \mathrm{sech}^4(z)\,dz$ equals $4 / 3$. -/
theorem integral_inv_cosh_pow_four : (∫ z : ℝ, (Real.cosh z)⁻¹ ^ 4) = 4 / 3 := by
  let P : ℝ → ℝ := fun u ↦ u - u ^ 3 / 3
  have hP : Continuous P := by fun_prop
  have hderiv : ∀ z : ℝ, HasDerivAt (fun y ↦ P (Real.tanh y)) ((Real.cosh z)⁻¹ ^ 4) z := fun z ↦ by
    have ht := Real.hasDerivAt_tanh z
    refine (ht.sub ((ht.pow 3).div_const 3)).congr_deriv ?_
    have hsq := Real.one_sub_tanh_sq z
    rw [one_div, ← inv_pow] at hsq ⊢
    simp only [Nat.cast_ofNat]
    linear_combination (Real.cosh z)⁻¹ ^ 2 * hsq
  rw [integral_of_hasDerivAt_of_tendsto hderiv (integrable_inv_cosh_pow 4 (by norm_num))
    ((hP.tendsto (-1)).comp Real.tendsto_tanh_atBot)
    ((hP.tendsto 1).comp Real.tendsto_tanh_atTop)]
  dsimp only [P]; norm_num

/-- The improper integral $\int_{\mathbb{R}} \mathrm{sech}^6(z)\,dz$ equals $16 / 15$. -/
theorem integral_inv_cosh_pow_six : (∫ z : ℝ, (Real.cosh z)⁻¹ ^ 6) = 16 / 15 := by
  let P : ℝ → ℝ := fun u ↦ u - (2 / 3) * u ^ 3 + (1 / 5) * u ^ 5
  have hP : Continuous P := by fun_prop
  have hderiv : ∀ z : ℝ, HasDerivAt (fun y ↦ P (Real.tanh y)) ((Real.cosh z)⁻¹ ^ 6) z := fun z ↦ by
    have ht := Real.hasDerivAt_tanh z
    refine ((ht.sub ((ht.pow 3).const_mul (2 / 3))).add
      ((ht.pow 5).const_mul (1 / 5))).congr_deriv ?_
    have hsq := Real.one_sub_tanh_sq z
    rw [one_div, ← inv_pow] at hsq ⊢
    simp only [Nat.cast_ofNat]
    linear_combination ((1 - Real.tanh z ^ 2) + (Real.cosh z)⁻¹ ^ 2) * (Real.cosh z)⁻¹ ^ 2 * hsq
  rw [integral_of_hasDerivAt_of_tendsto hderiv (integrable_inv_cosh_pow 6 (by norm_num))
    ((hP.tendsto (-1)).comp Real.tendsto_tanh_atBot)
    ((hP.tendsto 1).comp Real.tendsto_tanh_atTop)]
  dsimp only [P]; norm_num

private lemma integrable_and_integral_comp_affine {g : ℝ → ℝ} (hg : Integrable g)
    {κ : ℝ} (hκ : 0 < κ) (c : ℝ) : Integrable (fun x ↦ g (κ * (x - c))) ∧
      (∫ x : ℝ, g (κ * (x - c))) = κ⁻¹ * ∫ z : ℝ, g z := by
  refine ⟨(hg.comp_mul_left' hκ.ne').comp_sub_right c, ?_⟩
  calc (∫ x : ℝ, g (κ * (x - c))) = ∫ y : ℝ, g (κ * y) :=
        integral_sub_right_eq_self (fun y ↦ g (κ * y)) c
    _ = κ⁻¹ * ∫ z : ℝ, g z := by
        rw [Measure.integral_comp_mul_left g κ, abs_of_pos (inv_pos.mpr hκ), smul_eq_mul]

/-- **Exact mass of the KdV soliton.** For `α ≠ 0` and `0 < κ`, the spatial integral of
`kdvSoliton β α κ x₀ t` over `ℝ` equals `24 * β * κ / α`, independent of `t` and `x₀`. -/
theorem integral_kdvSoliton {α κ : ℝ} (hα : α ≠ 0) (hκ : 0 < κ) (β x₀ t : ℝ) :
    (∫ x : ℝ, kdvSoliton β α κ x₀ t x) = 24 * β * κ / α := by
  set c := 4 * β * κ ^ 2 * t + x₀
  simp_rw [kdvSoliton_apply, show ∀ x : ℝ, κ * (x - 4 * β * κ ^ 2 * t - x₀) = κ * (x - c) from
    fun x ↦ by dsimp only [c]; ring]
  rw [integral_const_mul,
    (integrable_and_integral_comp_affine (integrable_inv_cosh_pow 2 le_rfl) hκ c).2,
    integral_inv_cosh_sq]
  have hκ0 : κ ≠ 0 := hκ.ne'; field_simp [hα, hκ0]; ring

/-- **Exact $L^2$ norm squared of the KdV soliton.** For `α ≠ 0` and `0 < κ`, the spatial integral
of `(kdvSoliton β α κ x₀ t x) ^ 2` over `ℝ` equals `192 * β ^ 2 * κ ^ 3 / α ^ 2`. -/
theorem integral_kdvSoliton_sq {α κ : ℝ} (hα : α ≠ 0) (hκ : 0 < κ) (β x₀ t : ℝ) :
    (∫ x : ℝ, (kdvSoliton β α κ x₀ t x) ^ 2) = 192 * β ^ 2 * κ ^ 3 / α ^ 2 := by
  set c := 4 * β * κ ^ 2 * t + x₀
  have hrew : ∀ x : ℝ, (kdvSoliton β α κ x₀ t x) ^ 2 =
      (12 * β * κ ^ 2 / α) ^ 2 * (Real.cosh (κ * (x - c)))⁻¹ ^ 4 := fun x ↦ by
    rw [kdvSoliton_apply, show κ * (x - 4 * β * κ ^ 2 * t - x₀) = κ * (x - c) by dsimp [c]; ring]
    ring
  simp_rw [hrew]
  rw [integral_const_mul,
    (integrable_and_integral_comp_affine (integrable_inv_cosh_pow 4 (by norm_num)) hκ c).2,
    integral_inv_cosh_pow_four]
  have hκ0 : κ ≠ 0 := hκ.ne'; field_simp [hα, hκ0]; ring

/-- **Exact Hamiltonian energy of the KdV soliton.** For `α ≠ 0` and `0 < κ`, the KdV Hamiltonian
of `kdvSoliton β α κ x₀ t` over `ℝ` equals `-(1152 * β ^ 3 * κ ^ 5) / (5 * α ^ 2)`. -/
theorem integral_kdvSoliton_hamiltonian {α κ : ℝ} (hα : α ≠ 0) (hκ : 0 < κ) (β x₀ t : ℝ) :
    (∫ x : ℝ, ((β / 2) * (deriv (kdvSoliton β α κ x₀ t) x) ^ 2 -
        (α / 6) * (kdvSoliton β α κ x₀ t x) ^ 3)) =
      -(1152 * β ^ 3 * κ ^ 5) / (5 * α ^ 2) := by
  let A : ℝ := 12 * β * κ ^ 2 / α
  set c := 4 * β * κ ^ 2 * t + x₀
  have hrew : ∀ x : ℝ,
      (β / 2) * (deriv (kdvSoliton β α κ x₀ t) x) ^ 2 -
          (α / 6) * (kdvSoliton β α κ x₀ t x) ^ 3 =
        (2 * β * A ^ 2 * κ ^ 2) * (Real.cosh (κ * (x - c)))⁻¹ ^ 4 -
          (2 * β * A ^ 2 * κ ^ 2 + (α / 6) * A ^ 3) * (Real.cosh (κ * (x - c)))⁻¹ ^ 6 := by
    intro x; set θ := κ * (x - 4 * β * κ ^ 2 * t - x₀)
    have htsq : Real.tanh θ ^ 2 = 1 - (Real.cosh θ)⁻¹ ^ 2 := by
      have hsq := Real.one_sub_tanh_sq θ
      rw [one_div, ← inv_pow] at hsq
      linarith
    rw [(hasDerivAt_kdvSoliton_x β α κ x₀ t x).deriv, kdvSoliton_apply]
    change (β / 2) * (-(2 * A * κ) * Real.tanh θ * (Real.cosh θ)⁻¹ ^ 2) ^ 2 -
        (α / 6) * (A * (Real.cosh θ)⁻¹ ^ 2) ^ 3 = _
    rw [← (show θ = κ * (x - c) by dsimp only [θ, c]; ring)]
    linear_combination 2 * β * A ^ 2 * κ ^ 2 * (Real.cosh θ)⁻¹ ^ 4 * htsq
  obtain ⟨hint4, hval4⟩ := integrable_and_integral_comp_affine
    (integrable_inv_cosh_pow 4 (by norm_num)) hκ c
  obtain ⟨hint6, hval6⟩ := integrable_and_integral_comp_affine
    (integrable_inv_cosh_pow 6 (by norm_num)) hκ c
  simp_rw [hrew]; dsimp only [A]
  rw [integral_sub (hint4.const_mul _) (hint6.const_mul _), integral_const_mul,
    integral_const_mul, hval4, hval6, integral_inv_cosh_pow_four, integral_inv_cosh_pow_six]
  have hκ0 : κ ≠ 0 := hκ.ne'; field_simp [hα, hκ0]; ring

end PaperLib.PDE

end
