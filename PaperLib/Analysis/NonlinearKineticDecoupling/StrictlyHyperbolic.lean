module

public import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovConservation
public import Mathlib.Analysis.BoundedVariation

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Strictly Hyperbolic Conservation Systems, Lax Entropies, and Distributional Total Variation

One-dimensional strictly hyperbolic systems $\partial_t u + \partial_x F(u) = 0$ on open domains
$\Omega \subseteq \mathbb{R}^n$, Lax genuine nonlinearity and linear degeneracy, convex
entropy--entropy flux pairs, distributional total variation $\mathrm{TV}(v)$ with exact
difference-quotient duality
$\mathrm{TV}(v) = \sup_{h > 0} h^{-1} \lVert \tau_h v - v \rVert_{L^1(\mathbb{R})}$, weak and
Lax entropy $\mathrm{BV}$ solutions, characteristic shear helpers, and $2 \times 2$
Burgers--advection positive/negative witnesses.

## Main declarations

- **Strict hyperbolicity, Lax dichotomy & entropies**: `IsStrictlyHyperbolicOn`,
  `charNonlinearityFactor`, `IsLaxGenuinelyNonlinearOn`, `IsLinearlyDegenerateOn`,
  `HasLaxDichotomyOn`, `IsSystemEntropyPairOn`, `IsLaxConvexEntropyPairOn`.
- **Distributional $\mathrm{TV}$ & difference-quotient duality**: `IsAdmissibleTVTest`,
  `distributionalTV`, `distributionalTV_spatialShift`, `ae_norm_le_of_distributionalTV_le`,
  `eLpNorm_spatialShift_sub_le_of_distributionalTV_le`, `distributionalTV_eq_sSup`,
  `distributionalTV_eq_iSup`.
- **Weak/entropy BV solutions & witnesses**: `IsWeakConservationSolutionOn`,
  `SatisfiesLaxEntropyIneqOn`, `IsLaxEntropyBVSolutionOn`, `IsIntegrableStatePerturbation`,
  `characteristicShear`, `burgersAdvectionFlux`, `isStrictlyHyperbolicOn_burgersAdvection`,
  `hasLaxDichotomyOn_burgersAdvection`, `exists_isLaxEntropyBVSolutionOn`.
-/

@[expose] public section

open scoped RealInnerProductSpace ENNReal ContDiff Convolution

namespace MeasureTheory

/-! ### Section 1: Strictly Hyperbolic Conservation Systems, Lax Dichotomy, and Entropy Pairs -/

section StrictlyHyperbolicDefs
/-- Strict hyperbolicity of $\partial_t u + \partial_x F(u) = 0$ on an open domain
$\Omega \subseteq \mathbb{R}^n$: $F \in C^3(\Omega; \mathbb{R}^n)$, characteristic speeds
$\lambda_i$ and dual eigenframes $r_i, l_i$ are $C^2$ on $\Omega$ with
$\lambda_1(u) < \dots < \lambda_n(u)$, $DF(u) r_i(u) = \lambda_i(u) r_i(u)$,
$l_i(u)^\top DF(u) = \lambda_i(u) l_i(u)^\top$, $\lVert r_i(u) \rVert = 1$, and
$\langle l_i(u), r_j(u) \rangle = \delta_{ij}$ for all $u \in \Omega$. -/
def IsStrictlyHyperbolicOn {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (eigval : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (rightEigvec leftEigvec : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Prop :=
  IsOpen Ω ∧ ContDiffOn ℝ 3 F Ω ∧
    (∀ i : Fin n, ContDiffOn ℝ 2 (eigval i) Ω) ∧
    (∀ i : Fin n, ContDiffOn ℝ 2 (rightEigvec i) Ω) ∧
    (∀ i : Fin n, ContDiffOn ℝ 2 (leftEigvec i) Ω) ∧
    (∀ u ∈ Ω, StrictMono fun i : Fin n ↦ eigval i u) ∧
    (∀ u ∈ Ω, ∀ i : Fin n, fderiv ℝ F u (rightEigvec i u) = eigval i u • rightEigvec i u) ∧
    (∀ u ∈ Ω, ∀ (i : Fin n) (w : EuclideanSpace ℝ (Fin n)),
      inner ℝ (leftEigvec i u) (fderiv ℝ F u w) = eigval i u * inner ℝ (leftEigvec i u) w) ∧
    (∀ u ∈ Ω, ∀ i : Fin n, ‖rightEigvec i u‖ = 1) ∧
    ∀ u ∈ Ω, ∀ i j : Fin n,
      inner ℝ (leftEigvec i u) (rightEigvec j u) = if i = j then 1 else 0

section StrictlyHyperbolicAPI
variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {eigval : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
  {rightEigvec leftEigvec : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
/-- Definitional characterization of `IsStrictlyHyperbolicOn`. -/
@[grind =] lemma isStrictlyHyperbolicOn_iff :
    IsStrictlyHyperbolicOn Ω F eigval rightEigvec leftEigvec ↔
      IsOpen Ω ∧ ContDiffOn ℝ 3 F Ω ∧
        (∀ i : Fin n, ContDiffOn ℝ 2 (eigval i) Ω) ∧
        (∀ i : Fin n, ContDiffOn ℝ 2 (rightEigvec i) Ω) ∧
        (∀ i : Fin n, ContDiffOn ℝ 2 (leftEigvec i) Ω) ∧
        (∀ u ∈ Ω, StrictMono fun i : Fin n ↦ eigval i u) ∧
        (∀ u ∈ Ω, ∀ i : Fin n, fderiv ℝ F u (rightEigvec i u) = eigval i u • rightEigvec i u) ∧
        (∀ u ∈ Ω, ∀ (i : Fin n) (w : EuclideanSpace ℝ (Fin n)),
          inner ℝ (leftEigvec i u) (fderiv ℝ F u w) = eigval i u * inner ℝ (leftEigvec i u) w) ∧
        (∀ u ∈ Ω, ∀ i : Fin n, ‖rightEigvec i u‖ = 1) ∧
        ∀ u ∈ Ω, ∀ i j : Fin n,
          inner ℝ (leftEigvec i u) (rightEigvec j u) = if i = j then 1 else 0 := Iff.rfl
section Proj
variable (h : IsStrictlyHyperbolicOn Ω F eigval rightEigvec leftEigvec)
include h
/-- The state domain $\Omega$ of a strictly hyperbolic system is open. -/
lemma IsStrictlyHyperbolicOn.isOpen : IsOpen Ω := h.1
/-- The flux $F$ of a strictly hyperbolic system is $C^3$ on $\Omega$. -/
lemma IsStrictlyHyperbolicOn.contDiffOn_flux : ContDiffOn ℝ 3 F Ω := h.2.1
/-- Each characteristic speed $\lambda_i$ is $C^2$ on $\Omega$. -/
lemma IsStrictlyHyperbolicOn.contDiffOn_eigval (i : Fin n) : ContDiffOn ℝ 2 (eigval i) Ω :=
  h.2.2.1 i
/-- Each right eigenvector field $r_i$ is $C^2$ on $\Omega$. -/
lemma IsStrictlyHyperbolicOn.contDiffOn_rightEigvec (i : Fin n) :
    ContDiffOn ℝ 2 (rightEigvec i) Ω := h.2.2.2.1 i
/-- Each left eigenvector field $l_i$ is $C^2$ on $\Omega$. -/
lemma IsStrictlyHyperbolicOn.contDiffOn_leftEigvec (i : Fin n) :
    ContDiffOn ℝ 2 (leftEigvec i) Ω := h.2.2.2.2.1 i
/-- Characteristic speeds are strictly ordered at every $u \in \Omega$. -/
lemma IsStrictlyHyperbolicOn.strictMono_eigval {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ Ω) :
    StrictMono fun i : Fin n ↦ eigval i u := h.2.2.2.2.2.1 u hu
/-- Right eigenvector equation $DF(u) r_i(u) = \lambda_i(u) r_i(u)$ on $\Omega$. -/
lemma IsStrictlyHyperbolicOn.fderiv_flux_rightEigvec {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ Ω)
    (i : Fin n) : fderiv ℝ F u (rightEigvec i u) = eigval i u • rightEigvec i u :=
  h.2.2.2.2.2.2.1 u hu i
/-- Left eigenvector identity for $DF(u)$ on $\Omega$. -/
lemma IsStrictlyHyperbolicOn.inner_leftEigvec_fderiv_flux {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ Ω) (i : Fin n) (w : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (leftEigvec i u) (fderiv ℝ F u w) = eigval i u * inner ℝ (leftEigvec i u) w :=
  h.2.2.2.2.2.2.2.1 u hu i w
/-- Each right eigenvector $r_i(u)$ has unit norm on $\Omega$. -/
lemma IsStrictlyHyperbolicOn.norm_rightEigvec {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ Ω)
    (i : Fin n) : ‖rightEigvec i u‖ = 1 := h.2.2.2.2.2.2.2.2.1 u hu i
/-- Biorthogonality $\langle l_i(u), r_j(u) \rangle = \delta_{ij}$ on $\Omega$. -/
lemma IsStrictlyHyperbolicOn.inner_leftEigvec_rightEigvec {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ Ω) (i j : Fin n) :
    inner ℝ (leftEigvec i u) (rightEigvec j u) = if i = j then 1 else 0 :=
  h.2.2.2.2.2.2.2.2.2 u hu i j
/-- Right eigenvectors of a strictly hyperbolic system are nowhere zero on $\Omega$. -/
lemma IsStrictlyHyperbolicOn.rightEigvec_ne_zero {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ Ω)
    (i : Fin n) : rightEigvec i u ≠ 0 := fun h0 ↦ by
  have hnorm := h.norm_rightEigvec hu i; simp [h0] at hnorm
/-- Left eigenvectors of a strictly hyperbolic system are nowhere zero on $\Omega$. -/
lemma IsStrictlyHyperbolicOn.leftEigvec_ne_zero {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ Ω)
    (i : Fin n) : leftEigvec i u ≠ 0 := fun h0 ↦ by
  have hdual := h.inner_leftEigvec_rightEigvec hu i i; simp [h0] at hdual
end Proj
end StrictlyHyperbolicAPI

section LaxDichotomyDefs
variable {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
  (eigval : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
  (rightEigvec : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
/-- Directional derivative $\nabla \lambda_i(u) \cdot r_i(u) = D\lambda_i(u)(r_i(u))$. -/
noncomputable def charNonlinearityFactor (i : Fin n) (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ (eigval i) u (rightEigvec i u)
/-- Function-level definitional unfolding of `charNonlinearityFactor`. -/
lemma charNonlinearityFactor_def :
    charNonlinearityFactor eigval rightEigvec =
      fun i u ↦ fderiv ℝ (eigval i) u (rightEigvec i u) := rfl
/-- Pointwise evaluation formula for `charNonlinearityFactor`. -/
@[simp, grind =] lemma charNonlinearityFactor_apply (i : Fin n) (u : EuclideanSpace ℝ (Fin n)) :
    charNonlinearityFactor eigval rightEigvec i u = fderiv ℝ (eigval i) u (rightEigvec i u) := rfl

/-- Lax genuine nonlinearity on $\Omega$: $\nabla \lambda_i(u) \cdot r_i(u) \neq 0$. -/
def IsLaxGenuinelyNonlinearOn (i : Fin n) : Prop :=
  ∀ u ∈ Ω, charNonlinearityFactor eigval rightEigvec i u ≠ 0

/-- Linear degeneracy of family $i$ on $\Omega$: $\nabla \lambda_i(u) \cdot r_i(u) = 0$. -/
def IsLinearlyDegenerateOn (i : Fin n) : Prop :=
  ∀ u ∈ Ω, charNonlinearityFactor eigval rightEigvec i u = 0

/-- Lax dichotomy on $\Omega$: every family is genuinely nonlinear or linearly degenerate. -/
def HasLaxDichotomyOn : Prop :=
  ∀ i : Fin n, IsLaxGenuinelyNonlinearOn Ω eigval rightEigvec i ∨
    IsLinearlyDegenerateOn Ω eigval rightEigvec i
end LaxDichotomyDefs

section LaxDichotomyAPI
variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {eigval : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
  {rightEigvec : Fin n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {i : Fin n}
/-- Definitional characterization of `IsLaxGenuinelyNonlinearOn`. -/
@[grind =] lemma isLaxGenuinelyNonlinearOn_iff :
    IsLaxGenuinelyNonlinearOn Ω eigval rightEigvec i ↔
      ∀ u ∈ Ω, charNonlinearityFactor eigval rightEigvec i u ≠ 0 := Iff.rfl
/-- Definitional characterization of `IsLinearlyDegenerateOn`. -/
@[grind =] lemma isLinearlyDegenerateOn_iff :
    IsLinearlyDegenerateOn Ω eigval rightEigvec i ↔
      ∀ u ∈ Ω, charNonlinearityFactor eigval rightEigvec i u = 0 := Iff.rfl
/-- Definitional characterization of `HasLaxDichotomyOn`. -/
@[grind =] lemma hasLaxDichotomyOn_iff :
    HasLaxDichotomyOn Ω eigval rightEigvec ↔
      ∀ i : Fin n, IsLaxGenuinelyNonlinearOn Ω eigval rightEigvec i ∨
        IsLinearlyDegenerateOn Ω eigval rightEigvec i := Iff.rfl
end LaxDichotomyAPI

/-- First-order entropy--entropy flux compatibility $Dq(u) = D\eta(u) \circ DF(u)$ on $\Omega$. -/
def IsSystemEntropyPairOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Set E) (F : E → E) (η q : E → ℝ) : Prop :=
  ∀ u ∈ Ω, DifferentiableAt ℝ F u ∧ DifferentiableAt ℝ η u ∧ DifferentiableAt ℝ q u ∧
    ∀ v : E, fderiv ℝ q u v = fderiv ℝ η u (fderiv ℝ F u v)

/-- Convex $C^2$ Lax entropy--entropy flux pair $(\eta, q)$ on an open domain $\Omega \subseteq E$:
$\eta, q \in C^2(\Omega; \mathbb{R})$, $Dq = D\eta \circ DF$, and $D^2 \eta \ge 0$ on $\Omega$. -/
def IsLaxConvexEntropyPairOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Set E) (F : E → E) (η q : E → ℝ) : Prop :=
  IsOpen Ω ∧ ContDiffOn ℝ 2 η Ω ∧ ContDiffOn ℝ 2 q Ω ∧ IsSystemEntropyPairOn Ω F η q ∧
    ∀ u ∈ Ω, ∀ v : E, 0 ≤ fderiv ℝ (fderiv ℝ η) u v v

section EntropyPairAPI
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Ω : Set E} {F : E → E} {η q : E → ℝ}
/-- Definitional characterization of `IsSystemEntropyPairOn`. -/
@[grind =] lemma isSystemEntropyPairOn_iff :
    IsSystemEntropyPairOn Ω F η q ↔
      ∀ u ∈ Ω, DifferentiableAt ℝ F u ∧ DifferentiableAt ℝ η u ∧ DifferentiableAt ℝ q u ∧
        ∀ v : E, fderiv ℝ q u v = fderiv ℝ η u (fderiv ℝ F u v) := Iff.rfl
section SysProj
variable (h : IsSystemEntropyPairOn Ω F η q)
include h
/-- The flux $F$ of a system entropy pair is differentiable at every $u \in \Omega$. -/
lemma IsSystemEntropyPairOn.differentiableAt_flux {u : E} (hu : u ∈ Ω) :
    DifferentiableAt ℝ F u := (h u hu).1
/-- The entropy $\eta$ of a system entropy pair is differentiable at every $u \in \Omega$. -/
lemma IsSystemEntropyPairOn.differentiableAt_entropy {u : E} (hu : u ∈ Ω) :
    DifferentiableAt ℝ η u := (h u hu).2.1
/-- The entropy flux $q$ of a system entropy pair is differentiable at every $u \in \Omega$. -/
lemma IsSystemEntropyPairOn.differentiableAt_entropyFlux {u : E} (hu : u ∈ Ω) :
    DifferentiableAt ℝ q u := (h u hu).2.2.1
/-- Compatibility identity $Dq(u)(v) = D\eta(u)(DF(u)(v))$ on $\Omega$. -/
lemma IsSystemEntropyPairOn.fderiv_entropyFlux_eq {u : E} (hu : u ∈ Ω) (v : E) :
    fderiv ℝ q u v = fderiv ℝ η u (fderiv ℝ F u v) := (h u hu).2.2.2 v
end SysProj

/-- Definitional characterization of `IsLaxConvexEntropyPairOn`. -/
@[grind =] lemma isLaxConvexEntropyPairOn_iff :
    IsLaxConvexEntropyPairOn Ω F η q ↔
      IsOpen Ω ∧ ContDiffOn ℝ 2 η Ω ∧ ContDiffOn ℝ 2 q Ω ∧ IsSystemEntropyPairOn Ω F η q ∧
        ∀ u ∈ Ω, ∀ v : E, 0 ≤ fderiv ℝ (fderiv ℝ η) u v v := Iff.rfl
section LaxProj
variable (h : IsLaxConvexEntropyPairOn Ω F η q)
include h
/-- The state domain $\Omega$ of a convex Lax entropy pair is open. -/
lemma IsLaxConvexEntropyPairOn.isOpen : IsOpen Ω := h.1
/-- The entropy $\eta$ of a convex Lax entropy pair is $C^2$ on $\Omega$. -/
lemma IsLaxConvexEntropyPairOn.contDiffOn_entropy : ContDiffOn ℝ 2 η Ω := h.2.1
/-- The entropy flux $q$ of a convex Lax entropy pair is $C^2$ on $\Omega$. -/
lemma IsLaxConvexEntropyPairOn.contDiffOn_entropyFlux : ContDiffOn ℝ 2 q Ω := h.2.2.1
/-- Every convex Lax entropy pair satisfies first-order entropy compatibility on $\Omega$. -/
lemma IsLaxConvexEntropyPairOn.isSystemEntropyPairOn : IsSystemEntropyPairOn Ω F η q := h.2.2.2.1
/-- Positive semidefiniteness of the Hessian $D^2 \eta(u)(v, v) \ge 0$ on $\Omega$. -/
lemma IsLaxConvexEntropyPairOn.hessian_nonneg {u : E} (hu : u ∈ Ω) (v : E) :
    0 ≤ fderiv ℝ (fderiv ℝ η) u v v := h.2.2.2.2 u hu v
end LaxProj
end EntropyPairAPI
end StrictlyHyperbolicDefs

/-! ### Section 2: Distributional Total Variation and Difference-Quotient Duality -/

section DistributionalTV
/-- Admissible $C_c^1(\mathbb{R}; \mathbb{R}^n)$ test field $\phi$ with
$\lVert \phi \rVert_{L^\infty} \le 1$. -/
def IsAdmissibleTVTest {n : ℕ} (φ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ ∀ x : ℝ, ‖φ x‖ ≤ 1

section AdmissibleTVTestAPI
variable {n : ℕ} {φ : ℝ → EuclideanSpace ℝ (Fin n)}
/-- Definitional characterization of `IsAdmissibleTVTest`. -/
@[grind =] lemma isAdmissibleTVTest_iff :
    IsAdmissibleTVTest φ ↔ ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ ∀ x : ℝ, ‖φ x‖ ≤ 1 := Iff.rfl
/-- Every admissible $\mathrm{TV}$ test function is $C^1$. -/
lemma IsAdmissibleTVTest.contDiff (h : IsAdmissibleTVTest φ) : ContDiff ℝ 1 φ := h.1
/-- Every admissible $\mathrm{TV}$ test function has compact support. -/
lemma IsAdmissibleTVTest.hasCompactSupport (h : IsAdmissibleTVTest φ) : HasCompactSupport φ := h.2.1
/-- Pointwise unit norm bound $\lVert \phi(x) \rVert \le 1$ for admissible $\mathrm{TV}$ tests. -/
lemma IsAdmissibleTVTest.norm_le_one (h : IsAdmissibleTVTest φ) (x : ℝ) : ‖φ x‖ ≤ 1 := h.2.2 x
end AdmissibleTVTestAPI

/-- Extended distributional total variation
$\mathrm{TV}(v) = \sup \{\int_{\mathbb{R}} \langle v(x), \phi'(x) \rangle \, dx :
\phi \in C_c^1(\mathbb{R}; \mathbb{R}^n),\; \lVert \phi \rVert_\infty \le 1\} \in [0, \infty]$. -/
noncomputable def distributionalTV {n : ℕ} (v : ℝ → EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  sSup ((fun φ : ℝ → EuclideanSpace ℝ (Fin n) ↦
    ENNReal.ofReal (∫ x : ℝ, inner ℝ (v x) (deriv φ x))) '' {φ | IsAdmissibleTVTest φ})
/-- Function-level definitional unfolding of `distributionalTV`. -/
lemma distributionalTV_def {n : ℕ} :
    distributionalTV (n := n) = fun v ↦
      sSup ((fun φ : ℝ → EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (∫ x : ℝ, inner ℝ (v x) (deriv φ x))) '' {φ | IsAdmissibleTVTest φ}) := rfl
/-- Pointwise supremum formula for `distributionalTV`. -/
@[grind =] lemma distributionalTV_apply {n : ℕ} (v : ℝ → EuclideanSpace ℝ (Fin n)) :
    distributionalTV v =
      sSup ((fun φ : ℝ → EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (∫ x : ℝ, inner ℝ (v x) (deriv φ x))) '' {φ | IsAdmissibleTVTest φ}) := rfl

/-- Spatial translation by `h` preserves $L^1(\mathbb{R})$ integrability. -/
@[simp] lemma integrable_spatialShift_iff {E : Type*} [NormedAddCommGroup E] (h : ℝ) (v : ℝ → E) :
    Integrable (spatialShift h v) volume ↔ Integrable v volume := by
  rw [show spatialShift h v = v ∘ Homeomorph.subRight h from funext fun _ ↦ rfl]
  exact (measurePreserving_sub_right volume h).integrable_comp_emb
    (Homeomorph.subRight h).measurableEmbedding

/-- Spatial translation by `h` preserves local integrability on $\mathbb{R}$. -/
@[simp]
lemma locallyIntegrable_spatialShift_iff {E : Type*} [NormedAddCommGroup E] (h : ℝ) (v : ℝ → E) :
    LocallyIntegrable (spatialShift h v) volume ↔ LocallyIntegrable v volume := by
  have hfwd : ∀ (a : ℝ) (u : ℝ → E),
      LocallyIntegrable u volume → LocallyIntegrable (spatialShift a u) volume := fun a u hu ↦ by
    rw [show spatialShift a u = u ∘ Homeomorph.subRight a from funext fun _ ↦ rfl]
    exact locallyIntegrableOn_univ.mp (locallyIntegrableOn_comp_homeomorph (Homeomorph.subRight a)
      (measurePreserving_sub_right volume a) isOpen_univ isOpen_univ (fun _ _ ↦ trivial)
      (locallyIntegrableOn_univ.mpr hu))
  exact ⟨fun hs ↦ by simpa [spatialShift_spatialShift] using hfwd (-h) (spatialShift h v) hs,
    hfwd h v⟩

/-- Translation invariance of `distributionalTV` under `spatialShift`. -/
theorem distributionalTV_spatialShift {n : ℕ} (h : ℝ) (v : ℝ → EuclideanSpace ℝ (Fin n)) :
    distributionalTV (spatialShift h v) = distributionalTV v := by
  have hle : ∀ (a : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin n)),
      distributionalTV (spatialShift a u) ≤ distributionalTV u := fun a u ↦ sSup_le <| by
    rintro _ ⟨φ, hφ, rfl⟩
    refine le_sSup ⟨fun y ↦ φ (y + a), ⟨hφ.contDiff.comp (contDiff_id.add contDiff_const),
      hφ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight a),
      fun y ↦ hφ.norm_le_one (y + a)⟩, ?_⟩
    dsimp only; congr 1; simp_rw [spatialShift_apply, deriv_comp_add_const φ a]
    simpa [add_sub_cancel_right] using
      integral_add_right_eq_self (fun y ↦ inner ℝ (u (y - a)) (deriv φ y)) a
  exact le_antisymm (hle h v)
    (by simpa [spatialShift_spatialShift] using hle (-h) (spatialShift h v))

/-- Projecting a state profile onto a single coordinate axis does not increase
`distributionalTV`. -/
theorem distributionalTV_coord_le {n : ℕ} (i : Fin n) (u : ℝ → EuclideanSpace ℝ (Fin n)) :
    distributionalTV (fun x ↦ u x i • EuclideanSpace.single i (1 : ℝ)) ≤ distributionalTV u := by
  refine sSup_le ?_; rintro _ ⟨φ, hφ, rfl⟩
  let ei := EuclideanSpace.single i (1 : ℝ); let ψ := fun x ↦ (φ x i) • ei
  refine le_sSup ⟨ψ, ⟨((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hφ.contDiff).smul
      contDiff_const, (HasCompactSupport.comp_left (g := fun v : EuclideanSpace ℝ (Fin n) ↦ v i)
      hφ.hasCompactSupport rfl).smul_right, fun x ↦ by
      dsimp only [ψ, ei]; rw [norm_smul, PiLp.norm_single, norm_one, mul_one]
      exact (PiLp.norm_apply_le (φ x) i).trans (hφ.norm_le_one x)⟩, ?_⟩
  dsimp only; congr 1; congr 1; funext x
  have hd : deriv ψ x = deriv φ x i • ei :=
    (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt x
      (hφ.contDiff.differentiable one_ne_zero x).hasDerivAt).smul_const ei).deriv
  rw [hd, real_inner_smul_right, real_inner_smul_left, EuclideanSpace.inner_single_right,
    EuclideanSpace.inner_single_left]; simp only [one_mul, RCLike.conj_to_real]; ring

private lemma norm_real_inner_le_of_le_one {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hy : ‖y‖ ≤ 1) : ‖inner ℝ x y‖ ≤ ‖x‖ := by
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm x y).trans (mul_le_of_le_one_right (norm_nonneg x) hy)

private lemma integrable_inner_of_locallyIntegrable {n : ℕ} {v ψ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hv : LocallyIntegrable v volume) (hψc : Continuous ψ) (hψs : HasCompactSupport ψ) :
    Integrable (fun x ↦ inner ℝ (v x) (ψ x)) volume := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)) |>.mp
    hψs.isCompact.isBounded
  obtain ⟨C, hC⟩ := hψs.exists_bound_of_continuous hψc
  exact Integrable.mono' ((integrable_indicator_iff measurableSet_closedBall).mpr
      ((hv.integrableOn_isCompact (isCompact_closedBall 0 R)).norm.const_mul (max C 0)))
    (continuous_inner.comp_aestronglyMeasurable
      (hv.aestronglyMeasurable.prodMk hψc.aestronglyMeasurable))
    (Filter.Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ Metric.closedBall (0 : ℝ) R
      · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, mul_comm]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left ((hC x).trans (le_max_left _ _)) (norm_nonneg _))
      · have h0 : ψ x = 0 := Classical.byContradiction fun hne ↦ hx (hR (subset_tsupport ψ hne))
        simp [Set.indicator_of_notMem hx, h0])

/-- Subadditivity of `distributionalTV` for locally integrable vector-valued profiles. -/
theorem distributionalTV_add_le {n : ℕ} {u w : ℝ → EuclideanSpace ℝ (Fin n)}
    (hu : LocallyIntegrable u volume) (hw : LocallyIntegrable w volume) :
    distributionalTV (fun x ↦ u x + w x) ≤ distributionalTV u + distributionalTV w := by
  refine sSup_le ?_; rintro _ ⟨φ, hφ, rfl⟩
  simp_rw [inner_add_left]
  rw [integral_add (integrable_inner_of_locallyIntegrable hu (hφ.contDiff.continuous_deriv le_rfl)
      hφ.hasCompactSupport.deriv)
    (integrable_inner_of_locallyIntegrable hw (hφ.contDiff.continuous_deriv le_rfl)
      hφ.hasCompactSupport.deriv)]
  exact ENNReal.ofReal_add_le.trans (add_le_add (le_sSup ⟨φ, hφ, rfl⟩) (le_sSup ⟨φ, hφ, rfl⟩))

private lemma integral_inner_sliding_sub_le {n : ℕ}
    {v : ℝ → EuclideanSpace ℝ (Fin n)} {δ C h : ℝ} (hδ : 0 ≤ δ) (hC : 0 < C) (hh : 0 < h)
    (htv : distributionalTV v ≤ ENNReal.ofReal δ)
    {ξ : ℝ → EuclideanSpace ℝ (Fin n)} (hξ_cd : ContDiff ℝ 1 ξ) (hξ_cs : HasCompactSupport ξ)
    (hξ_int : ∀ y : ℝ, ‖∫ z in y..(y + h), ξ z‖ ≤ C) :
    ∫ y : ℝ, inner ℝ (v y) (ξ (y + h) - ξ y) ≤ δ * C := by
  let Φ : ℝ → EuclideanSpace ℝ (Fin n) := fun y ↦ C⁻¹ • ∫ z in y..(y + h), ξ z
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)) |>.mp
    hξ_cs.isCompact.isBounded
  have hΦ_cs : HasCompactSupport Φ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(max R 0 + h + 1)) (b := max R 0 + h + 1)) fun y hy ↦ by
      by_contra hout; apply hy; dsimp only [Φ]
      rw [intervalIntegral.integral_of_le (by linarith),
        setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ ?_, smul_zero]
      by_contra hnz; have hzR := hR (subset_tsupport ξ hnz)
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hzR
      rcases not_and_or.mp hout with hlt | hgt <;> linarith [le_max_left R 0, hz.1, hz.2]
  have hξ_cont := hξ_cd.continuous
  have hdΦ : ∀ y, HasDerivAt Φ (C⁻¹ • (ξ (y + h) - ξ y)) y := fun y ↦
    (((((hξ_cont.integral_hasStrictDerivAt 0 (y + h)).hasDerivAt.scomp y
      ((hasDerivAt_id' y).add_const h)).congr_deriv (one_smul ℝ _)).sub
      (hξ_cont.integral_hasStrictDerivAt 0 y).hasDerivAt).const_smul
      C⁻¹).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ congrArg (C⁻¹ • ·) (by
        dsimp only [Pi.sub_apply, Function.comp_apply]
        rw [eq_sub_iff_add_eq, add_comm, intervalIntegral.integral_add_adjacent_intervals
          (hξ_cont.intervalIntegrable _ _) (hξ_cont.intervalIntegrable _ _)]))
  have hd_eq : deriv Φ = fun y ↦ C⁻¹ • (ξ (y + h) - ξ y) := funext fun y ↦ (hdΦ y).deriv
  have hΦ_adm : IsAdmissibleTVTest Φ := ⟨contDiff_one_iff_deriv.mpr
    ⟨fun y ↦ (hdΦ y).differentiableAt, by rw [hd_eq]; fun_prop⟩, hΦ_cs, fun y ↦ by
      dsimp only [Φ]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hC.le)]
      exact (inv_mul_le_iff₀ hC).mpr (by linarith [hξ_int y])⟩
  have hle : ENNReal.ofReal (∫ y : ℝ, inner ℝ (v y) (deriv Φ y)) ≤ distributionalTV v := by
    rw [distributionalTV_apply]; exact le_sSup ⟨Φ, hΦ_adm, rfl⟩
  rw [show ∫ y : ℝ, inner ℝ (v y) (ξ (y + h) - ξ y) = C * ∫ y : ℝ, inner ℝ (v y) (deriv Φ y) by
    simp_rw [hd_eq, real_inner_smul_right, integral_const_mul, ← mul_assoc,
      mul_inv_cancel₀ hC.ne', one_mul], mul_comm δ C]
  exact mul_le_mul_of_nonneg_left ((ENNReal.ofReal_le_ofReal_iff hδ).mp (hle.trans htv)) hC.le

private noncomputable def stdBumpSeq (k : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨((k : ℝ) + 2)⁻¹, 2 * ((k : ℝ) + 2)⁻¹, by positivity,
    by linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (k : ℝ) + 2)]⟩
private lemma tendsto_stdBumpSeq_rOut :
    Filter.Tendsto (fun k ↦ (stdBumpSeq k).rOut) Filter.atTop (nhds 0) := by
  simpa [stdBumpSeq] using (tendsto_inv_atTop_zero.comp
    (Filter.tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop)).const_mul 2
private lemma lintegral_enorm_le_of_ae_tendsto {n : ℕ} {f : ℕ → ℝ → EuclideanSpace ℝ (Fin n)}
    {g : ℝ → EuclideanSpace ℝ (Fin n)} {C : ℝ≥0∞}
    (hf : ∀ k, AEStronglyMeasurable (f k) volume) (hle : ∀ k, ∫⁻ x, ‖f k x‖ₑ ∂volume ≤ C)
    (ht : ∀ᵐ x ∂volume, Filter.Tendsto (fun k ↦ f k x) Filter.atTop (nhds (g x))) :
    ∫⁻ x, ‖g x‖ₑ ∂volume ≤ C :=
  (lintegral_congr_ae (ht.mono fun _ hx ↦ hx.eNorm.liminf_eq.symm)).trans_le
    ((lintegral_liminf_le' fun k ↦ (hf k).eNorm).trans
      (Filter.liminf_le_of_frequently_le' (Filter.Eventually.of_forall hle).frequently))

/-- Any integrable profile $v : \mathbb{R} \to \mathbb{R}^n$ with `distributionalTV` bounded by
$\delta \ge 0$ satisfies $\lVert v(x) \rVert \le \delta$ almost everywhere on $\mathbb{R}$. -/
theorem ae_norm_le_of_distributionalTV_le {n : ℕ} {v : ℝ → EuclideanSpace ℝ (Fin n)} {δ : ℝ}
    (hδ : 0 ≤ δ) (hv : Integrable v volume) (htv : distributionalTV v ≤ ENNReal.ofReal δ) :
    ∀ᵐ x ∂volume, ‖v x‖ ≤ δ := by
  filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (μ := (volume : Measure ℝ)) tendsto_stdBumpSeq_rOut (K := 2)
    (Filter.Eventually.of_forall fun _ ↦ le_rfl) hv.locallyIntegrable] with x₀ hx₀
  refine le_of_tendsto hx₀.norm (Filter.Eventually.of_forall fun k ↦ ?_)
  set u := ((stdBumpSeq k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v) x₀
  by_cases hu : u = 0
  · simp [hu, hδ]
  · let w := ‖u‖⁻¹ • u
    have hw : ‖w‖ ≤ 1 := by simp [w, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
    let χ : ℝ → ℝ := fun x ↦ (stdBumpSeq k).normed volume (x₀ - x)
    have hχ_cd : ContDiff ℝ 1 χ :=
      ((stdBumpSeq k).contDiff_normed (n := 1)).comp (contDiff_const.sub contDiff_id)
    have hχ_cs : HasCompactSupport χ := ((stdBumpSeq k).hasCompactSupport_normed
      (μ := volume)).comp_homeomorph (Homeomorph.subLeft x₀)
    obtain ⟨C, hC⟩ := hχ_cs.exists_bound_of_continuous hχ_cd.continuous
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)) |>.mp
      hχ_cs.isCompact.isBounded
    have hint := hv.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hχ_cd.continuous
      hχ_cs
    have heq : ‖u‖ = ∫ x : ℝ, inner ℝ (v x) (χ x • w) := by
      rw [← (by simp [w, inner_smul_left, sq, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hu)] :
        inner ℝ w u = ‖u‖)]
      dsimp only [u]; rw [MeasureTheory.convolution_eq_swap]
      dsimp only [MeasureTheory.convolution, ContinuousLinearMap.lsmul_apply]
      rw [show inner ℝ w (∫ x, χ x • v x) = ∫ x, inner ℝ w (χ x • v x) from
        ((innerSL ℝ w).integral_comp_comm hint).symm]
      congr 1; ext x; rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm]
    rw [heq]
    have hχ_int : Integrable χ volume := hχ_cd.continuous.integrable_of_hasCompactSupport hχ_cs
    have hχ_int1 : ∫ x : ℝ, χ x = 1 :=
      (integral_sub_left_eq_self ((stdBumpSeq k).normed volume) volume x₀).trans
        ((stdBumpSeq k).integral_normed (μ := volume))
    refine le_of_tendsto (tendsto_integral_of_dominated_convergence
        (F := fun (m : ℕ) (y : ℝ) ↦ inner ℝ (v y) ((-(χ (y + (m + 1)) • w)) - (-(χ y • w))))
        (fun y ↦ 2 * max C 0 * ‖v y‖)
        (fun m ↦ continuous_inner.comp_aestronglyMeasurable (hv.aestronglyMeasurable.prodMk
          ((((hχ_cd.continuous.comp (continuous_id.add continuous_const)).smul
            continuous_const).neg).sub
            ((hχ_cd.continuous.smul continuous_const).neg)).aestronglyMeasurable))
        (hv.norm.const_mul _) (fun m ↦ Filter.Eventually.of_forall fun y ↦ ?_)
        (Filter.Eventually.of_forall fun y ↦ ?_)) (Filter.Eventually.of_forall fun m ↦ ?_)
    · rw [Real.norm_eq_abs, mul_comm (2 * max C 0)]
      refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans ?_) (norm_nonneg _))
      rw [norm_neg, norm_neg, norm_smul (χ (y + (m + 1))) w, norm_smul (χ y) w, two_mul]
      exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hw).trans
          ((hC _).trans (le_max_left _ _)))
        ((mul_le_of_le_one_right (norm_nonneg _) hw).trans ((hC _).trans (le_max_left _ _)))
    · obtain ⟨N, hN⟩ := exists_nat_gt (max R 0 - y)
      refine (tendsto_const_nhds (x := inner ℝ (v y) (χ y • w))).congr' ?_
      filter_upwards [Filter.eventually_atTop.mpr ⟨N, fun m hm ↦ hm⟩] with m hm
      have h0 : χ (y + (m + 1)) = 0 := by
        by_contra hnz; have hmR := hR (subset_tsupport χ hnz)
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hmR
        linarith [Nat.cast_le (α := ℝ).mpr hm, le_max_left R 0]
      simp [h0]
    · simpa [mul_one] using integral_inner_sliding_sub_le (C := 1) (h := (m : ℝ) + 1) hδ
        zero_lt_one (by positivity) htv (hχ_cd.smul contDiff_const).neg hχ_cs.smul_right.neg
        fun y ↦ by
          rw [intervalIntegral.integral_of_le (by linarith)]
          refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae
            ((hχ_int.smul_const w).neg.norm.integrableOn) hχ_int.integrableOn
            (Filter.Eventually.of_forall fun z ↦ by
              dsimp only [Pi.neg_apply]
              rw [norm_neg, norm_smul (χ z) w, Real.norm_of_nonneg ((stdBumpSeq k).nonneg_normed _)]
              exact mul_le_of_le_one_right ((stdBumpSeq k).nonneg_normed _) hw)).trans
            (hχ_int1 ▸ setIntegral_le_integral hχ_int
              (Filter.Eventually.of_forall fun z ↦ (stdBumpSeq k).nonneg_normed _)))

private lemma integral_norm_le_of_forall_admissibleTVTest {n : ℕ} {w : ℝ → EuclideanSpace ℝ (Fin n)}
    {M : ℝ} (hw_cd : ContDiff ℝ 1 w) (hw_int : Integrable w volume)
    (hψ : ∀ ψ, IsAdmissibleTVTest ψ → ∫ x : ℝ, inner ℝ (w x) (ψ x) ≤ M) :
    ∫ x : ℝ, ‖w x‖ ≤ M := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hb1 : ContDiff ℝ 1 (b : ℝ → ℝ) := b.contDiff
  let ε : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
  let ψ : ℕ → ℝ → EuclideanSpace ℝ (Fin n) := fun m x ↦
    (b (x / (m + 1)) * (Real.sqrt (‖w x‖ ^ 2 + ε m ^ 2))⁻¹) • w x
  have hden_pos : ∀ m x, 0 < ‖w x‖ ^ 2 + ε m ^ 2 := fun m x ↦
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (by dsimp [ε]; positivity))
  have hψ_adm : ∀ m, IsAdmissibleTVTest (ψ m) := fun m ↦ by
    have hsq_cd : ContDiff ℝ 1 (fun x ↦ ‖w x‖ ^ 2 + ε m ^ 2) :=
      (funext fun x ↦ (real_inner_self_eq_norm_sq (w x)).symm ▸ rfl :
        (fun x ↦ inner ℝ (w x) (w x) + ε m ^ 2) = fun x ↦ ‖w x‖ ^ 2 + ε m ^ 2) ▸
        (hw_cd.inner ℝ hw_cd).add contDiff_const
    refine ⟨((hb1.comp (contDiff_id.div_const _)).mul ((hsq_cd.sqrt fun x ↦ (hden_pos m x).ne').inv
          fun x ↦ (Real.sqrt_pos.mpr (hden_pos m x)).ne')).smul hw_cd,
      (b.hasCompactSupport.comp_homeomorph
        (Homeomorph.mulRight₀ ((m : ℝ) + 1)⁻¹ (by positivity))).mul_right.smul_right, fun x ↦ ?_⟩
    have hsp := Real.sqrt_pos.mpr (hden_pos m x)
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg b.nonneg (inv_nonneg.mpr hsp.le)), mul_assoc]
    refine (mul_le_of_le_one_left (by positivity) b.le_one).trans ((inv_mul_le_iff₀ hsp).mpr ?_)
    rw [mul_one]; exact (Real.sqrt_sq (norm_nonneg (w x))).symm.trans_le
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg (ε m))))
  refine le_of_tendsto (tendsto_integral_of_dominated_convergence (fun x ↦ ‖w x‖)
      (fun m ↦ continuous_inner.comp_aestronglyMeasurable
        (hw_int.aestronglyMeasurable.prodMk (hψ_adm m).contDiff.continuous.aestronglyMeasurable))
      hw_int.norm (fun m ↦ Filter.Eventually.of_forall fun x ↦
        norm_real_inner_le_of_le_one ((hψ_adm m).norm_le_one x))
      (Filter.Eventually.of_forall fun x ↦ ?_))
    (Filter.Eventually.of_forall fun m ↦ hψ (ψ m) (hψ_adm m))
  by_cases hwx : w x = 0
  · simp [ψ, hwx]
  · have hε0 : Filter.Tendsto ε Filter.atTop (nhds 0) := tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have hb0 : Filter.Tendsto (fun m : ℕ ↦ b (x / (m + 1))) Filter.atTop (nhds 1) := by
      have hc := hb1.continuous.continuousAt.tendsto.comp
        (by simpa [ε, div_eq_mul_inv] using hε0.const_mul x)
      rwa [b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)] at hc
    have hsq : Filter.Tendsto (fun m : ℕ ↦ (Real.sqrt (‖w x‖ ^ 2 + ε m ^ 2))⁻¹)
        Filter.atTop (nhds ‖w x‖⁻¹) := by
      have hnz : Real.sqrt (‖w x‖ ^ 2 + 0 ^ 2) ≠ 0 := by simp [Real.sqrt_sq (norm_nonneg _), hwx]
      simpa [Real.sqrt_sq (norm_nonneg _)] using (Real.continuous_sqrt.continuousAt.tendsto.comp
        (tendsto_const_nhds.add (hε0.pow 2))).inv₀ hnz
    simp_rw [show ∀ m, inner ℝ (w x) (ψ m x) =
      b (x / (m + 1)) * (Real.sqrt (‖w x‖ ^ 2 + ε m ^ 2))⁻¹ * ‖w x‖ ^ 2 from
      fun m ↦ by simp [ψ, real_inner_smul_right, mul_assoc]]
    have ht := (hb0.mul hsq).mul (tendsto_const_nhds (x := ‖w x‖ ^ 2))
    rwa [show 1 * ‖w x‖⁻¹ * ‖w x‖ ^ 2 = ‖w x‖ by
      rw [one_mul, sq, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hwx)]] at ht

private lemma lintegral_enorm_le_of_forall_admissibleTVTest_integrable {n : ℕ}
    {g : ℝ → EuclideanSpace ℝ (Fin n)} {M : ℝ} (hg : Integrable g volume)
    (hψ : ∀ ψ, IsAdmissibleTVTest ψ → ∀ y : ℝ, ∫ x : ℝ, inner ℝ (g (x - y)) (ψ x) ≤ M) :
    ∫⁻ x, ‖g x‖ₑ ∂volume ≤ ENNReal.ofReal M := by
  let wk : ℕ → ℝ → EuclideanSpace ℝ (Fin n) := fun k ↦
    (stdBumpSeq k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g
  have hwk_int : ∀ k, Integrable (wk k) volume := fun k ↦
    ((stdBumpSeq k).integrable_normed (μ := volume)).integrable_convolution
      (ContinuousLinearMap.lsmul ℝ ℝ) hg
  refine lintegral_enorm_le_of_ae_tendsto (fun k ↦ (hwk_int k).aestronglyMeasurable) (fun k ↦ ?_)
    (ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (μ := (volume : Measure ℝ)) tendsto_stdBumpSeq_rOut (K := 2)
      (Filter.Eventually.of_forall fun _ ↦ le_rfl) hg.locallyIntegrable)
  rw [← ofReal_integral_norm_eq_lintegral_eNorm (hwk_int k)]
  refine ENNReal.ofReal_le_ofReal (integral_norm_le_of_forall_admissibleTVTest
    (((stdBumpSeq k).hasCompactSupport_normed (μ := volume)).contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (n := (1 : ℕ∞))
      ((stdBumpSeq k).contDiff_normed (n := (1 : ℕ∞))) hg.locallyIntegrable)
    (hwk_int k) fun ψ hψ_adm ↦ ?_)
  have hc := ((stdBumpSeq k).integrable_normed (μ := volume)).convolution_integrand
    (ContinuousLinearMap.lsmul ℝ ℝ) hg
  have hprod : Integrable (fun p : ℝ × ℝ ↦
      inner ℝ ((stdBumpSeq k).normed volume p.2 • g (p.1 - p.2)) (ψ p.1)) (volume.prod volume) :=
    Integrable.mono' hc.norm (continuous_inner.comp_aestronglyMeasurable
      (hc.aestronglyMeasurable.prodMk hψ_adm.contDiff.continuous.aestronglyMeasurable.comp_fst))
      (Filter.Eventually.of_forall fun p ↦ norm_real_inner_le_of_le_one (hψ_adm.norm_le_one p.1))
  have h1 : ∀ᵐ x ∂volume, inner ℝ (wk k x) (ψ x) =
      ∫ y : ℝ, inner ℝ ((stdBumpSeq k).normed volume y • g (x - y)) (ψ x) := by
    filter_upwards [hc.prod_right_ae] with x hx
    dsimp only [wk, MeasureTheory.convolution, ContinuousLinearMap.lsmul_apply] at hx ⊢
    rw [real_inner_comm, show inner ℝ (ψ x) (∫ y, (stdBumpSeq k).normed volume y • g (x - y)) =
      ∫ y, inner ℝ (ψ x) ((stdBumpSeq k).normed volume y • g (x - y)) from
      ((innerSL ℝ (ψ x)).integral_comp_comm hx).symm]
    congr 1; ext y; exact real_inner_comm _ _
  rw [integral_congr_ae h1, ← integral_prod _ hprod, integral_prod_symm _ hprod]
  simp_rw [inner_smul_left, RCLike.conj_to_real, integral_const_mul]
  refine (integral_mono (by simpa [inner_smul_left, RCLike.conj_to_real, integral_const_mul] using
      hprod.swap.integral_prod_left) (((stdBumpSeq k).integrable_normed (μ := volume)).mul_const _)
    fun y ↦ mul_le_mul_of_nonneg_left (hψ ψ hψ_adm y) ((stdBumpSeq k).nonneg_normed y)).trans_eq ?_
  rw [integral_mul_const, (stdBumpSeq k).integral_normed (μ := volume), one_mul]

private lemma integral_inner_shift_sub_le_of_locallyIntegrable {n : ℕ}
    {v : ℝ → EuclideanSpace ℝ (Fin n)} {δ h : ℝ} (hδ : 0 ≤ δ) (hh : 0 < h)
    (hv : LocallyIntegrable v volume) (htv : distributionalTV v ≤ ENNReal.ofReal δ)
    {ψ : ℝ → EuclideanSpace ℝ (Fin n)} (hψ : IsAdmissibleTVTest ψ) :
    ∫ x : ℝ, inner ℝ (spatialShift h v x - v x) (ψ x) ≤ δ * h := by
  have hi1 := integrable_inner_of_locallyIntegrable
    ((locallyIntegrable_spatialShift_iff h v).mpr hv) hψ.contDiff.continuous hψ.hasCompactSupport
  have hi2 := integrable_inner_of_locallyIntegrable hv hψ.contDiff.continuous hψ.hasCompactSupport
  have hi3 : Integrable (fun x ↦ inner ℝ (v x) (ψ (x + h))) volume :=
    integrable_inner_of_locallyIntegrable hv (hψ.contDiff.continuous.comp
      (continuous_id.add continuous_const))
      (hψ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight h))
  have hshift : ∫ x : ℝ, inner ℝ (spatialShift h v x) (ψ x) =
      ∫ y : ℝ, inner ℝ (v y) (ψ (y + h)) := by
    simp_rw [spatialShift_apply]
    simpa [sub_eq_add_neg] using integral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun y : ℝ ↦ inner ℝ (v y) (ψ (y + h))) (-h)
  simp_rw [inner_sub_left]; rw [integral_sub hi1 hi2, hshift, ← integral_sub hi3 hi2]
  simp_rw [← inner_sub_right]
  exact integral_inner_sliding_sub_le hδ hh hh htv hψ.contDiff hψ.hasCompactSupport fun y ↦ by
    rw [intervalIntegral.integral_of_le (by linarith)]
    simpa [Real.volume_real_Ioc_of_le (by linarith : y ≤ y + h)] using
      norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Ioc y (y + h))
        (f := ψ) (C := 1) measure_Ioc_lt_top fun z _ ↦ hψ.norm_le_one z

private lemma eLpNorm_spatialShift_sub_le_of_pos {n : ℕ}
    {v : ℝ → EuclideanSpace ℝ (Fin n)} {δ h : ℝ} (hδ : 0 ≤ δ) (hh : 0 < h)
    (hv : LocallyIntegrable v volume) (htv : distributionalTV v ≤ ENNReal.ofReal δ) :
    eLpNorm (fun x ↦ spatialShift h v x - v x) 1 volume ≤ ENNReal.ofReal (δ * h) := by
  let g : ℝ → EuclideanSpace ℝ (Fin n) := fun x ↦ spatialShift h v x - v x
  have hg : LocallyIntegrable g volume := ((locallyIntegrable_spatialShift_iff h v).mpr hv).sub hv
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let gm : ℕ → ℝ → EuclideanSpace ℝ (Fin n) := fun m x ↦ b (x / (m + 1)) • g x
  have hgm : ∀ m, Integrable (gm m) volume := fun m ↦
    hg.integrable_smul_left_of_hasCompactSupport (b.continuous.comp (continuous_id.div_const _))
      (b.hasCompactSupport.comp_homeomorph (Homeomorph.mulRight₀ ((m : ℝ) + 1)⁻¹ (by positivity)))
  rw [show (fun x ↦ spatialShift h v x - v x) = g from rfl,
    eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable]
  refine lintegral_enorm_le_of_ae_tendsto (fun m ↦ (hgm m).aestronglyMeasurable) (fun m ↦ ?_)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  · refine lintegral_enorm_le_of_forall_admissibleTVTest_integrable (hgm m) fun ψ hψ y ↦ ?_
    let ψy : ℝ → EuclideanSpace ℝ (Fin n) := fun x ↦ b ((x - y) / (m + 1)) • ψ x
    have hψy : IsAdmissibleTVTest ψy := ⟨((b.contDiff (n := (1 : ℕ∞))).comp
        ((contDiff_id.sub contDiff_const).div_const _)).smul hψ.contDiff,
      hψ.hasCompactSupport.mono (Function.support_subset_iff'.mpr fun x hx ↦
        smul_eq_zero_of_right _ (Function.notMem_support.mp hx)), fun x ↦ by
        rw [norm_smul, Real.norm_of_nonneg b.nonneg]
        exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans (hψ.norm_le_one x)⟩
    simp_rw [show ∀ x, inner ℝ (gm m (x - y)) (ψ x) =
        inner ℝ (spatialShift h (spatialShift y v) x - spatialShift y v x) (ψy x) from fun x ↦ by
      rw [show gm m (x - y) = b ((x - y) / (m + 1)) • g (x - y) from rfl, real_inner_smul_left,
        ← real_inner_smul_right,
        show g (x - y) = spatialShift h (spatialShift y v) x - spatialShift y v x by
          simp only [g, spatialShift_apply, show x - y - h = x - h - y by ring]]]
    exact integral_inner_shift_sub_le_of_locallyIntegrable hδ hh
      ((locallyIntegrable_spatialShift_iff y v).mpr hv)
      ((distributionalTV_spatialShift y v).trans_le htv) hψy
  · obtain ⟨N, hN⟩ := exists_nat_gt |x|
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_atTop.mpr ⟨N, fun m hm ↦ hm⟩] with m hm
    have hb1 : b (x / (m + 1)) = 1 := b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < m + 1)]
      exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_le (α := ℝ).mpr hm]))
    simp [gm, hb1]

/-- For any locally integrable profile $v : \mathbb{R} \to \mathbb{R}^n$ with `distributionalTV`
bounded by $\delta \ge 0$ and any spatial shift $h \in \mathbb{R}$,
$\lVert \tau_h v - v \rVert_{L^1(\mathbb{R})} \le \delta \lvert h \rvert$. -/
theorem eLpNorm_spatialShift_sub_le_of_distributionalTV_le {n : ℕ}
    {v : ℝ → EuclideanSpace ℝ (Fin n)} {δ : ℝ} (hδ : 0 ≤ δ) (h : ℝ)
    (hv : LocallyIntegrable v volume) (htv : distributionalTV v ≤ ENNReal.ofReal δ) :
    eLpNorm (fun x ↦ spatialShift h v x - v x) 1 volume ≤ ENNReal.ofReal (δ * |h|) := by
  rcases lt_trichotomy h 0 with hh | rfl | hh
  · rw [abs_of_neg hh]
    have hsub : ∀ c : ℝ, AEStronglyMeasurable (fun x ↦ spatialShift c v x - v x) volume := fun c ↦
      (((locallyIntegrable_spatialShift_iff c v).mpr hv).sub hv).aestronglyMeasurable
    have hshift : eLpNorm (fun x ↦ spatialShift h v x - v x) 1 volume =
        eLpNorm (fun x ↦ spatialShift (-h) v x - v x) 1 volume := by
      rw [eLpNorm_one_eq_lintegral_eNorm (hsub h), eLpNorm_one_eq_lintegral_eNorm (hsub (-h)),
        ← lintegral_sub_right_eq_self (fun y ↦ ‖spatialShift (-h) v y - v y‖ₑ) h]
      congr 1; ext x; simp only [spatialShift_apply]
      rw [show x - h - -h = x by ring, ← ofReal_norm, ← ofReal_norm, norm_sub_rev]
    exact hshift.trans_le (eLpNorm_spatialShift_sub_le_of_pos hδ (neg_pos.mpr hh) hv htv)
  · simp
  · rw [abs_of_pos hh]; exact eLpNorm_spatialShift_sub_le_of_pos hδ hh hv htv

private lemma tendsto_integral_inner_slope {n : ℕ}
    {v : ℝ → EuclideanSpace ℝ (Fin n)} (hv : LocallyIntegrable v volume)
    {φ : ℝ → EuclideanSpace ℝ (Fin n)} (hφ : IsAdmissibleTVTest φ) :
    Filter.Tendsto (fun k : ℕ ↦
      ∫ x : ℝ, inner ℝ (v x) ((((k : ℝ) + 1)⁻¹)⁻¹ • (φ (x + ((k : ℝ) + 1)⁻¹) - φ x)))
      Filter.atTop (nhds (∫ x : ℝ, inner ℝ (v x) (deriv φ x))) := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)) |>.mp
    hφ.hasCompactSupport.isCompact.isBounded
  let K : Set ℝ := Metric.closedBall 0 (max R 0 + 1)
  obtain ⟨C, hC⟩ :=
    hφ.hasCompactSupport.deriv.exists_bound_of_continuous (hφ.contDiff.continuous_deriv le_rfl)
  let hk : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hhk_pos : ∀ k, 0 < hk k := fun k ↦ by dsimp [hk]; positivity
  refine tendsto_integral_of_dominated_convergence
    (fun x ↦ Set.indicator K (fun y ↦ max C 0 * ‖v y‖) x)
    (fun k ↦ (continuous_inner.comp_aestronglyMeasurable (hv.aestronglyMeasurable.prodMk
      (((hφ.contDiff.continuous.comp (continuous_id.add continuous_const)).sub
        hφ.contDiff.continuous).const_smul (hk k)⁻¹).aestronglyMeasurable)))
    ((integrable_indicator_iff measurableSet_closedBall).mpr
      ((hv.integrableOn_isCompact (isCompact_closedBall 0 _)).norm.const_mul _))
    (fun k ↦ Filter.Eventually.of_forall fun x ↦ ?_) (Filter.Eventually.of_forall fun x ↦ ?_)
  · by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, mul_comm]
      refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      change ‖(hk k)⁻¹ • (φ (x + hk k) - φ x)‖ ≤ max C 0
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hhk_pos k).le)]
      have hm := Convex.norm_image_sub_le_of_norm_deriv_le
        (fun y _ ↦ hφ.contDiff.differentiable one_ne_zero y)
        (fun y _ ↦ (hC y).trans (le_max_left C 0)) convex_univ (Set.mem_univ _) (Set.mem_univ _)
        (x := x) (y := x + hk k)
      rw [add_sub_cancel_left, Real.norm_of_nonneg (hhk_pos k).le] at hm
      exact (inv_mul_le_iff₀ (hhk_pos k)).mpr (by linarith)
    · have h1 : φ x = 0 := Classical.byContradiction fun hne ↦
        hx (Metric.closedBall_subset_closedBall (by linarith [le_max_left R 0])
          (hR (subset_tsupport φ hne)))
      have h2 : φ (x + hk k) = 0 := Classical.byContradiction fun hne ↦ hx (by
        have hm := hR (subset_tsupport φ hne); rw [Metric.mem_closedBall, dist_zero_right] at hm ⊢
        have htri := norm_sub_le (x + hk k) (hk k)
        rw [add_sub_cancel_right, Real.norm_of_nonneg (hhk_pos k).le] at htri
        linarith [le_max_left R 0, inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ (k : ℝ) + 1)])
      dsimp only [hk] at h2; simp [Set.indicator_of_notMem hx, h1, h2]
  · exact tendsto_const_nhds.inner ((hasDerivAt_iff_tendsto_slope_zero.mp
      (hφ.contDiff.differentiable one_ne_zero x).hasDerivAt).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within hk (tendsto_inv_atTop_zero.comp
        (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
        (Filter.Eventually.of_forall fun k ↦ (hhk_pos k).ne')))

private lemma distributionalTV_le_sSup {n : ℕ}
    {v : ℝ → EuclideanSpace ℝ (Fin n)} (hv : LocallyIntegrable v volume) :
    distributionalTV v ≤
      sSup ((fun h : ℝ ↦ (ENNReal.ofReal h)⁻¹ *
        eLpNorm (fun x ↦ spatialShift h v x - v x) 1 volume) '' Set.Ioi 0) := by
  refine sSup_le ?_; rintro _ ⟨φ, hφ, rfl⟩
  let hk : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hhk_pos : ∀ k, 0 < hk k := fun k ↦ by dsimp [hk]; positivity
  refine le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_integral_inner_slope hv hφ))
    (Filter.Eventually.of_forall fun k ↦ le_trans ?_ (le_sSup ⟨hk k, hhk_pos k, rfl⟩))
  dsimp only [Function.comp_apply]
  have hdiff_asm : AEStronglyMeasurable (fun x ↦ spatialShift (hk k) v x - v x) volume :=
    (((locallyIntegrable_spatialShift_iff (hk k) v).mpr hv).sub hv).aestronglyMeasurable
  by_cases htop : eLpNorm (fun x ↦ spatialShift (hk k) v x - v x) 1 volume = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)]; exact le_top
  · have hgi : Integrable (fun x ↦ spatialShift (hk k) v x - v x) volume := ⟨hdiff_asm, by
      rw [hasFiniteIntegral_iff_eNorm, ← eLpNorm_one_eq_lintegral_eNorm hdiff_asm]
      exact lt_top_iff_ne_top.mpr htop⟩
    have hi0 := integrable_inner_of_locallyIntegrable hv hφ.contDiff.continuous hφ.hasCompactSupport
    have hi1 : Integrable (fun x ↦ inner ℝ (v x) (φ (x + hk k))) volume :=
      integrable_inner_of_locallyIntegrable hv
        (hφ.contDiff.continuous.comp (continuous_id.add continuous_const))
        (hφ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight (hk k)))
    have hi_sv := integrable_inner_of_locallyIntegrable
      ((locallyIntegrable_spatialShift_iff (hk k) v).mpr hv) hφ.contDiff.continuous
      hφ.hasCompactSupport
    have hsh : ∫ x : ℝ, inner ℝ (v x) (φ (x + hk k)) =
        ∫ x : ℝ, inner ℝ (spatialShift (hk k) v x) (φ x) := by
      simp_rw [spatialShift_apply]
      simpa [add_sub_cancel_right] using integral_add_right_eq_self
        (μ := (volume : Measure ℝ)) (fun y : ℝ ↦ inner ℝ (v (y - hk k)) (φ y)) (hk k)
    have heq : ∫ x : ℝ, inner ℝ (v x) ((((k : ℝ) + 1)⁻¹)⁻¹ • (φ (x + ((k : ℝ) + 1)⁻¹) - φ x)) =
        (hk k)⁻¹ * ∫ x : ℝ, inner ℝ (spatialShift (hk k) v x - v x) (φ x) := by
      change ∫ x : ℝ, inner ℝ (v x) ((hk k)⁻¹ • (φ (x + hk k) - φ x)) = _
      simp_rw [real_inner_smul_right]; rw [integral_const_mul]
      simp_rw [inner_sub_right]; rw [integral_sub hi1 hi0, hsh, ← integral_sub hi_sv hi0]
      simp_rw [← inner_sub_left]
    rw [heq, ENNReal.ofReal_mul (inv_nonneg.mpr (hhk_pos k).le),
      ENNReal.ofReal_inv_of_pos (hhk_pos k),
      eLpNorm_one_eq_lintegral_eNorm hgi.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hgi]
    exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (integral_mono
      ((hi_sv.sub hi0).congr (Filter.Eventually.of_forall fun x ↦ (inner_sub_left _ _ _).symm))
      hgi.norm fun x ↦ (le_abs_self _).trans
        (by simpa [Real.norm_eq_abs] using norm_real_inner_le_of_le_one (hφ.norm_le_one x))))
      zero_le

/-- **Difference-quotient duality identity** (`sSup` form): for every locally integrable profile
$v \in L^1_{\mathrm{loc}}(\mathbb{R}; \mathbb{R}^n)$,
$\mathrm{TV}(v) = \sup_{h > 0} h^{-1} \lVert \tau_h v - v \rVert_{L^1(\mathbb{R})}$. -/
theorem distributionalTV_eq_sSup {n : ℕ} {v : ℝ → EuclideanSpace ℝ (Fin n)}
    (hv : LocallyIntegrable v volume) :
    distributionalTV v =
      sSup ((fun h : ℝ ↦ (ENNReal.ofReal h)⁻¹ *
        eLpNorm (fun x ↦ spatialShift h v x - v x) 1 volume) '' Set.Ioi 0) := by
  refine le_antisymm (distributionalTV_le_sSup hv) (sSup_le ?_)
  rintro _ ⟨h, hh : 0 < h, rfl⟩
  by_cases htop : distributionalTV v = ⊤
  · rw [htop]; exact le_top
  · have htv := (ENNReal.ofReal_toReal htop).symm
    have hle := eLpNorm_spatialShift_sub_le_of_pos ENNReal.toReal_nonneg hh hv htv.le
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, mul_comm, ← htv] at hle
    exact (ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.mpr hh).ne' ENNReal.ofReal_ne_top).mpr hle

/-- **Difference-quotient duality identity** (`iSup` form): for every locally integrable profile
$v \in L^1_{\mathrm{loc}}(\mathbb{R}; \mathbb{R}^n)$,
$\mathrm{TV}(v) = \sup_{h > 0} h^{-1} \lVert \tau_h v - v \rVert_{L^1(\mathbb{R})}$. -/
theorem distributionalTV_eq_iSup {n : ℕ} {v : ℝ → EuclideanSpace ℝ (Fin n)}
    (hv : LocallyIntegrable v volume) :
    distributionalTV v =
      ⨆ h : {h : ℝ // 0 < h}, (ENNReal.ofReal (h : ℝ))⁻¹ *
        eLpNorm (fun x ↦ spatialShift (h : ℝ) v x - v x) 1 volume := by
  rw [distributionalTV_eq_sSup hv]
  refine le_antisymm (sSup_le ?_) (iSup_le fun ⟨h, hh⟩ ↦ le_sSup ⟨h, hh, rfl⟩)
  rintro _ ⟨h, hh, rfl⟩
  exact le_iSup (fun r : {r : ℝ // 0 < r} ↦ (ENNReal.ofReal (r : ℝ))⁻¹ *
    eLpNorm (fun x ↦ spatialShift (r : ℝ) v x - v x) 1 volume) ⟨h, hh⟩

end DistributionalTV

/-! ### Section 3: Weak Conservation Solutions, Lax Entropy BV Solutions, and Perturbations -/

section ConservationSolutions
/-- Distributional weak solution of $\partial_t u + \partial_x F(u) = 0$ on $D$. -/
def IsWeakConservationSolutionOn {n : ℕ} (D : Set (ℝ × ℝ))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  LocallyIntegrableOn u D volume ∧ LocallyIntegrableOn (F ∘ u) D volume ∧
    ∀ φ : ℝ × ℝ → ℝ, IsSmoothCompactTestOn D φ →
      ∫ p in D, (deriv (fun t ↦ φ (t, p.2)) p.1 • u p +
        deriv (fun x ↦ φ (p.1, x)) p.2 • F (u p)) = 0

/-- Distributional Lax entropy inequality $\partial_t \eta(u) + \partial_x q(u) \le 0$ in
$\mathcal{D}'(D)$. -/
def SatisfiesLaxEntropyIneqOn {E : Type*} (D : Set (ℝ × ℝ)) (η q : E → ℝ)
    (u : ℝ × ℝ → E) : Prop :=
  LocallyIntegrableOn (η ∘ u) D volume ∧ LocallyIntegrableOn (q ∘ u) D volume ∧
    ∀ φ : ℝ × ℝ → ℝ, IsNonnegSmoothCompactTestOn D φ →
      0 ≤ ∫ p in D, (η (u p) * deriv (fun t ↦ φ (t, p.2)) p.1 +
        q (u p) * deriv (fun x ↦ φ (p.1, x)) p.2)

/-- Weak Lax-entropy $\mathrm{BV}$ solution of $\partial_t u + \partial_x F(u) = 0$ on
$[0, \infty) \times \mathbb{R}$ taking values in $\Omega$ with finite Jordan total variation
(`eVariationOn`) on every time slice $t \ge 0$. -/
def IsLaxEntropyBVSolutionOn {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : ℝ → ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ t ≥ 0, ∀ x : ℝ, u t x ∈ Ω) ∧ (∀ t ≥ 0, eVariationOn (u t) Set.univ < ⊤) ∧
    IsWeakConservationSolutionOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) F (Function.uncurry u) ∧
    ∀ η q : EuclideanSpace ℝ (Fin n) → ℝ, IsLaxConvexEntropyPairOn Ω F η q →
      SatisfiesLaxEntropyIneqOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) η q (Function.uncurry u)

/-- Admissible state perturbation $u \in L^1_{\mathrm{loc}}(\mathbb{R}; \Omega)$ with
$u - \bar{u} \in L^1(\mathbb{R}; \mathbb{R}^n)$. -/
def IsIntegrableStatePerturbation {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (uBar : EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  LocallyIntegrable u volume ∧ (∀ᵐ x : ℝ, u x ∈ Ω) ∧ Integrable (fun x ↦ u x - uBar) volume

section SolutionsAPI
variable {n : ℕ} {D : Set (ℝ × ℝ)} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {u : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {v : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
  {uBar : EuclideanSpace ℝ (Fin n)} {w : ℝ → EuclideanSpace ℝ (Fin n)}
/-- Definitional characterization of `IsWeakConservationSolutionOn`. -/
@[grind =] lemma isWeakConservationSolutionOn_iff :
    IsWeakConservationSolutionOn D F u ↔
      LocallyIntegrableOn u D volume ∧ LocallyIntegrableOn (F ∘ u) D volume ∧
        ∀ φ : ℝ × ℝ → ℝ, IsSmoothCompactTestOn D φ →
          ∫ p in D, (deriv (fun t ↦ φ (t, p.2)) p.1 • u p +
            deriv (fun x ↦ φ (p.1, x)) p.2 • F (u p)) = 0 := Iff.rfl
section WeakProj
variable (h : IsWeakConservationSolutionOn D F u)
include h
/-- Local integrability of the state $u$ for a weak conservation solution. -/
lemma IsWeakConservationSolutionOn.locallyIntegrableOn_state : LocallyIntegrableOn u D volume := h.1
/-- Local integrability of the flux $F \circ u$ for a weak conservation solution. -/
lemma IsWeakConservationSolutionOn.locallyIntegrableOn_flux :
    LocallyIntegrableOn (F ∘ u) D volume := h.2.1
/-- Distributional weak conservation identity against smooth compactly supported tests on $D$. -/
lemma IsWeakConservationSolutionOn.weak_eq {φ : ℝ × ℝ → ℝ} (hφ : IsSmoothCompactTestOn D φ) :
    ∫ p in D, (deriv (fun t ↦ φ (t, p.2)) p.1 • u p +
      deriv (fun x ↦ φ (p.1, x)) p.2 • F (u p)) = 0 := h.2.2 φ hφ
end WeakProj

/-- Definitional characterization of `IsLaxEntropyBVSolutionOn`. -/
@[grind =] lemma isLaxEntropyBVSolutionOn_iff :
    IsLaxEntropyBVSolutionOn Ω F v ↔
      (∀ t ≥ 0, ∀ x : ℝ, v t x ∈ Ω) ∧ (∀ t ≥ 0, eVariationOn (v t) Set.univ < ⊤) ∧
        IsWeakConservationSolutionOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) F (Function.uncurry v) ∧
        ∀ η q : EuclideanSpace ℝ (Fin n) → ℝ, IsLaxConvexEntropyPairOn Ω F η q →
          SatisfiesLaxEntropyIneqOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) η q (Function.uncurry v) :=
  Iff.rfl
section BVProj
variable (h : IsLaxEntropyBVSolutionOn Ω F v)
include h
/-- A Lax entropy $\mathrm{BV}$ solution takes values in $\Omega$ for all $t \ge 0$. -/
lemma IsLaxEntropyBVSolutionOn.mem_stateDomain {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : v t x ∈ Ω :=
  h.1 t ht x
/-- Finite spatial Jordan variation on every time slice $t \ge 0$. -/
lemma IsLaxEntropyBVSolutionOn.eVariationOn_lt_top {t : ℝ} (ht : 0 ≤ t) :
    eVariationOn (v t) Set.univ < ⊤ := h.2.1 t ht
/-- Every Lax entropy $\mathrm{BV}$ solution is a weak conservation solution. -/
lemma IsLaxEntropyBVSolutionOn.isWeakConservationSolutionOn :
    IsWeakConservationSolutionOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) F (Function.uncurry v) := h.2.2.1
/-- Every Lax entropy $\mathrm{BV}$ solution satisfies each convex Lax entropy inequality. -/
lemma IsLaxEntropyBVSolutionOn.satisfiesLaxEntropyIneqOn {η q : EuclideanSpace ℝ (Fin n) → ℝ}
    (hηq : IsLaxConvexEntropyPairOn Ω F η q) :
    SatisfiesLaxEntropyIneqOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) η q (Function.uncurry v) :=
  h.2.2.2 η q hηq
end BVProj

/-- Definitional characterization of `IsIntegrableStatePerturbation`. -/
@[grind =] lemma isIntegrableStatePerturbation_iff :
    IsIntegrableStatePerturbation Ω uBar w ↔
      LocallyIntegrable w volume ∧ (∀ᵐ x : ℝ, w x ∈ Ω) ∧
        Integrable (fun x ↦ w x - uBar) volume := Iff.rfl
section PertProj
variable (h : IsIntegrableStatePerturbation Ω uBar w)
include h
/-- Local integrability of an integrable state perturbation. -/
lemma IsIntegrableStatePerturbation.locallyIntegrable : LocallyIntegrable w volume := h.1
/-- Almost-everywhere membership in $\Omega$ for an integrable state perturbation. -/
lemma IsIntegrableStatePerturbation.ae_mem_stateDomain : ∀ᵐ x : ℝ, w x ∈ Ω := h.2.1
/-- Integrability of $u - \bar{u}$ for an integrable state perturbation. -/
lemma IsIntegrableStatePerturbation.integrable_sub : Integrable (fun x ↦ w x - uBar) volume := h.2.2
end PertProj
end SolutionsAPI

section LaxEntropyIneqAPI
variable {E : Type*} {D : Set (ℝ × ℝ)} {η q : E → ℝ} {u : ℝ × ℝ → E}
/-- Definitional characterization of `SatisfiesLaxEntropyIneqOn`. -/
@[grind =] lemma satisfiesLaxEntropyIneqOn_iff :
    SatisfiesLaxEntropyIneqOn D η q u ↔
      LocallyIntegrableOn (η ∘ u) D volume ∧ LocallyIntegrableOn (q ∘ u) D volume ∧
        ∀ φ : ℝ × ℝ → ℝ, IsNonnegSmoothCompactTestOn D φ →
          0 ≤ ∫ p in D, (η (u p) * deriv (fun t ↦ φ (t, p.2)) p.1 +
            q (u p) * deriv (fun x ↦ φ (p.1, x)) p.2) := Iff.rfl
section EntIneqProj
variable (h : SatisfiesLaxEntropyIneqOn D η q u)
include h
/-- Local integrability of $\eta \circ u$ on $D$. -/
lemma SatisfiesLaxEntropyIneqOn.locallyIntegrableOn_entropy :
    LocallyIntegrableOn (η ∘ u) D volume := h.1
/-- Local integrability of $q \circ u$ on $D$. -/
lemma SatisfiesLaxEntropyIneqOn.locallyIntegrableOn_entropyFlux :
    LocallyIntegrableOn (q ∘ u) D volume := h.2.1
/-- Distributional Lax entropy inequality against nonnegative smooth compactly supported tests. -/
lemma SatisfiesLaxEntropyIneqOn.entropy_ineq {φ : ℝ × ℝ → ℝ}
    (hφ : IsNonnegSmoothCompactTestOn D φ) :
    0 ≤ ∫ p in D, (η (u p) * deriv (fun t ↦ φ (t, p.2)) p.1 +
      q (u p) * deriv (fun x ↦ φ (p.1, x)) p.2) := h.2.2 φ hφ
end EntIneqProj
end LaxEntropyIneqAPI
end ConservationSolutions

/-! ### Section 4: Characteristic Shear and Traveling-Wave Weak Solutions -/

section CharacteristicShear
/-- Space-time characteristic shear $(t, x) \mapsto (t, x - c t)$ as a measurable equivalence. -/
def characteristicShear (c : ℝ) : ℝ × ℝ ≃ᵐ ℝ × ℝ where
  toEquiv := ⟨fun p ↦ (p.1, p.2 - c * p.1), fun p ↦ (p.1, p.2 + c * p.1),
    fun p ↦ by ext <;> simp, fun p ↦ by ext <;> simp⟩
  measurable_toFun :=
    measurable_fst.prodMk (measurable_snd.sub (measurable_const.mul measurable_fst))
  measurable_invFun :=
    measurable_fst.prodMk (measurable_snd.add (measurable_const.mul measurable_fst))
/-- Forward evaluation formula for `characteristicShear`. -/
@[simp, grind =] lemma characteristicShear_apply (c : ℝ) (p : ℝ × ℝ) :
    characteristicShear c p = (p.1, p.2 - c * p.1) := rfl
/-- Inverse evaluation formula for `characteristicShear`. -/
@[simp, grind =] lemma characteristicShear_symm_apply (c : ℝ) (p : ℝ × ℝ) :
    (characteristicShear c).symm p = (p.1, p.2 + c * p.1) := rfl

/-- `characteristicShear` preserves two-dimensional Lebesgue measure. -/
theorem measurePreserving_characteristicShear (c : ℝ) :
    MeasurePreserving (characteristicShear c) volume volume := by
  rw [Measure.volume_eq_prod]
  exact (MeasurePreserving.id volume).skew_product
    (measurable_snd.sub (measurable_const.mul measurable_fst))
    (Filter.Eventually.of_forall fun t ↦ (measurePreserving_sub_right volume (c * t)).map_eq)

/-- The characteristic coordinate $(t, x) \mapsto x - c t$ is quasi-measure-preserving. -/
theorem quasiMeasurePreserving_characteristicShear (c : ℝ) :
    QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ p.2 - c * p.1) volume volume :=
  (Measure.volume_eq_prod (α := ℝ) (β := ℝ) ▸ Measure.quasiMeasurePreserving_snd).comp
    (measurePreserving_characteristicShear c).quasiMeasurePreserving

private lemma deriv_fst_eq_fderiv_real {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hd : DifferentiableAt ℝ φ p) :
    deriv (fun t ↦ φ (t, p.2)) p.1 = fderiv ℝ φ p (1, 0) :=
  (hd.hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
private lemma deriv_snd_eq_fderiv_real {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hd : DifferentiableAt ℝ φ p) :
    deriv (fun x ↦ φ (p.1, x)) p.2 = fderiv ℝ φ p (0, 1) :=
  (hd.hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
private lemma integrable_traveling_weak {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ × ℝ → ℝ} (c : ℝ) (hφ : IsSmoothCompactTestOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) φ)
    {g : ℝ → E} (hg_asm : AEStronglyMeasurable g volume) {C : ℝ}
    (hg_bd : ∀ᵐ x ∂volume, ‖g x‖ ≤ C) :
    Integrable (fun p : ℝ × ℝ ↦
      (deriv (fun t ↦ φ (t, p.2)) p.1 + c * deriv (fun x ↦ φ (p.1, x)) p.2) •
        g (p.2 - c * p.1)) volume := by
  have hqp := quasiMeasurePreserving_characteristicShear c
  exact ((integrable_deriv_t_smoothCompactTest hφ).add
    ((integrable_deriv_x_smoothCompactTest hφ).const_mul c)).smul_of_top_left
    (memLp_top_of_bound (hg_asm.comp_quasiMeasurePreserving hqp) C
      (hqp.tendsto_ae.eventually hg_bd))

/-- Every essentially bounded measurable profile $g : \mathbb{R} \to E$ transported at constant
speed $c$ has vanishing weak transport pairing against any `IsSmoothCompactTestOn` on
$(0, \infty) \times \mathbb{R}$. -/
theorem integral_traveling_weak_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {φ : ℝ × ℝ → ℝ} (c : ℝ)
    (hφ : IsSmoothCompactTestOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) φ)
    {g : ℝ → E} (hg_asm : AEStronglyMeasurable g volume) {C : ℝ}
    (hg_bd : ∀ᵐ x ∂volume, ‖g x‖ ≤ C) :
    ∫ p in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ),
      (deriv (fun t ↦ φ (t, p.2)) p.1 + c * deriv (fun x ↦ φ (p.1, x)) p.2) •
        g (p.2 - c * p.1) = 0 := by
  let sh := characteristicShear c
  have hmp := measurePreserving_characteristicShear c
  have hφ1 : ContDiff ℝ 1 φ := hφ.contDiff.of_le (by simp)
  let F : ℝ × ℝ → E := fun p ↦
    (deriv (fun t ↦ φ (t, p.2)) p.1 + c * deriv (fun x ↦ φ (p.1, x)) p.2) • g (p.2 - c * p.1)
  have hout : ∀ p ∉ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ), F p = 0 := fun p hp ↦ by
    have h0 : φ =ᶠ[nhds p] 0 := Filter.eventually_of_mem
      ((isClosed_tsupport φ).isOpen_compl.mem_nhds fun hm ↦ hp (hφ.tsupport_subset hm))
      fun _ hr ↦ Classical.byContradiction fun hne ↦ hr (subset_tsupport φ hne)
    have hd := hφ1.differentiable one_ne_zero p
    simp only [F, deriv_fst_eq_fderiv_real hd, deriv_snd_eq_fderiv_real hd, h0.fderiv_eq]; simp
  have hint' : Integrable (fun p ↦ F (sh.symm p)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hmp.symm.integrable_comp_emb sh.symm.measurableEmbedding).mpr
      (integrable_traveling_weak c hφ hg_asm hg_bd)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hout, ← hmp.symm.integral_comp' (g := F),
    Measure.volume_eq_prod, integral_prod_symm _ hint']
  have hslice : ∀ y : ℝ, ∫ t : ℝ, F (sh.symm (t, y)) = 0 := fun y ↦ by
    let ψ : ℝ → ℝ := fun t ↦ φ (t, y + c * t)
    have hψ_deriv : ∀ t, HasDerivAt ψ
        (deriv (fun s ↦ φ (s, y + c * t)) t + c * deriv (fun x ↦ φ (t, x)) (y + c * t)) t :=
      fun t ↦ by
        have hd := hφ1.differentiable one_ne_zero (t, y + c * t)
        refine (hd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk
          (by simpa using ((hasDerivAt_id t).const_mul c).const_add y))).congr_deriv ?_
        rw [deriv_fst_eq_fderiv_real hd, deriv_snd_eq_fderiv_real hd,
          show ((1 : ℝ), c) = (1, 0) + c • (0, 1) by ext <;> simp, map_add, map_smul, smul_eq_mul]
    simp_rw [show ∀ t, F (sh.symm (t, y)) = deriv ψ t • g y from fun t ↦ by
      simp only [F, sh, characteristicShear_symm_apply, add_sub_cancel_right, (hψ_deriv t).deriv]]
    have hψ_cs : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact
      (hφ.hasCompactSupport.isCompact.image continuous_fst) fun t ht ↦
        ⟨(t, y + c * t), subset_tsupport φ ht, rfl⟩
    rw [integral_smul_const, integral_deriv_eq_zero_of_hasCompactSupport (g := ψ)
      (hφ1.comp (by fun_prop)) hψ_cs, zero_smul]
  simp_rw [hslice, integral_zero]

/-- Weak space-time pairing of a unit-speed traveling profile with a constant offset vanishes
against every `IsSmoothCompactTestOn` on $(0, \infty) \times \mathbb{R}$. -/
theorem integral_deriv_traveling_add_const_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {φ : ℝ × ℝ → ℝ}
    (hφ : IsSmoothCompactTestOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) φ)
    {g : ℝ → E} (hg_asm : AEStronglyMeasurable g volume) {C : ℝ}
    (hg_bd : ∀ᵐ s ∂volume, ‖g s‖ ≤ C) (d : E) :
    ∫ p in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ),
      (deriv (fun t ↦ φ (t, p.2)) p.1 • g (p.2 - p.1) +
        deriv (fun x ↦ φ (p.1, x)) p.2 • (g (p.2 - p.1) + d)) = 0 := by
  simp_rw [show ∀ p : ℝ × ℝ,
      deriv (fun t ↦ φ (t, p.2)) p.1 • g (p.2 - p.1) +
        deriv (fun x ↦ φ (p.1, x)) p.2 • (g (p.2 - p.1) + d) =
      (deriv (fun t ↦ φ (t, p.2)) p.1 + 1 * deriv (fun x ↦ φ (p.1, x)) p.2) • g (p.2 - 1 * p.1) +
        deriv (fun x ↦ φ (p.1, x)) p.2 • d from
    fun _ ↦ by simp only [one_mul, smul_add, add_smul, add_assoc]]
  rw [integral_add (integrable_traveling_weak 1 hφ hg_asm hg_bd).integrableOn
      ((integrable_deriv_x_smoothCompactTest hφ).smul_const d).integrableOn,
    integral_traveling_weak_zero 1 hφ hg_asm hg_bd, integral_smul_const,
    integral_deriv_x_smoothCompactTest_eq_zero hφ, zero_smul, add_zero]

end CharacteristicShear

/-! ### Section 5: Concrete $2 \times 2$ Burgers--Advection System and Predicate Witnesses -/

section BurgersAdvectionWitnesses
/-- Open left half-plane $\Omega = \{u \in \mathbb{R}^2 \mid u_0 < 0\}$ for Burgers--advection. -/
def burgersAdvectionDomain : Set (EuclideanSpace ℝ (Fin 2)) := {u | u 0 < 0}
/-- Membership characterization for `burgersAdvectionDomain`. -/
@[simp, grind =] lemma mem_burgersAdvectionDomain_iff {u : EuclideanSpace ℝ (Fin 2)} :
    u ∈ burgersAdvectionDomain ↔ u 0 < 0 := Iff.rfl
/-- Decoupled $2 \times 2$ Burgers--advection flux $F(u_0, u_1) = (\frac{1}{2} u_0^2, u_1)$. -/
noncomputable def burgersAdvectionFlux (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ((1 / 2 : ℝ) * u 0 ^ 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    u 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
/-- Pointwise evaluation formula for `burgersAdvectionFlux`. -/
@[simp, grind =] lemma burgersAdvectionFlux_apply (u : EuclideanSpace ℝ (Fin 2)) :
    burgersAdvectionFlux u = ((1 / 2 : ℝ) * u 0 ^ 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      u 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := rfl
/-- Characteristic wave speeds $\lambda_0(u) = u_0$ and $\lambda_1(u) = 1$. -/
def burgersAdvectionEigval (i : Fin 2) (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if i = 0 then u 0 else 1
/-- Pointwise evaluation formula for `burgersAdvectionEigval`. -/
@[simp, grind =] lemma burgersAdvectionEigval_apply (i : Fin 2) (u : EuclideanSpace ℝ (Fin 2)) :
    burgersAdvectionEigval i u = if i = 0 then u 0 else 1 := rfl
/-- Standard orthonormal characteristic eigenvector fields $r_i(u) = l_i(u) = e_i$. -/
noncomputable def burgersAdvectionEigvec (i : Fin 2) (_ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single i (1 : ℝ)
/-- Pointwise evaluation formula for `burgersAdvectionEigvec`. -/
@[simp, grind =] lemma burgersAdvectionEigvec_apply (i : Fin 2) (u : EuclideanSpace ℝ (Fin 2)) :
    burgersAdvectionEigvec i u = EuclideanSpace.single i (1 : ℝ) := rfl
/-- Quadratic convex entropy $\eta(u) = \frac{1}{2}(u_0^2 + u_1^2)$. -/
noncomputable def burgersAdvectionEntropy (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * u 0 ^ 2 + (1 / 2 : ℝ) * u 1 ^ 2
/-- Pointwise evaluation formula for `burgersAdvectionEntropy`. -/
@[simp, grind =] lemma burgersAdvectionEntropy_apply (u : EuclideanSpace ℝ (Fin 2)) :
    burgersAdvectionEntropy u = (1 / 2 : ℝ) * u 0 ^ 2 + (1 / 2 : ℝ) * u 1 ^ 2 := rfl
/-- Associated entropy flux $q(u) = \frac{1}{3} u_0^3 + \frac{1}{2} u_1^2$. -/
noncomputable def burgersAdvectionEntropyFlux (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 3 : ℝ) * u 0 ^ 3 + (1 / 2 : ℝ) * u 1 ^ 2
/-- Pointwise evaluation formula for `burgersAdvectionEntropyFlux`. -/
@[simp, grind =] lemma burgersAdvectionEntropyFlux_apply (u : EuclideanSpace ℝ (Fin 2)) :
    burgersAdvectionEntropyFlux u = (1 / 3 : ℝ) * u 0 ^ 3 + (1 / 2 : ℝ) * u 1 ^ 2 := rfl

/-- Fréchet derivative of `burgersAdvectionFlux`. -/
theorem hasFDerivAt_burgersAdvectionFlux (u : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt burgersAdvectionFlux
      ((u 0 • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))).smulRight
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) u := by
  unfold burgersAdvectionFlux
  exact (((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := u)).pow 2).const_mul
      (1 / 2 : ℝ)).congr_fderiv (by ext v; simp; ring) |>.smul_const _).add
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt).smul_const _)

/-- The $2 \times 2$ Burgers--advection system on $\{u_0 < 0\}$ is strictly hyperbolic. -/
theorem isStrictlyHyperbolicOn_burgersAdvection :
    IsStrictlyHyperbolicOn burgersAdvectionDomain burgersAdvectionFlux
      burgersAdvectionEigval burgersAdvectionEigvec burgersAdvectionEigvec := by
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := (3 : ℕ∞))
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff (n := (3 : ℕ∞))
  refine ⟨isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const,
    (((contDiff_const.mul (hp0.pow 2)).smul contDiff_const).add
      (hp1.smul contDiff_const)).contDiffOn,
    fun i ↦ by fin_cases i
               exacts [(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffOn,
                 contDiffOn_const],
    fun _ ↦ contDiffOn_const, fun _ ↦ contDiffOn_const, fun u hu i j hij ↦ by
      fin_cases i <;> fin_cases j
      exacts [absurd rfl hij.ne, by simpa using hu.trans zero_lt_one,
        absurd hij (by decide), absurd rfl hij.ne],
    fun u _ i ↦ by rw [(hasFDerivAt_burgersAdvectionFlux u).fderiv]
                   fin_cases i <;> ext k <;> fin_cases k <;> simp,
    fun u _ i w ↦ by rw [(hasFDerivAt_burgersAdvectionFlux u).fderiv]
                     fin_cases i <;> simp [EuclideanSpace.inner_single_left],
    fun _ _ _ ↦ by simp,
    fun _ _ i j ↦ by fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.inner_single_left]⟩

/-- The Burgers--advection state domain $\{u_0 < 0\}$ is nonempty. -/
theorem burgersAdvectionDomain_nonempty : burgersAdvectionDomain.Nonempty :=
  ⟨-EuclideanSpace.single 0 1, by simp⟩
/-- The first characteristic family of Burgers--advection is genuinely nonlinear. -/
theorem isLaxGenuinelyNonlinearOn_burgersAdvection :
    IsLaxGenuinelyNonlinearOn burgersAdvectionDomain burgersAdvectionEigval
      burgersAdvectionEigvec 0 := fun u _ ↦ by
  have hf : fderiv ℝ (burgersAdvectionEigval 0) u = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.fderiv
  simp [hf]
/-- The second characteristic family of Burgers--advection is linearly degenerate. -/
theorem isLinearlyDegenerateOn_burgersAdvection :
    IsLinearlyDegenerateOn burgersAdvectionDomain burgersAdvectionEigval
      burgersAdvectionEigvec 1 := fun _ _ ↦ by
  simp [show burgersAdvectionEigval 1 = fun _ ↦ (1 : ℝ) from rfl]
/-- The $2 \times 2$ Burgers--advection system satisfies the Lax characteristic dichotomy. -/
theorem hasLaxDichotomyOn_burgersAdvection :
    HasLaxDichotomyOn burgersAdvectionDomain burgersAdvectionEigval burgersAdvectionEigvec :=
  fun i ↦ by fin_cases i
             exacts [Or.inl isLaxGenuinelyNonlinearOn_burgersAdvection,
               Or.inr isLinearlyDegenerateOn_burgersAdvection]

private lemma hasFDerivAt_burgersAdvectionEntropy (u : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt burgersAdvectionEntropy
      (u 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        u 1 • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u := by
  let p := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2)
  unfold burgersAdvectionEntropy
  exact (((((p 0).hasFDerivAt (x := u)).pow 2).const_mul (1 / 2 : ℝ)).add
    ((((p 1).hasFDerivAt (x := u)).pow 2).const_mul (1 / 2 : ℝ))).congr_fderiv
    (by ext v; simp [p]; ring)
private lemma hasFDerivAt_fderiv_burgersAdvectionEntropy (u : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fderiv ℝ burgersAdvectionEntropy)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) u := by
  let p := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2)
  rw [show fderiv ℝ burgersAdvectionEntropy = fun w ↦ w 0 • p 0 + w 1 • p 1 by
    ext w v; rw [(hasFDerivAt_burgersAdvectionEntropy w).fderiv]]
  exact (((p 0).hasFDerivAt (x := u)).smul_const (p 0)).add
    (((p 1).hasFDerivAt (x := u)).smul_const (p 1))

/-- `(burgersAdvectionEntropy, burgersAdvectionEntropyFlux)` is a convex Lax entropy pair. -/
theorem isLaxConvexEntropyPairOn_burgersAdvection :
    IsLaxConvexEntropyPairOn burgersAdvectionDomain burgersAdvectionFlux
      burgersAdvectionEntropy burgersAdvectionEntropyFlux := by
  let p := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2)
  have hq : ∀ u, HasFDerivAt burgersAdvectionEntropyFlux (u 0 ^ 2 • p 0 + u 1 • p 1) u := fun u ↦ by
    unfold burgersAdvectionEntropyFlux
    exact (((((p 0).hasFDerivAt (x := u)).pow 3).const_mul (1 / 3 : ℝ)).add
      ((((p 1).hasFDerivAt (x := u)).pow 2).const_mul (1 / 2 : ℝ))).congr_fderiv
      (by ext v; simp [p]; ring)
  refine ⟨isOpen_lt (p 0).continuous continuous_const,
    ((contDiff_const.mul ((p 0).contDiff.pow 2)).add
      (contDiff_const.mul ((p 1).contDiff.pow 2))).contDiffOn,
    ((contDiff_const.mul ((p 0).contDiff.pow 3)).add
      (contDiff_const.mul ((p 1).contDiff.pow 2))).contDiffOn,
    fun u _ ↦ ⟨(hasFDerivAt_burgersAdvectionFlux u).differentiableAt,
      (hasFDerivAt_burgersAdvectionEntropy u).differentiableAt, (hq u).differentiableAt,
      fun v ↦ by rw [(hq u).fderiv, (hasFDerivAt_burgersAdvectionEntropy u).fderiv,
        (hasFDerivAt_burgersAdvectionFlux u).fderiv]; simp [p]; ring⟩,
    fun u _ v ↦ by
      rw [(hasFDerivAt_fderiv_burgersAdvectionEntropy u).fderiv]
      simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
      exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)⟩

/-- `(burgersAdvectionEntropy, burgersAdvectionEntropyFlux)` is a system entropy pair. -/
theorem isSystemEntropyPairOn_burgersAdvection :
    IsSystemEntropyPairOn burgersAdvectionDomain burgersAdvectionFlux
      burgersAdvectionEntropy burgersAdvectionEntropyFlux :=
  isLaxConvexEntropyPairOn_burgersAdvection.isSystemEntropyPairOn

/-- Non-tautology witness refuting `IsStrictlyHyperbolicOn`. -/
theorem exists_not_isStrictlyHyperbolicOn :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2))) (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (ev : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (r l : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      ¬ IsStrictlyHyperbolicOn Ω F ev r l :=
  ⟨Set.univ, 0, 0, 0, 0, fun h ↦ by simpa using h.norm_rightEigvec (u := 0) (Set.mem_univ _) 0⟩
/-- Non-tautology witness refuting `IsLaxGenuinelyNonlinearOn`. -/
theorem exists_not_isLaxGenuinelyNonlinearOn :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2))) (ev : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (r : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (i : Fin 2),
      ¬ IsLaxGenuinelyNonlinearOn Ω ev r i :=
  let ⟨u, hu⟩ := burgersAdvectionDomain_nonempty
  ⟨burgersAdvectionDomain, burgersAdvectionEigval, burgersAdvectionEigvec, 1,
    fun h ↦ h u hu (isLinearlyDegenerateOn_burgersAdvection u hu)⟩
/-- Non-tautology witness refuting `IsLinearlyDegenerateOn`. -/
theorem exists_not_isLinearlyDegenerateOn :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2))) (ev : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (r : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (i : Fin 2),
      ¬ IsLinearlyDegenerateOn Ω ev r i :=
  let ⟨u, hu⟩ := burgersAdvectionDomain_nonempty
  ⟨burgersAdvectionDomain, burgersAdvectionEigval, burgersAdvectionEigvec, 0,
    fun h ↦ isLaxGenuinelyNonlinearOn_burgersAdvection u hu (h u hu)⟩
/-- Non-tautology witness refuting `HasLaxDichotomyOn`. -/
theorem exists_not_hasLaxDichotomyOn :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2))) (ev : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (r : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      ¬ HasLaxDichotomyOn Ω ev r := by
  let ev : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ u ↦ u 0 ^ 2
  let r : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun i _ ↦ EuclideanSpace.single i 1
  refine ⟨Set.univ, ev, r, fun h ↦ ?_⟩
  have hdf : ∀ u, charNonlinearityFactor ev r 0 u = 2 * u 0 := fun u ↦ by
    have hd : HasFDerivAt (ev 0) ((2 * u 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) u :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := u)).pow 2).congr_fderiv
        (by ext v; simp)
    rw [charNonlinearityFactor_apply, hd.fderiv]; simp [r]
  rcases h 0 with hgnl | hld
  · exact hgnl 0 (Set.mem_univ _) (by rw [hdf]; simp)
  · have h1 := hld (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (Set.mem_univ _)
    rw [hdf] at h1; simp at h1
/-- Non-tautology witness refuting `IsSystemEntropyPairOn`. -/
theorem exists_not_isSystemEntropyPairOn :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2))) (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (η q : EuclideanSpace ℝ (Fin 2) → ℝ), ¬ IsSystemEntropyPairOn Ω F η q := by
  let e1 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  refine ⟨Set.univ, burgersAdvectionFlux, burgersAdvectionEntropy, fun _ ↦ 0, fun h ↦ ?_⟩
  have hcompat := h.fderiv_entropyFlux_eq (u := e1) (Set.mem_univ _) e1
  rw [(hasFDerivAt_const (0 : ℝ) e1).fderiv, (hasFDerivAt_burgersAdvectionEntropy e1).fderiv,
    (hasFDerivAt_burgersAdvectionFlux e1).fderiv] at hcompat; simp [e1] at hcompat
/-- Non-tautology witness refuting `IsLaxConvexEntropyPairOn` via concave entropy $-\eta$. -/
theorem exists_not_isLaxConvexEntropyPairOn :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2))) (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (η q : EuclideanSpace ℝ (Fin 2) → ℝ), ¬ IsLaxConvexEntropyPairOn Ω F η q := by
  let e0 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  refine ⟨burgersAdvectionDomain, burgersAdvectionFlux,
    -burgersAdvectionEntropy, -burgersAdvectionEntropyFlux, fun h ↦ ?_⟩
  have heq : fderiv ℝ (-burgersAdvectionEntropy) = -fderiv ℝ burgersAdvectionEntropy := by
    ext w; rw [Pi.neg_apply, (hasFDerivAt_burgersAdvectionEntropy w).neg.fderiv,
      (hasFDerivAt_burgersAdvectionEntropy w).fderiv]
  have hnn := h.hessian_nonneg (show -e0 ∈ burgersAdvectionDomain by simp [e0]) e0
  rw [heq, (hasFDerivAt_fderiv_burgersAdvectionEntropy (-e0)).neg.fderiv] at hnn
  simp [e0] at hnn; linarith

/-- Positive nontrivial witness for `IsAdmissibleTVTest`. -/
theorem exists_isAdmissibleTVTest :
    ∃ φ : {φ : ℝ → EuclideanSpace ℝ (Fin 2) // φ 0 ≠ 0}, IsAdmissibleTVTest φ.val := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  refine ⟨⟨fun x ↦ b x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ), by
      simp [b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)]⟩,
    b.contDiff.smul contDiff_const, b.hasCompactSupport.smul_right, fun x ↦ by
      rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_of_nonneg b.nonneg]
      exact b.le_one⟩
/-- Non-tautology witness refuting `IsAdmissibleTVTest`. -/
theorem exists_not_isAdmissibleTVTest :
    ∃ φ : ℝ → EuclideanSpace ℝ (Fin 2), ¬ IsAdmissibleTVTest φ :=
  ⟨fun _ ↦ EuclideanSpace.single (0 : Fin 2) (2 : ℝ), fun h ↦ by
    have hb := h.norm_le_one 0
    rw [PiLp.norm_single, Real.norm_of_nonneg (by positivity)] at hb; norm_num at hb⟩

private lemma integral_contDiffBump_pos_real {c : ℝ} (b : ContDiffBump c) : 0 < ∫ t : ℝ, b t :=
  integral_pos_of_integrable_nonneg_ne_zero b.continuous
    (b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport) (fun _ ↦ b.nonneg)
    (by rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]; exact one_ne_zero)
private lemma exists_nonnegSmoothCompactTestOn_integral_fst_lt_zero :
    ∃ φ : {φ : ℝ × ℝ → ℝ // IsNonnegSmoothCompactTestOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) φ},
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ),
        p.1 * deriv (fun t ↦ φ.val (t, p.2)) p.1 < 0 := by
  let bt : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by positivity, by norm_num⟩
  let bx : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by positivity, by norm_num⟩
  have hbt_cd : ContDiff ℝ ∞ (bt : ℝ → ℝ) := bt.contDiff
  have hbt_ts : tsupport (bt : ℝ → ℝ) ⊆ Set.Ioi (0 : ℝ) := by
    rw [bt.tsupport_eq]; intro t ht; rw [Metric.mem_closedBall, Real.dist_eq] at ht
    exact Set.mem_Ioi.mpr (by linarith [(abs_le.mp ht).1])
  refine ⟨⟨fun p : ℝ × ℝ ↦ bt p.1 * bx p.2, isNonnegSmoothCompactTestOn_mul hbt_cd
    bt.hasCompactSupport (fun _ ↦ bt.nonneg) hbt_ts bx.contDiff bx.hasCompactSupport
    (fun _ ↦ bx.nonneg)⟩, ?_⟩
  simp_rw [show ∀ p : ℝ × ℝ, deriv (fun t ↦ bt t * bx p.2) p.1 = deriv bt p.1 * bx p.2 from
    fun p ↦ (((hbt_cd.of_le (by simp)).differentiable one_ne_zero p.1).hasDerivAt.mul_const
      (bx p.2)).deriv]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ by
      have h0 : (bt : ℝ → ℝ) =ᶠ[nhds p.1] 0 := Filter.eventually_of_mem
        ((isClosed_tsupport bt).isOpen_compl.mem_nhds fun hm ↦ hp ⟨hbt_ts hm, trivial⟩)
        fun _ hy ↦ Classical.byContradiction fun hne ↦ hy (subset_tsupport bt hne)
      simp [h0.deriv_eq],
    show (fun p : ℝ × ℝ ↦ p.1 * (deriv bt p.1 * bx p.2)) =
      fun p ↦ (p.1 * deriv bt p.1) * bx p.2 from funext fun _ ↦ by ring,
    Measure.volume_eq_prod, integral_prod_mul (f := fun t ↦ t * deriv bt t) (g := bx),
    integral_mul_deriv_eq_neg_integral (hbt_cd.of_le (by simp)) bt.hasCompactSupport]
  nlinarith [integral_contDiffBump_pos_real bt, integral_contDiffBump_pos_real bx]

/-- Non-tautology witness refuting `IsWeakConservationSolutionOn`. -/
theorem exists_not_isWeakConservationSolutionOn :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (u : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)),
      ¬ IsWeakConservationSolutionOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) F u := by
  obtain ⟨⟨φ, hφ⟩, hneg⟩ := exists_nonnegSmoothCompactTestOn_integral_fst_lt_zero
  refine ⟨0, fun p ↦ p.1 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ), fun h ↦ ?_⟩
  have hz := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (h.weak_eq hφ.isSmoothCompactTestOn)
  simp only [Pi.zero_apply, smul_zero, add_zero, ← mul_smul, mul_comm _ (_ : ℝ),
    integral_smul_const, PiLp.smul_apply, PiLp.single_apply, ite_true, smul_eq_mul,
    PiLp.zero_apply] at hz; linarith
/-- Non-tautology witness refuting `SatisfiesLaxEntropyIneqOn`. -/
theorem exists_not_satisfiesLaxEntropyIneqOn :
    ∃ (η q : ℝ → ℝ) (u : ℝ × ℝ → ℝ),
      ¬ SatisfiesLaxEntropyIneqOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) η q u := by
  obtain ⟨⟨φ, hφ⟩, hneg⟩ := exists_nonnegSmoothCompactTestOn_integral_fst_lt_zero
  refine ⟨id, 0, Prod.fst, fun h ↦ ?_⟩
  have hineq := h.entropy_ineq hφ
  simp only [id_eq, Pi.zero_apply, zero_mul, add_zero] at hineq; linarith
/-- Non-tautology witness refuting `IsLaxEntropyBVSolutionOn`. -/
theorem exists_not_isLaxEntropyBVSolutionOn :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2))) (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (u : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)), ¬ IsLaxEntropyBVSolutionOn Ω F u :=
  ⟨burgersAdvectionDomain, burgersAdvectionFlux, 0, fun h ↦ by
    have hm := h.mem_stateDomain (t := 0) le_rfl 0; simp at hm⟩

/-- Positive nontrivial witness for `IsIntegrableStatePerturbation`. -/
theorem exists_isIntegrableStatePerturbation :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      (p : {p : EuclideanSpace ℝ (Fin 2) × (ℝ → EuclideanSpace ℝ (Fin 2)) // p.2 0 ≠ p.1}),
      IsIntegrableStatePerturbation Ω p.val.1 p.val.2 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let e0 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  refine ⟨burgersAdvectionDomain, ⟨(-e0, fun x ↦ -e0 - b x • e0), fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      simp [e0, b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)] at h0⟩,
    (continuous_const.sub (b.continuous.smul continuous_const)).locallyIntegrable,
    Filter.Eventually.of_forall fun x ↦ by
      simp only [mem_burgersAdvectionDomain_iff, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply,
        e0, PiLp.single_apply, ite_true, smul_eq_mul, mul_one]; linarith [b.nonneg' x], by
      rw [show (fun x : ℝ ↦ (-e0 - b x • e0) - -e0) = fun x ↦ -(b x • e0) from by ext; abel_nf]
      exact ((b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport).smul_const e0).neg⟩
/-- Non-tautology witness refuting `IsIntegrableStatePerturbation`. -/
theorem exists_not_isIntegrableStatePerturbation :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2))) (uBar : EuclideanSpace ℝ (Fin 2))
      (u : ℝ → EuclideanSpace ℝ (Fin 2)), ¬ IsIntegrableStatePerturbation Ω uBar u := by
  refine ⟨Set.univ, 0, fun _ ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ), fun h ↦ ?_⟩
  have hint := h.integrable_sub; simp only [sub_zero, integrable_const_iff] at hint
  rcases hint with h0 | hfin
  · exact (by simp : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ 0) h0
  · exact hfin.measure_univ_lt_top.ne Real.volume_univ

private lemma exists_burgersAdvection_isLaxEntropyBVSolutionOn :
    ∃ u : {u : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) // u 0 0 ≠ u 0 2},
      IsLaxEntropyBVSolutionOn burgersAdvectionDomain burgersAdvectionFlux u.val := by
  let e0 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e1 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let w : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ if s ≤ 0 then -e0 + e1 else -e0
  let D := Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)
  have hcomp : ∀ {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
      [SecondCountableTopology E] (f : EuclideanSpace ℝ (Fin 2) → E),
      AEStronglyMeasurable (f ∘ w) volume ∧ (∀ s, ‖f (w s)‖ ≤ max ‖f (-e0 + e1)‖ ‖f (-e0)‖) ∧
        LocallyIntegrableOn (f ∘ Function.uncurry fun t x ↦ w (x - t)) D volume := fun f ↦ by
    have hm : Measurable (f ∘ w) :=
      (funext fun s ↦ by dsimp only [Function.comp_apply, w]; split_ifs <;> rfl :
        f ∘ w = fun s ↦ if s ≤ 0 then f (-e0 + e1) else f (-e0)) ▸
        Measurable.ite measurableSet_Iic measurable_const measurable_const
    have hbd : ∀ s, ‖f (w s)‖ ≤ max ‖f (-e0 + e1)‖ ‖f (-e0)‖ := fun s ↦ by
      dsimp only [w]; split_ifs; exacts [le_max_left _ _, le_max_right _ _]
    exact ⟨hm.aestronglyMeasurable, hbd, ((memLp_top_of_bound
      (hm.comp (measurable_snd.sub measurable_fst)).aestronglyMeasurable _
      (Filter.Eventually.of_forall fun p ↦ hbd _)).locallyIntegrable le_top).locallyIntegrableOn D⟩
  have hF_eq : ∀ s, burgersAdvectionFlux (w s) = w s + (3 / 2 : ℝ) • e0 := fun s ↦ by
    dsimp only [w]; split_ifs <;> (ext i; fin_cases i <;> simp [e0, e1]; norm_num)
  refine ⟨⟨fun t x ↦ w (x - t), fun heq ↦ by
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
      norm_num [w, e0, e1] at hc⟩,
    fun _ _ _ ↦ by dsimp only [w]; split_ifs <;> simp [e0, e1], fun t _ ↦ ?_,
    ⟨(hcomp id).2.2, (hcomp burgersAdvectionFlux).2.2, fun φ hφ ↦ by
      dsimp only [Function.uncurry]; simp_rw [hF_eq]
      exact integral_deriv_traveling_add_const_eq_zero hφ (hcomp id).1
        (Filter.Eventually.of_forall (hcomp id).2.1) ((3 / 2 : ℝ) • e0)⟩, fun η q hηq ↦ ?_⟩
  · refine (iSup_le fun ⟨n, u, hu, _⟩ ↦ ?_).trans_lt (edist_lt_top (-e0) (-e0 + e1))
    by_cases hex : ∃ i ∈ Finset.range n, u i ≤ t ∧ t < u (i + 1)
    · obtain ⟨i₀, hi₀, hle₀, hgt₀⟩ := hex
      rw [Finset.sum_eq_single i₀]
      · simp [w, hle₀, not_le.mpr hgt₀]
      · intro j _ hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp [w, (hu hlt.le).trans hle₀, (hu (Nat.succ_le_of_lt hlt)).trans hle₀]
        · have h1 : t < u j := hgt₀.trans_le (hu (Nat.succ_le_of_lt hgt))
          simp [w, not_le.mpr h1, not_le.mpr (h1.trans_le (hu (Nat.le_succ j)))]
      · exact fun hnot ↦ absurd hi₀ hnot
    · push Not at hex
      rw [Finset.sum_eq_zero fun i hi ↦ by
        by_cases h1 : u i ≤ t
        · simp [w, h1, hex i hi h1]
        · have h2 : ¬ u (i + 1) ≤ t := fun hle ↦ h1 ((hu (Nat.le_succ i)).trans hle)
          simp [w, h1, h2]]
      exact zero_le
  · have hqe : ∀ s, q (w s) = η (w s) + (q (-e0) - η (-e0)) := fun s ↦ by
      let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun r ↦ -e0 + r • e1
      have hsys := hηq.isSystemEntropyPairOn
      have hdf : ∀ r, HasDerivAt (fun r ↦ q (g r) - η (g r)) 0 r := fun r ↦ by
        have hp : HasDerivAt g e1 r := by
          simpa [g] using ((hasDerivAt_id r).smul_const e1).const_add (-e0)
        have hgm : g r ∈ burgersAdvectionDomain := by simp [g, e0, e1]
        refine (((hsys.differentiableAt_entropyFlux hgm).hasFDerivAt.comp_hasDerivAt r hp).sub
          ((hsys.differentiableAt_entropy hgm).hasFDerivAt.comp_hasDerivAt r hp)).congr_deriv ?_
        rw [hsys.fderiv_entropyFlux_eq hgm e1, (hasFDerivAt_burgersAdvectionFlux (g r)).fderiv]
        simp [e1]
      have hc := is_const_of_deriv_eq_zero (fun r ↦ (hdf r).differentiableAt)
        (fun r ↦ (hdf r).deriv) 1 0
      dsimp only [g, w] at hc ⊢; split_ifs <;> simp only [one_smul, zero_smul, add_zero] at hc ⊢ <;>
        linarith
    refine ⟨(hcomp η).2.2, (hcomp q).2.2, fun φ hφ ↦ ?_⟩
    dsimp only [Function.uncurry]; simp_rw [hqe]
    rw [setIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ)
        (g := fun p ↦ deriv (fun t ↦ φ (t, p.2)) p.1 • (η ∘ w) (p.2 - p.1) +
          deriv (fun x ↦ φ (p.1, x)) p.2 • ((η ∘ w) (p.2 - p.1) + (q (-e0) - η (-e0))))
        fun _ _ ↦ by simp only [Function.comp_apply, smul_eq_mul]; ring,
      integral_deriv_traveling_add_const_eq_zero hφ.isSmoothCompactTestOn (hcomp η).1
        (Filter.Eventually.of_forall (hcomp η).2.1) (q (-e0) - η (-e0))]

/-- Positive nonconstant witness for `IsLaxEntropyBVSolutionOn`. -/
theorem exists_isLaxEntropyBVSolutionOn :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 2))) (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (u : {u : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) // u 0 0 ≠ u 0 2}),
      IsLaxEntropyBVSolutionOn Ω F u.val :=
  let ⟨u, hu⟩ := exists_burgersAdvection_isLaxEntropyBVSolutionOn
  ⟨burgersAdvectionDomain, burgersAdvectionFlux, u, hu⟩
/-- Positive nonconstant witness for `IsWeakConservationSolutionOn`. -/
theorem exists_isWeakConservationSolutionOn :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (u : {u : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) // u (0, 0) ≠ u (0, 2)}),
      IsWeakConservationSolutionOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) F u.val :=
  let ⟨⟨u, hne⟩, hu⟩ := exists_burgersAdvection_isLaxEntropyBVSolutionOn
  ⟨burgersAdvectionFlux, ⟨Function.uncurry u, hne⟩, hu.isWeakConservationSolutionOn⟩
/-- Positive nonconstant witness for `SatisfiesLaxEntropyIneqOn`. -/
theorem exists_satisfiesLaxEntropyIneqOn :
    ∃ (η q : EuclideanSpace ℝ (Fin 2) → ℝ)
      (u : {u : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) // u (0, 0) ≠ u (0, 2)}),
      SatisfiesLaxEntropyIneqOn (Set.Ioi (0 : ℝ) ×ˢ Set.univ) η q u.val :=
  let ⟨⟨u, hne⟩, hu⟩ := exists_burgersAdvection_isLaxEntropyBVSolutionOn
  ⟨burgersAdvectionEntropy, burgersAdvectionEntropyFlux, ⟨Function.uncurry u, hne⟩,
    hu.satisfiesLaxEntropyIneqOn isLaxConvexEntropyPairOn_burgersAdvection⟩

end BurgersAdvectionWitnesses

end MeasureTheory
