module

public import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovConservation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# One-Dimensional Hyperbolic Conservation Systems, Averaged Jacobians, and Shock Calculus

This module develops foundational analytical infrastructure for one-dimensional systems of
hyperbolic conservation laws $\partial_t u + \partial_x f(u) = 0$ on $\mathbb{R}^n$:
flux-conservation and quasilinear formulations, left/right eigenpairs and strict hyperbolicity,
Lax's genuine nonlinearity and linear degeneracy, the path-averaged Jacobian
$\bar{A}(u^+, u^-) = \int_0^1 A(\theta u^+ + (1 - \theta) u^-)\,\mathrm{d}\theta$ together with
its $C^2$ Schwarz-symmetry and Leibniz integral calculus, Rankine–Hugoniot and Lax entropy
admissibility conditions, guarded secant-slope calculus, and piecewise weak integration by parts.

## Main declarations

- **Conservation systems, Jacobians, and eigenpairs**:
  `jacobianMatrix`, `SatisfiesFluxConservationSystem`, `SatisfiesQuasilinearSystem`,
  `SatisfiesInitialCondition`, `satisfiesFluxConservationSystem_iff_quasilinear`,
  `IsLeftEigenpair`, `IsRightEigenpair`, `dotProduct_eq_zero_of_eigenpair_of_ne`,
  `IsStrictlyHyperbolicAt`, `IsStrictlyHyperbolicSystem`,
  `IsGenuinelyNonlinearField`, `IsLinearlyDegenerateField`.
- **Averaged Jacobian and $C^2$ calculus**:
  `segmentPoint`, `averagedJacobian`, `averagedJacobian_mulVec_sub_eq_sub`,
  `averagedJacobian_jacobianMatrix_mulVec_sub_eq_sub`, `jacobianMatrix_hessian_symm`,
  `hasDerivAt_averagedJacobian_right`, `hasDerivAt_averagedJacobian_left`,
  `integral_mul_deriv_eq_sub_integral`, `integral_one_sub_mul_deriv_eq_integral_sub`,
  `sum_integral_mul_deriv_averagedJacobian_right`,
  `sum_integral_one_sub_mul_deriv_averagedJacobian_left`,
  `sum_deriv_averagedJacobian_right_mul_sub`, `sum_deriv_averagedJacobian_left_mul_sub`.
- **Rankine–Hugoniot, Lax entropy, secant slope, and weak piecewise IBP**:
  `SatisfiesAveragedRankineHugoniot`, `SatisfiesSpectralRankineHugoniot`,
  `SatisfiesLaxEntropyCondition`, `satisfiesRankineHugoniot_iff_averaged`,
  `dotProduct_sub_eq_zero_of_averagedRankineHugoniot`,
  `satisfiesAveragedRankineHugoniot_iff_spectral`, `secantSlope`,
  `hasDerivAt_secantSlope_right`, `hasDerivAt_secantSlope_left`,
  `hasDerivAt_sqrt_secantSlope_right`, `hasDerivAt_sqrt_secantSlope_left`,
  `hasDerivAt_neg_sqrt_secantSlope_right`, `hasDerivAt_neg_sqrt_secantSlope_left`,
  `interfaceJumpResidual`, `forall_dotProduct_interfaceJumpResidual_iff`,
  `integral_piecewise_flux_ibp_eq_jump`.

## References

* Beatrice Ghitti, Eleuterio F. Toro, Lucas O. Müller, *Nonlinear lumped-parameter models for
  blood flow simulations in networks of vessels*, arXiv:2201.01617 (2022) (source licensed under
  CC BY 4.0).
-/

public section

open Set Filter Topology MeasureTheory
open scoped Interval

namespace PaperLib.Analysis.PDE.HyperbolicGTV

/-! ### Section 1: 1D Conservation Systems, Jacobians, and Eigenpairs -/

section ConservationSystems

variable {n : ℕ}

private lemma eq_sum_smul_single (w : Fin n → ℝ) :
    w = ∑ j : Fin n, w j • Pi.single j (1 : ℝ) := by
  ext k; simp [Finset.sum_apply, Pi.single_apply]

private lemma clm_apply_eq_sum_single (L : (Fin n → ℝ) →L[ℝ] ℝ) (w : Fin n → ℝ) :
    L w = ∑ j : Fin n, L (Pi.single j 1) * w j := by
  conv_lhs => rw [eq_sum_smul_single w]
  simp [map_sum, map_smul, mul_comm]

private lemma contDiffOn_comp_proj {m : WithTop ℕ∞} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {G : Set (Fin n → ℝ)} (hf : ContDiffOn ℝ m f G) (h : Fin n) :
    ContDiffOn ℝ m (fun v ↦ f v h) G := by
  simpa [Function.comp_def] using
    (ContinuousLinearMap.proj (R := ℝ) h).contDiff.comp_contDiffOn hf

private lemma intervalIntegrable_finsetSum {ι : Type*} {s : Finset ι} {g : ι → ℝ → ℝ}
    {a b : ℝ} (hg : ∀ i ∈ s, IntervalIntegrable (g i) volume a b) :
    IntervalIntegrable (fun θ ↦ ∑ i ∈ s, g i θ) volume a b := by
  convert IntervalIntegrable.sum s hg using 1
  ext θ; simp [Finset.sum_apply]

/-- The $n \times n$ Jacobian matrix $Df(u)$ of a vector flux $f : \mathbb{R}^n \to \mathbb{R}^n$,
whose $(h, j)$ entry is the $j$-th partial derivative of the $h$-th flux component at $u$. -/
@[expose]
noncomputable def jacobianMatrix (f : (Fin n → ℝ) → (Fin n → ℝ)) (u : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun h j ↦ fderiv ℝ (fun v ↦ f v h) u (Pi.single j 1)

lemma jacobianMatrix_def (f : (Fin n → ℝ) → (Fin n → ℝ)) (u : Fin n → ℝ) :
    jacobianMatrix f u = Matrix.of fun h j ↦ fderiv ℝ (fun v ↦ f v h) u (Pi.single j 1) := rfl

@[simp, grind =]
lemma jacobianMatrix_apply (f : (Fin n → ℝ) → (Fin n → ℝ)) (u : Fin n → ℝ) (h j : Fin n) :
    jacobianMatrix f u h j = fderiv ℝ (fun v ↦ f v h) u (Pi.single j 1) := rfl

/-- Applying `jacobianMatrix f u` to `w` computes the Fréchet directional derivative of each
component of `f` at `u`. -/
lemma jacobianMatrix_mulVec_eq_fderiv {f : (Fin n → ℝ) → (Fin n → ℝ)} {u w : Fin n → ℝ}
    (h : Fin n) :
    (jacobianMatrix f u).mulVec w h = fderiv ℝ (fun v ↦ f v h) u w := by
  rw [clm_apply_eq_sum_single]; rfl

/-- Classical solution predicate for the 1D flux conservation system
$\partial_t u_i + \partial_x (f(u)_i) = 0$ on $\Omega \subseteq \mathbb{R}^2$, pairing
`DifferentiableAt` with `deriv` at every point of $\Omega$. -/
@[expose]
def SatisfiesFluxConservationSystem (f : (Fin n → ℝ) → (Fin n → ℝ))
    (u : ℝ → ℝ → Fin n → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ Ω, ∀ i : Fin n,
    DifferentiableAt ℝ (fun t ↦ u t p.2 i) p.1 ∧
    DifferentiableAt ℝ (fun x ↦ f (u p.1 x) i) p.2 ∧
    deriv (fun t ↦ u t p.2 i) p.1 + deriv (fun x ↦ f (u p.1 x) i) p.2 = 0

@[grind =]
lemma satisfiesFluxConservationSystem_iff {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {u : ℝ → ℝ → Fin n → ℝ} {Ω : Set (ℝ × ℝ)} :
    SatisfiesFluxConservationSystem f u Ω ↔
      ∀ p ∈ Ω, ∀ i : Fin n,
        DifferentiableAt ℝ (fun t ↦ u t p.2 i) p.1 ∧
        DifferentiableAt ℝ (fun x ↦ f (u p.1 x) i) p.2 ∧
        deriv (fun t ↦ u t p.2 i) p.1 + deriv (fun x ↦ f (u p.1 x) i) p.2 = 0 := Iff.rfl

/-- Classical solution predicate for the 1D quasilinear system
$\partial_t u_i + (A(u)\,\partial_x u)_i = 0$ on $\Omega \subseteq \mathbb{R}^2$, pairing
`DifferentiableAt` with `deriv` at every point of $\Omega$. -/
@[expose]
def SatisfiesQuasilinearSystem (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (u : ℝ → ℝ → Fin n → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ Ω, ∀ i : Fin n,
    DifferentiableAt ℝ (fun t ↦ u t p.2 i) p.1 ∧
    DifferentiableAt ℝ (fun x ↦ u p.1 x i) p.2 ∧
    deriv (fun t ↦ u t p.2 i) p.1 +
      (A (u p.1 p.2)).mulVec (fun j ↦ deriv (fun x ↦ u p.1 x j) p.2) i = 0

@[grind =]
lemma satisfiesQuasilinearSystem_iff {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {u : ℝ → ℝ → Fin n → ℝ} {Ω : Set (ℝ × ℝ)} :
    SatisfiesQuasilinearSystem A u Ω ↔
      ∀ p ∈ Ω, ∀ i : Fin n,
        DifferentiableAt ℝ (fun t ↦ u t p.2 i) p.1 ∧
        DifferentiableAt ℝ (fun x ↦ u p.1 x i) p.2 ∧
        deriv (fun t ↦ u t p.2 i) p.1 +
          (A (u p.1 p.2)).mulVec (fun j ↦ deriv (fun x ↦ u p.1 x j) p.2) i = 0 := Iff.rfl

/-- Initial-condition predicate $u(0, x) = \bar{u}(x)$ for all $x \in \mathbb{R}$. -/
@[expose]
def SatisfiesInitialCondition (u : ℝ → ℝ → Fin n → ℝ) (uBar : ℝ → Fin n → ℝ) : Prop :=
  ∀ x : ℝ, u 0 x = uBar x

@[grind =]
lemma satisfiesInitialCondition_iff {u : ℝ → ℝ → Fin n → ℝ} {uBar : ℝ → Fin n → ℝ} :
    SatisfiesInitialCondition u uBar ↔ ∀ x : ℝ, u 0 x = uBar x := Iff.rfl

/-- Equivalence between the flux-conservation and quasilinear formulations on $\Omega$ when $u$ is
spatially differentiable on $\Omega$, $f$ is Fréchet differentiable at every state $u(p)$ for
$p \in \Omega$, and $A(u(p)) = Df(u(p))$. -/
theorem satisfiesFluxConservationSystem_iff_quasilinear {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {u : ℝ → ℝ → Fin n → ℝ} {Ω : Set (ℝ × ℝ)}
    (hux : ∀ p ∈ Ω, ∀ j : Fin n, DifferentiableAt ℝ (fun x ↦ u p.1 x j) p.2)
    (hf : ∀ p ∈ Ω, DifferentiableAt ℝ f (u p.1 p.2))
    (hA : ∀ p ∈ Ω, A (u p.1 p.2) = jacobianMatrix f (u p.1 p.2)) :
    SatisfiesFluxConservationSystem f u Ω ↔ SatisfiesQuasilinearSystem A u Ω := by
  have hcomp : ∀ p ∈ Ω, ∀ i : Fin n,
      HasDerivAt (fun x ↦ f (u p.1 x) i)
        ((A (u p.1 p.2)).mulVec (fun j ↦ deriv (fun x ↦ u p.1 x j) p.2) i) p.2 := by
    intro p hp i
    have hdu : HasDerivAt (fun x ↦ u p.1 x) (fun j ↦ deriv (fun x ↦ u p.1 x j) p.2) p.2 :=
      hasDerivAt_pi.mpr fun j ↦ (hux p hp j).hasDerivAt
    have hfi : DifferentiableAt ℝ (fun v ↦ f v i) (u p.1 p.2) := by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.proj (R := ℝ) i).differentiableAt.comp (u p.1 p.2) (hf p hp)
    have hd : HasDerivAt (fun x ↦ f (u p.1 x) i)
        (fderiv ℝ (fun v ↦ f v i) (u p.1 p.2) (fun j ↦ deriv (fun x ↦ u p.1 x j) p.2)) p.2 :=
      hfi.hasFDerivAt.comp_hasDerivAt p.2 hdu
    rwa [← jacobianMatrix_mulVec_eq_fderiv, ← hA p hp] at hd
  exact ⟨fun h p hp i ↦ let ⟨hut, _, heq⟩ := h p hp i
      ⟨hut, hux p hp i, by rwa [(hcomp p hp i).deriv] at heq⟩,
    fun h p hp i ↦ let ⟨hut, _, heq⟩ := h p hp i
      ⟨hut, (hcomp p hp i).differentiableAt, by rwa [(hcomp p hp i).deriv]⟩⟩

/-- Left eigenpair predicate $l \neq 0$ and $l^\top M = \lambda l^\top$ for an $n \times n$ real
matrix $M$. -/
@[expose]
def IsLeftEigenpair (M : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (l : Fin n → ℝ) : Prop :=
  l ≠ 0 ∧ Matrix.vecMul l M = lam • l

@[grind =]
lemma isLeftEigenpair_iff {M : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ} {l : Fin n → ℝ} :
    IsLeftEigenpair M lam l ↔ l ≠ 0 ∧ Matrix.vecMul l M = lam • l := Iff.rfl

/-- Pairing a left eigenpair $(l, \lambda)$ of $M$ with $M v$ yields $\lambda (l \cdot v)$. -/
lemma IsLeftEigenpair.dotProduct_mulVec {M : Matrix (Fin n) (Fin n) ℝ}
    {lam : ℝ} {l : Fin n → ℝ} (hl : IsLeftEigenpair M lam l) (v : Fin n → ℝ) :
    l ⬝ᵥ M.mulVec v = lam * (l ⬝ᵥ v) := by
  rw [Matrix.dotProduct_mulVec, (isLeftEigenpair_iff.mp hl).2, smul_dotProduct, smul_eq_mul]

/-- Right eigenpair predicate $r \neq 0$ and $M r = \lambda r$ for an $n \times n$ real matrix
$M$. -/
@[expose]
def IsRightEigenpair (M : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (r : Fin n → ℝ) : Prop :=
  r ≠ 0 ∧ M.mulVec r = lam • r

@[grind =]
lemma isRightEigenpair_iff {M : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ} {r : Fin n → ℝ} :
    IsRightEigenpair M lam r ↔ r ≠ 0 ∧ M.mulVec r = lam • r := Iff.rfl

/-- Biorthogonality: a left eigenvector and a right eigenvector corresponding to distinct
eigenvalues of the same matrix are orthogonal. -/
theorem dotProduct_eq_zero_of_eigenpair_of_ne {M : Matrix (Fin n) (Fin n) ℝ}
    {lam₁ lam₂ : ℝ} {l r : Fin n → ℝ}
    (hl : IsLeftEigenpair M lam₁ l) (hr : IsRightEigenpair M lam₂ r) (hne : lam₁ ≠ lam₂) :
    l ⬝ᵥ r = 0 := by
  have h1 : lam₁ * (l ⬝ᵥ r) = lam₂ * (l ⬝ᵥ r) := by
    calc lam₁ * (l ⬝ᵥ r) = l ⬝ᵥ M.mulVec r := (hl.dotProduct_mulVec r).symm
      _ = l ⬝ᵥ (lam₂ • r) := by rw [(isRightEigenpair_iff.mp hr).2]
      _ = lam₂ * (l ⬝ᵥ r) := by rw [dotProduct_smul, smul_eq_mul]
  exact (mul_eq_zero.mp (show (lam₁ - lam₂) * (l ⬝ᵥ r) = 0 by linarith)).resolve_left
    (sub_ne_zero.mpr hne)

/-- Pointwise strict hyperbolicity of $M$: strictly ordered real eigenvalues
$\lambda_0 < \dots < \lambda_{n-1}$ with normalized left/right eigenvectors ($l_i \cdot r_i = 1$).
-/
@[expose]
def IsStrictlyHyperbolicAt (M : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ) (l r : Fin n → Fin n → ℝ) : Prop :=
  StrictMono lam ∧ (∀ i, IsLeftEigenpair M (lam i) (l i)) ∧
    (∀ i, IsRightEigenpair M (lam i) (r i)) ∧ (∀ i, l i ⬝ᵥ r i = 1)

@[grind =]
lemma isStrictlyHyperbolicAt_iff {M : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} {l r : Fin n → Fin n → ℝ} :
    IsStrictlyHyperbolicAt M lam l r ↔
      StrictMono lam ∧ (∀ i, IsLeftEigenpair M (lam i) (l i)) ∧
        (∀ i, IsRightEigenpair M (lam i) (r i)) ∧ (∀ i, l i ⬝ᵥ r i = 1) := Iff.rfl

/-- Biorthogonality of distinct eigenmodes in a strictly hyperbolic matrix. -/
lemma IsStrictlyHyperbolicAt.dotProduct_eq_zero_of_ne {M : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} {l r : Fin n → Fin n → ℝ} (h : IsStrictlyHyperbolicAt M lam l r)
    {i j : Fin n} (hij : i ≠ j) : l i ⬝ᵥ r j = 0 :=
  dotProduct_eq_zero_of_eigenpair_of_ne
    (h.2.1 i) (h.2.2.1 j) (h.1.injective.ne hij)

/-- Spectral expansion $w = \sum_i (l_i \cdot w)\, r_i$ in the biorthogonal eigenbasis of a
strictly hyperbolic matrix. -/
theorem IsStrictlyHyperbolicAt.spectral_expansion {M : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} {l r : Fin n → Fin n → ℝ}
    (h : IsStrictlyHyperbolicAt M lam l r) (w : Fin n → ℝ) :
    ∑ i : Fin n, (l i ⬝ᵥ w) • r i = w := by
  let L : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ l i j
  let R : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j i ↦ r i j
  have hLR : L * R = 1 := by
    ext i j
    change l i ⬝ᵥ r j = (1 : Matrix (Fin n) (Fin n) ℝ) i j
    by_cases hij : i = j
    · subst hij; simp [h.2.2.2 i]
    · simp [hij, h.dotProduct_eq_zero_of_ne hij]
  have hRL : R * L = 1 := mul_eq_one_comm.mp hLR
  ext k
  have hk := congrFun (congrFun (congrArg Matrix.mulVec hRL) w) k
  simp only [Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at hk
  simpa [R, L, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using hk

/-- Strict hyperbolicity of a matrix field $A : \mathbb{R}^n \to \mathbb{R}^{n \times n}$ on a
state domain $G \subseteq \mathbb{R}^n$. -/
@[expose]
def IsStrictlyHyperbolicSystem (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (lam : (Fin n → ℝ) → Fin n → ℝ) (l r : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (G : Set (Fin n → ℝ)) : Prop :=
  ∀ u ∈ G, IsStrictlyHyperbolicAt (A u) (lam u) (l u) (r u)

@[grind =]
lemma isStrictlyHyperbolicSystem_iff {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {lam : (Fin n → ℝ) → Fin n → ℝ} {l r : (Fin n → ℝ) → Fin n → Fin n → ℝ}
    {G : Set (Fin n → ℝ)} :
    IsStrictlyHyperbolicSystem A lam l r G ↔
      ∀ u ∈ G, IsStrictlyHyperbolicAt (A u) (lam u) (l u) (r u) := Iff.rfl

/-- Lax genuine nonlinearity of $(\lambda, r)$ on $G \subseteq \mathbb{R}^n$: at every $u \in G$,
$\lambda$ is Fréchet differentiable at $u$ and $D\lambda(u)\, r(u) \neq 0$ (which automatically
implies $r(u) \neq 0$). -/
@[expose]
def IsGenuinelyNonlinearField (lam : (Fin n → ℝ) → ℝ) (r : (Fin n → ℝ) → (Fin n → ℝ))
    (G : Set (Fin n → ℝ)) : Prop :=
  ∀ u ∈ G, DifferentiableAt ℝ lam u ∧ fderiv ℝ lam u (r u) ≠ 0

@[grind =]
lemma isGenuinelyNonlinearField_iff {lam : (Fin n → ℝ) → ℝ} {r : (Fin n → ℝ) → (Fin n → ℝ)}
    {G : Set (Fin n → ℝ)} :
    IsGenuinelyNonlinearField lam r G ↔
      ∀ u ∈ G, DifferentiableAt ℝ lam u ∧ fderiv ℝ lam u (r u) ≠ 0 := Iff.rfl

/-- Lax linear degeneracy of $(\lambda, r)$ on $G \subseteq \mathbb{R}^n$: at every $u \in G$,
$r(u) \neq 0$, $\lambda$ is Fréchet differentiable at $u$, and $D\lambda(u)\, r(u) = 0$. -/
@[expose]
def IsLinearlyDegenerateField (lam : (Fin n → ℝ) → ℝ) (r : (Fin n → ℝ) → (Fin n → ℝ))
    (G : Set (Fin n → ℝ)) : Prop :=
  ∀ u ∈ G, r u ≠ 0 ∧ DifferentiableAt ℝ lam u ∧ fderiv ℝ lam u (r u) = 0

@[grind =]
lemma isLinearlyDegenerateField_iff {lam : (Fin n → ℝ) → ℝ} {r : (Fin n → ℝ) → (Fin n → ℝ)}
    {G : Set (Fin n → ℝ)} :
    IsLinearlyDegenerateField lam r G ↔
      ∀ u ∈ G, r u ≠ 0 ∧ DifferentiableAt ℝ lam u ∧ fderiv ℝ lam u (r u) = 0 := Iff.rfl

/-! #### Private non-vacuity and sharpness checks on `Fin 2 → ℝ` -/

private def diagSpeeds : Fin 2 → ℝ := ![1, 2]

private def diagMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal diagSpeeds

private def diagBasis (i : Fin 2) : Fin 2 → ℝ := Pi.single i 1

private def diagLinearFlux (u : Fin 2 → ℝ) : Fin 2 → ℝ := diagMatrix.mulVec u

private def diagTravelingWave (t x : ℝ) : Fin 2 → ℝ := fun i ↦ x - diagSpeeds i * t

private lemma diagBasis_ne_zero (i : Fin 2) : diagBasis i ≠ 0 := fun h ↦ by
  have hi := congrFun h i
  simp [diagBasis] at hi

private lemma hasDerivAt_diagTravelingWave_t (t x : ℝ) (i : Fin 2) :
    HasDerivAt (fun s ↦ diagTravelingWave s x i) (-diagSpeeds i) t := by
  have h := (hasDerivAt_const t x).fun_sub ((hasDerivAt_id t).const_mul (diagSpeeds i))
  simpa [diagTravelingWave] using h

private lemma hasDerivAt_diagTravelingWave_x (t x : ℝ) (i : Fin 2) :
    HasDerivAt (fun y ↦ diagTravelingWave t y i) 1 x := by
  have h := (hasDerivAt_id x).fun_sub (hasDerivAt_const x (diagSpeeds i * t))
  simpa [diagTravelingWave] using h

private lemma isStrictlyHyperbolicAt_diagMatrix :
    IsStrictlyHyperbolicAt diagMatrix diagSpeeds diagBasis diagBasis := by
  refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [diagSpeeds] at hij ⊢,
    fun i ↦ ?_, fun i ↦ ?_,
    fun i ↦ by fin_cases i <;> simp [diagBasis, dotProduct, Fin.sum_univ_two]⟩
  · rw [isLeftEigenpair_iff]
    refine ⟨diagBasis_ne_zero i, ?_⟩
    ext j; fin_cases i <;> fin_cases j <;>
      simp [diagMatrix, diagSpeeds, diagBasis, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · rw [isRightEigenpair_iff]
    refine ⟨diagBasis_ne_zero i, ?_⟩
    ext j; fin_cases i <;> fin_cases j <;>
      simp [diagMatrix, diagSpeeds, diagBasis, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem exists_satisfiesQuasilinearSystem :
    ∃ (A : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ → ℝ → Fin 2 → ℝ),
      SatisfiesQuasilinearSystem A u univ := by
  refine ⟨fun _ ↦ diagMatrix, diagTravelingWave, fun p _ i ↦ ?_⟩
  refine ⟨(hasDerivAt_diagTravelingWave_t p.1 p.2 i).differentiableAt,
    (hasDerivAt_diagTravelingWave_x p.1 p.2 i).differentiableAt, ?_⟩
  have hdx : (fun j : Fin 2 ↦ deriv (fun x ↦ diagTravelingWave p.1 x j) p.2) = fun _ ↦ 1 := by
    ext j; exact (hasDerivAt_diagTravelingWave_x p.1 p.2 j).deriv
  rw [(hasDerivAt_diagTravelingWave_t p.1 p.2 i).deriv, hdx]
  fin_cases i <;> simp [diagMatrix, diagSpeeds, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem exists_not_satisfiesQuasilinearSystem :
    ∃ (A : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ → ℝ → Fin 2 → ℝ),
      ¬ SatisfiesQuasilinearSystem A u univ := by
  refine ⟨fun _ ↦ diagMatrix, fun t _ _ ↦ t, fun h ↦ ?_⟩
  obtain ⟨_, _, heq⟩ := h (0, 0) (mem_univ _) 0
  have ht : deriv (fun t : ℝ ↦ t) 0 = 1 := (hasDerivAt_id (0 : ℝ)).deriv
  simp [ht, Matrix.mulVec, dotProduct] at heq

private theorem exists_satisfiesFluxConservationSystem :
    ∃ (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (u : ℝ → ℝ → Fin 2 → ℝ),
      SatisfiesFluxConservationSystem f u univ := by
  refine ⟨diagLinearFlux, diagTravelingWave, fun p _ i ↦ ?_⟩
  have hfx_eq : (fun x : ℝ ↦ diagLinearFlux (diagTravelingWave p.1 x) i) =
      fun x : ℝ ↦ diagSpeeds i * diagTravelingWave p.1 x i := by
    ext x; fin_cases i <;>
      simp [diagLinearFlux, diagTravelingWave, diagMatrix, diagSpeeds, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two]
  have hfx : HasDerivAt (fun x : ℝ ↦ diagLinearFlux (diagTravelingWave p.1 x) i)
      (diagSpeeds i) p.2 := by
    rw [hfx_eq]; simpa using (hasDerivAt_diagTravelingWave_x p.1 p.2 i).const_mul (diagSpeeds i)
  refine ⟨(hasDerivAt_diagTravelingWave_t p.1 p.2 i).differentiableAt, hfx.differentiableAt, ?_⟩
  rw [(hasDerivAt_diagTravelingWave_t p.1 p.2 i).deriv, hfx.deriv]; ring

private theorem exists_not_satisfiesFluxConservationSystem :
    ∃ (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (u : ℝ → ℝ → Fin 2 → ℝ),
      ¬ SatisfiesFluxConservationSystem f u univ := by
  refine ⟨diagLinearFlux, fun t _ _ ↦ t, fun h ↦ ?_⟩
  obtain ⟨_, _, heq⟩ := h (0, 0) (mem_univ _) 0
  have ht : deriv (fun t : ℝ ↦ t) 0 = 1 := (hasDerivAt_id (0 : ℝ)).deriv
  have hx : deriv (fun _ : ℝ ↦ diagLinearFlux (fun _ ↦ (0 : ℝ)) 0) 0 = 0 :=
    (hasDerivAt_const (0 : ℝ) _).deriv
  simp [ht, hx] at heq

private theorem exists_satisfiesInitialCondition :
    ∃ (u : ℝ → ℝ → Fin 2 → ℝ) (uBar : ℝ → Fin 2 → ℝ), SatisfiesInitialCondition u uBar :=
  ⟨diagTravelingWave, fun x _ ↦ x, fun x ↦ by ext i; simp [diagTravelingWave]⟩

private theorem exists_not_satisfiesInitialCondition :
    ∃ (u : ℝ → ℝ → Fin 2 → ℝ) (uBar : ℝ → Fin 2 → ℝ), ¬ SatisfiesInitialCondition u uBar :=
  ⟨fun _ _ _ ↦ 0, fun _ _ ↦ 1, fun h ↦ by have := congrFun (h 0) 0; norm_num at this⟩

private theorem exists_isLeftEigenpair :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ) (l : Fin 2 → ℝ), IsLeftEigenpair M lam l :=
  ⟨diagMatrix, diagSpeeds 0, diagBasis 0, isStrictlyHyperbolicAt_diagMatrix.2.1 0⟩

private theorem exists_not_isLeftEigenpair :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ) (l : Fin 2 → ℝ), ¬ IsLeftEigenpair M lam l :=
  ⟨diagMatrix, 0, diagBasis 0, fun h ↦ by
    have h0 := congrFun (isLeftEigenpair_iff.mp h).2 0
    simp [diagMatrix, diagSpeeds, diagBasis, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h0⟩

private theorem not_isLeftEigenpair_zero (M : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) :
    ¬ IsLeftEigenpair M lam 0 :=
  fun h ↦ h.1 rfl

private theorem exists_isRightEigenpair :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ) (r : Fin 2 → ℝ), IsRightEigenpair M lam r :=
  ⟨diagMatrix, diagSpeeds 0, diagBasis 0, isStrictlyHyperbolicAt_diagMatrix.2.2.1 0⟩

private theorem exists_not_isRightEigenpair :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ) (r : Fin 2 → ℝ), ¬ IsRightEigenpair M lam r :=
  ⟨diagMatrix, 0, diagBasis 0, fun h ↦ by
    have h0 := congrFun (isRightEigenpair_iff.mp h).2 0
    simp [diagMatrix, diagSpeeds, diagBasis, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0⟩

private theorem not_isRightEigenpair_zero (M : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) :
    ¬ IsRightEigenpair M lam 0 :=
  fun h ↦ h.1 rfl

private theorem exists_isStrictlyHyperbolicAt :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (lam : Fin 2 → ℝ) (l r : Fin 2 → Fin 2 → ℝ),
      IsStrictlyHyperbolicAt M lam l r :=
  ⟨diagMatrix, diagSpeeds, diagBasis, diagBasis, isStrictlyHyperbolicAt_diagMatrix⟩

private theorem exists_not_isStrictlyHyperbolicAt :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (lam : Fin 2 → ℝ) (l r : Fin 2 → Fin 2 → ℝ),
      ¬ IsStrictlyHyperbolicAt M lam l r :=
  ⟨0, fun _ ↦ 0, diagBasis, diagBasis, fun h ↦
    lt_irrefl 0 (h.1 (show (0 : Fin 2) < 1 by decide))⟩

private theorem exists_isStrictlyHyperbolicSystem :
    ∃ (A : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (lam : (Fin 2 → ℝ) → Fin 2 → ℝ)
      (l r : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ),
      IsStrictlyHyperbolicSystem A lam l r univ :=
  ⟨fun _ ↦ diagMatrix, fun _ ↦ diagSpeeds, fun _ ↦ diagBasis, fun _ ↦ diagBasis,
    fun _ _ ↦ isStrictlyHyperbolicAt_diagMatrix⟩

private theorem exists_not_isStrictlyHyperbolicSystem :
    ∃ (A : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (lam : (Fin 2 → ℝ) → Fin 2 → ℝ)
      (l r : (Fin 2 → ℝ) → Fin 2 → Fin 2 → ℝ),
      ¬ IsStrictlyHyperbolicSystem A lam l r univ :=
  ⟨fun _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ diagBasis, fun _ ↦ diagBasis, fun h ↦
    lt_irrefl 0 ((h 0 (mem_univ _)).1 (show (0 : Fin 2) < 1 by decide))⟩

private lemma fderiv_proj_zero_single_zero (u : Fin 2 → ℝ) :
    DifferentiableAt ℝ (fun v : Fin 2 → ℝ ↦ v 0) u ∧
      fderiv ℝ (fun v : Fin 2 → ℝ ↦ v 0) u (diagBasis 0) = 1 := by
  have heq : (fun v : Fin 2 → ℝ ↦ v 0) = ContinuousLinearMap.proj (R := ℝ) 0 := rfl
  have hclm := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt (x := u)
  exact ⟨hclm.differentiableAt, by rw [heq, hclm.fderiv]; simp [diagBasis]⟩

private theorem exists_isGenuinelyNonlinearField :
    ∃ (lam : (Fin 2 → ℝ) → ℝ) (r : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
      IsGenuinelyNonlinearField lam r univ :=
  ⟨fun u ↦ u 0, fun _ ↦ diagBasis 0, fun u _ ↦
    ⟨(fderiv_proj_zero_single_zero u).1, by rw [(fderiv_proj_zero_single_zero u).2]; norm_num⟩⟩

private theorem exists_not_isGenuinelyNonlinearField :
    ∃ (lam : (Fin 2 → ℝ) → ℝ) (r : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
      ¬ IsGenuinelyNonlinearField lam r univ :=
  ⟨fun _ ↦ 0, fun _ ↦ diagBasis 0, fun h ↦ by have h0 := (h 0 (mem_univ _)).2; simp at h0⟩

private theorem exists_isLinearlyDegenerateField :
    ∃ (lam : (Fin 2 → ℝ) → ℝ) (r : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
      IsLinearlyDegenerateField lam r univ :=
  ⟨fun _ ↦ 0, fun _ ↦ diagBasis 0, fun _ _ ↦
    ⟨diagBasis_ne_zero 0, differentiableAt_const 0, by simp⟩⟩

private theorem exists_not_isLinearlyDegenerateField :
    ∃ (lam : (Fin 2 → ℝ) → ℝ) (r : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
      ¬ IsLinearlyDegenerateField lam r univ :=
  ⟨fun u ↦ u 0, fun _ ↦ diagBasis 0, fun h ↦ by
    have h0 := (h 0 (mem_univ _)).2.2
    rw [(fderiv_proj_zero_single_zero 0).2] at h0
    norm_num at h0⟩

private theorem not_isLinearlyDegenerateField_zero (lam : (Fin n → ℝ) → ℝ) :
    ¬ IsLinearlyDegenerateField lam 0 univ :=
  fun h ↦ (h 0 (mem_univ _)).1 rfl

end ConservationSystems

/-! ### Section 2: Averaged Jacobian and its $C^2$ Calculus -/

section AveragedJacobian

variable {n : ℕ}

/-- Convex combination $\theta u^+ + (1 - \theta) u^-$ along the line segment joining $u^-$ and
$u^+$. -/
@[expose]
def segmentPoint (uPlus uMinus : Fin n → ℝ) (θ : ℝ) : Fin n → ℝ :=
  θ • uPlus + (1 - θ) • uMinus

lemma segmentPoint_def (uPlus uMinus : Fin n → ℝ) (θ : ℝ) :
    segmentPoint uPlus uMinus θ = θ • uPlus + (1 - θ) • uMinus := rfl

@[simp, grind =]
lemma segmentPoint_apply (uPlus uMinus : Fin n → ℝ) (θ : ℝ) (i : Fin n) :
    segmentPoint uPlus uMinus θ i = θ * uPlus i + (1 - θ) * uMinus i := rfl

@[simp, grind =]
lemma segmentPoint_zero (uPlus uMinus : Fin n → ℝ) : segmentPoint uPlus uMinus 0 = uMinus := by
  ext i; simp

@[simp, grind =]
lemma segmentPoint_one (uPlus uMinus : Fin n → ℝ) : segmentPoint uPlus uMinus 1 = uPlus := by
  ext i; simp

@[simp, grind =]
lemma segmentPoint_self (u : Fin n → ℝ) (θ : ℝ) : segmentPoint u u θ = u := by
  ext i; simp; ring

@[simp, grind =]
lemma segmentPoint_one_sub (uPlus uMinus : Fin n → ℝ) (θ : ℝ) :
    segmentPoint uPlus uMinus (1 - θ) = segmentPoint uMinus uPlus θ := by
  ext i; simp; ring

/-- Derivative of the segment path $\theta \mapsto \theta u^+ + (1 - \theta) u^-$ equals
$u^+ - u^-$. -/
lemma hasDerivAt_segmentPoint (uPlus uMinus : Fin n → ℝ) (θ : ℝ) :
    HasDerivAt (segmentPoint uPlus uMinus) (uPlus - uMinus) θ := by
  rw [hasDerivAt_pi]
  intro i
  have h := ((hasDerivAt_id' θ).mul_const (uPlus i)).fun_add
    (((hasDerivAt_const θ (1 : ℝ)).fun_sub (hasDerivAt_id' θ)).mul_const (uMinus i))
  simpa [segmentPoint_apply, Pi.sub_apply, sub_eq_add_neg] using h

/-- Continuity of the segment path $\theta \mapsto \theta u^+ + (1 - \theta) u^-$. -/
lemma continuous_segmentPoint (uPlus uMinus : Fin n → ℝ) :
    Continuous (segmentPoint uPlus uMinus) :=
  continuous_iff_continuousAt.mpr fun θ ↦ (hasDerivAt_segmentPoint uPlus uMinus θ).continuousAt

/-- Path-averaged Jacobian matrix
$\bar{A}(u^+, u^-) = \int_0^1 A(\theta u^+ + (1 - \theta) u^-)\,\mathrm{d}\theta$. -/
@[expose]
noncomputable def averagedJacobian (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (uPlus uMinus : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun h j ↦ ∫ θ in (0 : ℝ)..1, A (segmentPoint uPlus uMinus θ) h j

lemma averagedJacobian_def (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (uPlus uMinus : Fin n → ℝ) :
    averagedJacobian A uPlus uMinus =
      Matrix.of fun h j ↦ ∫ θ in (0 : ℝ)..1, A (segmentPoint uPlus uMinus θ) h j := rfl

@[simp, grind =]
lemma averagedJacobian_apply (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (uPlus uMinus : Fin n → ℝ) (h j : Fin n) :
    averagedJacobian A uPlus uMinus h j =
      ∫ θ in (0 : ℝ)..1, A (segmentPoint uPlus uMinus θ) h j := rfl

@[simp, grind =]
lemma averagedJacobian_self (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) :
    averagedJacobian A u u = A u := by
  ext h j; simp

/-- Symmetry of the averaged Jacobian: $\bar{A}(u^+, u^-) = \bar{A}(u^-, u^+)$. -/
theorem averagedJacobian_symm (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (uPlus uMinus : Fin n → ℝ) :
    averagedJacobian A uPlus uMinus = averagedJacobian A uMinus uPlus := by
  ext h j
  rw [averagedJacobian_apply, averagedJacobian_apply]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun θ ↦ A (segmentPoint uPlus uMinus θ) h j) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
  simpa [segmentPoint_one_sub] using hsub.symm

/-- Fundamental theorem of calculus for the averaged Jacobian:
$\bar{A}(u^+, u^-)(u^+ - u^-) = f(u^+) - f(u^-)$ whenever $A$ gives the directional derivative of
$f$ along the segment $[u^-, u^+]$ with integrable entries. -/
theorem averagedJacobian_mulVec_sub_eq_sub {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {uPlus uMinus : Fin n → ℝ}
    (hderiv : ∀ h : Fin n, ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ ↦ f (segmentPoint uPlus uMinus τ) h)
        ((A (segmentPoint uPlus uMinus θ)).mulVec (uPlus - uMinus) h) θ)
    (hint : ∀ h j : Fin n,
      IntervalIntegrable (fun θ ↦ A (segmentPoint uPlus uMinus θ) h j) volume 0 1) :
    (averagedJacobian A uPlus uMinus).mulVec (uPlus - uMinus) = f uPlus - f uMinus := by
  ext h
  have hint_term : ∀ j : Fin n,
      IntervalIntegrable
        (fun θ ↦ A (segmentPoint uPlus uMinus θ) h j * (uPlus j - uMinus j)) volume 0 1 :=
    fun j ↦ (hint h j).mul_const _
  have hint_sum :
      IntervalIntegrable
        (fun θ ↦ (A (segmentPoint uPlus uMinus θ)).mulVec (uPlus - uMinus) h) volume 0 1 := by
    simpa [Matrix.mulVec, dotProduct] using
      intervalIntegrable_finsetSum (s := Finset.univ) fun j _ ↦ hint_term j
  calc
    (averagedJacobian A uPlus uMinus).mulVec (uPlus - uMinus) h
        = ∑ j : Fin n, ∫ θ in (0 : ℝ)..1,
            A (segmentPoint uPlus uMinus θ) h j * (uPlus j - uMinus j) := by
          rw [Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [averagedJacobian_apply, Pi.sub_apply, intervalIntegral.integral_mul_const]
    _ = ∫ θ in (0 : ℝ)..1, (A (segmentPoint uPlus uMinus θ)).mulVec (uPlus - uMinus) h :=
          (intervalIntegral.integral_finsetSum fun j _ ↦ hint_term j).symm
    _ = f (segmentPoint uPlus uMinus 1) h - f (segmentPoint uPlus uMinus 0) h :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt (hderiv h) hint_sum
    _ = (f uPlus - f uMinus) h := by simp

private lemma contDiffOn_jacobianMatrix_entry {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {G : Set (Fin n → ℝ)} (hG : IsOpen G) (hf : ContDiffOn ℝ 2 f G) (h j : Fin n) :
    ContDiffOn ℝ 1 (fun v ↦ jacobianMatrix f v h j) G := by
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ (fun v ↦ f v h)) G :=
    (contDiffOn_comp_proj hf h).fderiv_of_isOpen hG (m := 1) le_rfl
  simpa [Function.comp_def, jacobianMatrix_apply] using
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).contDiff.comp_contDiffOn hfd

/-- Fundamental theorem of calculus for the averaged Jacobian of a $C^1$ flux on an open set $G$
containing the segment joining $u^-$ and $u^+$. -/
theorem averagedJacobian_jacobianMatrix_mulVec_sub_eq_sub {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {G : Set (Fin n → ℝ)} {uPlus uMinus : Fin n → ℝ} (hG : IsOpen G) (hf : ContDiffOn ℝ 1 f G)
    (hseg : ∀ θ ∈ Set.uIcc (0 : ℝ) 1, segmentPoint uPlus uMinus θ ∈ G) :
    (averagedJacobian (jacobianMatrix f) uPlus uMinus).mulVec (uPlus - uMinus) =
      f uPlus - f uMinus := by
  apply averagedJacobian_mulVec_sub_eq_sub
  · intro h θ hθ
    have hfh : DifferentiableAt ℝ (fun v ↦ f v h) (segmentPoint uPlus uMinus θ) :=
      ((contDiffOn_comp_proj hf h).contDiffAt (hG.mem_nhds (hseg θ hθ))).differentiableAt
        one_ne_zero
    have hd : HasDerivAt (fun τ ↦ f (segmentPoint uPlus uMinus τ) h)
        (fderiv ℝ (fun v ↦ f v h) (segmentPoint uPlus uMinus θ) (uPlus - uMinus)) θ :=
      hfh.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_segmentPoint uPlus uMinus θ)
    rwa [← jacobianMatrix_mulVec_eq_fderiv] at hd
  · intro h j
    have hcont : ContinuousOn (fun v ↦ jacobianMatrix f v h j) G := by
      simpa [Function.comp_def, jacobianMatrix_apply] using
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).continuous.comp_continuousOn
          ((contDiffOn_comp_proj hf h).fderiv_of_isOpen hG (m := 0) le_rfl).continuousOn
    exact (hcont.comp (continuous_segmentPoint uPlus uMinus).continuousOn
      fun θ hθ ↦ hseg θ hθ).intervalIntegrable

/-- Schwarz Hessian symmetry for the Jacobian matrix of a $C^2$ flux $f$ on an open set $G$:
$\partial_{u_m} (Df(u))_{hj} = \partial_{u_j} (Df(u))_{hm}$. -/
theorem jacobianMatrix_hessian_symm {f : (Fin n → ℝ) → (Fin n → ℝ)} {G : Set (Fin n → ℝ)}
    {u : Fin n → ℝ} (hG : IsOpen G) (hf : ContDiffOn ℝ 2 f G) (hu : u ∈ G) (h j m : Fin n) :
    fderiv ℝ (fun v ↦ jacobianMatrix f v h j) u (Pi.single m 1) =
      fderiv ℝ (fun v ↦ jacobianMatrix f v h m) u (Pi.single j 1) := by
  have hfh : ContDiffAt ℝ 2 (fun v ↦ f v h) u :=
    (contDiffOn_comp_proj hf h).contDiffAt (hG.mem_nhds hu)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (fun v ↦ f v h)) u :=
    (hfh.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have heval : ∀ k : Fin n,
      fderiv ℝ (fun v ↦ jacobianMatrix f v h k) u =
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ))).comp
          (fderiv ℝ (fderiv ℝ (fun v ↦ f v h)) u) := fun k ↦ by
    have hcomp := (ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ))).hasFDerivAt.comp u
      hdiff.hasFDerivAt
    simpa [Function.comp_def, jacobianMatrix_apply] using hcomp.fderiv
  rw [heval j, heval m]
  exact hfh.isSymmSndFDerivAt (by simp) (Pi.single m 1) (Pi.single j 1)

private lemma segmentPoint_update_right_eq (uPlus uMinus : Fin n → ℝ) (m : Fin n) (s θ : ℝ) :
    segmentPoint (Function.update uPlus m s) uMinus θ =
      segmentPoint uPlus uMinus θ + (θ * (s - uPlus m)) • Pi.single m (1 : ℝ) := by
  ext k
  by_cases hk : k = m
  · subst hk; simp [segmentPoint]; ring
  · simp [segmentPoint, hk]

private lemma continuousOn_fderiv_jacobianMatrix_segmentPoint {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {G : Set (Fin n → ℝ)} {uPlus uMinus : Fin n → ℝ} (hG : IsOpen G) (hf : ContDiffOn ℝ 2 f G)
    (hseg : ∀ θ ∈ Set.uIcc (0 : ℝ) 1, segmentPoint uPlus uMinus θ ∈ G) (h j m : Fin n) :
    ContinuousOn
      (fun θ ↦ fderiv ℝ (fun v ↦ jacobianMatrix f v h j)
        (segmentPoint uPlus uMinus θ) (Pi.single m 1)) (Set.uIcc 0 1) := by
  have hfd : ContinuousOn (fderiv ℝ (fun v ↦ jacobianMatrix f v h j)) G :=
    ((contDiffOn_jacobianMatrix_entry hG hf h j).fderiv_of_isOpen hG (m := 0) le_rfl).continuousOn
  have hev : ContinuousOn
      (fun v ↦ fderiv ℝ (fun v ↦ jacobianMatrix f v h j) v (Pi.single m 1)) G := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single m (1 : ℝ))).continuous.comp_continuousOn hfd
  exact hev.comp (continuous_segmentPoint uPlus uMinus).continuousOn fun θ hθ ↦ hseg θ hθ

/-- Leibniz differentiation under the integral sign with respect to the right state $u^+_m$ for
the averaged Jacobian of a $C^2$ flux $f$ on an open set $G$ containing the segment
$[u^-, u^+]$. -/
theorem hasDerivAt_averagedJacobian_right {f : (Fin n → ℝ) → (Fin n → ℝ)} {G : Set (Fin n → ℝ)}
    {uPlus uMinus : Fin n → ℝ} (hG : IsOpen G) (hf : ContDiffOn ℝ 2 f G)
    (hseg : ∀ θ ∈ Set.uIcc (0 : ℝ) 1, segmentPoint uPlus uMinus θ ∈ G) (h j m : Fin n) :
    HasDerivAt
      (fun s ↦ averagedJacobian (jacobianMatrix f) (Function.update uPlus m s) uMinus h j)
      (∫ θ in (0 : ℝ)..1,
        θ * fderiv ℝ (fun v ↦ jacobianMatrix f v h j)
          (segmentPoint uPlus uMinus θ) (Pi.single m 1))
      (uPlus m) := by
  let g : ℝ × ℝ → (Fin n → ℝ) := fun p ↦ segmentPoint (Function.update uPlus m p.1) uMinus p.2
  have hg_eq : g = fun p : ℝ × ℝ ↦
      (p.2 • uPlus + (1 - p.2) • uMinus) + (p.2 * (p.1 - uPlus m)) • Pi.single m (1 : ℝ) := by
    ext ⟨s, θ⟩ k
    simpa [g, segmentPoint] using congrFun (segmentPoint_update_right_eq uPlus uMinus m s θ) k
  have hg_smooth : ContDiff ℝ 1 g := by
    rw [hg_eq]
    exact (((contDiff_snd.smul contDiff_const).add
      ((contDiff_const.sub contDiff_snd).smul contDiff_const)).add
      ((contDiff_snd.mul (contDiff_fst.sub contDiff_const)).smul contDiff_const))
  have htube : ({uPlus m} : Set ℝ) ×ˢ Set.uIcc (0 : ℝ) 1 ⊆ g ⁻¹' G := by
    rintro ⟨s, θ⟩ ⟨hs, hθ⟩
    rw [mem_singleton_iff] at hs; subst hs
    simpa [g, Function.update_eq_self] using hseg θ hθ
  obtain ⟨U, V, hU_open, _, huU, hV_sub, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_uIcc (hG.preimage hg_smooth.continuous)
      htube
  let F : ℝ → ℝ → ℝ := fun s θ ↦ jacobianMatrix f (g (s, θ)) h j
  have hF_c1 : ContDiffOn ℝ 1 F.uncurry (U ×ˢ Set.uIcc (0 : ℝ) 1) :=
    (contDiffOn_jacobianMatrix_entry hG hf h j).comp hg_smooth.contDiffOn
      fun p hp ↦ hUV ⟨hp.1, hV_sub hp.2⟩
  have hFderiv := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (a := (0 : ℝ)) (b := 1) (hU_open.mem_nhds (huU rfl)) hF_c1
  have hpoint : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
      fderiv ℝ (fun s ↦ F s θ) (uPlus m) =
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (θ * fderiv ℝ (fun v ↦ jacobianMatrix f v h j)
            (segmentPoint uPlus uMinus θ) (Pi.single m 1)) := by
    intro θ hθ
    have hdiffA : DifferentiableAt ℝ (fun v ↦ jacobianMatrix f v h j)
        (segmentPoint uPlus uMinus θ) :=
      ((contDiffOn_jacobianMatrix_entry hG hf h j).contDiffAt
        (hG.mem_nhds (hseg θ hθ))).differentiableAt one_ne_zero
    have hg_slice : HasDerivAt (fun s ↦ g (s, θ)) (θ • Pi.single m (1 : ℝ)) (uPlus m) := by
      have heq : (fun s ↦ g (s, θ)) = fun s ↦
          segmentPoint uPlus uMinus θ + (θ * (s - uPlus m)) • Pi.single m (1 : ℝ) := by
        ext s k; exact congrFun (segmentPoint_update_right_eq uPlus uMinus m s θ) k
      rw [heq]
      have hlin : HasDerivAt (fun s : ℝ ↦ θ * (s - uPlus m)) (θ * (1 - 0)) (uPlus m) :=
        ((hasDerivAt_id (uPlus m)).fun_sub (hasDerivAt_const (uPlus m) (uPlus m))).const_mul θ
      simpa using (hlin.smul_const (Pi.single m (1 : ℝ))).const_add (segmentPoint uPlus uMinus θ)
    have h0 : g (uPlus m, θ) = segmentPoint uPlus uMinus θ := by
      simp [g, Function.update_eq_self]
    have hd : HasDerivAt (fun s ↦ F s θ)
        (θ * fderiv ℝ (fun v ↦ jacobianMatrix f v h j)
          (segmentPoint uPlus uMinus θ) (Pi.single m 1)) (uPlus m) := by
      have hcomp := (h0 ▸ hdiffA.hasFDerivAt).comp_hasDerivAt (uPlus m) hg_slice
      simpa [F, h0, Function.comp_def, map_smul, smul_eq_mul] using hcomp
    exact hd.hasFDerivAt.fderiv
  have hcont_rhs := continuous_id.continuousOn.mul
    (continuousOn_fderiv_jacobianMatrix_segmentPoint hG hf hseg h j m)
  have hint_clm : IntervalIntegrable (fun θ ↦ fderiv ℝ (fun s ↦ F s θ) (uPlus m)) volume 0 1 := by
    have hcont_smul := (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ ℝ
      (1 : ℝ →L[ℝ] ℝ)).continuous.comp_continuousOn hcont_rhs
    exact hcont_smul.intervalIntegrable.congr fun θ hθ ↦
      (hpoint θ (Set.uIoc_subset_uIcc hθ)).symm
  have heval_int :
      (∫ θ in (0 : ℝ)..1, fderiv ℝ (fun s ↦ F s θ) (uPlus m)) (1 : ℝ) =
        ∫ θ in (0 : ℝ)..1,
          θ * fderiv ℝ (fun v ↦ jacobianMatrix f v h j)
            (segmentPoint uPlus uMinus θ) (Pi.single m 1) := by
    have happ := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm hint_clm
    change (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
      (∫ θ in (0 : ℝ)..1, fderiv ℝ (fun s ↦ F s θ) (uPlus m)) = _
    rw [← happ]
    exact intervalIntegral.integral_congr fun θ hθ ↦ by simp [hpoint θ hθ]
  have hderiv := hFderiv.hasDerivAt
  rw [heval_int] at hderiv
  exact hderiv

/-- Leibniz differentiation under the integral sign with respect to the left state $u^-_m$ for
the averaged Jacobian of a $C^2$ flux $f$ on an open set $G$ containing the segment
$[u^-, u^+]$. -/
theorem hasDerivAt_averagedJacobian_left {f : (Fin n → ℝ) → (Fin n → ℝ)} {G : Set (Fin n → ℝ)}
    {uPlus uMinus : Fin n → ℝ} (hG : IsOpen G) (hf : ContDiffOn ℝ 2 f G)
    (hseg : ∀ θ ∈ Set.uIcc (0 : ℝ) 1, segmentPoint uPlus uMinus θ ∈ G) (h j m : Fin n) :
    HasDerivAt
      (fun s ↦ averagedJacobian (jacobianMatrix f) uPlus (Function.update uMinus m s) h j)
      (∫ θ in (0 : ℝ)..1,
        (1 - θ) * fderiv ℝ (fun v ↦ jacobianMatrix f v h j)
          (segmentPoint uPlus uMinus θ) (Pi.single m 1))
      (uMinus m) := by
  have hseg' : ∀ θ ∈ Set.uIcc (0 : ℝ) 1, segmentPoint uMinus uPlus θ ∈ G := by
    intro θ hθ
    rw [← segmentPoint_one_sub]
    apply hseg
    rw [Set.uIcc_of_le zero_le_one] at hθ ⊢
    exact ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have hright := hasDerivAt_averagedJacobian_right hG hf hseg' h j m
  have hfun : (fun s ↦ averagedJacobian (jacobianMatrix f) uPlus (Function.update uMinus m s) h j) =
      fun s ↦ averagedJacobian (jacobianMatrix f) (Function.update uMinus m s) uPlus h j := by
    ext s; rw [averagedJacobian_symm]
  have hint_eq :
      (∫ θ in (0 : ℝ)..1, θ * fderiv ℝ (fun v ↦ jacobianMatrix f v h j)
          (segmentPoint uMinus uPlus θ) (Pi.single m 1)) =
        ∫ θ in (0 : ℝ)..1, (1 - θ) * fderiv ℝ (fun v ↦ jacobianMatrix f v h j)
          (segmentPoint uPlus uMinus θ) (Pi.single m 1) := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun θ ↦ θ * fderiv ℝ (fun v ↦ jacobianMatrix f v h j)
        (segmentPoint uMinus uPlus θ) (Pi.single m 1)) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
    simpa [segmentPoint_one_sub] using hsub.symm
  rw [hfun, ← hint_eq]
  exact hright

/-- Integration by parts identity $\int_0^1 \theta\, g'(\theta)\,\mathrm{d}\theta =
g(1) - \int_0^1 g(\theta)\,\mathrm{d}\theta$. -/
theorem integral_mul_deriv_eq_sub_integral {g g' : ℝ → ℝ}
    (hg : ∀ θ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (g' θ) θ)
    (hg' : IntervalIntegrable g' volume 0 1) :
    ∫ θ in (0 : ℝ)..1, θ * g' θ = g 1 - ∫ θ in (0 : ℝ)..1, g θ := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun θ : ℝ ↦ θ) (u' := fun _ : ℝ ↦ (1 : ℝ)) (v := g) (v' := g')
    (fun θ _ ↦ hasDerivAt_id θ) hg intervalIntegrable_const hg'
  simpa using hibp

/-- Integration by parts identity $\int_0^1 (1 - \theta)\, g'(\theta)\,\mathrm{d}\theta =
\left(\int_0^1 g(\theta)\,\mathrm{d}\theta\right) - g(0)$. -/
theorem integral_one_sub_mul_deriv_eq_integral_sub {g g' : ℝ → ℝ}
    (hg : ∀ θ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (g' θ) θ)
    (hg' : IntervalIntegrable g' volume 0 1) :
    ∫ θ in (0 : ℝ)..1, (1 - θ) * g' θ = (∫ θ in (0 : ℝ)..1, g θ) - g 0 := by
  have hu : ∀ θ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun τ : ℝ ↦ 1 - τ) (-1) θ := fun θ _ ↦ by
    simpa using (hasDerivAt_const θ (1 : ℝ)).fun_sub (hasDerivAt_id θ)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun θ : ℝ ↦ 1 - θ) (u' := fun _ : ℝ ↦ (-1 : ℝ)) (v := g) (v' := g')
    hu hg intervalIntegrable_const hg'
  simp only [sub_self, zero_mul, sub_zero, one_mul, neg_mul,
    intervalIntegral.integral_neg] at hibp
  linarith

private lemma sum_integral_weight_mul_deriv {w : ℝ → ℝ}
    {dA : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ}
    {uPlus uMinus : Fin n → ℝ} {h m : Fin n}
    (hw : ContinuousOn w (Set.uIcc 0 1))
    (hsym : ∀ θ ∈ Set.uIcc (0 : ℝ) 1, ∀ j : Fin n,
      dA (segmentPoint uPlus uMinus θ) h j m = dA (segmentPoint uPlus uMinus θ) h m j)
    (hint : ∀ j : Fin n,
      IntervalIntegrable (fun θ ↦ dA (segmentPoint uPlus uMinus θ) h j m) volume 0 1) :
    ∑ j : Fin n,
        (∫ θ in (0 : ℝ)..1, w θ * dA (segmentPoint uPlus uMinus θ) h j m) *
          (uPlus j - uMinus j) =
      ∫ θ in (0 : ℝ)..1,
        w θ * (∑ j : Fin n, dA (segmentPoint uPlus uMinus θ) h m j * (uPlus j - uMinus j)) := by
  have hint_mul : ∀ j : Fin n,
      IntervalIntegrable
        (fun θ ↦ w θ * dA (segmentPoint uPlus uMinus θ) h j m * (uPlus j - uMinus j))
        volume 0 1 := fun j ↦ ((hint j).continuousOn_mul hw).mul_const _
  calc
    ∑ j : Fin n,
        (∫ θ in (0 : ℝ)..1, w θ * dA (segmentPoint uPlus uMinus θ) h j m) * (uPlus j - uMinus j)
        = ∑ j : Fin n, ∫ θ in (0 : ℝ)..1,
            w θ * dA (segmentPoint uPlus uMinus θ) h j m * (uPlus j - uMinus j) :=
          Finset.sum_congr rfl fun j _ ↦ (intervalIntegral.integral_mul_const _ _).symm
    _ = ∫ θ in (0 : ℝ)..1,
          ∑ j : Fin n, w θ * dA (segmentPoint uPlus uMinus θ) h j m * (uPlus j - uMinus j) :=
          (intervalIntegral.integral_finsetSum fun j _ ↦ hint_mul j).symm
    _ = ∫ θ in (0 : ℝ)..1,
          w θ * (∑ j : Fin n, dA (segmentPoint uPlus uMinus θ) h m j * (uPlus j - uMinus j)) := by
          refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hsym θ hθ j, mul_assoc]

/-- General right-state contraction identity for an averaged matrix field with symmetric
partial derivatives along $[u^-, u^+]$:
$\sum_j \left(\int_0^1 \theta\, \partial_{u_m} A_{hj}\right)(u^+_j - u^-_j) =
A(u^+)_{hm} - \bar{A}(u^+, u^-)_{hm}$. -/
theorem sum_integral_mul_deriv_averagedJacobian_right
    {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {dA : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ}
    {uPlus uMinus : Fin n → ℝ} {h m : Fin n}
    (hsym : ∀ θ ∈ Set.uIcc (0 : ℝ) 1, ∀ j : Fin n,
      dA (segmentPoint uPlus uMinus θ) h j m = dA (segmentPoint uPlus uMinus θ) h m j)
    (hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ ↦ A (segmentPoint uPlus uMinus τ) h m)
        (∑ j : Fin n, dA (segmentPoint uPlus uMinus θ) h m j * (uPlus j - uMinus j)) θ)
    (hint : ∀ j : Fin n,
      IntervalIntegrable (fun θ ↦ dA (segmentPoint uPlus uMinus θ) h j m) volume 0 1) :
    ∑ j : Fin n,
        (∫ θ in (0 : ℝ)..1, θ * dA (segmentPoint uPlus uMinus θ) h j m) * (uPlus j - uMinus j) =
      A uPlus h m - averagedJacobian A uPlus uMinus h m := by
  have hint_g' : IntervalIntegrable
      (fun θ ↦ ∑ j : Fin n, dA (segmentPoint uPlus uMinus θ) h m j * (uPlus j - uMinus j))
      volume 0 1 :=
    intervalIntegrable_finsetSum fun j _ ↦ ((hint j).mul_const _).congr fun θ hθ ↦ by
      rw [hsym θ (Set.uIoc_subset_uIcc hθ) j]
  rw [sum_integral_weight_mul_deriv (w := fun θ : ℝ ↦ θ) continuous_id.continuousOn hsym hint,
    integral_mul_deriv_eq_sub_integral hderiv hint_g']
  simp

/-- General left-state contraction identity for an averaged matrix field with symmetric
partial derivatives along $[u^-, u^+]$:
$\sum_j \left(\int_0^1 (1 - \theta)\, \partial_{u_m} A_{hj}\right)(u^+_j - u^-_j) =
\bar{A}(u^+, u^-)_{hm} - A(u^-)_{hm}$. -/
theorem sum_integral_one_sub_mul_deriv_averagedJacobian_left
    {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {dA : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ}
    {uPlus uMinus : Fin n → ℝ} {h m : Fin n}
    (hsym : ∀ θ ∈ Set.uIcc (0 : ℝ) 1, ∀ j : Fin n,
      dA (segmentPoint uPlus uMinus θ) h j m = dA (segmentPoint uPlus uMinus θ) h m j)
    (hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ ↦ A (segmentPoint uPlus uMinus τ) h m)
        (∑ j : Fin n, dA (segmentPoint uPlus uMinus θ) h m j * (uPlus j - uMinus j)) θ)
    (hint : ∀ j : Fin n,
      IntervalIntegrable (fun θ ↦ dA (segmentPoint uPlus uMinus θ) h j m) volume 0 1) :
    ∑ j : Fin n,
        (∫ θ in (0 : ℝ)..1, (1 - θ) * dA (segmentPoint uPlus uMinus θ) h j m) *
          (uPlus j - uMinus j) =
      averagedJacobian A uPlus uMinus h m - A uMinus h m := by
  have hint_g' : IntervalIntegrable
      (fun θ ↦ ∑ j : Fin n, dA (segmentPoint uPlus uMinus θ) h m j * (uPlus j - uMinus j))
      volume 0 1 :=
    intervalIntegrable_finsetSum fun j _ ↦ ((hint j).mul_const _).congr fun θ hθ ↦ by
      rw [hsym θ (Set.uIoc_subset_uIcc hθ) j]
  rw [sum_integral_weight_mul_deriv (w := fun θ : ℝ ↦ 1 - θ)
      (continuous_const.sub continuous_id).continuousOn hsym hint,
    integral_one_sub_mul_deriv_eq_integral_sub hderiv hint_g']
  simp

private lemma hasDerivAt_jacobianMatrix_segmentPoint {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {G : Set (Fin n → ℝ)} {uPlus uMinus : Fin n → ℝ} (hG : IsOpen G) (hf : ContDiffOn ℝ 2 f G)
    (hseg : ∀ θ ∈ Set.uIcc (0 : ℝ) 1, segmentPoint uPlus uMinus θ ∈ G) (h m : Fin n) (θ : ℝ)
    (hθ : θ ∈ Set.uIcc (0 : ℝ) 1) :
    HasDerivAt (fun τ ↦ jacobianMatrix f (segmentPoint uPlus uMinus τ) h m)
      (∑ j : Fin n,
        fderiv ℝ (fun v ↦ jacobianMatrix f v h m) (segmentPoint uPlus uMinus θ) (Pi.single j 1) *
          (uPlus j - uMinus j)) θ := by
  have hdiff : DifferentiableAt ℝ (fun v ↦ jacobianMatrix f v h m) (segmentPoint uPlus uMinus θ) :=
    ((contDiffOn_jacobianMatrix_entry hG hf h m).contDiffAt
      (hG.mem_nhds (hseg θ hθ))).differentiableAt one_ne_zero
  have hd := hdiff.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_segmentPoint uPlus uMinus θ)
  rwa [clm_apply_eq_sum_single] at hd

/-- Exact right-state derivative contraction for the averaged Jacobian of a $C^2$ flux $f$ on an
open set $G$ containing the segment $[u^-, u^+]$:
$\sum_j \frac{\partial \bar{A}_{hj}}{\partial u^+_m} (u^+_j - u^-_j) =
A(u^+)_{hm} - \bar{A}(u^+, u^-)_{hm}$. -/
theorem sum_deriv_averagedJacobian_right_mul_sub {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {G : Set (Fin n → ℝ)} {uPlus uMinus : Fin n → ℝ} (hG : IsOpen G) (hf : ContDiffOn ℝ 2 f G)
    (hseg : ∀ θ ∈ Set.uIcc (0 : ℝ) 1, segmentPoint uPlus uMinus θ ∈ G) (h m : Fin n) :
    ∑ j : Fin n,
        deriv (fun s ↦ averagedJacobian (jacobianMatrix f)
          (Function.update uPlus m s) uMinus h j) (uPlus m) * (uPlus j - uMinus j) =
      jacobianMatrix f uPlus h m - averagedJacobian (jacobianMatrix f) uPlus uMinus h m := by
  simp_rw [fun j ↦ (hasDerivAt_averagedJacobian_right hG hf hseg h j m).deriv]
  exact sum_integral_mul_deriv_averagedJacobian_right
    (dA := fun u h j m ↦ fderiv ℝ (fun v ↦ jacobianMatrix f v h j) u (Pi.single m 1))
    (fun θ hθ j ↦ jacobianMatrix_hessian_symm hG hf (hseg θ hθ) h j m)
    (fun θ hθ ↦ hasDerivAt_jacobianMatrix_segmentPoint hG hf hseg h m θ hθ)
    (fun j ↦ (continuousOn_fderiv_jacobianMatrix_segmentPoint hG hf hseg h j m).intervalIntegrable)

/-- Exact left-state derivative contraction for the averaged Jacobian of a $C^2$ flux $f$ on an
open set $G$ containing the segment $[u^-, u^+]$:
$\sum_j \frac{\partial \bar{A}_{hj}}{\partial u^-_m} (u^+_j - u^-_j) =
\bar{A}(u^+, u^-)_{hm} - A(u^-)_{hm}$. -/
theorem sum_deriv_averagedJacobian_left_mul_sub {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {G : Set (Fin n → ℝ)} {uPlus uMinus : Fin n → ℝ} (hG : IsOpen G) (hf : ContDiffOn ℝ 2 f G)
    (hseg : ∀ θ ∈ Set.uIcc (0 : ℝ) 1, segmentPoint uPlus uMinus θ ∈ G) (h m : Fin n) :
    ∑ j : Fin n,
        deriv (fun s ↦ averagedJacobian (jacobianMatrix f)
          uPlus (Function.update uMinus m s) h j) (uMinus m) * (uPlus j - uMinus j) =
      averagedJacobian (jacobianMatrix f) uPlus uMinus h m - jacobianMatrix f uMinus h m := by
  simp_rw [fun j ↦ (hasDerivAt_averagedJacobian_left hG hf hseg h j m).deriv]
  exact sum_integral_one_sub_mul_deriv_averagedJacobian_left
    (dA := fun u h j m ↦ fderiv ℝ (fun v ↦ jacobianMatrix f v h j) u (Pi.single m 1))
    (fun θ hθ j ↦ jacobianMatrix_hessian_symm hG hf (hseg θ hθ) h j m)
    (fun θ hθ ↦ hasDerivAt_jacobianMatrix_segmentPoint hG hf hseg h m θ hθ)
    (fun j ↦ (continuousOn_fderiv_jacobianMatrix_segmentPoint hG hf hseg h j m).intervalIntegrable)

end AveragedJacobian

/-! ### Section 3: Rankine–Hugoniot, Lax Entropy, Secant Slope, and Weak Piecewise IBP -/

section ShockConditionsAndIBP

variable {n : ℕ}

/-- Averaged-Jacobian Rankine–Hugoniot condition
$\bar{A}(u^+, u^-)(u^+ - u^-) = s (u^+ - u^-)$. -/
@[expose]
def SatisfiesAveragedRankineHugoniot (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (s : ℝ)
    (uPlus uMinus : Fin n → ℝ) : Prop :=
  (averagedJacobian A uPlus uMinus).mulVec (uPlus - uMinus) = s • (uPlus - uMinus)

@[simp, grind =]
lemma satisfiesAveragedRankineHugoniot_iff {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {s : ℝ}
    {uPlus uMinus : Fin n → ℝ} :
    SatisfiesAveragedRankineHugoniot A s uPlus uMinus ↔
      (averagedJacobian A uPlus uMinus).mulVec (uPlus - uMinus) = s • (uPlus - uMinus) := Iff.rfl

/-- Spectral Rankine–Hugoniot condition for the $k$-th characteristic family:
$s = \lambda_k$ and $l_i \cdot (u^+ - u^-) = 0$ for all $i \neq k$. -/
@[expose]
def SatisfiesSpectralRankineHugoniot (lam : Fin n → ℝ) (l : Fin n → Fin n → ℝ) (k : Fin n)
    (s : ℝ) (uPlus uMinus : Fin n → ℝ) : Prop :=
  s = lam k ∧ ∀ i : Fin n, i ≠ k → l i ⬝ᵥ (uPlus - uMinus) = 0

@[grind =]
lemma satisfiesSpectralRankineHugoniot_iff {lam : Fin n → ℝ} {l : Fin n → Fin n → ℝ} {k : Fin n}
    {s : ℝ} {uPlus uMinus : Fin n → ℝ} :
    SatisfiesSpectralRankineHugoniot lam l k s uPlus uMinus ↔
      s = lam k ∧ ∀ i : Fin n, i ≠ k → l i ⬝ᵥ (uPlus - uMinus) = 0 := Iff.rfl

/-- Lax shock entropy admissibility inequality
$\lambda_k(u^+, u^+) \le \lambda_k(u^+, u^-) \le \lambda_k(u^-, u^-)$. -/
@[expose]
def SatisfiesLaxEntropyCondition (lam : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ) (k : Fin n)
    (uPlus uMinus : Fin n → ℝ) : Prop :=
  lam uPlus uPlus k ≤ lam uPlus uMinus k ∧ lam uPlus uMinus k ≤ lam uMinus uMinus k

@[grind =]
lemma satisfiesLaxEntropyCondition_iff {lam : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ} {k : Fin n}
    {uPlus uMinus : Fin n → ℝ} :
    SatisfiesLaxEntropyCondition lam k uPlus uMinus ↔
      lam uPlus uPlus k ≤ lam uPlus uMinus k ∧ lam uPlus uMinus k ≤ lam uMinus uMinus k := Iff.rfl

/-- Equivalence between `MeasureTheory.SatisfiesRankineHugoniot` and
`SatisfiesAveragedRankineHugoniot` whenever $\bar{A}(u^+, u^-)(u^+ - u^-) = f(u^+) - f(u^-)$. -/
theorem satisfiesRankineHugoniot_iff_averaged {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {s : ℝ} {uPlus uMinus : Fin n → ℝ}
    (havg : (averagedJacobian A uPlus uMinus).mulVec (uPlus - uMinus) = f uPlus - f uMinus) :
    MeasureTheory.SatisfiesRankineHugoniot f s uMinus uPlus ↔
      SatisfiesAveragedRankineHugoniot A s uPlus uMinus := by
  rw [MeasureTheory.satisfiesRankineHugoniot_iff, satisfiesAveragedRankineHugoniot_iff, havg]

/-- Orthogonality of a jump $u^+ - u^-$ satisfying the averaged Rankine–Hugoniot condition at
speed $s$ against any left eigenvector of $\bar{A}(u^+, u^-)$ with eigenvalue $\mu \neq s$. -/
theorem dotProduct_sub_eq_zero_of_averagedRankineHugoniot
    {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {s μ : ℝ} {uPlus uMinus v : Fin n → ℝ}
    (hrh : SatisfiesAveragedRankineHugoniot A s uPlus uMinus)
    (hl : IsLeftEigenpair (averagedJacobian A uPlus uMinus) μ v) (hne : μ ≠ s) :
    v ⬝ᵥ (uPlus - uMinus) = 0 := by
  by_cases h : uPlus = uMinus
  · subst h; simp
  · exact dotProduct_eq_zero_of_eigenpair_of_ne hl ⟨sub_ne_zero.mpr h, hrh⟩ hne

/-- Full equivalence between the averaged-Jacobian and spectral Rankine–Hugoniot conditions for
a $k$-shock with non-vanishing $k$-th characteristic jump component $l_k \cdot (u^+ - u^-) \neq 0$
when $\bar{A}(u^+, u^-)$ is strictly hyperbolic. -/
theorem satisfiesAveragedRankineHugoniot_iff_spectral {A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} {l r : Fin n → Fin n → ℝ} {k : Fin n} {s : ℝ} {uPlus uMinus : Fin n → ℝ}
    (hsh : IsStrictlyHyperbolicAt (averagedJacobian A uPlus uMinus) lam l r)
    (hlk : l k ⬝ᵥ (uPlus - uMinus) ≠ 0) :
    SatisfiesAveragedRankineHugoniot A s uPlus uMinus ↔
      SatisfiesSpectralRankineHugoniot lam l k s uPlus uMinus := by
  constructor
  · intro hrh
    have hlam : lam k * (l k ⬝ᵥ (uPlus - uMinus)) = s * (l k ⬝ᵥ (uPlus - uMinus)) := by
      calc lam k * (l k ⬝ᵥ (uPlus - uMinus))
          = l k ⬝ᵥ (averagedJacobian A uPlus uMinus).mulVec (uPlus - uMinus) :=
            ((hsh.2.1 k).dotProduct_mulVec (uPlus - uMinus)).symm
        _ = l k ⬝ᵥ (s • (uPlus - uMinus)) := by rw [satisfiesAveragedRankineHugoniot_iff.mp hrh]
        _ = s * (l k ⬝ᵥ (uPlus - uMinus)) := by rw [dotProduct_smul, smul_eq_mul]
    have hs : s = lam k := (mul_right_cancel₀ hlk hlam).symm
    exact ⟨hs, fun i hik ↦ dotProduct_sub_eq_zero_of_averagedRankineHugoniot hrh (hsh.2.1 i)
      (hs ▸ hsh.1.injective.ne hik)⟩
  · rintro ⟨hs, horth⟩
    rw [satisfiesAveragedRankineHugoniot_iff]
    have hexp : uPlus - uMinus = (l k ⬝ᵥ (uPlus - uMinus)) • r k := by
      conv_lhs => rw [← hsh.spectral_expansion (uPlus - uMinus)]
      exact Finset.sum_eq_single k
        (fun i _ hik ↦ by rw [horth i hik, zero_smul])
        (fun hk ↦ absurd (Finset.mem_univ k) hk)
    rw [hexp, Matrix.mulVec_smul, (isRightEigenpair_iff.mp (hsh.2.2.1 k)).2, hs, smul_comm]

private theorem exists_satisfiesAveragedRankineHugoniot :
    ∃ (A : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ) (uPlus uMinus : Fin 2 → ℝ),
      uPlus ≠ uMinus ∧ SatisfiesAveragedRankineHugoniot A s uPlus uMinus := by
  refine ⟨fun _ ↦ diagMatrix, diagSpeeds 0, diagBasis 0, 0,
    fun h ↦ by have h0 := congrFun h 0; simp [diagBasis] at h0, ?_⟩
  rw [satisfiesAveragedRankineHugoniot_iff, sub_zero]
  have havg : averagedJacobian (fun _ ↦ diagMatrix) (diagBasis 0) 0 = diagMatrix := by
    ext h j; simp
  rw [havg]; exact (isStrictlyHyperbolicAt_diagMatrix.2.2.1 0).2

private theorem exists_not_satisfiesAveragedRankineHugoniot :
    ∃ (A : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ) (uPlus uMinus : Fin 2 → ℝ),
      ¬ SatisfiesAveragedRankineHugoniot A s uPlus uMinus := by
  refine ⟨fun _ ↦ diagMatrix, 0, diagBasis 0, 0, fun h ↦ ?_⟩
  rw [satisfiesAveragedRankineHugoniot_iff, sub_zero] at h
  have havg : averagedJacobian (fun _ ↦ diagMatrix) (diagBasis 0) 0 = diagMatrix := by
    ext i j; simp
  rw [havg] at h
  have h0 := congrFun h 0
  simp [diagMatrix, diagSpeeds, diagBasis, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0

private theorem exists_satisfiesSpectralRankineHugoniot :
    ∃ (lam : Fin 2 → ℝ) (l : Fin 2 → Fin 2 → ℝ) (k : Fin 2) (s : ℝ) (uPlus uMinus : Fin 2 → ℝ),
      uPlus ≠ uMinus ∧ SatisfiesSpectralRankineHugoniot lam l k s uPlus uMinus := by
  refine ⟨diagSpeeds, diagBasis, 0, diagSpeeds 0, diagBasis 0, 0,
    fun h ↦ by have h0 := congrFun h 0; simp [diagBasis] at h0, rfl, fun i hi ↦ ?_⟩
  fin_cases i
  · exact absurd rfl hi
  · simp [diagBasis, dotProduct, Fin.sum_univ_two]

private theorem exists_not_satisfiesSpectralRankineHugoniot :
    ∃ (lam : Fin 2 → ℝ) (l : Fin 2 → Fin 2 → ℝ) (k : Fin 2) (s : ℝ) (uPlus uMinus : Fin 2 → ℝ),
      ¬ SatisfiesSpectralRankineHugoniot lam l k s uPlus uMinus :=
  ⟨diagSpeeds, diagBasis, 0, 0, diagBasis 0, 0, fun h ↦ by have := h.1; simp [diagSpeeds] at this⟩

private theorem exists_satisfiesLaxEntropyCondition :
    ∃ (lam : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Fin 2 → ℝ) (k : Fin 2) (uPlus uMinus : Fin 2 → ℝ),
      uPlus ≠ uMinus ∧ SatisfiesLaxEntropyCondition lam k uPlus uMinus := by
  refine ⟨fun u v i ↦ (u i + v i) / 2, 0, 0, diagBasis 0,
    fun h ↦ by have h0 := congrFun h 0; simp [diagBasis] at h0, ?_⟩
  rw [satisfiesLaxEntropyCondition_iff]
  simp [diagBasis]; norm_num

private theorem exists_not_satisfiesLaxEntropyCondition :
    ∃ (lam : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Fin 2 → ℝ) (k : Fin 2) (uPlus uMinus : Fin 2 → ℝ),
      ¬ SatisfiesLaxEntropyCondition lam k uPlus uMinus := by
  refine ⟨fun u v i ↦ (u i + v i) / 2, 0, diagBasis 0, 0, fun h ↦ ?_⟩
  rw [satisfiesLaxEntropyCondition_iff] at h
  simp [diagBasis] at h; linarith [h.1]

/-- Secant slope $(p(\rho^+) - p(\rho^-)) / (\rho^+ - \rho^-)$ between two scalar states
(taking Mathlib's totalized value $0$ on the diagonal $\rho^+ = \rho^-$; all calculus lemmas
explicitly guard $\rho^+ \neq \rho^-$). -/
@[expose]
noncomputable def secantSlope (p : ℝ → ℝ) (ρPlus ρMinus : ℝ) : ℝ :=
  (p ρPlus - p ρMinus) / (ρPlus - ρMinus)

lemma secantSlope_def (p : ℝ → ℝ) (ρPlus ρMinus : ℝ) :
    secantSlope p ρPlus ρMinus = (p ρPlus - p ρMinus) / (ρPlus - ρMinus) := rfl

@[grind =]
lemma secantSlope_apply (p : ℝ → ℝ) (ρPlus ρMinus : ℝ) :
    secantSlope p ρPlus ρMinus = (p ρPlus - p ρMinus) / (ρPlus - ρMinus) := rfl

/-- Symmetry of the secant slope under exchanging $\rho^+$ and $\rho^-$. -/
lemma secantSlope_symm (p : ℝ → ℝ) (ρPlus ρMinus : ℝ) :
    secantSlope p ρPlus ρMinus = secantSlope p ρMinus ρPlus := by
  rw [secantSlope_apply, secantSlope_apply,
    show p ρPlus - p ρMinus = -(p ρMinus - p ρPlus) by ring,
    show ρPlus - ρMinus = -(ρMinus - ρPlus) by ring, neg_div_neg_eq]

/-- Clearing the denominator of `secantSlope` for distinct states $\rho^+ \neq \rho^-$. -/
lemma secantSlope_mul_sub {p : ℝ → ℝ} {ρPlus ρMinus : ℝ} (hne : ρPlus ≠ ρMinus) :
    secantSlope p ρPlus ρMinus * (ρPlus - ρMinus) = p ρPlus - p ρMinus :=
  div_mul_cancel₀ _ (sub_ne_zero.mpr hne)

/-- Right-state derivative of `secantSlope` at distinct states $\rho^+ \neq \rho^-$. -/
theorem hasDerivAt_secantSlope_right {p : ℝ → ℝ} {p' ρPlus ρMinus : ℝ}
    (hp : HasDerivAt p p' ρPlus) (hne : ρPlus ≠ ρMinus) :
    HasDerivAt (fun ρ ↦ secantSlope p ρ ρMinus)
      ((p' - secantSlope p ρPlus ρMinus) / (ρPlus - ρMinus)) ρPlus := by
  have hsub : ρPlus - ρMinus ≠ 0 := sub_ne_zero.mpr hne
  have hdiv := (hp.sub_const (p ρMinus)).fun_div ((hasDerivAt_id' ρPlus).sub_const ρMinus) hsub
  convert hdiv using 1
  · rfl
  · rw [secantSlope_apply]; field_simp [hsub]

/-- Left-state derivative of `secantSlope` at distinct states $\rho^+ \neq \rho^-$. -/
theorem hasDerivAt_secantSlope_left {p : ℝ → ℝ} {p' ρPlus ρMinus : ℝ}
    (hp : HasDerivAt p p' ρMinus) (hne : ρPlus ≠ ρMinus) :
    HasDerivAt (fun ρ ↦ secantSlope p ρPlus ρ)
      ((secantSlope p ρPlus ρMinus - p') / (ρPlus - ρMinus)) ρMinus := by
  have hsym : (fun ρ ↦ secantSlope p ρPlus ρ) = fun ρ ↦ secantSlope p ρ ρPlus := by
    ext ρ; exact secantSlope_symm p ρPlus ρ
  rw [hsym]
  convert hasDerivAt_secantSlope_right hp hne.symm using 1
  rw [secantSlope_symm p ρMinus ρPlus]
  have hsub : ρPlus - ρMinus ≠ 0 := sub_ne_zero.mpr hne
  have hsub' : ρMinus - ρPlus ≠ 0 := sub_ne_zero.mpr hne.symm
  field_simp [hsub, hsub']; ring

/-- Right-state derivative of $\sqrt{\mathrm{secantSlope}\, p\, \rho\, \rho^-}$ at distinct states
with strictly positive secant slope. -/
theorem hasDerivAt_sqrt_secantSlope_right {p : ℝ → ℝ} {p' ρPlus ρMinus : ℝ}
    (hp : HasDerivAt p p' ρPlus) (hne : ρPlus ≠ ρMinus)
    (hpos : 0 < secantSlope p ρPlus ρMinus) :
    HasDerivAt (fun ρ ↦ Real.sqrt (secantSlope p ρ ρMinus))
      ((p' - secantSlope p ρPlus ρMinus) /
        (2 * Real.sqrt (secantSlope p ρPlus ρMinus) * (ρPlus - ρMinus))) ρPlus := by
  convert (hasDerivAt_secantSlope_right hp hne).sqrt hpos.ne' using 1
  have hsub : ρPlus - ρMinus ≠ 0 := sub_ne_zero.mpr hne
  have hsq : Real.sqrt (secantSlope p ρPlus ρMinus) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hsub, hsq]

/-- Left-state derivative of $\sqrt{\mathrm{secantSlope}\, p\, \rho^+\, \rho}$ at distinct states
with strictly positive secant slope. -/
theorem hasDerivAt_sqrt_secantSlope_left {p : ℝ → ℝ} {p' ρPlus ρMinus : ℝ}
    (hp : HasDerivAt p p' ρMinus) (hne : ρPlus ≠ ρMinus)
    (hpos : 0 < secantSlope p ρPlus ρMinus) :
    HasDerivAt (fun ρ ↦ Real.sqrt (secantSlope p ρPlus ρ))
      ((secantSlope p ρPlus ρMinus - p') /
        (2 * Real.sqrt (secantSlope p ρPlus ρMinus) * (ρPlus - ρMinus))) ρMinus := by
  convert (hasDerivAt_secantSlope_left hp hne).sqrt hpos.ne' using 1
  have hsub : ρPlus - ρMinus ≠ 0 := sub_ne_zero.mpr hne
  have hsq : Real.sqrt (secantSlope p ρPlus ρMinus) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hsub, hsq]

/-- Right-state derivative of $-\sqrt{\mathrm{secantSlope}\, p\, \rho\, \rho^-}$ at distinct
states with strictly positive secant slope. -/
theorem hasDerivAt_neg_sqrt_secantSlope_right {p : ℝ → ℝ} {p' ρPlus ρMinus : ℝ}
    (hp : HasDerivAt p p' ρPlus) (hne : ρPlus ≠ ρMinus)
    (hpos : 0 < secantSlope p ρPlus ρMinus) :
    HasDerivAt (fun ρ ↦ -Real.sqrt (secantSlope p ρ ρMinus))
      (-((p' - secantSlope p ρPlus ρMinus) /
        (2 * Real.sqrt (secantSlope p ρPlus ρMinus) * (ρPlus - ρMinus)))) ρPlus :=
  (hasDerivAt_sqrt_secantSlope_right hp hne hpos).neg

/-- Left-state derivative of $-\sqrt{\mathrm{secantSlope}\, p\, \rho^+\, \rho}$ at distinct
states with strictly positive secant slope. -/
theorem hasDerivAt_neg_sqrt_secantSlope_left {p : ℝ → ℝ} {p' ρPlus ρMinus : ℝ}
    (hp : HasDerivAt p p' ρMinus) (hne : ρPlus ≠ ρMinus)
    (hpos : 0 < secantSlope p ρPlus ρMinus) :
    HasDerivAt (fun ρ ↦ -Real.sqrt (secantSlope p ρPlus ρ))
      (-((secantSlope p ρPlus ρMinus - p') /
        (2 * Real.sqrt (secantSlope p ρPlus ρMinus) * (ρPlus - ρMinus)))) ρMinus :=
  (hasDerivAt_sqrt_secantSlope_left hp hne hpos).neg

/-- Interface Rankine–Hugoniot jump residual $s (w^+ - w^-) - (F^+ - F^-)$ across a shock of
speed $s$. -/
@[expose]
def interfaceJumpResidual (s : ℝ) (wPlus wMinus FPlus FMinus : Fin n → ℝ) : Fin n → ℝ :=
  s • (wPlus - wMinus) - (FPlus - FMinus)

lemma interfaceJumpResidual_def (s : ℝ) (wPlus wMinus FPlus FMinus : Fin n → ℝ) :
    interfaceJumpResidual s wPlus wMinus FPlus FMinus =
      s • (wPlus - wMinus) - (FPlus - FMinus) := rfl

@[simp, grind =]
lemma interfaceJumpResidual_apply (s : ℝ) (wPlus wMinus FPlus FMinus : Fin n → ℝ) (i : Fin n) :
    interfaceJumpResidual s wPlus wMinus FPlus FMinus i =
      s * (wPlus i - wMinus i) - (FPlus i - FMinus i) := rfl

/-- Characterization of the vanishing of `interfaceJumpResidual` as
$s (w^+ - w^-) = F^+ - F^-$. -/
lemma interfaceJumpResidual_eq_zero_iff {s : ℝ} {wPlus wMinus FPlus FMinus : Fin n → ℝ} :
    interfaceJumpResidual s wPlus wMinus FPlus FMinus = 0 ↔
      s • (wPlus - wMinus) = FPlus - FMinus := sub_eq_zero

/-- Weak test-function characterization: `interfaceJumpResidual` vanishes if and only if its
dot product with every test vector $\varphi \in \mathbb{R}^n$ vanishes. -/
theorem forall_dotProduct_interfaceJumpResidual_iff {s : ℝ}
    {wPlus wMinus FPlus FMinus : Fin n → ℝ} :
    (∀ φ : Fin n → ℝ, φ ⬝ᵥ interfaceJumpResidual s wPlus wMinus FPlus FMinus = 0) ↔
      interfaceJumpResidual s wPlus wMinus FPlus FMinus = 0 :=
  ⟨fun h ↦ by ext i; simpa [dotProduct, Pi.single_apply] using h (Pi.single i 1),
    fun h φ ↦ by rw [h, dotProduct_zero]⟩

private lemma hasDerivAt_dotProduct {u u' v v' : ℝ → Fin n → ℝ} {x : ℝ}
    (hu : HasDerivAt u (u' x) x) (hv : HasDerivAt v (v' x) x) :
    HasDerivAt (fun y ↦ u y ⬝ᵥ v y) (u' x ⬝ᵥ v x + u x ⬝ᵥ v' x) x := by
  have hsum : HasDerivAt (fun y ↦ ∑ i : Fin n, u y i * v y i)
      (∑ i : Fin n, (u' x i * v x i + u x i * v' x i)) x :=
    HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pi.mp hu i).mul (hasDerivAt_pi.mp hv i)
  simpa [dotProduct, Finset.sum_add_distrib] using hsum

/-- One-dimensional piecewise integration by parts across an interface $c$ for a test function
$\varphi$ vanishing at $a$ and $b$: the sum of the two piecewise divergence integrals equals
$-\varphi(c) \cdot (F^+(c) - F^-(c))$. -/
theorem integral_piecewise_flux_ibp_eq_jump {φ φ' FMinus FMinus' FPlus FPlus' : ℝ → Fin n → ℝ}
    {a c b : ℝ}
    (hφL : ∀ x ∈ Set.uIcc a c, HasDerivAt φ (φ' x) x)
    (hφR : ∀ x ∈ Set.uIcc c b, HasDerivAt φ (φ' x) x)
    (hFL : ∀ x ∈ Set.uIcc a c, HasDerivAt FMinus (FMinus' x) x)
    (hFR : ∀ x ∈ Set.uIcc c b, HasDerivAt FPlus (FPlus' x) x)
    (hintL : IntervalIntegrable (fun x ↦ φ' x ⬝ᵥ FMinus x + φ x ⬝ᵥ FMinus' x) volume a c)
    (hintR : IntervalIntegrable (fun x ↦ φ' x ⬝ᵥ FPlus x + φ x ⬝ᵥ FPlus' x) volume c b)
    (hφa : φ a = 0) (hφb : φ b = 0) :
    (∫ x in a..c, (φ' x ⬝ᵥ FMinus x + φ x ⬝ᵥ FMinus' x)) +
        (∫ x in c..b, (φ' x ⬝ᵥ FPlus x + φ x ⬝ᵥ FPlus' x)) =
      -(φ c ⬝ᵥ (FPlus c - FMinus c)) := by
  have hL := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ hasDerivAt_dotProduct (hφL x hx) (hFL x hx)) hintL
  have hR := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ hasDerivAt_dotProduct (hφR x hx) (hFR x hx)) hintR
  rw [hL, hR, hφa, hφb, zero_dotProduct, zero_dotProduct, dotProduct_sub]
  ring

end ShockConditionsAndIBP

end PaperLib.Analysis.PDE.HyperbolicGTV
