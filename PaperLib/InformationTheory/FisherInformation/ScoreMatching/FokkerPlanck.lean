module

public import PaperLib.InformationTheory.FisherInformation.ScoreMatching.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Fokker–Planck PDE, Drift-Corrected Field, Log-Likelihood ODE, and Score PDE

Coordinate-free $d$-dimensional Fokker–Planck operator and its equivalences with the
probability-flow continuity equation, the log-likelihood (LL) ODE, and the Score PDE on
finite-dimensional real inner product spaces `E`, together with matrix specializations on
`EuclideanSpace ℝ ι` and nontrivial `EuclideanSpace ℝ (Fin 2)` Brownian motion witnesses.

## Main declarations

- `PaperLib.InformationTheory.opDiv`, `PaperLib.InformationTheory.opDiv_def`,
  `PaperLib.InformationTheory.opDivEvalMap`,
  `PaperLib.InformationTheory.inner_opDiv_right`,
  `PaperLib.InformationTheory.opDiv_eq_sum_orthonormalBasis`,
  `PaperLib.InformationTheory.opDiv_smul`.
- `PaperLib.InformationTheory.driftCorrected`, `PaperLib.InformationTheory.probFlowVelocity`,
  `PaperLib.InformationTheory.llOperator`, `PaperLib.InformationTheory.fokkerPlanckRhs`, plus
  `@[simp]` zero/const lemmas and `PaperLib.InformationTheory.divVec_gradient_eq_laplacian`.
- `PaperLib.InformationTheory.fokkerPlanckRhs_eq_neg_divVec_probFlowVelocity` and
  `PaperLib.InformationTheory.fokkerPlanckRhs_eq_mul_llOperator`: equivalence between the
  second-order Fokker–Planck operator, the probability-flow continuity equation, and the
  log-likelihood operator.
- `PaperLib.InformationTheory.hasDerivAt_log_of_fokkerPlanck` and
  `PaperLib.InformationTheory.fokkerPlanck_of_hasDerivAt_log`: equivalence between the
  Fokker–Planck PDE and the log-likelihood ODE.
- `PaperLib.InformationTheory.hasDerivAt_gradient_of_llOperator`: Schwarz-symmetry derivation of
  the Score PDE from the log-likelihood ODE.
- `PaperLib.InformationTheory.driftCorrectedMat`,
  `PaperLib.InformationTheory.probFlowVelocityMat`, `PaperLib.InformationTheory.llOperatorMat`,
  `PaperLib.InformationTheory.fokkerPlanckRhsMat` and bridge theorems.
- `PaperLib.InformationTheory.bmGaussian2D`,
  `PaperLib.InformationTheory.bmGaussian2D_solves_llOperator`,
  `PaperLib.InformationTheory.bmGaussian2D_solves_fokkerPlanck`,
  `PaperLib.InformationTheory.bmGaussian2D_solves_scorePDE`,
  `PaperLib.InformationTheory.wrongSignScore2D_fails_llOperator`,
  `PaperLib.InformationTheory.wrongSignScore2D_fails_scorePDE`.

## References

* Zheyuan Hu, Zhongqiang Zhang, George Em Karniadakis, Kenji Kawaguchi, *Score-Based
  Physics-Informed Neural Networks for High-Dimensional Fokker-Planck Equations*,
  arXiv:2402.07465 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Real Set
open scoped ContDiff Gradient Matrix Matrix.Norms.L2Operator RealInnerProductSpace Topology

namespace PaperLib.InformationTheory

/-! ### 1. Coordinate-Free Operator Row Divergence `opDiv` -/

private def clmAdjointCLM (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) where
  toFun T := T.adjoint
  map_add' A B := by simp
  map_smul' c A := by simp
  cont := ContinuousLinearMap.adjoint.continuous

section OpDiv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]

/-- Pointwise evaluation operator `h ↦ (fderiv ℝ M x h).adjoint v` for `opDiv`. -/
def opDivEvalMap (M : E → (E →L[ℝ] E)) (x v : E) : E →ₗ[ℝ] E where
  toFun h := (fderiv ℝ M x h).adjoint v
  map_add' h₁ h₂ := by simp
  map_smul' c h := by simp

private def opDivDualLM (M : E → (E →L[ℝ] E)) (x : E) : E →ₗ[ℝ] ℝ where
  toFun v := LinearMap.trace ℝ E (opDivEvalMap M x v)
  map_add' u v := by
    have h : opDivEvalMap M x (u + v) = opDivEvalMap M x u + opDivEvalMap M x v := by
      ext h; simp [opDivEvalMap]
    rw [h, map_add]
  map_smul' c v := by
    have h : opDivEvalMap M x (c • v) = c • opDivEvalMap M x v := by
      ext h; simp [opDivEvalMap]
    rw [h, map_smul]; rfl

/-- Coordinate-free row divergence `opDiv M x` of an operator-valued field `M : E → (E →L[ℝ] E)`,
representing `v ↦ divVec (fun y ↦ (M y).adjoint v) x` via the Riesz isomorphism. -/
def opDiv (M : E → (E →L[ℝ] E)) (x : E) : E :=
  (toDual ℝ E).symm (LinearMap.toContinuousLinearMap (opDivDualLM M x))

/-- Definitional characterization of `opDiv` as the Riesz dual of
`v ↦ LinearMap.trace ℝ E (h ↦ (fderiv ℝ M x h).adjoint v)`. -/
lemma opDiv_def (M : E → (E →L[ℝ] E)) (x v : E) :
    ⟪opDiv M x, v⟫_ℝ = LinearMap.trace ℝ E (opDivEvalMap M x v) := by
  change ⟪(toDual ℝ E).symm (LinearMap.toContinuousLinearMap (opDivDualLM M x)), v⟫_ℝ = _
  rw [← toDual_apply_apply (𝕜 := ℝ) (E := E), LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- Pairing `opDiv M x` with a test vector `v` equals `divVec (fun y ↦ (M y).adjoint v) x`
where `M` is differentiable at `x`. -/
theorem inner_opDiv_right {M : E → (E →L[ℝ] E)} {x : E} (hM : DifferentiableAt ℝ M x) (v : E) :
    ⟪opDiv M x, v⟫_ℝ = divVec (fun y ↦ (M y).adjoint v) x := by
  let Ladj : (E →L[ℝ] E) →L[ℝ] E := (ContinuousLinearMap.apply ℝ E v).comp (clmAdjointCLM E)
  have hcomp : HasFDerivAt (fun y ↦ (M y).adjoint v) (Ladj.comp (fderiv ℝ M x)) x := by
    change HasFDerivAt (⇑Ladj ∘ M) (Ladj.comp (fderiv ℝ M x)) x
    exact Ladj.hasFDerivAt.comp x hM.hasFDerivAt
  have heval : (Ladj.comp (fderiv ℝ M x) : E →ₗ[ℝ] E) = opDivEvalMap M x v := by
    ext h; rfl
  rw [divVec_apply, hcomp.fderiv, heval, opDiv_def]

/-- Orthonormal basis expansion of `opDiv`:
$\mathrm{opDiv}(M)(x) = \sum_i DM(x)(b_i)(b_i)$. -/
theorem opDiv_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (M : E → (E →L[ℝ] E)) (x : E) : opDiv M x = ∑ i, fderiv ℝ M x (b i) (b i) := by
  refine ext_inner_right ℝ fun v ↦ ?_
  have hlhs : ⟪opDiv M x, v⟫_ℝ = LinearMap.trace ℝ E (opDivEvalMap M x v) := by
    change ⟪(toDual ℝ E).symm (LinearMap.toContinuousLinearMap (opDivDualLM M x)), v⟫_ℝ = _
    rw [← toDual_apply_apply (𝕜 := ℝ) (E := E), LinearIsometryEquiv.apply_symm_apply]
    rfl
  rw [hlhs, LinearMap.trace_eq_sum_inner _ b, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ⟪b i, (fderiv ℝ M x (b i)).adjoint v⟫_ℝ = ⟪fderiv ℝ M x (b i) (b i), v⟫_ℝ
  exact ContinuousLinearMap.adjoint_inner_right _ _ _

/-- `opDiv` of the zero operator field vanishes everywhere. -/
@[simp, grind =]
theorem opDiv_zero (x : E) : opDiv (0 : E → (E →L[ℝ] E)) x = 0 := by
  let b := stdOrthonormalBasis ℝ E
  simp [opDiv_eq_sum_orthonormalBasis b]

/-- `opDiv` of a constant operator field vanishes everywhere. -/
@[simp]
theorem opDiv_const (C : E →L[ℝ] E) (x : E) : opDiv (fun _ : E ↦ C) x = 0 := by
  let b := stdOrthonormalBasis ℝ E
  simp [opDiv_eq_sum_orthonormalBasis b]

/-- `opDiv` commutes with negation. -/
@[simp, grind =]
theorem opDiv_neg (M : E → (E →L[ℝ] E)) (x : E) : opDiv (-M) x = -opDiv M x := by
  let b := stdOrthonormalBasis ℝ E
  simp [opDiv_eq_sum_orthonormalBasis b, fderiv_neg, Finset.sum_neg_distrib]

/-- `opDiv` commutes with constant scalar multiplication. -/
@[simp, grind =]
theorem opDiv_const_smul (c : ℝ) (M : E → (E →L[ℝ] E)) (x : E) :
    opDiv (c • M) x = c • opDiv M x := by
  let b := stdOrthonormalBasis ℝ E
  simp [opDiv_eq_sum_orthonormalBasis b, fderiv_const_smul_field, Finset.smul_sum]

/-- `opDiv` is additive at points of differentiability. -/
@[simp]
theorem opDiv_add {M₁ M₂ : E → (E →L[ℝ] E)} {x : E} (h₁ : DifferentiableAt ℝ M₁ x)
    (h₂ : DifferentiableAt ℝ M₂ x) : opDiv (M₁ + M₂) x = opDiv M₁ x + opDiv M₂ x := by
  let b := stdOrthonormalBasis ℝ E
  simp [opDiv_eq_sum_orthonormalBasis b, fderiv_add h₁ h₂, Finset.sum_add_distrib]

/-- Local congruence of `opDiv`: if `M₁ =ᶠ[𝓝 x] M₂`, then `opDiv M₁ x = opDiv M₂ x`. -/
theorem eventuallyEq_opDiv_eq {M₁ M₂ : E → (E →L[ℝ] E)} {x : E}
    (h : M₁ =ᶠ[𝓝 x] M₂) : opDiv M₁ x = opDiv M₂ x := by
  let b := stdOrthonormalBasis ℝ E
  simp [opDiv_eq_sum_orthonormalBasis b, h.fderiv_eq]

/-- Product rule for `opDiv`:
$\mathrm{opDiv}(p M)(x) = p(x)\,\mathrm{opDiv}(M)(x) + M(x)(\nabla p(x))$. -/
theorem opDiv_smul {p : E → ℝ} {M : E → (E →L[ℝ] E)} {x : E} (hp : DifferentiableAt ℝ p x)
    (hM : DifferentiableAt ℝ M x) :
    opDiv (fun y ↦ p y • M y) x = p x • opDiv M x + M x (gradient p x) := by
  let b := stdOrthonormalBasis ℝ E
  rw [opDiv_eq_sum_orthonormalBasis b _ x, opDiv_eq_sum_orthonormalBasis b M x]
  have hfd := fderiv_fun_smul hp hM
  simp only [hfd, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, Finset.sum_add_distrib, Finset.smul_sum]
  congr 1
  have hgrad : M x (gradient p x) = ∑ i, fderiv ℝ p x (b i) • M x (b i) := by
    conv_lhs => rw [← b.sum_repr' (gradient p x)]
    simp only [map_sum, map_smul, inner_gradient_right, conj_trivial]
  rw [hgrad]

omit [CompleteSpace E] in
private def opDivSumCLM : (E →L[ℝ] (E →L[ℝ] E)) →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ ∑ i, A (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i)
      map_add' := fun A B ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c A ↦ by simp [Finset.smul_sum] }

private lemma opDiv_eq_opDivSumCLM (M : E → (E →L[ℝ] E)) :
    opDiv M = fun x ↦ opDivSumCLM (fderiv ℝ M x) := by
  funext x; exact opDiv_eq_sum_orthonormalBasis (stdOrthonormalBasis ℝ E) M x

/-- If `M` is `C^n` at `x` with `m + 1 ≤ n`, then `opDiv M` is `C^m` at `x`. -/
theorem contDiffAt_opDiv {m n : WithTop ℕ∞} {M : E → (E →L[ℝ] E)} {x : E}
    (hM : ContDiffAt ℝ n M x) (hm : m + 1 ≤ n) : ContDiffAt ℝ m (opDiv M) x := by
  rw [opDiv_eq_opDivSumCLM]
  exact (opDivSumCLM (E := E)).contDiff.contDiffAt.comp x (hM.fderiv_right hm)

/-- If `M` is `C^n` on `E` with `m + 1 ≤ n`, then `opDiv M` is `C^m`. -/
theorem contDiff_opDiv {m n : WithTop ℕ∞} {M : E → (E →L[ℝ] E)}
    (hM : ContDiff ℝ n M) (hm : m + 1 ≤ n) : ContDiff ℝ m (opDiv M) := by
  rw [opDiv_eq_opDivSumCLM]
  exact (opDivSumCLM (E := E)).contDiff.comp (hM.fderiv_right hm)

/-- `divVec (gradient u) x = Δ u x` on any finite-dimensional real inner product space `E`. -/
theorem divVec_gradient_eq_laplacian (u : E → ℝ) (x : E) :
    divVec (gradient u) x = Δ u x := by
  let b := stdOrthonormalBasis ℝ E
  rw [divVec_eq_sum_orthonormalBasis b (gradient u) x,
    laplacian_eq_iteratedFDeriv_orthonormalBasis u b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm, ← toDual_apply_apply (𝕜 := ℝ) (E := E), iteratedFDeriv_two_apply]
  let e : E ≃L[ℝ] StrongDual ℝ E :=
    { toFun := toDual ℝ E
      invFun := (toDual ℝ E).symm
      left_inv := (toDual ℝ E).symm_apply_apply
      right_inv := (toDual ℝ E).apply_symm_apply
      map_add' := map_add _
      map_smul' := fun c z ↦ by simp
      continuous_toFun := (toDual ℝ E).continuous
      continuous_invFun := (toDual ℝ E).symm.continuous }
  have hcomp : fderiv ℝ (fun y ↦ e (gradient u y)) x =
      (e : E →L[ℝ] StrongDual ℝ E).comp (fderiv ℝ (gradient u) x) :=
    e.comp_fderiv
  have hpt : (fun y ↦ e (gradient u y)) = fderiv ℝ u := by
    funext y; exact toDual_gradient
  rw [hpt] at hcomp
  exact (congrArg (fun L : E →L[ℝ] StrongDual ℝ E ↦ L (b i) (b i)) hcomp).symm

end OpDiv

/-! ### 2. Drift-Corrected Field, LL ODE Operator, Probability Flow Velocity, and Fokker–Planck -/

section Operators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]

/-- **Drift-corrected vector field**:
$A(x, t) := f(x, t) - \frac{1}{2}\mathrm{opDiv}\bigl(y \mapsto G(y, t) G(y, t)^*\bigr)(x)$. -/
def driftCorrected (f : E → ℝ → E) (G : E → ℝ → (E →L[ℝ] E)) (x : E) (t : ℝ) : E :=
  f x t - (1 / 2 : ℝ) • opDiv (fun y ↦ (G y t).comp (G y t).adjoint) x

lemma driftCorrected_def (f : E → ℝ → E) (G : E → ℝ → (E →L[ℝ] E)) (x : E) (t : ℝ) :
    driftCorrected f G x t =
      f x t - (1 / 2 : ℝ) • opDiv (fun y ↦ (G y t).comp (G y t).adjoint) x := by rfl

@[simp]
theorem driftCorrected_const_diffusion (f : E → ℝ → E) (G₀ : ℝ → (E →L[ℝ] E)) (x : E) (t : ℝ) :
    driftCorrected f (fun _ τ ↦ G₀ τ) x t = f x t := by simp [driftCorrected_def]

theorem driftCorrected_zero_diffusion (f : E → ℝ → E) (x : E) (t : ℝ) :
    driftCorrected f (fun _ _ ↦ 0) x t = f x t := by simp [driftCorrected_def]

/-- **Probability-flow ODE velocity field**:
$\tilde{f}(x, t) := A(x, t) - \frac{1}{2} G(x, t) G(x, t)^* s(x, t)$. -/
def probFlowVelocity (A : E → ℝ → E) (G : E → ℝ → (E →L[ℝ] E)) (s : E → ℝ → E)
    (x : E) (t : ℝ) : E :=
  A x t - (1 / 2 : ℝ) • (G x t ((G x t).adjoint (s x t)))

omit [FiniteDimensional ℝ E] in
lemma probFlowVelocity_def (A : E → ℝ → E) (G : E → ℝ → (E →L[ℝ] E)) (s : E → ℝ → E)
    (x : E) (t : ℝ) :
    probFlowVelocity A G s x t = A x t - (1 / 2 : ℝ) • (G x t ((G x t).adjoint (s x t))) := by rfl

omit [FiniteDimensional ℝ E] in
@[simp]
theorem probFlowVelocity_zero_score (A : E → ℝ → E) (G : E → ℝ → (E →L[ℝ] E)) (x : E) (t : ℝ) :
    probFlowVelocity A G (fun _ _ ↦ 0) x t = A x t := by simp [probFlowVelocity_def]

omit [FiniteDimensional ℝ E] in
@[simp]
theorem probFlowVelocity_zero_diffusion (A : E → ℝ → E) (s : E → ℝ → E) (x : E) (t : ℝ) :
    probFlowVelocity A (fun _ _ ↦ 0) s x t = A x t := by simp [probFlowVelocity_def]

/-- **Log-likelihood (LL) ODE right-hand side operator**:
$\mathcal{L}(A, G, s)(x, t) := -\bigl(\nabla \cdot \tilde{f}(\cdot, t)(x)
+ \langle s(x, t), \tilde{f}(x, t)\rangle\bigr)$,
where $\tilde{f} = \mathrm{probFlowVelocity}(A, G, s)$. -/
def llOperator (A : E → ℝ → E) (G : E → ℝ → (E →L[ℝ] E)) (s : E → ℝ → E)
    (x : E) (t : ℝ) : ℝ :=
  -(divVec (fun y ↦ probFlowVelocity A G s y t) x + ⟪s x t, probFlowVelocity A G s x t⟫_ℝ)

lemma llOperator_def (A : E → ℝ → E) (G : E → ℝ → (E →L[ℝ] E)) (s : E → ℝ → E)
    (x : E) (t : ℝ) :
    llOperator A G s x t =
      -(divVec (fun y ↦ probFlowVelocity A G s y t) x +
        ⟪s x t, probFlowVelocity A G s x t⟫_ℝ) := by rfl

@[simp]
theorem llOperator_zero (x : E) (t : ℝ) :
    llOperator (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) x t = 0 := by
  simp [llOperator_def, probFlowVelocity_def]

/-- Expanded formula for `llOperator` at a differentiable point `(x, t)`:
$\mathcal{L}(A, G, s)(x, t) = \frac{1}{2}\nabla \cdot (G G^* s)(x, t)
+ \frac{1}{2}\|G(x, t)^* s(x, t)\|^2 - \nabla \cdot A(x, t) - \langle A(x, t), s(x, t)\rangle$. -/
theorem llOperator_eq {A : E → ℝ → E} {G : E → ℝ → (E →L[ℝ] E)} {s : E → ℝ → E} {x : E} {t : ℝ}
    (hA : DifferentiableAt ℝ (fun y ↦ A y t) x)
    (hGGs : DifferentiableAt ℝ (fun y ↦ G y t ((G y t).adjoint (s y t))) x) :
    llOperator A G s x t =
      (1 / 2 : ℝ) * divVec (fun y ↦ G y t ((G y t).adjoint (s y t))) x +
        (1 / 2 : ℝ) * ‖(G x t).adjoint (s x t)‖ ^ 2 -
        divVec (fun y ↦ A y t) x - ⟪A x t, s x t⟫_ℝ := by
  rw [llOperator_def]
  have hpf : (fun y ↦ probFlowVelocity A G s y t) =
      (fun y ↦ A y t) - (1 / 2 : ℝ) • fun y ↦ G y t ((G y t).adjoint (s y t)) := by
    funext y; simp [probFlowVelocity_def]
  rw [hpf, divVec_sub hA (hGGs.const_smul (1 / 2 : ℝ)), divVec_const_smul]
  rw [probFlowVelocity_def, inner_sub_right, inner_smul_right]
  have hnorm : ⟪s x t, G x t ((G x t).adjoint (s x t))⟫_ℝ = ‖(G x t).adjoint (s x t)‖ ^ 2 := by
    rw [← ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
  rw [hnorm, real_inner_comm (s x t) (A x t)]
  ring

/-- **Fokker–Planck PDE right-hand side operator**:
$-\nabla \cdot (p(\cdot, t) f(\cdot, t))(x) +
\frac{1}{2}\nabla \cdot \bigl(\mathrm{opDiv}(z \mapsto p(z, t) G(z, t) G(z, t)^*)\bigr)(x)$. -/
def fokkerPlanckRhs (f : E → ℝ → E) (G : E → ℝ → (E →L[ℝ] E)) (p : E → ℝ → ℝ)
    (x : E) (t : ℝ) : ℝ :=
  -divVec (fun y ↦ p y t • f y t) x +
    (1 / 2 : ℝ) * divVec
      (fun y ↦ opDiv (fun z ↦ p z t • ((G z t).comp (G z t).adjoint)) y) x

lemma fokkerPlanckRhs_def (f : E → ℝ → E) (G : E → ℝ → (E →L[ℝ] E)) (p : E → ℝ → ℝ)
    (x : E) (t : ℝ) :
    fokkerPlanckRhs f G p x t =
      -divVec (fun y ↦ p y t • f y t) x +
        (1 / 2 : ℝ) * divVec
          (fun y ↦ opDiv (fun z ↦ p z t • ((G z t).comp (G z t).adjoint)) y) x := by rfl

@[simp]
theorem fokkerPlanckRhs_zero_density (f : E → ℝ → E) (G : E → ℝ → (E →L[ℝ] E)) (x : E) (t : ℝ) :
    fokkerPlanckRhs f G (fun _ _ ↦ 0) x t = 0 := by simp [fokkerPlanckRhs_def]

@[simp]
theorem fokkerPlanckRhs_zero_coeffs (p : E → ℝ → ℝ) (x : E) (t : ℝ) :
    fokkerPlanckRhs (fun _ _ ↦ 0) (fun _ _ ↦ 0) p x t = 0 := by simp [fokkerPlanckRhs_def]

/-- For zero drift and identity diffusion $G = \mathrm{id}$, `fokkerPlanckRhs` reduces to the half
Laplacian $\frac{1}{2}\Delta p(\cdot, t)(x)$. -/
theorem fokkerPlanckRhs_zero_id {p : E → ℝ → ℝ} {x : E} {t : ℝ}
    (hp : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ p z t) y) :
    fokkerPlanckRhs (fun _ _ ↦ 0) (fun _ _ ↦ ContinuousLinearMap.id ℝ E) p x t =
      (1 / 2 : ℝ) * Δ (fun y ↦ p y t) x := by
  rw [fokkerPlanckRhs_def]
  have hz : (fun y ↦ p y t • (0 : E)) = 0 := funext fun y ↦ smul_zero _
  rw [hz, divVec_zero, neg_zero, zero_add]
  congr 1
  have heq : (fun y ↦ opDiv (fun z ↦ p z t •
      ((ContinuousLinearMap.id ℝ E).comp (ContinuousLinearMap.id ℝ E).adjoint)) y) =ᶠ[𝓝 x]
      fun y ↦ gradient (fun z ↦ p z t) y := by
    refine hp.mono fun y hy ↦ ?_
    have hD : (ContinuousLinearMap.id ℝ E).comp (ContinuousLinearMap.id ℝ E).adjoint =
        ContinuousLinearMap.id ℝ E := by
      rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.comp_id]
    simp only [hD]
    rw [opDiv_smul hy (differentiableAt_const _), opDiv_const, smul_zero, zero_add]
    rfl
  rw [eventuallyEq_divVec_eq heq, divVec_gradient_eq_laplacian]

end Operators

/-! ### 3. Fundamental Fokker–Planck, Continuity, LL ODE, and Score PDE Equivalences -/

section Equivalences

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma contDiffAt_diffusionOp {G : E → ℝ → (E →L[ℝ] E)} {x : E} {t : ℝ}
    (hG : ContDiffAt ℝ 2 (fun y ↦ G y t) x) :
    ContDiffAt ℝ 2 (fun y ↦ (G y t).comp (G y t).adjoint) x := by
  have hadj : (fun y ↦ (G y t).adjoint) = clmAdjointCLM E ∘ fun y ↦ G y t := rfl
  exact hG.clm_comp (hadj ▸ (clmAdjointCLM E).contDiff.contDiffAt.comp x hG)

/-- **Fokker–Planck Continuity Equivalence**: for `C^2` spatial density `p(·, t)` with `0 < p x t`,
`C^2` spatial diffusion `G(·, t)`, and differentiable spatial drift `f(·, t)`,
`fokkerPlanckRhs f G p x t = -divVec (fun y ↦ p y t • probFlowVelocity A G s y t) x`,
where `A = driftCorrected f G` and `s y τ = densityScore (fun z ↦ p z τ) y`. -/
theorem fokkerPlanckRhs_eq_neg_divVec_probFlowVelocity {f : E → ℝ → E}
    {G : E → ℝ → (E →L[ℝ] E)} {p : E → ℝ → ℝ} {x : E} {t : ℝ}
    (hp_pos : 0 < p x t) (hp : ContDiffAt ℝ 2 (fun y ↦ p y t) x)
    (hG : ContDiffAt ℝ 2 (fun y ↦ G y t) x) (hf : DifferentiableAt ℝ (fun y ↦ f y t) x) :
    fokkerPlanckRhs f G p x t =
      -divVec (fun y ↦ p y t • probFlowVelocity (driftCorrected f G) G
        (fun z τ ↦ densityScore (fun w ↦ p w τ) z) y t) x := by
  let D : E → (E →L[ℝ] E) := fun y ↦ (G y t).comp (G y t).adjoint
  let s : E → ℝ → E := fun z τ ↦ densityScore (fun w ↦ p w τ) z
  have hD_cd : ContDiffAt ℝ 2 D x := contDiffAt_diffusionOp hG
  have hp_ev_cd : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 (fun z ↦ p z t) y :=
    (hp.of_le le_rfl).eventually (by simp)
  have hD_ev_cd : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 D y :=
    (hD_cd.of_le le_rfl).eventually (by simp)
  have hp_ev_pos : ∀ᶠ y in 𝓝 x, 0 < p y t :=
    hp.continuousAt.eventually (lt_mem_nhds hp_pos)
  have hev_opDiv : (fun y ↦ opDiv (fun z ↦ p z t • D z) y) =ᶠ[𝓝 x]
      fun y ↦ p y t • opDiv D y + p y t • D y (s y t) := by
    filter_upwards [hp_ev_cd, hD_ev_cd, hp_ev_pos] with y hy_p hy_D hy_pos
    rw [opDiv_smul (hy_p.differentiableAt (by norm_num)) (hy_D.differentiableAt (by norm_num))]
    have hsm := smul_densityScore_eq_gradient (hy_p.differentiableAt (by norm_num)) hy_pos.ne'
    rw [← hsm, map_smul]
  have hpf_diff : DifferentiableAt ℝ (fun y ↦ p y t • f y t) x :=
    (hp.differentiableAt (by norm_num)).smul hf
  have hopD_diff : DifferentiableAt ℝ (fun y ↦ p y t • opDiv D y) x :=
    (hp.differentiableAt (by norm_num)).smul
      ((contDiffAt_opDiv (m := 1) hD_cd le_rfl).differentiableAt one_ne_zero)
  have hs_cd : ContDiffAt ℝ 1 (fun y ↦ s y t) x := contDiffAt_densityScore hp le_rfl hp_pos.ne'
  have hDs_diff : DifferentiableAt ℝ (fun y ↦ p y t • D y (s y t)) x :=
    (hp.differentiableAt (by norm_num)).smul
      ((hD_cd.differentiableAt (by norm_num)).clm_apply (hs_cd.differentiableAt one_ne_zero))
  have hrew : (fun y ↦ p y t • probFlowVelocity (driftCorrected f G) G s y t) =
      (fun y ↦ p y t • f y t) -
        (1 / 2 : ℝ) • ((fun y ↦ p y t • opDiv D y) + fun y ↦ p y t • D y (s y t)) := by
    funext y
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, probFlowVelocity_def, driftCorrected_def,
      smul_sub, smul_add, D, ContinuousLinearMap.comp_apply]
    module
  have hadd_eq : divVec ((fun y ↦ p y t • opDiv D y) + fun y ↦ p y t • D y (s y t)) x =
      divVec (fun y ↦ p y t • opDiv D y) x + divVec (fun y ↦ p y t • D y (s y t)) x :=
    divVec_add hopD_diff hDs_diff
  rw [fokkerPlanckRhs_def, eventuallyEq_divVec_eq hev_opDiv, hrew,
    divVec_sub hpf_diff ((hopD_diff.add hDs_diff).const_smul (1 / 2 : ℝ)), divVec_const_smul]
  change -divVec (fun y ↦ p y t • f y t) x +
      (1 / 2 : ℝ) * divVec ((fun y ↦ p y t • opDiv D y) + fun y ↦ p y t • D y (s y t)) x = _
  rw [hadd_eq]
  ring

private lemma fokkerPlanckRhs_eq_mul_llOperator {f : E → ℝ → E} {G : E → ℝ → (E →L[ℝ] E)}
    {p : E → ℝ → ℝ} {x : E} {t : ℝ} (hp_pos : 0 < p x t)
    (hp : ContDiffAt ℝ 2 (fun y ↦ p y t) x) (hG : ContDiffAt ℝ 2 (fun y ↦ G y t) x)
    (hf : DifferentiableAt ℝ (fun y ↦ f y t) x) :
    fokkerPlanckRhs f G p x t =
      p x t * llOperator (driftCorrected f G) G (fun z τ ↦ densityScore (fun w ↦ p w τ) z) x t := by
  let s : E → ℝ → E := fun z τ ↦ densityScore (fun w ↦ p w τ) z
  let A := driftCorrected f G
  have hD_cd : ContDiffAt ℝ 2 (fun y ↦ (G y t).comp (G y t).adjoint) x :=
    contDiffAt_diffusionOp hG
  have hA_diff : DifferentiableAt ℝ (fun y ↦ A y t) x :=
    hf.sub (((contDiffAt_opDiv (m := 1) hD_cd le_rfl).differentiableAt one_ne_zero).const_smul _)
  have hs_diff : DifferentiableAt ℝ (fun y ↦ s y t) x :=
    (contDiffAt_densityScore (m := 1) hp le_rfl hp_pos.ne').differentiableAt one_ne_zero
  have hGadj_diff : DifferentiableAt ℝ (fun y ↦ (G y t).adjoint) x := by
    have hadj : (fun y ↦ (G y t).adjoint) = clmAdjointCLM E ∘ fun y ↦ G y t := rfl
    rw [hadj]
    exact (clmAdjointCLM E).differentiableAt.comp x (hG.differentiableAt (by norm_num))
  have hpf_diff : DifferentiableAt ℝ (fun y ↦ probFlowVelocity A G s y t) x := by
    have hGGs : DifferentiableAt ℝ (fun y ↦ G y t ((G y t).adjoint (s y t))) x :=
      (hG.differentiableAt (by norm_num)).clm_apply (hGadj_diff.clm_apply hs_diff)
    exact hA_diff.sub (hGGs.const_smul _)
  rw [fokkerPlanckRhs_eq_neg_divVec_probFlowVelocity hp_pos hp hG hf]
  change -divVec ((fun y ↦ p y t) • fun y ↦ probFlowVelocity A G s y t) x = _
  rw [divVec_smul (hp.differentiableAt (by norm_num)) hpf_diff,
    ← smul_densityScore_eq_gradient (hp.differentiableAt (by norm_num)) hp_pos.ne',
    real_inner_smul_left, llOperator_def]
  change -(p x t * divVec (fun y ↦ probFlowVelocity A G s y t) x +
      p x t * ⟪s x t, probFlowVelocity A G s x t⟫_ℝ) = _
  ring

/-- **Fokker–Planck implies LL ODE**: if `p` satisfies the Fokker–Planck PDE at `(x, t)` with
`0 < p x t` and `C^2` spatial regularity in `p`, `G` (and differentiable `f`), then
`q = Real.log ∘ p` satisfies the LL ODE
$\partial_t \log p(x, t) = \mathcal{L}(A, G, \nabla \log p)(x, t)$. -/
theorem hasDerivAt_log_of_fokkerPlanck {f : E → ℝ → E} {G : E → ℝ → (E →L[ℝ] E)}
    {p : E → ℝ → ℝ} {x : E} {t : ℝ} (hp_pos : 0 < p x t)
    (hp : ContDiffAt ℝ 2 (fun y ↦ p y t) x) (hG : ContDiffAt ℝ 2 (fun y ↦ G y t) x)
    (hf : DifferentiableAt ℝ (fun y ↦ f y t) x)
    (hfp : HasDerivAt (fun τ ↦ p x τ) (fokkerPlanckRhs f G p x t) t) :
    HasDerivAt (fun τ ↦ Real.log (p x τ))
      (llOperator (driftCorrected f G) G (fun z τ ↦ densityScore (fun w ↦ p w τ) z) x t) t := by
  have hlog := hfp.log hp_pos.ne'
  rw [fokkerPlanckRhs_eq_mul_llOperator hp_pos hp hG hf, div_eq_inv_mul, ← mul_assoc,
    inv_mul_cancel₀ hp_pos.ne', one_mul] at hlog
  exact hlog

/-- **LL ODE implies Fokker–Planck**: if `q` satisfies the LL ODE at `(x, t)` with `s = ∇ q`,
then `p = Real.exp ∘ q` satisfies the Fokker–Planck PDE at `(x, t)`. -/
theorem fokkerPlanck_of_hasDerivAt_log {f : E → ℝ → E} {G : E → ℝ → (E →L[ℝ] E)}
    {q : E → ℝ → ℝ} {x : E} {t : ℝ} (hq : ContDiffAt ℝ 2 (fun y ↦ q y t) x)
    (hG : ContDiffAt ℝ 2 (fun y ↦ G y t) x) (hf : DifferentiableAt ℝ (fun y ↦ f y t) x)
    (hll : HasDerivAt (fun τ ↦ q x τ)
      (llOperator (driftCorrected f G) G (fun z τ ↦ gradient (fun w ↦ q w τ) z) x t) t) :
    HasDerivAt (fun τ ↦ Real.exp (q x τ))
      (fokkerPlanckRhs f G (fun y τ ↦ Real.exp (q y τ)) x t) t := by
  have hexp := hll.exp
  have hp_cd : ContDiffAt ℝ 2 (fun y ↦ Real.exp (q y t)) x := Real.contDiff_exp.contDiffAt.comp x hq
  have hs_eq : (fun z τ ↦ densityScore (fun w ↦ Real.exp (q w τ)) z) =
      fun z τ ↦ gradient (fun w ↦ q w τ) z := by
    funext z τ; exact densityScore_exp _ _
  have hmul := fokkerPlanckRhs_eq_mul_llOperator (p := fun y τ ↦ Real.exp (q y τ))
    (Real.exp_pos (q x t)) hp_cd hG hf
  rw [hs_eq] at hmul
  exact hexp.congr_deriv (by rw [hmul, mul_comm])

/-- **Score PDE via Schwarz Symmetry**: if `q : E → ℝ → ℝ` is jointly `C^2` at `(x, t)` and
satisfies the LL ODE $\partial_t q(y, t) = \mathcal{L}(A, G, s)(y, t)$ in a spatial neighborhood
of `x`, then $\nabla_x q$ satisfies the Score PDE
$\partial_t \nabla_x q(x, t) = \nabla_x \bigl(\mathcal{L}(A, G, s)(\cdot, t)\bigr)(x)$. -/
theorem hasDerivAt_gradient_of_llOperator {A : E → ℝ → E} {G : E → ℝ → (E →L[ℝ] E)}
    {s : E → ℝ → E} {q : E → ℝ → ℝ} {x : E} {t : ℝ}
    (hq : ContDiffAt ℝ 2 (fun z : E × ℝ ↦ q z.1 z.2) (x, t))
    (hll : ∀ᶠ y in 𝓝 x, HasDerivAt (fun τ ↦ q y τ) (llOperator A G s y t) t) :
    HasDerivAt (fun τ ↦ gradient (fun y ↦ q y τ) x)
      (gradient (fun y ↦ llOperator A G s y t) x) t := by
  let Q : E × ℝ → ℝ := fun z ↦ q z.1 z.2
  let ι₁ : E →L[ℝ] E × ℝ := ContinuousLinearMap.inl ℝ E ℝ
  have hQ_ev : ∀ᶠ z in 𝓝 (x, t), DifferentiableAt ℝ Q z :=
    ((hq.of_le le_rfl).eventually (by simp)).mono fun z hz ↦ hz.differentiableAt (by norm_num)
  have hQ_tau : ∀ᶠ τ in 𝓝 t, DifferentiableAt ℝ Q (x, τ) :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually hQ_ev
  have hQ_y : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ Q (y, t) :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually hQ_ev
  have hgrad_ev : (fun τ ↦ gradient (fun y ↦ q y τ) x) =ᶠ[𝓝 t]
      fun τ ↦ (toDual ℝ E).symm ((fderiv ℝ Q (x, τ)).comp ι₁) := by
    refine hQ_tau.mono fun τ hτ ↦ ?_
    have h1 : HasFDerivAt (fun y : E ↦ (y, τ)) ι₁ x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const τ x)
    have hcomp : HasFDerivAt (fun y ↦ q y τ) ((fderiv ℝ Q (x, τ)).comp ι₁) x := by
      change HasFDerivAt (Q ∘ fun y : E ↦ (y, τ)) ((fderiv ℝ Q (x, τ)).comp ι₁) x
      exact hτ.hasFDerivAt.comp x h1
    exact (hcomp.hasGradientAt).gradient
  have hll_ev : (fun y ↦ llOperator A G s y t) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ Q (y, t) (0, 1) := by
    filter_upwards [hll, hQ_y] with y hy_ll hy_Q
    have h2 : HasDerivAt (fun τ : ℝ ↦ (y, τ)) (0, 1) t :=
      (hasDerivAt_const t y).prodMk (hasDerivAt_id t)
    exact hy_ll.unique (hy_Q.hasFDerivAt.comp_hasDerivAt t h2)
  have hQ_fd : HasFDerivAt (fderiv ℝ Q) (fderiv ℝ (fderiv ℝ Q) (x, t)) (x, t) :=
    ((hq.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  let H := fderiv ℝ (fderiv ℝ Q) (x, t)
  have hderiv_tau : HasDerivAt (fun τ ↦ (toDual ℝ E).symm ((fderiv ℝ Q (x, τ)).comp ι₁))
      ((toDual ℝ E).symm ((H (0, 1)).comp ι₁)) t := by
    let compL : StrongDual ℝ (E × ℝ) →L[ℝ] StrongDual ℝ E :=
      ContinuousLinearMap.precomp ℝ ι₁
    let L : StrongDual ℝ (E × ℝ) →L[ℝ] E :=
      ((toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp compL
    have h2 : HasDerivAt (fun τ : ℝ ↦ (x, τ)) (0, 1) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    exact L.hasFDerivAt.comp_hasDerivAt t (hQ_fd.comp_hasDerivAt t h2)
  have hgrad_ll : HasGradientAt (fun y ↦ llOperator A G s y t)
      ((toDual ℝ E).symm ((H (0, 1)).comp ι₁)) x := by
    have h1 : HasFDerivAt (fun y : E ↦ (y, t)) ι₁ x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
    have heval :=
      ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).hasFDerivAt.comp (x, t) hQ_fd).comp x h1
    have hsymm : ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).comp H).comp ι₁ =
        (H (0, 1)).comp ι₁ := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
      exact (hq.isSymmSndFDerivAt (by simp)).eq (v, 0) (0, 1)
    rw [hsymm] at heval
    rw [hasGradientAt_iff_hasFDerivAt, LinearIsometryEquiv.apply_symm_apply]
    exact heval.congr_of_eventuallyEq hll_ev
  rw [hgrad_ll.gradient]
  exact hderiv_tau.congr_of_eventuallyEq hgrad_ev

end Equivalences

/-! ### 4. Matrix Specializations on `EuclideanSpace ℝ ι` -/

section MatrixSpec

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix specialization of `driftCorrected` on `EuclideanSpace ℝ ι`
via `Matrix.toEuclideanCLM`. -/
def driftCorrectedMat (f : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι)
    (G : EuclideanSpace ℝ ι → ℝ → Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) (t : ℝ) :
    EuclideanSpace ℝ ι :=
  driftCorrected f (fun y τ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (G y τ)) x t

lemma driftCorrectedMat_def (f : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι)
    (G : EuclideanSpace ℝ ι → ℝ → Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) (t : ℝ) :
    driftCorrectedMat f G x t =
      driftCorrected f (fun y τ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (G y τ)) x t := by rfl

/-- Matrix specialization of `probFlowVelocity` on `EuclideanSpace ℝ ι`. -/
def probFlowVelocityMat (A : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι)
    (G : EuclideanSpace ℝ ι → ℝ → Matrix ι ι ℝ)
    (s : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) (t : ℝ) :
    EuclideanSpace ℝ ι :=
  probFlowVelocity A (fun y τ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (G y τ)) s x t

lemma probFlowVelocityMat_def (A : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι)
    (G : EuclideanSpace ℝ ι → ℝ → Matrix ι ι ℝ)
    (s : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) (t : ℝ) :
    probFlowVelocityMat A G s x t =
      probFlowVelocity A (fun y τ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (G y τ)) s x t := by rfl

/-- Matrix specialization of `llOperator` on `EuclideanSpace ℝ ι`. -/
def llOperatorMat (A : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι)
    (G : EuclideanSpace ℝ ι → ℝ → Matrix ι ι ℝ)
    (s : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) (t : ℝ) : ℝ :=
  llOperator A (fun y τ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (G y τ)) s x t

lemma llOperatorMat_def (A : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι)
    (G : EuclideanSpace ℝ ι → ℝ → Matrix ι ι ℝ)
    (s : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) (t : ℝ) :
    llOperatorMat A G s x t =
      llOperator A (fun y τ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (G y τ)) s x t := by rfl

/-- Matrix specialization of `fokkerPlanckRhs` on `EuclideanSpace ℝ ι`. -/
def fokkerPlanckRhsMat (f : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι)
    (G : EuclideanSpace ℝ ι → ℝ → Matrix ι ι ℝ) (p : EuclideanSpace ℝ ι → ℝ → ℝ)
    (x : EuclideanSpace ℝ ι) (t : ℝ) : ℝ :=
  fokkerPlanckRhs f (fun y τ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (G y τ)) p x t

lemma fokkerPlanckRhsMat_def (f : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι)
    (G : EuclideanSpace ℝ ι → ℝ → Matrix ι ι ℝ) (p : EuclideanSpace ℝ ι → ℝ → ℝ)
    (x : EuclideanSpace ℝ ι) (t : ℝ) :
    fokkerPlanckRhsMat f G p x t =
      fokkerPlanckRhs f (fun y τ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (G y τ)) p x t := by rfl

@[simp]
theorem driftCorrectedMat_const_diffusion (f : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι)
    (G₀ : ℝ → Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) (t : ℝ) :
    driftCorrectedMat f (fun _ τ ↦ G₀ τ) x t = f x t := by
  simp [driftCorrectedMat_def]

@[simp]
theorem probFlowVelocityMat_zero_score (A : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι)
    (G : EuclideanSpace ℝ ι → ℝ → Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) (t : ℝ) :
    probFlowVelocityMat A G (fun _ _ ↦ 0) x t = A x t := by
  simp [probFlowVelocityMat_def]

@[simp]
theorem fokkerPlanckRhsMat_zero_density (f : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι)
    (G : EuclideanSpace ℝ ι → ℝ → Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) (t : ℝ) :
    fokkerPlanckRhsMat f G (fun _ _ ↦ 0) x t = 0 := by
  simp [fokkerPlanckRhsMat_def]

/-- Composition with adjoint for `Matrix.toEuclideanCLM`:
$(M_{\mathrm{CLM}}) \circ (M_{\mathrm{CLM}})^* = (M M^\top)_{\mathrm{CLM}}$. -/
@[simp]
theorem toEuclideanCLM_comp_adjoint (M : Matrix ι ι ℝ) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) M).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) M).adjoint =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (M * Mᵀ) := by
  have hstar : (Matrix.toEuclideanCLM (𝕜 := ℝ) M).adjoint =
      star (Matrix.toEuclideanCLM (𝕜 := ℝ) M) :=
    (ContinuousLinearMap.star_eq_adjoint _).symm
  rw [hstar, ← map_star, ← ContinuousLinearMap.mul_def, ← map_mul]
  rfl

/-- Coordinate row-divergence formula for `Matrix.toEuclideanCLM`:
$\mathrm{opDiv}(A_{\mathrm{CLM}})(x)_i = \sum_j \partial_{e_j} A_{i j}(x)$. -/
theorem opDiv_toEuclideanCLM_apply {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {x : EuclideanSpace ℝ ι} (hA : DifferentiableAt ℝ A x) (i : ι) :
    opDiv (fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A y)) x i =
      ∑ j, fderiv ℝ (fun y ↦ A y i j) x (EuclideanSpace.single j 1) := by
  rw [opDiv_eq_sum_orthonormalBasis (EuclideanSpace.basisFun ι ℝ) _ x]
  simp only [EuclideanSpace.basisFun_apply]
  change (∑ j, ((fderiv ℝ (fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A y)) x)
    (EuclideanSpace.single j 1)) (EuclideanSpace.single j 1)).ofLp i = _
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let eval_ij : Matrix ι ι ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M i j
        map_add' := fun M N ↦ rfl
        map_smul' := fun c M ↦ rfl }
  have hcomp : fderiv ℝ (fun y ↦ A y i j) x = eval_ij.comp (fderiv ℝ A x) := by
    change fderiv ℝ (⇑eval_ij ∘ A) x = eval_ij.comp (fderiv ℝ A x)
    exact (eval_ij.hasFDerivAt.comp x hA.hasFDerivAt).fderiv
  let toCLM : Matrix ι ι ℝ →L[ℝ] (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanCLM (𝕜 := ℝ)).toAlgEquiv.toLinearMap
  have hcomp_clm : fderiv ℝ (fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A y)) x =
      toCLM.comp (fderiv ℝ A x) := by
    change fderiv ℝ (⇑toCLM ∘ A) x = toCLM.comp (fderiv ℝ A x)
    exact (toCLM.hasFDerivAt.comp x hA.hasFDerivAt).fderiv
  rw [hcomp, hcomp_clm]
  simp [toCLM, eval_ij, Matrix.mulVec, dotProduct]
  rfl

/-- Coordinate formula for `driftCorrectedMat`:
$A(x, t)_i = f(x, t)_i -
  \frac{1}{2}\sum_j \partial_{e_j} (G(y, t) G(y, t)^\top)_{i j}\big|_{y=x}$. -/
theorem driftCorrectedMat_apply {f : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι}
    {G : EuclideanSpace ℝ ι → ℝ → Matrix ι ι ℝ} {x : EuclideanSpace ℝ ι} {t : ℝ}
    (hG : DifferentiableAt ℝ (fun y ↦ G y t) x) (i : ι) :
    driftCorrectedMat f G x t i =
      f x t i - (1 / 2 : ℝ) *
        ∑ j, fderiv ℝ (fun y ↦ (G y t * (G y t)ᵀ) i j) x (EuclideanSpace.single j 1) := by
  rw [driftCorrectedMat_def, driftCorrected_def]
  simp_rw [toEuclideanCLM_comp_adjoint]
  let transpCLM : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.transpose
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hGt : DifferentiableAt ℝ (fun y ↦ (G y t)ᵀ) x :=
    transpCLM.differentiableAt.comp x hG
  have hGGt : DifferentiableAt ℝ (fun y ↦ G y t * (G y t)ᵀ) x := hG.mul hGt
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  rw [opDiv_toEuclideanCLM_apply hGGt i]

/-- Coordinate formula for `probFlowVelocityMat`:
$\tilde{f}(x, t)_i = A(x, t)_i - \frac{1}{2} \sum_j (G(x, t) G(x, t)^\top)_{i j} s(x, t)_j$. -/
theorem probFlowVelocityMat_apply (A : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι)
    (G : EuclideanSpace ℝ ι → ℝ → Matrix ι ι ℝ)
    (s : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) (t : ℝ) (i : ι) :
    probFlowVelocityMat A G s x t i =
      A x t i - (1 / 2 : ℝ) * ∑ j, (G x t * (G x t)ᵀ) i j * s x t j := by
  rw [probFlowVelocityMat_def, probFlowVelocity_def]
  dsimp only
  have hcomp : (Matrix.toEuclideanCLM (𝕜 := ℝ) (G x t))
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (G x t)).adjoint (s x t)) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (G x t * (G x t)ᵀ) (s x t) := by
    rw [← ContinuousLinearMap.comp_apply, toEuclideanCLM_comp_adjoint]
  rw [hcomp]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.ofLp_toEuclideanCLM,
    Matrix.mulVec, dotProduct]

private lemma contDiffAt_toEuclideanCLM {G : EuclideanSpace ℝ ι → ℝ → Matrix ι ι ℝ}
    {x : EuclideanSpace ℝ ι} {t : ℝ} (hG : ContDiffAt ℝ 2 (fun y ↦ G y t) x) :
    ContDiffAt ℝ 2 (fun y ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (G y t)) x := by
  let toCLM : Matrix ι ι ℝ →L[ℝ] (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanCLM (𝕜 := ℝ)).toAlgEquiv.toLinearMap
  exact toCLM.contDiff.contDiffAt.comp x hG

/-- Matrix specialization of `fokkerPlanckRhs_eq_neg_divVec_probFlowVelocity`. -/
theorem fokkerPlanckRhsMat_eq_neg_divVec_probFlowVelocityMat
    {f : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι}
    {G : EuclideanSpace ℝ ι → ℝ → Matrix ι ι ℝ} {p : EuclideanSpace ℝ ι → ℝ → ℝ}
    {x : EuclideanSpace ℝ ι} {t : ℝ} (hp_pos : 0 < p x t)
    (hp : ContDiffAt ℝ 2 (fun y ↦ p y t) x) (hG : ContDiffAt ℝ 2 (fun y ↦ G y t) x)
    (hf : DifferentiableAt ℝ (fun y ↦ f y t) x) :
    fokkerPlanckRhsMat f G p x t =
      -divVec (fun y ↦ p y t • probFlowVelocityMat (driftCorrectedMat f G) G
        (fun z τ ↦ densityScore (fun w ↦ p w τ) z) y t) x :=
  fokkerPlanckRhs_eq_neg_divVec_probFlowVelocity hp_pos hp (contDiffAt_toEuclideanCLM hG) hf

/-- Matrix specialization of `hasDerivAt_log_of_fokkerPlanck`. -/
theorem hasDerivAt_log_of_fokkerPlanckMat
    {f : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι}
    {G : EuclideanSpace ℝ ι → ℝ → Matrix ι ι ℝ} {p : EuclideanSpace ℝ ι → ℝ → ℝ}
    {x : EuclideanSpace ℝ ι} {t : ℝ} (hp_pos : 0 < p x t)
    (hp : ContDiffAt ℝ 2 (fun y ↦ p y t) x) (hG : ContDiffAt ℝ 2 (fun y ↦ G y t) x)
    (hf : DifferentiableAt ℝ (fun y ↦ f y t) x)
    (hfp : HasDerivAt (fun τ ↦ p x τ) (fokkerPlanckRhsMat f G p x t) t) :
    HasDerivAt (fun τ ↦ Real.log (p x τ))
      (llOperatorMat (driftCorrectedMat f G) G
        (fun z τ ↦ densityScore (fun w ↦ p w τ) z) x t) t :=
  hasDerivAt_log_of_fokkerPlanck hp_pos hp (contDiffAt_toEuclideanCLM hG) hf hfp

/-- Matrix specialization of `fokkerPlanck_of_hasDerivAt_log`. -/
theorem fokkerPlanckMat_of_hasDerivAt_log
    {f : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι}
    {G : EuclideanSpace ℝ ι → ℝ → Matrix ι ι ℝ} {q : EuclideanSpace ℝ ι → ℝ → ℝ}
    {x : EuclideanSpace ℝ ι} {t : ℝ}
    (hq : ContDiffAt ℝ 2 (fun y ↦ q y t) x) (hG : ContDiffAt ℝ 2 (fun y ↦ G y t) x)
    (hf : DifferentiableAt ℝ (fun y ↦ f y t) x)
    (hll : HasDerivAt (fun τ ↦ q x τ)
      (llOperatorMat (driftCorrectedMat f G) G
        (fun z τ ↦ gradient (fun w ↦ q w τ) z) x t) t) :
    HasDerivAt (fun τ ↦ Real.exp (q x τ))
      (fokkerPlanckRhsMat f G (fun y τ ↦ Real.exp (q y τ)) x t) t :=
  fokkerPlanck_of_hasDerivAt_log hq (contDiffAt_toEuclideanCLM hG) hf hll

/-- Matrix specialization of `hasDerivAt_gradient_of_llOperator`. -/
theorem hasDerivAt_gradient_of_llOperatorMat
    {A : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι}
    {G : EuclideanSpace ℝ ι → ℝ → Matrix ι ι ℝ}
    {s : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι}
    {q : EuclideanSpace ℝ ι → ℝ → ℝ} {x : EuclideanSpace ℝ ι} {t : ℝ}
    (hq : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ ι × ℝ ↦ q z.1 z.2) (x, t))
    (hll : ∀ᶠ y in 𝓝 x, HasDerivAt (fun τ ↦ q y τ) (llOperatorMat A G s y t) t) :
    HasDerivAt (fun τ ↦ gradient (fun y ↦ q y τ) x)
      (gradient (fun y ↦ llOperatorMat A G s y t) x) t :=
  hasDerivAt_gradient_of_llOperator hq hll

end MatrixSpec

/-! ### 5. `[Nontrivial]` `EuclideanSpace ℝ (Fin 2)` Brownian Motion Witnesses -/

section Witnesses

/-- 2D isotropic Brownian motion heat-kernel density starting from $\mathcal{N}(0, I_2)$:
$p(x, t) = \bigl(2\pi(1 + t)\bigr)^{-1} \exp\bigl(-\|x\|^2 / (2(1 + t))\bigr)$ for `t > -1`. -/
def bmGaussian2D (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  (2 * π * (1 + t))⁻¹ * Real.exp (-‖x‖ ^ 2 / (2 * (1 + t)))

lemma bmGaussian2D_def (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    bmGaussian2D x t = (2 * π * (1 + t))⁻¹ * Real.exp (-‖x‖ ^ 2 / (2 * (1 + t))) := by rfl

theorem bmGaussian2D_pos {t : ℝ} (ht : -1 < t) (x : EuclideanSpace ℝ (Fin 2)) :
    0 < bmGaussian2D x t := by
  rw [bmGaussian2D_def]
  have h1t : 0 < 1 + t := by linarith
  positivity

/-- Exact spatial density score of `bmGaussian2D`: $\nabla_x \log p(x, t) = -(1 + t)^{-1} x$. -/
@[simp]
theorem densityScore_bmGaussian2D {t : ℝ} (ht : -1 < t) (x : EuclideanSpace ℝ (Fin 2)) :
    densityScore (fun y ↦ bmGaussian2D y t) x = -((1 + t)⁻¹ • x) := by
  have h1t : 0 < 1 + t := by linarith
  have hfn : (fun y ↦ bmGaussian2D y t) =
      fun y ↦ (2 * π * (1 + t))⁻¹ * Real.exp (-(1 + t)⁻¹ / 2 * ‖y - 0‖ ^ 2) := by
    funext y; rw [bmGaussian2D_def, sub_zero]; congr 2; field_simp [h1t.ne']
  rw [hfn, densityScore_gaussian_profile (inv_ne_zero (by positivity)) 0 x]
  simp

private lemma bmGaussian2D_log_eq {t : ℝ} (ht : -1 < t) (x : EuclideanSpace ℝ (Fin 2)) :
    Real.log (bmGaussian2D x t) = -Real.log (2 * π * (1 + t)) - ‖x‖ ^ 2 / (2 * (1 + t)) := by
  have h1t : 0 < 1 + t := by linarith
  rw [bmGaussian2D_def, Real.log_mul (inv_ne_zero (by positivity)) (Real.exp_ne_zero _),
    Real.log_inv, Real.log_exp]
  ring

private lemma bmGaussian2D_llOperator_val {t : ℝ} (ht : -1 < t) (x : EuclideanSpace ℝ (Fin 2)) :
    llOperator (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 2)))
        (fun _ _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
        (fun y τ ↦ densityScore (fun z ↦ bmGaussian2D z τ) y) x t =
      -(1 + t)⁻¹ + ‖x‖ ^ 2 / (2 * (1 + t) ^ 2) := by
  have h1t : 0 < 1 + t := by linarith
  have hs_pt : ∀ y, densityScore (fun z ↦ bmGaussian2D z t) y = -((1 + t)⁻¹ • y) :=
    fun y ↦ densityScore_bmGaussian2D ht y
  have hs_diff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
      densityScore (fun z ↦ bmGaussian2D z t) y) x := by
    rw [funext hs_pt]
    exact ((differentiableAt_id).const_smul (1 + t)⁻¹).neg
  have hs_diff' : DifferentiableAt ℝ (fun y ↦ (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      ((ContinuousLinearMap.id ℝ _).adjoint (densityScore (fun z ↦ bmGaussian2D z t) y))) x := by
    simpa [ContinuousLinearMap.adjoint_id] using hs_diff
  rw [llOperator_eq (differentiableAt_const _) hs_diff']
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.adjoint_id, divVec_const,
    inner_zero_left, sub_zero]
  have hdiv : divVec (fun y : EuclideanSpace ℝ (Fin 2) ↦
      densityScore (fun z ↦ bmGaussian2D z t) y) x = -((1 + t)⁻¹ * 2) := by
    rw [funext hs_pt]
    change divVec (-((1 + t)⁻¹ • fun y : EuclideanSpace ℝ (Fin 2) ↦ y)) x = _
    rw [divVec_neg, divVec_const_smul, divVec_fun_id, finrank_euclideanSpace_fin]
    norm_num
  rw [hdiv, hs_pt, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1t.le)]
  field_simp [h1t.ne']

/-- **Positive 2D Brownian motion witness (LL ODE)**:
`bmGaussian2D` satisfies the log-likelihood ODE for all `t > -1`. -/
theorem bmGaussian2D_solves_llOperator {t : ℝ} (ht : -1 < t) (x : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun τ ↦ Real.log (bmGaussian2D x τ))
      (llOperator (fun _ _ ↦ 0) (fun _ _ ↦ ContinuousLinearMap.id ℝ _)
        (fun y τ ↦ densityScore (fun z ↦ bmGaussian2D z τ) y) x t) t := by
  have h1t : 0 < 1 + t := by linarith
  have hev : (fun τ ↦ Real.log (bmGaussian2D x τ)) =ᶠ[𝓝 t]
      fun τ ↦ -Real.log (2 * π * (1 + τ)) - ‖x‖ ^ 2 / (2 * (1 + τ)) := by
    filter_upwards [Ioi_mem_nhds ht] with τ hτ
    exact bmGaussian2D_log_eq hτ x
  have hd1 : HasDerivAt (fun τ ↦ 2 * π * (1 + τ)) (2 * π) t := by
    simpa using ((hasDerivAt_id t).const_add (1 : ℝ)).const_mul (2 * π)
  have hd_log : HasDerivAt (fun τ ↦ -Real.log (2 * π * (1 + τ))) (-(1 + t)⁻¹) t := by
    refine (hd1.log (by positivity)).neg.congr_deriv ?_
    field_simp [h1t.ne', pi_ne_zero]
  have hd_inv : HasDerivAt (fun τ ↦ ‖x‖ ^ 2 / (2 * (1 + τ)))
      (-(‖x‖ ^ 2 / (2 * (1 + t) ^ 2))) t := by
    have h2 : HasDerivAt (fun τ ↦ 2 * (1 + τ)) 2 t := by
      simpa using ((hasDerivAt_id t).const_add (1 : ℝ)).const_mul 2
    have hdiv := (hasDerivAt_const t (‖x‖ ^ 2)).div h2 (by positivity)
    refine hdiv.congr_deriv ?_
    field_simp [h1t.ne']
    ring
  rw [bmGaussian2D_llOperator_val ht x]
  refine (hd_log.sub hd_inv).congr_of_eventuallyEq hev |>.congr_deriv (by ring)

/-- **Positive 2D Brownian motion witness (Fokker–Planck PDE)**:
`bmGaussian2D` solves the 2D Fokker–Planck equation $\partial_t p = \frac{1}{2}\Delta p$ for all
`t > -1`. -/
theorem bmGaussian2D_solves_fokkerPlanck {t : ℝ} (ht : -1 < t) (x : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun τ ↦ bmGaussian2D x τ)
      (fokkerPlanckRhs (fun _ _ ↦ 0) (fun _ _ ↦ ContinuousLinearMap.id ℝ _)
        bmGaussian2D x t) t := by
  have hev : (fun τ ↦ Real.exp (Real.log (bmGaussian2D x τ))) =ᶠ[𝓝 t]
      fun τ ↦ bmGaussian2D x τ := by
    filter_upwards [Ioi_mem_nhds ht] with τ hτ
    exact Real.exp_log (bmGaussian2D_pos hτ x)
  have hq_cd : ContDiffAt ℝ 2 (fun y ↦ Real.log (bmGaussian2D y t)) x := by
    have hfn : (fun y ↦ Real.log (bmGaussian2D y t)) =
        fun y ↦ -Real.log (2 * π * (1 + t)) - ‖y‖ ^ 2 / (2 * (1 + t)) :=
      funext fun y ↦ bmGaussian2D_log_eq ht y
    rw [hfn]
    exact contDiffAt_const.sub ((contDiff_norm_sq ℝ).contDiffAt.div_const _)
  have hs_eq : (fun z τ ↦ gradient (fun w ↦ Real.log (bmGaussian2D w τ)) z) =
      fun z τ ↦ densityScore (fun w ↦ bmGaussian2D w τ) z := by
    funext z τ
    exact (congrFun (densityScore_def (E := EuclideanSpace ℝ (Fin 2))
      (fun w ↦ bmGaussian2D w τ)) z).symm
  have hll := bmGaussian2D_solves_llOperator ht x
  rw [← hs_eq] at hll
  have hd_eq : driftCorrected (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 2)))
      (fun _ _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) = fun _ _ ↦ 0 :=
    funext fun y ↦ funext fun τ ↦ driftCorrected_const_diffusion _ _ y τ
  have hll' : HasDerivAt (fun τ ↦ Real.log (bmGaussian2D x τ))
      (llOperator (driftCorrected (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 2)))
          (fun _ _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))))
        (fun _ _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
        (fun z τ ↦ gradient (fun w ↦ Real.log (bmGaussian2D w τ)) z) x t) t := by
    rwa [hd_eq]
  have hfp := fokkerPlanck_of_hasDerivAt_log (f := fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 2)))
    (G := fun _ _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
    (q := fun y τ ↦ Real.log (bmGaussian2D y τ))
    hq_cd contDiffAt_const (differentiableAt_const (0 : EuclideanSpace ℝ (Fin 2))) hll'
  have heq_t : ∀ y, Real.exp (Real.log (bmGaussian2D y t)) = bmGaussian2D y t :=
    fun y ↦ Real.exp_log (bmGaussian2D_pos ht y)
  have heq_rhs : fokkerPlanckRhs (fun _ _ ↦ 0) (fun _ _ ↦ ContinuousLinearMap.id ℝ _)
      (fun y τ ↦ Real.exp (Real.log (bmGaussian2D y τ))) x t =
      fokkerPlanckRhs (fun _ _ ↦ 0) (fun _ _ ↦ ContinuousLinearMap.id ℝ _)
        bmGaussian2D x t := by
    simp_rw [fokkerPlanckRhs_def, heq_t]
  rw [heq_rhs] at hfp
  exact hfp.congr_of_eventuallyEq hev.symm

/-- **Positive 2D Brownian motion witness (Score PDE)**:
the score of `bmGaussian2D` solves the Score PDE for all `t > -1`. -/
theorem bmGaussian2D_solves_scorePDE {t : ℝ} (ht : -1 < t) (x : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun τ ↦ gradient (fun y ↦ Real.log (bmGaussian2D y τ)) x)
      (gradient (fun y ↦ llOperator (fun _ _ ↦ 0) (fun _ _ ↦ ContinuousLinearMap.id ℝ _)
        (fun z τ ↦ densityScore (fun w ↦ bmGaussian2D w τ) z) y t) x) t := by
  have hq : ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      Real.log (bmGaussian2D p.1 p.2)) (x, t) := by
    have hev : (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ Real.log (bmGaussian2D p.1 p.2)) =ᶠ[𝓝 (x, t)]
        fun p ↦ -Real.log (2 * π * (1 + p.2)) - ‖p.1‖ ^ 2 / (2 * (1 + p.2)) := by
      have hopen : IsOpen {p : EuclideanSpace ℝ (Fin 2) × ℝ | -1 < p.2} :=
        isOpen_lt continuous_const continuous_snd
      filter_upwards [hopen.mem_nhds ht] with p hp
      exact bmGaussian2D_log_eq hp p.1
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have h1t : 0 < 1 + t := by linarith
    have h1 : ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        -Real.log (2 * π * (1 + p.2))) (x, t) :=
      ((Real.contDiffAt_log.mpr (by positivity)).comp (x, t)
        (contDiffAt_const.mul (contDiffAt_const.add contDiffAt_snd))).neg
    have h2 : ContDiffAt ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        ‖p.1‖ ^ 2 / (2 * (1 + p.2))) (x, t) :=
      ((contDiff_norm_sq ℝ).contDiffAt.comp (x, t) contDiffAt_fst).div
        (contDiffAt_const.mul (contDiffAt_const.add contDiffAt_snd)) (by positivity)
    exact h1.sub h2
  exact hasDerivAt_gradient_of_llOperator hq
    (Eventually.of_forall fun y ↦ bmGaussian2D_solves_llOperator ht y)

/-- **Positive 2D matrix witness**: `bmGaussian2D` solves the matrix Fokker–Planck PDE with
`G = 1 : Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem bmGaussian2D_solves_fokkerPlanckMat {t : ℝ} (ht : -1 < t)
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun τ ↦ bmGaussian2D x τ)
      (fokkerPlanckRhsMat (fun _ _ ↦ 0) (fun _ _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
        bmGaussian2D x t) t := by
  have hid : Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    ext v i; simp
  simpa only [fokkerPlanckRhsMat_def, hid] using bmGaussian2D_solves_fokkerPlanck ht x

/-- **Negative 2D witness (LL ODE failure)**: the wrong-sign score
$s_{\mathrm{bad}}(x, t) = +(1 + t)^{-1} x$ fails the LL ODE for `bmGaussian2D` at `(0, 0)`
(`-1 ≠ 1`). -/
theorem wrongSignScore2D_fails_llOperator :
    let s_bad : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun x t ↦ (1 + t)⁻¹ • x
    ¬ HasDerivAt (fun τ ↦ Real.log (bmGaussian2D 0 τ))
      (llOperator (fun _ _ ↦ 0) (fun _ _ ↦ ContinuousLinearMap.id ℝ _) s_bad 0 0) 0 := by
  intro s_bad hbad
  have hgood := bmGaussian2D_solves_llOperator (t := 0) (by norm_num) 0
  have heq := hbad.unique hgood
  have hval_good : llOperator (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 2)))
      (fun _ _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      (fun y τ ↦ densityScore (fun z ↦ bmGaussian2D z τ) y) 0 0 = -1 := by
    rw [bmGaussian2D_llOperator_val (by norm_num) 0]; norm_num
  have hval_bad : llOperator (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 2)))
      (fun _ _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) s_bad 0 0 = 1 := by
    have hs_diff : DifferentiableAt ℝ
        (fun y ↦ (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
          ((ContinuousLinearMap.id ℝ _).adjoint (s_bad y 0))) 0 := by
      simp [s_bad, ContinuousLinearMap.adjoint_id]
    rw [llOperator_eq (differentiableAt_const _) hs_diff]
    have hdiv : divVec (fun y : EuclideanSpace ℝ (Fin 2) ↦ y) 0 = 2 := by
      rw [divVec_fun_id, finrank_euclideanSpace_fin]; norm_num
    simp [s_bad, ContinuousLinearMap.adjoint_id, hdiv]
  rw [hval_good, hval_bad] at heq
  norm_num at heq

/-- **Negative 2D witness (Score PDE failure)**: the wrong-sign score
$s_{\mathrm{bad}}(x, t) = +(1 + t)^{-1} x$ fails the Score PDE
$\partial_t s_{\mathrm{bad}}(x_0, 0) =
  \nabla_x \mathcal{L}(0, \mathrm{id}, s_{\mathrm{bad}})(x_0, 0)$
at $x_0 = e_0 \neq 0$ (`-x₀ ≠ x₀`). -/
theorem wrongSignScore2D_fails_scorePDE :
    let s_bad : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun x t ↦ (1 + t)⁻¹ • x
    let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    ¬ HasDerivAt (fun τ ↦ s_bad x₀ τ)
      (gradient (fun y ↦ llOperator (fun _ _ ↦ 0) (fun _ _ ↦ ContinuousLinearMap.id ℝ _)
        s_bad y 0) x₀) 0 := by
  intro s_bad x₀ hbad
  have hderiv_lhs : HasDerivAt (fun τ ↦ s_bad x₀ τ) (-x₀) 0 := by
    have hinv : HasDerivAt (fun τ : ℝ ↦ (1 + τ)⁻¹) (-1) 0 := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ 1 + τ) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
      convert h1.inv (by norm_num)
      norm_num
    simpa [s_bad] using hinv.smul_const x₀
  have hll_fn : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      llOperator (fun _ _ ↦ 0) (fun _ _ ↦ ContinuousLinearMap.id ℝ _) s_bad y 0) =
      fun y ↦ 1 + (1 / 2 : ℝ) * ‖y‖ ^ 2 := by
    funext y
    have hs_diff : DifferentiableAt ℝ
        (fun z ↦ (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
          ((ContinuousLinearMap.id ℝ _).adjoint (s_bad z 0))) y := by
      simp [s_bad, ContinuousLinearMap.adjoint_id]
    rw [llOperator_eq (differentiableAt_const _) hs_diff]
    have hdiv : divVec (fun z : EuclideanSpace ℝ (Fin 2) ↦ z) y = 2 := by
      rw [divVec_fun_id, finrank_euclideanSpace_fin]; norm_num
    simp [s_bad, ContinuousLinearMap.adjoint_id, hdiv]
  have hgrad_rhs : gradient (fun y ↦ llOperator (fun _ _ ↦ 0)
      (fun _ _ ↦ ContinuousLinearMap.id ℝ _) s_bad y 0) x₀ = x₀ := by
    rw [hll_fn]
    have hg := TauCeti.gradient_mul_norm_sq_add (E := EuclideanSpace ℝ (Fin 2)) 1 1 x₀
    simpa only [one_smul, add_comm, mul_comm, one_div] using
      (by simpa [add_comm] using hg : gradient (fun y ↦ 1 + (1 / 2 : ℝ) * ‖y‖ ^ 2) x₀ = x₀)
  rw [hgrad_rhs] at hbad
  have heq := hbad.unique hderiv_lhs
  have h0 : x₀ = 0 := by
    have := eq_neg_iff_add_eq_zero.mp heq
    rw [← two_smul ℝ x₀] at this
    exact (smul_eq_zero.mp this).resolve_left two_ne_zero
  have hn : ‖x₀‖ = 1 := by simp [x₀, PiLp.norm_single]
  rw [h0, norm_zero] at hn
  norm_num at hn

end Witnesses

end PaperLib.InformationTheory
