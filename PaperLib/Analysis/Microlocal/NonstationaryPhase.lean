module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Multidimensional Non-Stationary Phase and WKB Lagrangian Localization

This module formalizes coordinate-free formal transpose operators along vector fields on
finite-dimensional real inner product spaces, multidimensional vector-valued integration by parts,
Hörmander's principle of non-stationary phase in high-frequency and semiclassical regimes, and WKB
Lagrangian phase-space localization contrasted with stationary-covector non-decay.

## Main declarations

- `Microlocal.transposeVecFieldOp`, `Microlocal.phaseVectorField`,
  `Microlocal.nonstationaryPhaseOp`, `Microlocal.oscillatoryPhaseIntegral`: formal transpose
  operator $D^*_X u = -(\mathrm{tr}\,DX)\,u - Du(X)$, normalized gradient field
  $X_\phi = \|\nabla \phi\|^{-2} \nabla \phi$, phase operator $L_\phi = -i D^*_{X_\phi}$, and
  oscillatory integral $I(\phi, u, \omega) = \int_E e^{i\omega\phi(x)} u(x)\,dx$.
- `Microlocal.tsupport_transposeVecFieldOp_subset`,
  `Microlocal.tsupport_iterate_nonstationaryPhaseOp_subset`,
  `Microlocal.contDiff_transposeVecFieldOp`, `Microlocal.contDiffOn_phaseVectorField`,
  `Microlocal.contDiff_iterate_nonstationaryPhaseOp`,
  `Microlocal.integral_fderiv_apply_smul_eq_integral_transposeVecFieldOp`: support monotonicity,
  $C^\infty$ stability on open non-stationary domains, and multidimensional integration by parts.
- `Microlocal.oscillatoryPhaseIntegral_eq_inv_pow_smul`,
  `Microlocal.abs_pow_mul_norm_oscillatoryPhaseIntegral_le`,
  `Microlocal.norm_oscillatoryPhaseIntegral_inv_le`,
  `Microlocal.exists_one_add_abs_pow_mul_norm_oscillatoryPhaseIntegral_le`: iterated identity,
  high-frequency $|\omega|^N$ and semiclassical $O(h^N)$ bounds, and global rapid decay.
- `Microlocal.wkbFourierTransform`,
  `Microlocal.exists_one_add_abs_pow_mul_norm_wkbFourierTransform_le`,
  `Microlocal.exists_wkbFourierTransform_sharpness`: WKB oscillatory Fourier transform, rapid decay
  outside $\nabla \psi(\mathrm{supp}(u))$, and stationary-covector sharpness.

## References

* Toshio Nagano, Naoya Miyazaki, *Generalized Fresnel integrals as oscillatory integrals with
  positive real power phase functions and applications to asymptotic expansions*,
  arXiv:2005.12754 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Microlocal

open Filter Function InnerProductSpace MeasureTheory Set
open scoped ContDiff Gradient InnerProductSpace

/-! ### Formal transpose vector-field operator and normalized phase vector field -/

section TransposeVecFieldOp

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V]

private noncomputable def complexSMulCLM (c : ℂ) : V →L[ℝ] V :=
  (ContinuousLinearMap.lsmul ℂ ℂ c).restrictScalars ℝ

/-- The formal transpose vector-field operator $D^*_X u \colon E \to V$ associated with a vector
field $X \colon E \to E$ and an amplitude $u \colon E \to V$, defined pointwise by
$(D^*_X u)(x) = -(\mathrm{tr}\,DX(x))\,u(x) - Du(x)(X(x))$ using real Fréchet derivatives. -/
noncomputable def transposeVecFieldOp (X : E → E) (u : E → V) (x : E) : V :=
  -(LinearMap.trace ℝ E (fderiv ℝ X x : E →ₗ[ℝ] E)) • u x - fderiv ℝ u x (X x)

/-- Definitional expansion of `transposeVecFieldOp`. -/
lemma transposeVecFieldOp_def (X : E → E) (u : E → V) :
    transposeVecFieldOp X u = fun x ↦
      -(LinearMap.trace ℝ E (fderiv ℝ X x : E →ₗ[ℝ] E)) • u x - fderiv ℝ u x (X x) := rfl

/-- Pointwise evaluation of `transposeVecFieldOp`. -/
@[grind =]
lemma transposeVecFieldOp_apply (X : E → E) (u : E → V) (x : E) :
    transposeVecFieldOp X u x =
      -(LinearMap.trace ℝ E (fderiv ℝ X x : E →ₗ[ℝ] E)) • u x - fderiv ℝ u x (X x) := rfl

/-- `transposeVecFieldOp` vanishes on the zero amplitude. -/
@[simp, grind =]
lemma transposeVecFieldOp_zero (X : E → E) : transposeVecFieldOp X (0 : E → V) = 0 := by
  ext x; simp [transposeVecFieldOp_apply]

/-- Additivity of `transposeVecFieldOp` in the amplitude `u` at a point of differentiability. -/
lemma transposeVecFieldOp_add (X : E → E) {u v : E → V} {x : E}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    transposeVecFieldOp X (u + v) x =
      transposeVecFieldOp X u x + transposeVecFieldOp X v x := by
  simp only [transposeVecFieldOp_apply, Pi.add_apply, smul_add, fderiv_add hu hv, add_apply]
  abel

/-- Negation of the amplitude commutes with `transposeVecFieldOp`. -/
@[simp, grind =]
lemma transposeVecFieldOp_neg (X : E → E) (u : E → V) :
    transposeVecFieldOp X (-u) = -transposeVecFieldOp X u := by
  ext x; simp only [transposeVecFieldOp_apply, Pi.neg_apply, smul_neg, fderiv_neg, neg_apply]; abel

/-- Subtractivity of `transposeVecFieldOp` in the amplitude `u` at a point of differentiability. -/
lemma transposeVecFieldOp_sub (X : E → E) {u v : E → V} {x : E}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    transposeVecFieldOp X (u - v) x =
      transposeVecFieldOp X u x - transposeVecFieldOp X v x := by
  rw [sub_eq_add_neg, transposeVecFieldOp_add X hu hv.neg, transposeVecFieldOp_neg, Pi.neg_apply,
    sub_eq_add_neg]

/-- Complex scalar homogeneity of `transposeVecFieldOp` in the amplitude. -/
@[simp, grind =]
lemma transposeVecFieldOp_const_smul (X : E → E) (c : ℂ) (u : E → V) :
    transposeVecFieldOp X (c • u) = c • transposeVecFieldOp X u := by
  ext x
  have happ : fderiv ℝ (c • u) x (X x) = c • fderiv ℝ u x (X x) := by
    by_cases hu : DifferentiableAt ℝ u x
    · exact congrArg (fun L : E →L[ℝ] V ↦ L (X x))
        (((complexSMulCLM c).hasFDerivAt.comp x hu.hasFDerivAt).fderiv)
    · rcases eq_or_ne c 0 with rfl | hc
      · simp
      · have hnot : ¬ DifferentiableAt ℝ (c • u) x := fun hcu ↦ hu (by
          have hd := ((complexSMulCLM c⁻¹).hasFDerivAt.comp x hcu.hasFDerivAt).differentiableAt
          have heq : (complexSMulCLM c⁻¹) ∘ (c • u) = u := by
            ext y; exact inv_smul_smul₀ hc (u y)
          rwa [heq] at hd)
        rw [fderiv_zero_of_not_differentiableAt hnot, fderiv_zero_of_not_differentiableAt hu,
          zero_apply, smul_zero]
  simp only [transposeVecFieldOp_apply, Pi.smul_apply, happ, smul_sub, smul_comm _ c]

/-- `transposeVecFieldOp` vanishes for the zero vector field. -/
@[simp, grind =]
lemma transposeVecFieldOp_zero_field (u : E → V) : transposeVecFieldOp (0 : E → E) u = 0 := by
  ext x; simp [transposeVecFieldOp_apply]

/-- Additivity of `transposeVecFieldOp` in the vector field `X` at a point where both fields are
differentiable. -/
lemma transposeVecFieldOp_add_field {X Y : E → E} (u : E → V) {x : E}
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) :
    transposeVecFieldOp (X + Y) u x =
      transposeVecFieldOp X u x + transposeVecFieldOp Y u x := by
  simp only [transposeVecFieldOp_apply, Pi.add_apply, fderiv_add hX hY,
    ContinuousLinearMap.toLinearMap_add, map_add, neg_add, add_smul]
  abel

/-- Real scalar homogeneity of `transposeVecFieldOp` in the vector field. -/
@[simp, grind =]
lemma transposeVecFieldOp_smul_field (r : ℝ) (X : E → E) (u : E → V) :
    transposeVecFieldOp (r • X) u = r • transposeVecFieldOp X u := by
  ext x; simp only [transposeVecFieldOp_apply, Pi.smul_apply, fderiv_const_smul_field,
    ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul, mul_smul, smul_sub, neg_smul,
    smul_neg]

/-- Support monotonicity: $\mathrm{supp}(D^*_X u) \subseteq \mathrm{supp}(u)$. -/
theorem tsupport_transposeVecFieldOp_subset (X : E → E) (u : E → V) :
    tsupport (transposeVecFieldOp X u) ⊆ tsupport u := by
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport u)
  by_contra hnot
  exact hx (by
    simp only [transposeVecFieldOp_apply, image_eq_zero_of_notMem_tsupport hnot,
      fderiv_of_notMem_tsupport ℝ hnot, smul_zero, zero_apply, sub_zero])

/-- `transposeVecFieldOp` preserves compact support of the amplitude `u`. -/
theorem hasCompactSupport_transposeVecFieldOp (X : E → E) {u : E → V} (hu : HasCompactSupport u) :
    HasCompactSupport (transposeVecFieldOp X u) :=
  hu.of_isClosed_subset (isClosed_tsupport _) (tsupport_transposeVecFieldOp_subset X u)

end TransposeVecFieldOp

section PhaseVectorFieldAndNonstationaryOp

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The normalized phase vector field $X_\phi \colon E \to E$ associated with a real phase function
$\phi \colon E \to \mathbb{R}$, defined pointwise by
$X_\phi(x) = \|\nabla \phi(x)\|^{-2}\,\nabla \phi(x)$ (vanishing where $\nabla \phi(x) = 0$). -/
noncomputable def phaseVectorField (ϕ : E → ℝ) (x : E) : E :=
  (‖∇ ϕ x‖ ^ 2)⁻¹ • ∇ ϕ x

/-- Definitional expansion of `phaseVectorField`. -/
lemma phaseVectorField_def (ϕ : E → ℝ) :
    phaseVectorField ϕ = fun x ↦ (‖∇ ϕ x‖ ^ 2)⁻¹ • ∇ ϕ x := rfl

/-- Pointwise evaluation of `phaseVectorField`. -/
@[grind =]
lemma phaseVectorField_apply (ϕ : E → ℝ) (x : E) :
    phaseVectorField ϕ x = (‖∇ ϕ x‖ ^ 2)⁻¹ • ∇ ϕ x := rfl

/-- At any critical point where $\nabla \phi(x) = 0$, the normalized phase vector field vanishes. -/
lemma phaseVectorField_of_gradient_eq_zero {ϕ : E → ℝ} {x : E} (h : ∇ ϕ x = 0) :
    phaseVectorField ϕ x = 0 := by simp [phaseVectorField_apply, h]

/-- The normalized phase vector field of the zero phase vanishes. -/
@[simp, grind =]
lemma phaseVectorField_zero : phaseVectorField (0 : E → ℝ) = 0 := by
  ext x; simp [phaseVectorField_apply]

/-- Inner product normalization $\langle \nabla \phi(x), X_\phi(x) \rangle = 1$ at any point where
$\nabla \phi(x) \neq 0$. -/
theorem inner_gradient_phaseVectorField {ϕ : E → ℝ} {x : E} (hgrad : ∇ ϕ x ≠ 0) :
    ⟪∇ ϕ x, phaseVectorField ϕ x⟫_ℝ = 1 := by
  rw [phaseVectorField_apply, real_inner_smul_right, real_inner_self_eq_norm_sq,
    inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hgrad))]

/-- Directional derivative normalization $D\phi(x)(X_\phi(x)) = 1$ at any point where $\phi$ is
differentiable and $\nabla \phi(x) \neq 0$. -/
theorem fderiv_apply_phaseVectorField {ϕ : E → ℝ} {x : E} (hϕ : DifferentiableAt ℝ ϕ x)
    (hgrad : ∇ ϕ x ≠ 0) :
    fderiv ℝ ϕ x (phaseVectorField ϕ x) = 1 := by
  rw [hϕ.hasGradientAt.fderiv_apply, inner_gradient_phaseVectorField hgrad]

/-- Euclidean norm of `phaseVectorField`: $\|X_\phi(x)\| = \|\nabla \phi(x)\|^{-1}$ everywhere. -/
theorem norm_phaseVectorField (ϕ : E → ℝ) (x : E) :
    ‖phaseVectorField ϕ x‖ = ‖∇ ϕ x‖⁻¹ := by
  by_cases h : ∇ ϕ x = 0
  · simp [phaseVectorField_apply, h]
  · have hn : 0 < ‖∇ ϕ x‖ := norm_pos_iff.mpr h
    rw [phaseVectorField_apply, norm_smul, Real.norm_of_nonneg (by positivity), sq, mul_inv,
      mul_assoc, inv_mul_cancel₀ hn.ne', mul_one]

/-- The non-stationary phase transpose operator $L_\phi u \colon E \to V$ associated with a real
phase $\phi \colon E \to \mathbb{R}$, defined pointwise by
$(L_\phi u)(x) = (-i)\,(D^*_{X_\phi} u)(x)$. -/
noncomputable def nonstationaryPhaseOp (ϕ : E → ℝ) (u : E → V) (x : E) : V :=
  (-Complex.I) • transposeVecFieldOp (phaseVectorField ϕ) u x

/-- Definitional expansion of `nonstationaryPhaseOp`. -/
lemma nonstationaryPhaseOp_def (ϕ : E → ℝ) (u : E → V) :
    nonstationaryPhaseOp ϕ u = (-Complex.I) • transposeVecFieldOp (phaseVectorField ϕ) u := rfl

/-- Pointwise evaluation of `nonstationaryPhaseOp`. -/
@[grind =]
lemma nonstationaryPhaseOp_apply (ϕ : E → ℝ) (u : E → V) (x : E) :
    nonstationaryPhaseOp ϕ u x =
      (-Complex.I) • transposeVecFieldOp (phaseVectorField ϕ) u x := rfl

/-- `nonstationaryPhaseOp` vanishes on the zero amplitude. -/
@[simp, grind =]
lemma nonstationaryPhaseOp_zero (ϕ : E → ℝ) : nonstationaryPhaseOp ϕ (0 : E → V) = 0 := by
  ext x; simp [nonstationaryPhaseOp_apply]

/-- Additivity of `nonstationaryPhaseOp` in the amplitude `u` at a point of differentiability. -/
lemma nonstationaryPhaseOp_add (ϕ : E → ℝ) {u v : E → V} {x : E}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    nonstationaryPhaseOp ϕ (u + v) x =
      nonstationaryPhaseOp ϕ u x + nonstationaryPhaseOp ϕ v x := by
  rw [nonstationaryPhaseOp_apply, transposeVecFieldOp_add (phaseVectorField ϕ) hu hv, smul_add,
    ← nonstationaryPhaseOp_apply, ← nonstationaryPhaseOp_apply]

/-- Negation of the amplitude commutes with `nonstationaryPhaseOp`. -/
@[simp, grind =]
lemma nonstationaryPhaseOp_neg (ϕ : E → ℝ) (u : E → V) :
    nonstationaryPhaseOp ϕ (-u) = -nonstationaryPhaseOp ϕ u := by
  ext x; rw [nonstationaryPhaseOp_apply, transposeVecFieldOp_neg, Pi.neg_apply, Pi.neg_apply,
    smul_neg, nonstationaryPhaseOp_apply]

/-- Subtractivity of `nonstationaryPhaseOp` in the amplitude `u` at a point of differentiability. -/
lemma nonstationaryPhaseOp_sub (ϕ : E → ℝ) {u v : E → V} {x : E}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    nonstationaryPhaseOp ϕ (u - v) x =
      nonstationaryPhaseOp ϕ u x - nonstationaryPhaseOp ϕ v x := by
  rw [nonstationaryPhaseOp_apply, transposeVecFieldOp_sub (phaseVectorField ϕ) hu hv, smul_sub,
    ← nonstationaryPhaseOp_apply, ← nonstationaryPhaseOp_apply]

/-- Complex scalar homogeneity of `nonstationaryPhaseOp` in the amplitude. -/
@[simp, grind =]
lemma nonstationaryPhaseOp_const_smul (ϕ : E → ℝ) (c : ℂ) (u : E → V) :
    nonstationaryPhaseOp ϕ (c • u) = c • nonstationaryPhaseOp ϕ u := by
  ext x; simp only [nonstationaryPhaseOp_apply, transposeVecFieldOp_const_smul, Pi.smul_apply,
    smul_comm (-Complex.I) c]

/-- Support monotonicity: $\mathrm{supp}(L_\phi u) \subseteq \mathrm{supp}(u)$. -/
theorem tsupport_nonstationaryPhaseOp_subset (ϕ : E → ℝ) (u : E → V) :
    tsupport (nonstationaryPhaseOp ϕ u) ⊆ tsupport u :=
  (tsupport_smul_subset_right _ _).trans (tsupport_transposeVecFieldOp_subset _ u)

/-- `nonstationaryPhaseOp` preserves compact support of the amplitude `u`. -/
theorem hasCompactSupport_nonstationaryPhaseOp (ϕ : E → ℝ) {u : E → V} (hu : HasCompactSupport u) :
    HasCompactSupport (nonstationaryPhaseOp ϕ u) :=
  hu.of_isClosed_subset (isClosed_tsupport _) (tsupport_nonstationaryPhaseOp_subset ϕ u)

/-- Iterated support monotonicity: $\mathrm{supp}((L_\phi)^N u) \subseteq \mathrm{supp}(u)$. -/
theorem tsupport_iterate_nonstationaryPhaseOp_subset (ϕ : E → ℝ) (u : E → V) (N : ℕ) :
    tsupport ((nonstationaryPhaseOp ϕ)^[N] u) ⊆ tsupport u := by
  induction N with
  | zero => exact subset_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (tsupport_nonstationaryPhaseOp_subset ϕ _).trans ih

/-- Iterates of `nonstationaryPhaseOp` preserve compact support for every $N \in \mathbb{N}$. -/
theorem hasCompactSupport_iterate_nonstationaryPhaseOp (ϕ : E → ℝ) {u : E → V}
    (hu : HasCompactSupport u) (N : ℕ) : HasCompactSupport ((nonstationaryPhaseOp ϕ)^[N] u) :=
  hu.of_isClosed_subset (isClosed_tsupport _) (tsupport_iterate_nonstationaryPhaseOp_subset ϕ u N)

end PhaseVectorFieldAndNonstationaryOp

/-! ### Euclidean oscillatory integral -/

section OscillatoryPhaseIntegral

variable {E V : Type*} [MeasureSpace E] [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The Euclidean oscillatory integral $I(\phi, u, \omega) = \int_E e^{i \omega \phi(x)} u(x)\,dx$
of a real phase $\phi \colon E \to \mathbb{R}$ and a vector-valued amplitude $u \colon E \to V$ at
frequency $\omega \in \mathbb{R}$. -/
noncomputable def oscillatoryPhaseIntegral (ϕ : E → ℝ) (u : E → V) (w : ℝ) : V :=
  ∫ x, Complex.exp (Complex.I * w * ϕ x) • u x

/-- Definitional expansion of `oscillatoryPhaseIntegral`. -/
lemma oscillatoryPhaseIntegral_def (ϕ : E → ℝ) (u : E → V) (w : ℝ) :
    oscillatoryPhaseIntegral ϕ u w = ∫ x, Complex.exp (Complex.I * w * ϕ x) • u x := rfl

/-- At frequency `0`, `oscillatoryPhaseIntegral` reduces to the Bochner integral of `u`. -/
@[simp, grind =]
lemma oscillatoryPhaseIntegral_zero_freq (ϕ : E → ℝ) (u : E → V) :
    oscillatoryPhaseIntegral ϕ u 0 = ∫ x, u x := by simp [oscillatoryPhaseIntegral_def]

/-- For the zero phase, `oscillatoryPhaseIntegral` reduces to the Bochner integral of `u`. -/
@[simp, grind =]
lemma oscillatoryPhaseIntegral_zero_phase (u : E → V) (w : ℝ) :
    oscillatoryPhaseIntegral (0 : E → ℝ) u w = ∫ x, u x := by simp [oscillatoryPhaseIntegral_def]

/-- `oscillatoryPhaseIntegral` vanishes for the zero amplitude. -/
@[simp, grind =]
lemma oscillatoryPhaseIntegral_zero_amp (ϕ : E → ℝ) (w : ℝ) :
    oscillatoryPhaseIntegral ϕ (0 : E → V) w = 0 := by simp [oscillatoryPhaseIntegral_def]

/-- Additivity of `oscillatoryPhaseIntegral` in the amplitude when both oscillatory integrands are
Bochner integrable. -/
lemma oscillatoryPhaseIntegral_add {ϕ : E → ℝ} {u v : E → V} {w : ℝ}
    (hu : Integrable (fun x ↦ Complex.exp (Complex.I * w * ϕ x) • u x))
    (hv : Integrable (fun x ↦ Complex.exp (Complex.I * w * ϕ x) • v x)) :
    oscillatoryPhaseIntegral ϕ (u + v) w =
      oscillatoryPhaseIntegral ϕ u w + oscillatoryPhaseIntegral ϕ v w := by
  simp only [oscillatoryPhaseIntegral_def, Pi.add_apply, smul_add]
  exact integral_add hu hv

/-- Complex scalar homogeneity of `oscillatoryPhaseIntegral` in the amplitude. -/
@[simp, grind =]
lemma oscillatoryPhaseIntegral_const_smul (ϕ : E → ℝ) (c : ℂ) (u : E → V) (w : ℝ) :
    oscillatoryPhaseIntegral ϕ (c • u) w = c • oscillatoryPhaseIntegral ϕ u w := by
  simp only [oscillatoryPhaseIntegral_def, Pi.smul_apply, smul_comm _ c, integral_smul]

/-- Negating the phase function in `oscillatoryPhaseIntegral` is equivalent to negating the
frequency parameter $\omega$. -/
lemma oscillatoryPhaseIntegral_neg_phase (ϕ : E → ℝ) (u : E → V) (w : ℝ) :
    oscillatoryPhaseIntegral (fun x ↦ -ϕ x) u w = oscillatoryPhaseIntegral ϕ u (-w) := by
  simp only [oscillatoryPhaseIntegral_def, Complex.ofReal_neg, mul_neg, neg_mul]

/-- Triangle inequality for `oscillatoryPhaseIntegral`:
$\|I(\phi, u, \omega)\| \le \int_E \|u(x)\|\,dx$ since $|e^{i \omega \phi(x)}| = 1$ pointwise. -/
theorem norm_oscillatoryPhaseIntegral_le_integral_norm (ϕ : E → ℝ) (u : E → V) (w : ℝ) :
    ‖oscillatoryPhaseIntegral ϕ u w‖ ≤ ∫ x, ‖u x‖ := by
  have hnorm : ∀ x, ‖Complex.exp (Complex.I * w * ϕ x) • u x‖ = ‖u x‖ := fun x ↦ by
    have hexp : Complex.I * (w : ℂ) * (ϕ x : ℂ) = ((w * ϕ x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [norm_smul, hexp, Complex.norm_exp_ofReal_mul_I, one_mul]
  calc
    ‖oscillatoryPhaseIntegral ϕ u w‖
      ≤ ∫ x, ‖Complex.exp (Complex.I * w * ϕ x) • u x‖ := norm_integral_le_integral_norm _
    _ = ∫ x, ‖u x‖ := by simp_rw [hnorm]

end OscillatoryPhaseIntegral

/-! ### Smoothness stability and multidimensional integration by parts -/

section SmoothnessStability

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Regularity preservation for `transposeVecFieldOp`: if $U \subseteq E$ is open,
$X \in C^{n+1}(U, E)$, and $u \in C^{n+1}(E, V)$ has $\mathrm{supp}(u) \subseteq U$ (for any
$n \in \mathbb{N} \cup \{\infty, \omega\}$), then $D^*_X u \in C^n(E, V)$. -/
theorem contDiff_transposeVecFieldOp {n : WithTop ℕ∞} {U : Set E} (hU : IsOpen U) {X : E → E}
    {u : E → V} (hX : ContDiffOn ℝ (n + 1) X U) (hu : ContDiff ℝ (n + 1) u)
    (hsupp : tsupport u ⊆ U) : ContDiff ℝ n (transposeVecFieldOp X u) := by
  have htr : ContDiffOn ℝ n
      (fun x ↦ -(LinearMap.trace ℝ E (fderiv ℝ X x : E →ₗ[ℝ] E))) U := by
    have hfd : ContDiffOn ℝ n (fderiv ℝ X) U := hX.fderiv_of_isOpen hU le_rfl
    simpa only [Function.comp_def, TauCeti.traceCLM_apply] using
      ((TauCeti.traceCLM ℝ E).contDiff.comp_contDiffOn hfd).neg
  have hterm1 : ContDiff ℝ n
      (fun x ↦ -(LinearMap.trace ℝ E (fderiv ℝ X x : E →ₗ[ℝ] E)) • u x) :=
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V).contDiff_of_tsupport_subset_right htr
      (hu.of_le le_self_add).contDiffOn hU hsupp
  have hdu : ContDiff ℝ n (fderiv ℝ u) := hu.fderiv_right le_rfl
  have hterm2 : ContDiff ℝ n (fun x ↦ fderiv ℝ u x (X x)) :=
    (ContinuousLinearMap.apply ℝ V :
      E →L[ℝ] (E →L[ℝ] V) →L[ℝ] V).contDiff_of_tsupport_subset_right
      (hX.of_le le_self_add) hdu.contDiffOn hU ((tsupport_fderiv_subset ℝ).trans hsupp)
  exact hterm1.sub hterm2

/-- Smoothness of `phaseVectorField` on an open non-stationary region $U$: if
$\phi \in C^\infty(U, \mathbb{R})$ satisfies $\nabla \phi(x) \neq 0$ for all $x \in U$, then
$X_\phi \in C^\infty(U, E)$. -/
theorem contDiffOn_phaseVectorField {U : Set E} (hU : IsOpen U) {ϕ : E → ℝ}
    (hϕ : ContDiffOn ℝ ∞ ϕ U) (hgrad : ∀ x ∈ U, ∇ ϕ x ≠ 0) :
    ContDiffOn ℝ ∞ (phaseVectorField ϕ) U := by
  have hg : ContDiffOn ℝ ∞ (∇ ϕ) U := fun _ hx ↦
    ((hϕ.contDiffAt (hU.mem_nhds hx)).gradient_right (by simp)).contDiffWithinAt
  exact ((hg.norm_sq ℝ).inv fun x hx ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hgrad x hx))).smul hg

/-- Single-step smoothness preservation of `nonstationaryPhaseOp` on an open non-stationary region
$U \subseteq E$. -/
theorem contDiff_nonstationaryPhaseOp {U : Set E} (hU : IsOpen U) {ϕ : E → ℝ} {u : E → V}
    (hϕ : ContDiffOn ℝ ∞ ϕ U) (hgrad : ∀ x ∈ U, ∇ ϕ x ≠ 0)
    (hu : ContDiff ℝ ∞ u) (hsupp : tsupport u ⊆ U) :
    ContDiff ℝ ∞ (nonstationaryPhaseOp ϕ u) :=
  (complexSMulCLM (-Complex.I)).contDiff.comp
    (contDiff_transposeVecFieldOp (n := ∞) hU
      (by simpa using contDiffOn_phaseVectorField hU hϕ hgrad) (by simpa using hu) hsupp)

/-- Iterated smoothness preservation of `nonstationaryPhaseOp`: for every $N \in \mathbb{N}$, if
$\phi \in C^\infty(U, \mathbb{R})$ has nonvanishing gradient on the open set $U$ and
$u \in C^\infty(E, V)$ satisfies $\mathrm{supp}(u) \subseteq U$, then
$(L_\phi)^N u \in C^\infty(E, V)$. -/
theorem contDiff_iterate_nonstationaryPhaseOp {U : Set E} (hU : IsOpen U) {ϕ : E → ℝ}
    {u : E → V} (hϕ : ContDiffOn ℝ ∞ ϕ U) (hgrad : ∀ x ∈ U, ∇ ϕ x ≠ 0)
    (hu : ContDiff ℝ ∞ u) (hsupp : tsupport u ⊆ U) (N : ℕ) :
    ContDiff ℝ ∞ ((nonstationaryPhaseOp ϕ)^[N] u) := by
  induction N with
  | zero => exact hu
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact contDiff_nonstationaryPhaseOp hU hϕ hgrad ih
      ((tsupport_iterate_nonstationaryPhaseOp_subset ϕ u k).trans hsupp)

end SmoothnessStability

section IntegrationByParts

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- **Multidimensional vector-field integration by parts**: if $U \subseteq E$ is open,
$X \in C^1(U, E)$, $\psi \in C^1(U, \mathbb{C})$, and $u \in C^1(E, V)$ has compact support
$\mathrm{supp}(u) \subseteq U$, then
$\int_E (D\psi(x)(X(x)))\,u(x)\,dx = \int_E \psi(x)\,(D^*_X u)(x)\,dx$. -/
theorem integral_fderiv_apply_smul_eq_integral_transposeVecFieldOp
    {U : Set E} (hU : IsOpen U) {X : E → E} {ψ : E → ℂ} {u : E → V}
    (hX : ContDiffOn ℝ 1 X U) (hψ : ContDiffOn ℝ 1 ψ U)
    (hu : ContDiff ℝ 1 u) (hcpt : HasCompactSupport u) (hsupp : tsupport u ⊆ U) :
    ∫ x, (fderiv ℝ ψ x (X x)) • u x = ∫ x, ψ x • transposeVecFieldOp X u x := by
  have ht_sub := tsupport_transposeVecFieldOp_subset X u
  let b := stdOrthonormalBasis ℝ E
  let g : Fin (Module.finrank ℝ E) → E → V := fun j x ↦ ⟪b j, X x⟫_ℝ • (ψ x • u x)
  have hg_smooth : ∀ j, ContDiff ℝ 1 (g j) := fun j ↦ by
    have hψu : ContDiff ℝ 1 (fun x ↦ ψ x • u x) :=
      (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] V →L[ℝ] V).contDiff_of_tsupport_subset_right
        hψ hu.contDiffOn hU hsupp
    exact (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V).contDiff_of_tsupport_subset_right
      ((innerSL ℝ (b j)).contDiff.comp_contDiffOn hX) hψu.contDiffOn hU
      ((tsupport_smul_subset_right ψ u).trans hsupp)
  have hg_cpt : ∀ j, HasCompactSupport (g j) := fun j ↦
    hcpt.mono ((support_smul_subset_right _ _).trans (support_smul_subset_right _ _))
  have hint_zero : ∑ j, ∫ x, fderiv ℝ (g j) x (b j) = 0 := Finset.sum_eq_zero fun j _ ↦
    TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (hg_smooth j) (hg_cpt j) (b j)
  rw [← integral_finsetSum _ fun j _ ↦
    TauCeti.integrable_fderiv_apply_of_hasCompactSupport (hg_smooth j) (hg_cpt j) (b j)]
    at hint_zero
  have hsum_eq : ∀ x, ∑ j, fderiv ℝ (g j) x (b j) =
      (fderiv ℝ ψ x (X x)) • u x - ψ x • transposeVecFieldOp X u x := fun x ↦ by
    by_cases hx : x ∈ tsupport u
    · have hX_d := (hX.differentiableOn one_ne_zero x (hsupp hx)).differentiableAt
        (hU.mem_nhds (hsupp hx))
      have hψ_d := (hψ.differentiableOn one_ne_zero x (hsupp hx)).differentiableAt
        (hU.mem_nhds (hsupp hx))
      have hu_d := hu.differentiable one_ne_zero x
      have hstep : ∀ j, fderiv ℝ (g j) x (b j) = ⟪b j, fderiv ℝ X x (b j)⟫_ℝ • (ψ x • u x) +
          ⟪b j, X x⟫_ℝ • ((fderiv ℝ ψ x (b j)) • u x + ψ x • fderiv ℝ u x (b j)) := fun j ↦ by
        have hgj : HasFDerivAt (g j) _ x := ((innerSL ℝ (b j)).hasFDerivAt.comp x
          hX_d.hasFDerivAt).smul (hψ_d.hasFDerivAt.smul hu_d.hasFDerivAt)
        simpa [add_comm] using congrArg (fun L : E →L[ℝ] V ↦ L (b j)) hgj.fderiv
      simp_rw [hstep, Finset.sum_add_distrib]
      have h1 : ∑ j, ⟪b j, fderiv ℝ X x (b j)⟫_ℝ • (ψ x • u x) =
          (LinearMap.trace ℝ E (fderiv ℝ X x : E →ₗ[ℝ] E)) • (ψ x • u x) := by
        rw [← Finset.sum_smul, LinearMap.trace_eq_sum_inner _ b]; rfl
      have h2 : ∑ j, ⟪b j, X x⟫_ℝ • ((fderiv ℝ ψ x (b j)) • u x + ψ x • fderiv ℝ u x (b j)) =
          (fderiv ℝ ψ x (X x)) • u x + ψ x • fderiv ℝ u x (X x) := by
        simp_rw [smul_add, Finset.sum_add_distrib]
        congr 1
        · conv_rhs => rw [← b.sum_repr' (X x), map_sum, Finset.sum_smul]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_assoc]
        · conv_rhs => rw [← b.sum_repr' (X x), map_sum, Finset.smul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_comm]
      rw [h1, h2, transposeVecFieldOp_apply, smul_sub, neg_smul, smul_neg,
        smul_comm (LinearMap.trace ℝ E (fderiv ℝ X x : E →ₗ[ℝ] E)) (ψ x) (u x)]
      abel
    · have hgu : ∀ j, x ∉ tsupport (g j) := fun j hmem ↦
        hx (((tsupport_smul_subset_right _ _).trans (tsupport_smul_subset_right _ _)) hmem)
      simp only [fderiv_of_notMem_tsupport ℝ (hgu _), zero_apply, Finset.sum_const_zero,
        image_eq_zero_of_notMem_tsupport hx,
        image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (ht_sub hmem), smul_zero, sub_zero]
  simp_rw [hsum_eq] at hint_zero
  have hint_lhs : Integrable (fun x ↦ (fderiv ℝ ψ x (X x)) • u x) := by
    have hfdψ : ContinuousOn (fderiv ℝ ψ) U := hψ.continuousOn_fderiv_of_isOpen hU le_rfl
    have hcont : Continuous (fun x ↦ (fderiv ℝ ψ x (X x)) • u x) :=
      ((hfdψ.clm_apply hX.continuousOn).smul
        hu.continuous.continuousOn).continuous_of_tsupport_subset
        hU ((tsupport_smul_subset_right _ u).trans hsupp)
    exact hcont.integrable_of_hasCompactSupport (hcpt.mono (support_smul_subset_right _ _))
  have hint_rhs : Integrable (fun x ↦ ψ x • transposeVecFieldOp X u x) := by
    have htop : Continuous (transposeVecFieldOp X u) :=
      (contDiff_transposeVecFieldOp (n := 0) hU (by simpa using hX) (by simpa using hu)
        hsupp).continuous
    have hcont : Continuous (fun x ↦ ψ x • transposeVecFieldOp X u x) :=
      (hψ.continuousOn.smul htop.continuousOn).continuous_of_tsupport_subset hU
        ((tsupport_smul_subset_right ψ _).trans (ht_sub.trans hsupp))
    exact hcont.integrable_of_hasCompactSupport
      ((hasCompactSupport_transposeVecFieldOp X hcpt).mono (support_smul_subset_right _ _))
  rw [integral_sub hint_lhs hint_rhs, sub_eq_zero] at hint_zero
  exact hint_zero

end IntegrationByParts

/-! ### Principle of non-stationary phase -/

section NonstationaryPhase

/-- Directional derivative of the oscillatory exponential $y \mapsto e^{i \omega \phi(y)}$ along the
normalized phase vector field $X_\phi(x)$: when $\phi$ is differentiable at $x$ and
$\nabla \phi(x) \neq 0$,
$D(y \mapsto e^{i \omega \phi(y)})(x)(X_\phi(x)) = i \omega e^{i \omega \phi(x)}$. -/
theorem fderiv_cexp_phase_apply_phaseVectorField {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ϕ : E → ℝ} {x : E} (w : ℝ) (hϕ : DifferentiableAt ℝ ϕ x) (hgrad : ∇ ϕ x ≠ 0) :
    fderiv ℝ (fun y ↦ Complex.exp (Complex.I * w * ϕ y)) x (phaseVectorField ϕ x) =
      Complex.I * w * Complex.exp (Complex.I * w * ϕ x) := by
  have h1 : HasFDerivAt (fun y ↦ (ϕ y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ ϕ x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hϕ.hasFDerivAt
  have h3 := (h1.const_mul (Complex.I * (w : ℂ))).cexp
  have happ := congrArg (fun L : E →L[ℝ] ℂ ↦ L (phaseVectorField ϕ x)) h3.fderiv
  have hdir : fderiv ℝ ϕ x (phaseVectorField ϕ x) = 1 :=
    fderiv_apply_phaseVectorField hϕ hgrad
  simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, hdir,
    Complex.ofReal_one, smul_eq_mul, mul_one] at happ
  exact happ.trans (by ring)

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Single-step non-stationary phase integration-by-parts identity: for $\omega \neq 0$,
$I(\phi, u, \omega) = \omega^{-1} I(\phi, L_\phi u, \omega)$. -/
theorem oscillatoryPhaseIntegral_eq_inv_smul
    {U : Set E} (hU : IsOpen U) {ϕ : E → ℝ} {u : E → V} {w : ℝ}
    (hϕ : ContDiffOn ℝ ∞ ϕ U) (hgrad : ∀ x ∈ U, ∇ ϕ x ≠ 0)
    (hu : ContDiff ℝ ∞ u) (hcpt : HasCompactSupport u) (hsupp : tsupport u ⊆ U) (hw : w ≠ 0) :
    oscillatoryPhaseIntegral ϕ u w =
      (w : ℂ)⁻¹ • oscillatoryPhaseIntegral ϕ (nonstationaryPhaseOp ϕ u) w := by
  let ψ : E → ℂ := fun x ↦ Complex.exp (Complex.I * w * ϕ x)
  have hψ_smooth : ContDiffOn ℝ 1 ψ U :=
    (contDiffOn_const.mul
      (Complex.ofRealCLM.contDiff.comp_contDiffOn (hϕ.of_le (by simp)))).cexp
  have hX_smooth : ContDiffOn ℝ 1 (phaseVectorField ϕ) U :=
    (contDiffOn_phaseVectorField hU hϕ hgrad).of_le (by simp)
  have hibp := integral_fderiv_apply_smul_eq_integral_transposeVecFieldOp hU hX_smooth hψ_smooth
    (hu.of_le (by simp)) hcpt hsupp
  have hlhs : ∫ x, (fderiv ℝ ψ x (phaseVectorField ϕ x)) • u x =
      (Complex.I * (w : ℂ)) • oscillatoryPhaseIntegral ϕ u w := by
    have hcongr : (fun x ↦ (fderiv ℝ ψ x (phaseVectorField ϕ x)) • u x) =
        fun x ↦ (Complex.I * (w : ℂ)) • (Complex.exp (Complex.I * w * ϕ x) • u x) := by
      ext x
      by_cases hx : x ∈ tsupport u
      · have hxU : x ∈ U := hsupp hx
        have hϕx : DifferentiableAt ℝ ϕ x :=
          (hϕ.differentiableOn (by simp) x hxU).differentiableAt (hU.mem_nhds hxU)
        rw [fderiv_cexp_phase_apply_phaseVectorField w hϕx (hgrad x hxU), mul_smul]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    rw [hcongr, integral_smul, oscillatoryPhaseIntegral_def]
  have hrhs : ∫ x, ψ x • transposeVecFieldOp (phaseVectorField ϕ) u x =
      Complex.I • oscillatoryPhaseIntegral ϕ (nonstationaryPhaseOp ϕ u) w := by
    have hcongr : (fun x ↦ ψ x • transposeVecFieldOp (phaseVectorField ϕ) u x) =
        fun x ↦ Complex.I • (Complex.exp (Complex.I * w * ϕ x) • nonstationaryPhaseOp ϕ u x) := by
      ext x
      have hi2 : Complex.I * -Complex.I = 1 := by
        rw [mul_neg, Complex.I_mul_I, neg_neg]
      rw [nonstationaryPhaseOp_apply, smul_comm (Complex.exp _) (-Complex.I), smul_smul, hi2,
        one_smul]
    rw [hcongr, integral_smul, oscillatoryPhaseIntegral_def]
  rw [hlhs, hrhs] at hibp
  have hiw : Complex.I * (w : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hw)
  calc
    oscillatoryPhaseIntegral ϕ u w
      = (Complex.I * (w : ℂ))⁻¹ • (Complex.I •
          oscillatoryPhaseIntegral ϕ (nonstationaryPhaseOp ϕ u) w) := by
        rw [← hibp, inv_smul_smul₀ hiw]
    _ = (w : ℂ)⁻¹ • oscillatoryPhaseIntegral ϕ (nonstationaryPhaseOp ϕ u) w := by
        rw [smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ Complex.I_ne_zero, mul_one]

/-- **Principle of non-stationary phase (iterated identity)**: for every $N \in \mathbb{N}$ and
every $\omega \neq 0$, $I(\phi, u, \omega) = \omega^{-N} I(\phi, (L_\phi)^N u, \omega)$. -/
theorem oscillatoryPhaseIntegral_eq_inv_pow_smul {U : Set E} (hU : IsOpen U) {ϕ : E → ℝ}
    {u : E → V} {w : ℝ} (hϕ : ContDiffOn ℝ ∞ ϕ U) (hgrad : ∀ x ∈ U, ∇ ϕ x ≠ 0)
    (hu : ContDiff ℝ ∞ u) (hcpt : HasCompactSupport u) (hsupp : tsupport u ⊆ U)
    (N : ℕ) (hw : w ≠ 0) :
    oscillatoryPhaseIntegral ϕ u w =
      ((w : ℂ)⁻¹ ^ N) • oscillatoryPhaseIntegral ϕ ((nonstationaryPhaseOp ϕ)^[N] u) w := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [ih, oscillatoryPhaseIntegral_eq_inv_smul hU hϕ hgrad
        (contDiff_iterate_nonstationaryPhaseOp hU hϕ hgrad hu hsupp k)
        (hasCompactSupport_iterate_nonstationaryPhaseOp ϕ hcpt k)
        ((tsupport_iterate_nonstationaryPhaseOp_subset ϕ u k).trans hsupp) hw,
      smul_smul, ← pow_succ, Function.iterate_succ_apply']

/-- **Principle of non-stationary phase (high-frequency bound)**: for every $N \in \mathbb{N}$ and
$\omega \neq 0$,
$|\omega|^N \|I(\phi, u, \omega)\| \le \int_E \|((L_\phi)^N u)(x)\|\,dx$. -/
theorem abs_pow_mul_norm_oscillatoryPhaseIntegral_le {U : Set E} (hU : IsOpen U) {ϕ : E → ℝ}
    {u : E → V} {w : ℝ} (hϕ : ContDiffOn ℝ ∞ ϕ U) (hgrad : ∀ x ∈ U, ∇ ϕ x ≠ 0)
    (hu : ContDiff ℝ ∞ u) (hcpt : HasCompactSupport u) (hsupp : tsupport u ⊆ U)
    (N : ℕ) (hw : w ≠ 0) :
    |w| ^ N * ‖oscillatoryPhaseIntegral ϕ u w‖ ≤ ∫ x, ‖((nonstationaryPhaseOp ϕ)^[N] u) x‖ := by
  rw [oscillatoryPhaseIntegral_eq_inv_pow_smul hU hϕ hgrad hu hcpt hsupp N hw, norm_smul,
    norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero N (abs_ne_zero.mpr hw)), one_mul]
  exact norm_oscillatoryPhaseIntegral_le_integral_norm ϕ ((nonstationaryPhaseOp ϕ)^[N] u) w

/-- **Principle of non-stationary phase (semiclassical $O(h^N)$ bound)**: for all
$N \in \mathbb{N}$ and $h > 0$,
$\|I(\phi, u, h^{-1})\| \le \bigl(\int_E \|((L_\phi)^N u)(x)\|\,dx\bigr) h^N$. -/
theorem norm_oscillatoryPhaseIntegral_inv_le {U : Set E} (hU : IsOpen U) {ϕ : E → ℝ}
    {u : E → V} {h : ℝ} (hϕ : ContDiffOn ℝ ∞ ϕ U) (hgrad : ∀ x ∈ U, ∇ ϕ x ≠ 0)
    (hu : ContDiff ℝ ∞ u) (hcpt : HasCompactSupport u) (hsupp : tsupport u ⊆ U)
    (N : ℕ) (hh : 0 < h) :
    ‖oscillatoryPhaseIntegral ϕ u h⁻¹‖ ≤ (∫ x, ‖((nonstationaryPhaseOp ϕ)^[N] u) x‖) * h ^ N := by
  have hbound := abs_pow_mul_norm_oscillatoryPhaseIntegral_le hU hϕ hgrad hu hcpt hsupp N
    (inv_ne_zero hh.ne')
  rw [abs_of_pos (inv_pos.mpr hh), inv_pow] at hbound
  have hpow : 0 < h ^ N := pow_pos hh N
  calc
    ‖oscillatoryPhaseIntegral ϕ u h⁻¹‖
      = ((h ^ N)⁻¹ * ‖oscillatoryPhaseIntegral ϕ u h⁻¹‖) * h ^ N := by
        rw [mul_assoc, mul_comm _ (h ^ N), ← mul_assoc, inv_mul_cancel₀ hpow.ne', one_mul]
    _ ≤ (∫ x, ‖((nonstationaryPhaseOp ϕ)^[N] u) x‖) * h ^ N :=
        mul_le_mul_of_nonneg_right hbound hpow.le

/-- **Principle of non-stationary phase (global rapid decay)**: for every $N \in \mathbb{N}$ there
exists $C \ge 0$ such that $(1 + |\omega|)^N \|I(\phi, u, \omega)\| \le C$ for all
$\omega \in \mathbb{R}$. -/
theorem exists_one_add_abs_pow_mul_norm_oscillatoryPhaseIntegral_le {U : Set E} (hU : IsOpen U)
    {ϕ : E → ℝ} {u : E → V} (hϕ : ContDiffOn ℝ ∞ ϕ U) (hgrad : ∀ x ∈ U, ∇ ϕ x ≠ 0)
    (hu : ContDiff ℝ ∞ u) (hcpt : HasCompactSupport u) (hsupp : tsupport u ⊆ U) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℝ, (1 + |w|) ^ N * ‖oscillatoryPhaseIntegral ϕ u w‖ ≤ C := by
  let M0 : ℝ := ∫ x, ‖u x‖
  let MN : ℝ := ∫ x, ‖((nonstationaryPhaseOp ϕ)^[N] u) x‖
  have hM0 : 0 ≤ M0 := integral_nonneg fun _ ↦ norm_nonneg _
  refine ⟨(2 : ℝ) ^ N * max M0 MN, by positivity, fun w ↦ ?_⟩
  by_cases hw : |w| ≤ 1
  · have h1 : (1 + |w|) ^ N ≤ (2 : ℝ) ^ N :=
      pow_le_pow_left₀ (by positivity) (by linarith) N
    calc
      (1 + |w|) ^ N * ‖oscillatoryPhaseIntegral ϕ u w‖
        ≤ (2 : ℝ) ^ N * M0 :=
          mul_le_mul h1 (norm_oscillatoryPhaseIntegral_le_integral_norm ϕ u w)
            (norm_nonneg _) (by positivity)
      _ ≤ (2 : ℝ) ^ N * max M0 MN :=
          mul_le_mul_of_nonneg_left (le_max_left M0 MN) (by positivity)
  · push Not at hw
    have hw_ne : w ≠ 0 := by rintro rfl; norm_num at hw
    calc
      (1 + |w|) ^ N * ‖oscillatoryPhaseIntegral ϕ u w‖
        ≤ (2 * |w|) ^ N * ‖oscillatoryPhaseIntegral ϕ u w‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) N)
            (norm_nonneg _)
      _ = (2 : ℝ) ^ N * (|w| ^ N * ‖oscillatoryPhaseIntegral ϕ u w‖) := by rw [mul_pow, mul_assoc]
      _ ≤ (2 : ℝ) ^ N * MN := mul_le_mul_of_nonneg_left
          (abs_pow_mul_norm_oscillatoryPhaseIntegral_le hU hϕ hgrad hu hcpt hsupp N hw_ne)
          (by positivity)
      _ ≤ (2 : ℝ) ^ N * max M0 MN :=
          mul_le_mul_of_nonneg_left (le_max_right M0 MN) (by positivity)

end NonstationaryPhase

/-! ### WKB oscillatory Fourier transform and Lagrangian localization -/

section WKBLagrangian

section WKBDefs

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasureSpace E]
  [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The WKB oscillatory Fourier transform
$J_{\psi, u}(\omega, \xi) = \int_E e^{i \omega (\psi(x) - \langle x, \xi \rangle)} u(x)\,dx$
associated with an eikonal phase $\psi \colon E \to \mathbb{R}$ and an amplitude $u \colon E \to V$
at frequency $\omega \in \mathbb{R}$ and covector $\xi \in E$. -/
noncomputable def wkbFourierTransform (ψ : E → ℝ) (u : E → V) (w : ℝ) (ξ : E) : V :=
  oscillatoryPhaseIntegral (fun x ↦ ψ x - ⟪x, ξ⟫_ℝ) u w

/-- Definitional expansion of `wkbFourierTransform`. -/
lemma wkbFourierTransform_def (ψ : E → ℝ) (u : E → V) (w : ℝ) (ξ : E) :
    wkbFourierTransform ψ u w ξ = oscillatoryPhaseIntegral (fun x ↦ ψ x - ⟪x, ξ⟫_ℝ) u w := rfl

/-- At frequency `0`, `wkbFourierTransform` reduces to the Bochner integral of `u`. -/
@[simp, grind =]
lemma wkbFourierTransform_zero_freq (ψ : E → ℝ) (u : E → V) (ξ : E) :
    wkbFourierTransform ψ u 0 ξ = ∫ x, u x := by simp [wkbFourierTransform_def]

/-- `wkbFourierTransform` vanishes for the zero amplitude. -/
@[simp, grind =]
lemma wkbFourierTransform_zero_amp (ψ : E → ℝ) (w : ℝ) (ξ : E) :
    wkbFourierTransform ψ (0 : E → V) w ξ = 0 := by simp [wkbFourierTransform_def]

/-- At zero eikonal phase, `wkbFourierTransform` reduces to the linear-phase oscillatory integral
with phase `x ↦ -⟪x, ξ⟫_ℝ`. -/
lemma wkbFourierTransform_zero_phase (u : E → V) (w : ℝ) (ξ : E) :
    wkbFourierTransform (0 : E → ℝ) u w ξ =
      oscillatoryPhaseIntegral (fun x ↦ -⟪x, ξ⟫_ℝ) u w := by simp [wkbFourierTransform_def]

/-- At covector `0`, `wkbFourierTransform` reduces to `oscillatoryPhaseIntegral`. -/
@[simp, grind =]
lemma wkbFourierTransform_zero_covector (ψ : E → ℝ) (u : E → V) (w : ℝ) :
    wkbFourierTransform ψ u w 0 = oscillatoryPhaseIntegral ψ u w := by
  simp [wkbFourierTransform_def]

/-- Complex scalar homogeneity of `wkbFourierTransform` in the amplitude. -/
@[simp, grind =]
lemma wkbFourierTransform_const_smul (ψ : E → ℝ) (c : ℂ) (u : E → V) (w : ℝ) (ξ : E) :
    wkbFourierTransform ψ (c • u) w ξ = c • wkbFourierTransform ψ u w ξ := by
  simp [wkbFourierTransform_def]

/-- Uniform $L^1$ amplitude bound for `wkbFourierTransform`:
$\|J_{\psi, u}(\omega, \xi)\| \le \int_E \|u(x)\|\,dx$. -/
theorem norm_wkbFourierTransform_le_integral_norm (ψ : E → ℝ) (u : E → V) (w : ℝ) (ξ : E) :
    ‖wkbFourierTransform ψ u w ξ‖ ≤ ∫ x, ‖u x‖ :=
  norm_oscillatoryPhaseIntegral_le_integral_norm _ u w

end WKBDefs

private lemma gradient_inner_right {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (ξ x : E) :
    ∇ (fun y : E ↦ ⟪y, ξ⟫_ℝ) x = ξ :=
  HasGradientAt.gradient <| by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hd : HasFDerivAt (fun y : E ↦ ⟪ξ, y⟫_ℝ) (innerSL ℝ ξ) x := (innerSL ℝ ξ).hasFDerivAt
    have hd' : HasFDerivAt (fun y : E ↦ ⟪y, ξ⟫_ℝ) (innerSL ℝ ξ) x := by
      simpa only [real_inner_comm] using hd
    exact hd'.congr_fderiv (by ext v; simp)

section WKBTheorems

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- **WKB Lagrangian phase-space localization**: if $U \subseteq E$ is open,
$\psi \in C^\infty(U, \mathbb{R})$, $u \in C^\infty(E, V)$ has compact support
$K = \mathrm{supp}(u) \subseteq U$, and $\xi \notin \nabla \psi(K)$, then for every
$N \in \mathbb{N}$ there exists $C \ge 0$ such that
$(1 + |\omega|)^N \|J_{\psi, u}(\omega, \xi)\| \le C$ for all $\omega \in \mathbb{R}$. -/
theorem exists_one_add_abs_pow_mul_norm_wkbFourierTransform_le {U : Set E} (hU : IsOpen U)
    {ψ : E → ℝ} {u : E → V} {ξ : E} (hψ : ContDiffOn ℝ ∞ ψ U) (hu : ContDiff ℝ ∞ u)
    (hcpt : HasCompactSupport u) (hsupp : tsupport u ⊆ U) (hξ : ξ ∉ (∇ ψ) '' tsupport u) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℝ, (1 + |w|) ^ N * ‖wkbFourierTransform ψ u w ξ‖ ≤ C := by
  let ϕ : E → ℝ := fun x ↦ ψ x - ⟪x, ξ⟫_ℝ
  have hlin_smooth : ContDiff ℝ ∞ (fun x : E ↦ ⟪x, ξ⟫_ℝ) := contDiff_id.inner ℝ contDiff_const
  have hϕ_smooth : ContDiffOn ℝ ∞ ϕ U := hψ.sub hlin_smooth.contDiffOn
  have hgrad_eq : ∀ x ∈ U, ∇ ϕ x = ∇ ψ x - ξ := fun x hx ↦ by
    have hψx : DifferentiableAt ℝ ψ x :=
      (hψ.differentiableOn (by simp) x hx).differentiableAt (hU.mem_nhds hx)
    have hlinx : DifferentiableAt ℝ (fun y : E ↦ ⟪y, ξ⟫_ℝ) x :=
      hlin_smooth.differentiable (by simp) x
    rw [show ϕ = ψ - fun y : E ↦ ⟪y, ξ⟫_ℝ from rfl, TauCeti.gradient_sub hψx hlinx,
      gradient_inner_right]
  have hgrad_cont : ContinuousOn (∇ ϕ) U := fun _ hx ↦
    ((hϕ_smooth.contDiffAt (hU.mem_nhds hx)).gradient_right (m := 0) (by simp))
      |>.continuousAt.continuousWithinAt
  let Uξ : Set E := {x ∈ U | ∇ ϕ x ≠ 0}
  have hUξ_open : IsOpen Uξ := hgrad_cont.isOpen_inter_preimage hU isOpen_ne
  have hsupp_Uξ : tsupport u ⊆ Uξ := fun x hx ↦ by
    refine ⟨hsupp hx, ?_⟩
    rw [hgrad_eq x (hsupp hx), sub_ne_zero]
    exact fun heq ↦ hξ ⟨x, hx, heq⟩
  exact exists_one_add_abs_pow_mul_norm_oscillatoryPhaseIntegral_le hUξ_open
    (hϕ_smooth.mono fun _ hx ↦ hx.1) (fun _ hx ↦ hx.2) hu hcpt hsupp_Uξ N

/-- **Stationary-covector sharpness and non-vacuity for WKB Lagrangian localization**: on any
finite-dimensional real inner product space $E$, for every covector $\xi_0 \in E$, the linear
phase $\psi_0(x) = \langle x, \xi_0 \rangle$ satisfies $\nabla \psi_0(x) = \xi_0$ everywhere, and
there exists a smooth compactly supported real-valued nonnegative amplitude
$u \in C_c^\infty(E, \mathbb{C})$ with $\int_E \mathrm{Re}\,u(x)\,dx > 0$ such that:
(1) for every $\xi \neq \xi_0$ and $N \in \mathbb{N}$, $J_{\psi_0, u}(\omega, \xi)$ decays rapidly
of order $(1 + |\omega|)^{-N}$ (yielding non-stationary covectors whenever `[Nontrivial E]`);
(2) at the stationary covector $\xi_0$,
$\|J_{\psi_0, u}(\omega, \xi_0)\| = \int_E \mathrm{Re}\,u(x)\,dx$ is a strictly positive constant
independent of $\omega$, so $J_{\psi_0, u}(\omega, \xi_0)$ does not tend to $0$ as
$\omega \to +\infty$. -/
theorem exists_wkbFourierTransform_sharpness (ξ₀ : E) :
    (∀ x : E, ∇ (fun y : E ↦ ⟪y, ξ₀⟫_ℝ) x = ξ₀) ∧
      ∃ u : E → ℂ, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
        (∀ x : E, 0 ≤ (u x).re) ∧ (∀ x : E, (u x).im = 0) ∧
        (∀ ξ : E, ξ ≠ ξ₀ → ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
          ∀ w : ℝ, (1 + |w|) ^ N * ‖wkbFourierTransform (fun y ↦ ⟪y, ξ₀⟫_ℝ) u w ξ‖ ≤ C) ∧
        0 < ∫ x : E, (u x).re ∧
        (∀ w : ℝ, ‖wkbFourierTransform (fun y ↦ ⟪y, ξ₀⟫_ℝ) u w ξ₀‖ = ∫ x : E, (u x).re) ∧
        ¬ Tendsto (fun w : ℝ ↦ wkbFourierTransform (fun y ↦ ⟪y, ξ₀⟫_ℝ) u w ξ₀)
            atTop (nhds 0) := by
  let ψ₀ : E → ℝ := fun y ↦ ⟪y, ξ₀⟫_ℝ
  have hgrad₀ : ∀ x : E, ∇ ψ₀ x = ξ₀ := gradient_inner_right ξ₀
  have hψ₀_smooth : ContDiff ℝ ∞ ψ₀ := contDiff_id.inner ℝ contDiff_const
  let χ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  let u : E → ℂ := fun x ↦ (χ x : ℂ)
  have hχ_smooth : ContDiff ℝ ∞ (χ : E → ℝ) := χ.contDiff
  have hu_smooth : ContDiff ℝ ∞ u := Complex.ofRealCLM.contDiff.comp hχ_smooth
  have hu_cpt : HasCompactSupport u := χ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hu_re : ∀ x, (u x).re = χ x := fun x ↦ Complex.ofReal_re (χ x)
  have hu_im : ∀ x, (u x).im = 0 := fun x ↦ Complex.ofReal_im (χ x)
  have hχ_int : Integrable (χ : E → ℝ) :=
    hχ_smooth.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport
  have hχ_pos : 0 < ∫ x, (χ : E → ℝ) x := by
    have hball : IntegrableOn (fun _ : E ↦ (1 : ℝ)) (Metric.closedBall (0 : E) 1) :=
      integrableOn_const (hs := measure_closedBall_lt_top.ne) (hC := by simp)
    calc
      0 < volume.real (Metric.closedBall (0 : E) 1) :=
        ENNReal.toReal_pos (Metric.measure_closedBall_pos volume (0 : E) one_pos).ne'
          measure_closedBall_lt_top.ne
      _ = ∫ x, (Metric.closedBall (0 : E) 1).indicator (fun _ ↦ (1 : ℝ)) x := by
        rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, mul_one]
      _ ≤ ∫ x, (χ : E → ℝ) x := by
        refine integral_mono ((integrable_indicator_iff measurableSet_closedBall).mpr hball)
          hχ_int fun x ↦ ?_
        by_cases hx : x ∈ Metric.closedBall (0 : E) 1
        · simp [Set.indicator_of_mem hx, χ.one_of_mem_closedBall hx]
        · simp [Set.indicator_of_notMem hx, χ.nonneg]
  have hstat_eq : ∀ w : ℝ, wkbFourierTransform ψ₀ u w ξ₀ = ((∫ x, (χ : E → ℝ) x : ℝ) : ℂ) := by
    intro w
    have hzero : (fun x ↦ ψ₀ x - ⟪x, ξ₀⟫_ℝ) = 0 := by ext x; simp [ψ₀]
    rw [wkbFourierTransform_def, hzero, oscillatoryPhaseIntegral_zero_phase]
    exact integral_ofReal
  refine ⟨hgrad₀, u, hu_smooth, hu_cpt, fun x ↦ by rw [hu_re]; exact χ.nonneg, hu_im,
    fun ξ hξ N ↦ ?_, by simpa only [hu_re] using hχ_pos, fun w ↦ ?_, ?_⟩
  · refine exists_one_add_abs_pow_mul_norm_wkbFourierTransform_le isOpen_univ
      hψ₀_smooth.contDiffOn hu_smooth hu_cpt (subset_univ _) ?_ N
    rintro ⟨x, -, hx_eq⟩
    exact hξ (by rw [← hx_eq, hgrad₀ x])
  · rw [hstat_eq w, Complex.norm_real, Real.norm_of_nonneg hχ_pos.le]
    simp_rw [hu_re]
  · intro htend
    have hconst : Tendsto (fun w : ℝ ↦ wkbFourierTransform ψ₀ u w ξ₀) atTop
        (nhds ((∫ x, (χ : E → ℝ) x : ℝ) : ℂ)) := by
      simpa only [hstat_eq] using
        (tendsto_const_nhds (x := ((∫ x, (χ : E → ℝ) x : ℝ) : ℂ)) (f := atTop))
    have heq : ((∫ x, (χ : E → ℝ) x : ℝ) : ℂ) = 0 := tendsto_nhds_unique hconst htend
    rw [Complex.ofReal_eq_zero] at heq
    linarith

end WKBTheorems

end WKBLagrangian

end Microlocal
