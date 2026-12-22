/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Analysis.ODE.RetardedEquation
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Analysis.Matrix.Perturbation
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.Analysis.Complex.Conformal.Hurwitz

/-!
# Delay-Independent and Delay-Dependent Stability for Retarded Linear Systems

This module develops foundational Layer 3 theory for finite-dimensional linear time-invariant
retarded differential systems `x'(t) = A *ᵥ x(t) + B *ᵥ x(t - τ)` on coordinate space `ι → ℝ`:

1. **Retarded LTI vector field and characteristic quasi-polynomial**:
   `ODE.ltiDelayField`, global history-Lipschitz well-posedness via
   `ODE.exists_isGlobalRetardedSol_of_isRetardedLipschitz`, exponential mode characterization,
   `ODE.delayCharMatrix`, `ODE.delayCharQuasipoly`, zero-delay reduction to
   `Matrix.IsHurwitzStable (A + B)`, and conjugation symmetry.
2. **Gershgorin localization and $D$-partition delay-independent stability**:
   uniform norm bound on closed right-half-plane roots
   (`ODE.norm_le_of_delayCharQuasipoly_eq_zero_of_re_nonneg`), the general holomorphic homotopy
   $D$-partition principle (`ODE.forall_re_neg_of_homotopy_no_imag_roots`), and the
   delay-independent stability criterion `ODE.isDelayIndepStable_of_forall_imag_ne_zero` via
   compactness and `TauCeti.hurwitz_eventually_exists_eq_zero`.
3. **Transverse imaginary-axis crossing via the implicit function theorem**:
   `ODE.exists_root_re_pos_of_transverse_crossing`,
   `ODE.exists_delay_root_re_pos_of_transverse_crossing`, and
   `ODE.isDelayDepStable_of_transverse_crossing`.
4. **Scalar non-vacuity and sharpness witnesses**:
   delay-independent `(-2, 1)`, delay-dependent crossing `(-1, -2)` at `ω₀ = √3`,
   `τ₀ = 2π / (3√3)`, and zero-delay unstable `(1, 0)`.

## Main declarations

* `ODE.ltiDelayField`, `ODE.ltiDelayField_def`, `ODE.ltiDelayField_apply`,
  `ODE.isRetardedLipschitz_ltiDelayField`, `ODE.exists_isGlobalRetardedSol_ltiDelayField`.
* `ODE.delayCharMatrix`, `ODE.delayCharMatrix_def`, `ODE.delayCharQuasipoly`,
  `ODE.delayCharQuasipoly_def`, `ODE.delayCharQuasipoly_zero_delay`,
  `ODE.delayCharQuasipoly_eq_zero_iff_exists_mulVec`, `ODE.delayCharQuasipoly_conj`,
  `ODE.hasDerivAt_exp_smul_of_delayCharMatrix_mulVec`.
* `ODE.IsDelayAsympStable`, `ODE.isDelayAsympStable_def`, `ODE.isDelayAsympStable_iff`,
  `ODE.IsDelayIndepStable`, `ODE.isDelayIndepStable_def`, `ODE.isDelayIndepStable_iff`,
  `ODE.IsDelayDepStable`, `ODE.isDelayDepStable_def`, `ODE.isDelayDepStable_iff`,
  `ODE.isDelayAsympStable_zero_iff`, `ODE.isDelayAsympStable_zero_eval_zero_ne_zero`.
* `ODE.norm_le_of_delayCharQuasipoly_eq_zero_of_re_nonneg`,
  `ODE.differentiable_delayCharQuasipoly`, `ODE.contDiff_uncurry_delayCharQuasipoly`,
  `ODE.forall_re_neg_of_homotopy_no_imag_roots`,
  `ODE.isDelayIndepStable_of_forall_imag_ne_zero`.
* `ODE.exists_root_re_pos_of_transverse_crossing`,
  `ODE.exists_delay_root_re_pos_of_transverse_crossing`,
  `ODE.isDelayDepStable_of_transverse_crossing`.
* `ODE.isDelayIndepStable_scalar_witness`, `ODE.isDelayDepStable_scalar_witness`,
  `ODE.not_isDelayIndepStable_scalar_unstable_witness`.

## References

* Benjamín A. Itzá-Ortiz, Raúl Villafuerte-Segura, Eduardo Alvarado-Santos, *Delay-dependent and
  delay-independent stability of Cournot duopoly model with tax evasion and time-delay*,
  arXiv:2103.02719 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Filter Matrix Metric Polynomial Set Topology

namespace ODE

section DelayField

variable {ι : Type*} [Fintype ι]

/-- The **retarded LTI vector field** $\varphi \mapsto A \varphi(0) + B \varphi(-\tau)$ on
history paths $\varphi \colon \mathbb{R} \to (\iota \to \mathbb{R})$. -/
def ltiDelayField (A B : Matrix ι ι ℝ) (τ : ℝ) (φ : ℝ → (ι → ℝ)) : ι → ℝ :=
  A *ᵥ φ 0 + B *ᵥ φ (-τ)

/-- Definitional unfolding of `ODE.ltiDelayField`. -/
lemma ltiDelayField_def (A B : Matrix ι ι ℝ) (τ : ℝ) (φ : ℝ → (ι → ℝ)) :
    ltiDelayField A B τ φ = A *ᵥ φ 0 + B *ᵥ φ (-τ) := rfl

/-- Pointwise evaluation of `ODE.ltiDelayField`. -/
@[simp, grind =]
lemma ltiDelayField_apply (A B : Matrix ι ι ℝ) (τ : ℝ) (φ : ℝ → (ι → ℝ)) :
    ltiDelayField A B τ φ = A *ᵥ φ 0 + B *ᵥ φ (-τ) := rfl

private lemma norm_mulVec_le_sum_abs (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    ‖M *ᵥ v‖ ≤ (∑ i : ι, ∑ j : ι, |M i j|) * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (norm_nonneg v))).2 fun i ↦ ?_
  rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∑ j : ι, |M i j * v j| ≤ (∑ j : ι, |M i j|) * ‖v‖ := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [abs_mul, ← Real.norm_eq_abs (v j)]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (abs_nonneg _)
  exact hterm.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun k ↦ ∑ j : ι, |M k j|)
      (fun k _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (M k j))
      (Finset.mem_univ i)) (norm_nonneg v))

/-- For any $\tau \ge 0$, the retarded LTI vector field `ODE.ltiDelayField A B τ` is
history-Lipschitz on $C([-\tau, 0], \iota \to \mathbb{R})$ with constant
$\sum_{i, j} (|A_{ij}| + |B_{ij}|)$. -/
theorem isRetardedLipschitz_ltiDelayField (A B : Matrix ι ι ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    IsRetardedLipschitz (ltiDelayField A B τ) τ (∑ i : ι, ∑ j : ι, (|A i j| + |B i j|)) := by
  refine ⟨Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity,
    fun φ₁ φ₂ hφ₁ hφ₂ ↦ ?_⟩
  have hdiff : ltiDelayField A B τ φ₁ - ltiDelayField A B τ φ₂ =
      A *ᵥ (φ₁ - φ₂) 0 + B *ᵥ (φ₁ - φ₂) (-τ) := by
    ext i
    simp only [ltiDelayField_apply, Pi.sub_apply, Matrix.mulVec, dotProduct, Pi.add_apply]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hdiff]
  have h0 : ‖(φ₁ - φ₂) 0‖ ≤ historySupNorm τ (φ₁ - φ₂) :=
    norm_apply_le_historySupNorm (hφ₁.sub hφ₂) ⟨neg_nonpos.mpr hτ, le_rfl⟩
  have hm : ‖(φ₁ - φ₂) (-τ)‖ ≤ historySupNorm τ (φ₁ - φ₂) :=
    norm_apply_le_historySupNorm (hφ₁.sub hφ₂) ⟨le_rfl, neg_nonpos.mpr hτ⟩
  have hA := (norm_mulVec_le_sum_abs A ((φ₁ - φ₂) 0)).trans
    (mul_le_mul_of_nonneg_left h0 (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      abs_nonneg _))
  have hB := (norm_mulVec_le_sum_abs B ((φ₁ - φ₂) (-τ))).trans
    (mul_le_mul_of_nonneg_left hm (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      abs_nonneg _))
  have hsum : (∑ i : ι, ∑ j : ι, |A i j|) + ∑ i : ι, ∑ j : ι, |B i j| =
      ∑ i : ι, ∑ j : ι, (|A i j| + |B i j|) := by
    simp only [← Finset.sum_add_distrib]
  refine (norm_add_le _ _).trans ((add_le_add hA hB).trans_eq ?_)
  rw [← add_mul, hsum]

/-- Every continuous initial history on $[-\tau, 0]$ ($\tau \ge 0$) admits a global retarded
solution to the LTI delay equation $x'(t) = A x(t) + B x(t - \tau)$. -/
theorem exists_isGlobalRetardedSol_ltiDelayField (A B : Matrix ι ι ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    {φ : ℝ → (ι → ℝ)} (hφ : ContinuousOn φ (Icc (-τ) 0)) :
    ∃ x : ℝ → (ι → ℝ), IsGlobalRetardedSol τ (ltiDelayField A B τ) φ x :=
  exists_isGlobalRetardedSol_of_isRetardedLipschitz hτ (isRetardedLipschitz_ltiDelayField A B hτ) hφ

end DelayField

section Quasipolynomial

variable {ι : Type*} [DecidableEq ι]

/-- The **characteristic delay matrix** $A + e^{-\lambda \tau} B - \lambda I$ over $\mathbb{C}$.
-/
noncomputable def delayCharMatrix (A B : Matrix ι ι ℝ) (τ : ℝ) (z : ℂ) : Matrix ι ι ℂ :=
  A.map (algebraMap ℝ ℂ) + Complex.exp (-z * (τ : ℂ)) • B.map (algebraMap ℝ ℂ) -
    z • (1 : Matrix ι ι ℂ)

/-- Definitional unfolding of `ODE.delayCharMatrix`. -/
lemma delayCharMatrix_def (A B : Matrix ι ι ℝ) (τ : ℝ) (z : ℂ) :
    delayCharMatrix A B τ z =
      A.map (algebraMap ℝ ℂ) + Complex.exp (-z * (τ : ℂ)) • B.map (algebraMap ℝ ℂ) -
        z • (1 : Matrix ι ι ℂ) := rfl

variable [Fintype ι]

/-- The **characteristic quasi-polynomial** $\det(A + e^{-\lambda \tau} B - \lambda I)$. -/
noncomputable def delayCharQuasipoly (A B : Matrix ι ι ℝ) (τ : ℝ) (z : ℂ) : ℂ :=
  (delayCharMatrix A B τ z).det

/-- Definitional unfolding of `ODE.delayCharQuasipoly`. -/
lemma delayCharQuasipoly_def (A B : Matrix ι ι ℝ) (τ : ℝ) (z : ℂ) :
    delayCharQuasipoly A B τ z = (delayCharMatrix A B τ z).det := rfl

/-- At delay $\tau = 0$, the characteristic quasi-polynomial reduces up to $(-1)^{|\iota|}$ to the
characteristic polynomial of $A + B$. -/
@[simp, grind =]
theorem delayCharQuasipoly_zero_delay (A B : Matrix ι ι ℝ) (z : ℂ) :
    delayCharQuasipoly A B 0 z = (-1 : ℂ) ^ Fintype.card ι * aeval z (A + B).charpoly := by
  have hm : delayCharMatrix A B 0 z =
      -((z • (1 : Matrix ι ι ℂ)) - (A + B).map (algebraMap ℝ ℂ)) := by
    ext i j
    simp only [delayCharMatrix_def, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul,
      Matrix.neg_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply, map_add,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    ring
  rw [delayCharQuasipoly_def, hm, Matrix.det_neg]
  congr 1
  have hmap : ((A + B).map (algebraMap ℝ ℂ)).charpoly.eval z = aeval z (A + B).charpoly := by
    rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
  rw [← hmap, Matrix.eval_charpoly]
  congr 1
  ext i j
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero]

/-- Nullspace characterization: `delayCharQuasipoly A B τ z = 0` iff $z$ is an eigenvalue of
$A + e^{-z\tau} B$. -/
theorem delayCharQuasipoly_eq_zero_iff_exists_mulVec (A B : Matrix ι ι ℝ) (τ : ℝ) (z : ℂ) :
    delayCharQuasipoly A B τ z = 0 ↔
      ∃ v : ι → ℂ, v ≠ 0 ∧
        (A.map (algebraMap ℝ ℂ) + Complex.exp (-z * (τ : ℂ)) • B.map (algebraMap ℝ ℂ)) *ᵥ v =
          z • v := by
  rw [delayCharQuasipoly_def, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  simp only [delayCharMatrix_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    sub_eq_zero]

/-- Complex conjugation symmetry of `ODE.delayCharQuasipoly`. -/
theorem delayCharQuasipoly_conj (A B : Matrix ι ι ℝ) (τ : ℝ) (z : ℂ) :
    delayCharQuasipoly A B τ (starRingEnd ℂ z) = starRingEnd ℂ (delayCharQuasipoly A B τ z) := by
  have hm : delayCharMatrix A B τ (starRingEnd ℂ z) =
      (delayCharMatrix A B τ z).map (starRingEnd ℂ) := by
    ext i j
    simp only [delayCharMatrix_def, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.map_apply, Matrix.one_apply, map_sub, map_add, map_mul, Complex.conj_ofReal,
      ← Complex.exp_conj, smul_eq_mul]
    by_cases hij : i = j <;> simp [hij]
  rw [delayCharQuasipoly_def, delayCharQuasipoly_def, hm]
  exact (RingHom.map_det (starRingEnd ℂ) (delayCharMatrix A B τ z)).symm

/-- Exponential mode characterization: $t \mapsto e^{z t} v$ satisfies the retarded LTI equation
$x'(t) = A x(t) + B x(t - \tau)$ everywhere on $\mathbb{R}$ iff
`delayCharMatrix A B τ z *ᵥ v = 0`. -/
theorem hasDerivAt_exp_smul_of_delayCharMatrix_mulVec (A B : Matrix ι ι ℝ) (τ : ℝ) (z : ℂ)
    (v : ι → ℂ) :
    delayCharMatrix A B τ z *ᵥ v = 0 ↔
      ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.exp (z * (s : ℂ)) • v)
        ((A.map (algebraMap ℝ ℂ)) *ᵥ (Complex.exp (z * (t : ℂ)) • v) +
          (B.map (algebraMap ℝ ℂ)) *ᵥ (Complex.exp (z * ((t - τ : ℝ) : ℂ)) • v)) t := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.exp (z * (s : ℂ)) • v)
      ((z * Complex.exp (z * (t : ℂ))) • v) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ z * (s : ℂ)) z t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul z)
    have h2 : HasDerivAt (fun s : ℝ ↦ Complex.exp (z * (s : ℂ)))
        (Complex.exp (z * (t : ℂ)) * z) t :=
      (Complex.hasDerivAt_exp (z * (t : ℂ))).comp t h1
    simpa only [mul_comm] using h2.smul_const v
  have hrhs : ∀ t : ℝ,
      (A.map (algebraMap ℝ ℂ)) *ᵥ (Complex.exp (z * (t : ℂ)) • v) +
          (B.map (algebraMap ℝ ℂ)) *ᵥ (Complex.exp (z * ((t - τ : ℝ) : ℂ)) • v) -
        (z * Complex.exp (z * (t : ℂ))) • v =
      Complex.exp (z * (t : ℂ)) • (delayCharMatrix A B τ z *ᵥ v) := fun t ↦ by
    have hexp : Complex.exp (z * ((t - τ : ℝ) : ℂ)) =
        Complex.exp (z * (t : ℂ)) * Complex.exp (-z * (τ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_smul,
      delayCharMatrix_def, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, hexp]
    ring
  constructor
  · intro hv t
    have heq : (z * Complex.exp (z * (t : ℂ))) • v =
        (A.map (algebraMap ℝ ℂ)) *ᵥ (Complex.exp (z * (t : ℂ)) • v) +
          (B.map (algebraMap ℝ ℂ)) *ᵥ (Complex.exp (z * ((t - τ : ℝ) : ℂ)) • v) := by
      have h0 := hrhs t
      rw [hv, smul_zero, sub_eq_zero] at h0
      exact h0.symm
    exact heq ▸ hderiv t
  · intro h
    have heq := (h 0).unique (hderiv 0)
    have h0 := hrhs 0
    rw [heq, sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul] at h0
    exact h0.symm

end Quasipolynomial

section StabilityPredicates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An LTI retarded system $x'(t) = A x(t) + B x(t - \tau)$ is **asymptotically stable at
delay $\tau$** if every complex root of its characteristic quasi-polynomial has strictly negative
real part. -/
def IsDelayAsympStable (A B : Matrix ι ι ℝ) (τ : ℝ) : Prop :=
  ∀ z : ℂ, delayCharQuasipoly A B τ z = 0 → z.re < 0

/-- Definitional unfolding of `ODE.IsDelayAsympStable`. -/
lemma isDelayAsympStable_def (A B : Matrix ι ι ℝ) (τ : ℝ) :
    IsDelayAsympStable A B τ = (∀ z : ℂ, delayCharQuasipoly A B τ z = 0 → z.re < 0) := rfl

/-- Equational characterization of `ODE.IsDelayAsympStable`. -/
@[simp, grind =]
lemma isDelayAsympStable_iff (A B : Matrix ι ι ℝ) (τ : ℝ) :
    IsDelayAsympStable A B τ ↔ ∀ z : ℂ, delayCharQuasipoly A B τ z = 0 → z.re < 0 := Iff.rfl

/-- An LTI retarded system is **delay-independent stable** if it is asymptotically stable at every
nonnegative delay $\tau \ge 0$. -/
def IsDelayIndepStable (A B : Matrix ι ι ℝ) : Prop :=
  ∀ τ : ℝ, 0 ≤ τ → IsDelayAsympStable A B τ

/-- Definitional unfolding of `ODE.IsDelayIndepStable`. -/
lemma isDelayIndepStable_def (A B : Matrix ι ι ℝ) :
    IsDelayIndepStable A B = (∀ τ : ℝ, 0 ≤ τ → IsDelayAsympStable A B τ) := rfl

/-- Equational characterization of `ODE.IsDelayIndepStable`. -/
@[simp, grind =]
lemma isDelayIndepStable_iff (A B : Matrix ι ι ℝ) :
    IsDelayIndepStable A B ↔ ∀ τ : ℝ, 0 ≤ τ → IsDelayAsympStable A B τ := Iff.rfl

/-- An LTI retarded system is **delay-dependent stable** if it is asymptotically stable at zero
delay $\tau = 0$ yet loses asymptotic stability at some strictly positive delay $\tau > 0$. -/
def IsDelayDepStable (A B : Matrix ι ι ℝ) : Prop :=
  IsDelayAsympStable A B 0 ∧ ∃ τ : ℝ, 0 < τ ∧ ¬ IsDelayAsympStable A B τ

/-- Definitional unfolding of `ODE.IsDelayDepStable`. -/
lemma isDelayDepStable_def (A B : Matrix ι ι ℝ) :
    IsDelayDepStable A B =
      (IsDelayAsympStable A B 0 ∧ ∃ τ : ℝ, 0 < τ ∧ ¬ IsDelayAsympStable A B τ) := rfl

/-- Equational characterization of `ODE.IsDelayDepStable`. -/
@[simp, grind =]
lemma isDelayDepStable_iff (A B : Matrix ι ι ℝ) :
    IsDelayDepStable A B ↔
      IsDelayAsympStable A B 0 ∧ ∃ τ : ℝ, 0 < τ ∧ ¬ IsDelayAsympStable A B τ := Iff.rfl

/-- Zero-delay asymptotic stability is equivalent to Hurwitz stability of $A + B$. -/
theorem isDelayAsympStable_zero_iff (A B : Matrix ι ι ℝ) :
    IsDelayAsympStable A B 0 ↔ (A + B).IsHurwitzStable := by
  simp only [isDelayAsympStable_iff, delayCharQuasipoly_zero_delay, mul_eq_zero, pow_eq_zero_iff',
    neg_eq_zero, one_ne_zero, ne_eq, false_and, false_or, isHurwitzStable_iff]

/-- Under zero-delay stability, $\lambda = 0$ is never a root of `delayCharQuasipoly A B τ` for
any $\tau \in \mathbb{R}$. -/
theorem isDelayAsympStable_zero_eval_zero_ne_zero {A B : Matrix ι ι ℝ}
    (h0 : IsDelayAsympStable A B 0) (τ : ℝ) : delayCharQuasipoly A B τ 0 ≠ 0 := by
  have heq : delayCharQuasipoly A B τ 0 = delayCharQuasipoly A B 0 0 := by
    simp only [delayCharQuasipoly_def, delayCharMatrix_def, neg_zero, zero_mul, Complex.exp_zero,
      Complex.ofReal_zero, mul_zero]
  rw [heq]
  intro hz
  exact absurd (h0 0 hz) (by simp)

end StabilityPredicates

section DPartition

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Gershgorin closed right-half-plane root bound**: for $\tau \ge 0$, every root $z$ of
`delayCharQuasipoly A B τ` with $\mathrm{Re}(z) \ge 0$ satisfies
$\|z\| \le \sum_{i,j} (|A_{ij}| + |B_{ij}|)$. -/
theorem norm_le_of_delayCharQuasipoly_eq_zero_of_re_nonneg {A B : Matrix ι ι ℝ} {τ : ℝ} {z : ℂ}
    (hτ : 0 ≤ τ) (hzre : 0 ≤ z.re) (hz : delayCharQuasipoly A B τ z = 0) :
    ‖z‖ ≤ ∑ i : ι, ∑ j : ι, (|A i j| + |B i j|) := by
  obtain ⟨v, hv, hmv⟩ := (delayCharQuasipoly_eq_zero_iff_exists_mulVec A B τ z).mp hz
  let M : Matrix ι ι ℂ :=
    A.map (algebraMap ℝ ℂ) + Complex.exp (-z * (τ : ℂ)) • B.map (algebraMap ℝ ℂ)
  obtain ⟨i, hi⟩ := Matrix.exists_mem_gershgorinRowDisk_of_mulVec_eq_smul hmv hv
  rw [Matrix.mem_gershgorinRowDisk_iff, Matrix.offDiagRowSum_def] at hi
  have hexp : ‖Complex.exp (-z * (τ : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_exp]
    have hre : (-z * (τ : ℂ)).re = -(z.re * τ) := by simp
    rw [hre, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg hzre hτ)
  have hentry : ∀ k j : ι, ‖M k j‖ ≤ |A k j| + |B k j| := fun k j ↦ by
    dsimp only [M]
    simp only [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.coe_algebraMap]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Complex.norm_real, Real.norm_eq_abs]
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) hexp
  have hz_le : ‖z‖ ≤ ‖M i i‖ + ∑ j ∈ Finset.univ.erase i, ‖M i j‖ := by
    have htri : ‖z‖ ≤ ‖z - M i i‖ + ‖M i i‖ := by
      simpa using norm_add_le (z - M i i) (M i i)
    linarith
  have hrow_eq : ‖M i i‖ + ∑ j ∈ Finset.univ.erase i, ‖M i j‖ = ∑ j : ι, ‖M i j‖ := by
    rw [add_comm, Finset.sum_erase_eq_sub (Finset.mem_univ i), sub_add_cancel]
  rw [hrow_eq] at hz_le
  refine hz_le.trans ((Finset.sum_le_sum fun j _ ↦ hentry i j).trans ?_)
  exact Finset.single_le_sum (f := fun k ↦ ∑ j : ι, (|A k j| + |B k j|))
    (fun k _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity) (Finset.mem_univ i)

/-- For fixed delay $\tau$, `delayCharQuasipoly A B τ` is an entire holomorphic function on
$\mathbb{C}$. -/
theorem differentiable_delayCharQuasipoly (A B : Matrix ι ι ℝ) (τ : ℝ) :
    Differentiable ℂ (delayCharQuasipoly A B τ) := by
  have hentry : ∀ i j : ι, Differentiable ℂ (fun z : ℂ ↦ delayCharMatrix A B τ z i j) := by
    intro i j
    have hfn : (fun z : ℂ ↦ delayCharMatrix A B τ z i j) = fun z : ℂ ↦
        (A i j : ℂ) + Complex.exp (-z * (τ : ℂ)) * (B i j : ℂ) -
          (if i = j then z else 0) := by
      ext z
      simp only [delayCharMatrix_def, Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Complex.coe_algebraMap, mul_ite,
        mul_one, mul_zero]
    rw [hfn]
    refine ((differentiable_const _).add
      (((differentiable_id.neg.mul_const _).cexp).mul_const _)).sub ?_
    split_ifs
    · exact differentiable_id
    · exact differentiable_const _
  have hfn : delayCharQuasipoly A B τ = fun z ↦
      ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ) • ∏ i : ι, delayCharMatrix A B τ z (σ i) i := by
    ext z
    simp only [delayCharQuasipoly_def, Matrix.det_apply]
  rw [hfn]
  refine Differentiable.fun_sum fun σ _ ↦ ?_
  refine Differentiable.const_smul ?_ _
  have hprod : ∀ s : Finset ι,
      Differentiable ℂ (fun z : ℂ ↦ ∏ i ∈ s, delayCharMatrix A B τ z (σ i) i) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact differentiable_const 1
    | @insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (hentry (σ a) a).mul ih
  exact hprod Finset.univ

/-- As a function of $(\tau, z) \in \mathbb{R} \times \mathbb{C}$, `delayCharQuasipoly A B` is
$C^\infty$ smooth over $\mathbb{R}$. -/
theorem contDiff_uncurry_delayCharQuasipoly (A B : Matrix ι ι ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℂ ↦ delayCharQuasipoly A B p.1 p.2) := by
  have hentry : ∀ i j : ι,
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℂ ↦ delayCharMatrix A B p.1 p.2 i j) := by
    intro i j
    have hfn : (fun p : ℝ × ℂ ↦ delayCharMatrix A B p.1 p.2 i j) = fun p : ℝ × ℂ ↦
        (A i j : ℂ) + Complex.exp (-p.2 * (p.1 : ℂ)) * (B i j : ℂ) -
          (if i = j then p.2 else 0) := by
      ext p
      simp only [delayCharMatrix_def, Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Complex.coe_algebraMap, mul_ite,
        mul_one, mul_zero]
    rw [hfn]
    have hexp : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : ℝ × ℂ ↦ Complex.exp (-p.2 * (p.1 : ℂ))) :=
      Complex.contDiff_exp.comp
        (contDiff_snd.neg.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst))
    refine (contDiff_const.add (hexp.mul contDiff_const)).sub ?_
    split_ifs
    · exact contDiff_snd
    · exact contDiff_const
  simp only [delayCharQuasipoly_def, Matrix.det_apply]
  refine ContDiff.sum fun σ _ ↦ ?_
  have hprod : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℂ ↦ ∏ i : ι, delayCharMatrix A B p.1 p.2 (σ i) i) :=
    contDiff_prod fun i _ ↦ hentry (σ i) i
  have hfn : (fun p : ℝ × ℂ ↦ (Equiv.Perm.sign σ) •
      ∏ i : ι, delayCharMatrix A B p.1 p.2 (σ i) i) = fun p : ℝ × ℂ ↦
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : ι, delayCharMatrix A B p.1 p.2 (σ i) i := by
    ext p; simp [Units.smul_def, zsmul_eq_mul]
  rw [hfn]
  exact contDiff_const.mul hprod

private lemma tendstoLocallyUniformlyOn_of_continuous_uncurry {q : ℝ → ℂ → ℂ}
    (hq_cont : Continuous (Function.uncurry q)) {τs : ℕ → ℝ} {τ₀ : ℝ}
    (hτs : Tendsto τs atTop (𝓝 τ₀)) (Ω : Set ℂ) :
    TendstoLocallyUniformlyOn (fun n z ↦ q (τs n) z) (q τ₀) atTop Ω := by
  rw [tendstoLocallyUniformlyOn_iff_filter]
  intro z _
  rw [Metric.tendstoUniformlyOnFilter_iff]
  intro ε hε
  have hc : ContinuousAt (Function.uncurry q) (τ₀, z) := hq_cont.continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hc (ε / 2) (half_pos hε)
  have h1 : ∀ᶠ n in atTop, dist (τs n) τ₀ < δ :=
    hτs (Metric.ball_mem_nhds τ₀ hδ)
  have h2 : ∀ᶠ w in 𝓝[Ω] z, dist w z < δ :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds z hδ)
  refine Filter.eventually_prod_iff.mpr ⟨_, h1, _, h2, @fun a hn b hw ↦ ?_⟩
  have hdist1 : dist (τs a, b) (τ₀, z) < δ := by
    rw [Prod.dist_eq]
    exact max_lt hn hw
  have hdist2 : dist (τ₀, b) (τ₀, z) < δ := by
    rw [Prod.dist_eq, dist_self]
    exact max_lt hδ hw
  have hb1 : dist (q (τs a) b) (q τ₀ z) < ε / 2 := hball hdist1
  have hb2 : dist (q τ₀ b) (q τ₀ z) < ε / 2 := hball hdist2
  calc
    dist (q τ₀ b) (q (τs a) b)
        ≤ dist (q τ₀ b) (q τ₀ z) + dist (q τ₀ z) (q (τs a) b) := dist_triangle _ _ _
    _ = dist (q τ₀ b) (q τ₀ z) + dist (q (τs a) b) (q τ₀ z) := by rw [dist_comm (q τ₀ z)]
    _ < ε / 2 + ε / 2 := add_lt_add hb2 hb1
    _ = ε := add_halves ε

/-- **General holomorphic homotopy $D$-partition theorem**: let
$q \colon \mathbb{R} \to \mathbb{C} \to \mathbb{C}$ be continuous in $(\tau, z)$, holomorphic in
$z$ on $\{z : \mathrm{Re}(z) > 0\}$ for each $\tau \ge 0$, not identically zero on
$\{z : \mathrm{Re}(z) > 0\}$ for each $\tau \ge 0$, and satisfy a uniform compactness bound
$\|z\| \le R$ on closed right-half-plane roots for $\tau \ge 0$. If $q(0, \cdot)$ has all roots in
$\{z : \mathrm{Re}(z) < 0\}$ and $q(\tau, i\omega) \ne 0$ for all $\tau \ge 0$ and
$\omega \in \mathbb{R}$, then $q(\tau, \cdot)$ has all roots in $\{z : \mathrm{Re}(z) < 0\}$ for
every $\tau \ge 0$. -/
theorem forall_re_neg_of_homotopy_no_imag_roots {q : ℝ → ℂ → ℂ} {R : ℝ}
    (hq_cont : Continuous (Function.uncurry q))
    (hq_diff : ∀ τ : ℝ, 0 ≤ τ → DifferentiableOn ℂ (q τ) {z : ℂ | 0 < z.re})
    (hq_nc : ∀ τ : ℝ, 0 ≤ τ → ¬ ∀ z ∈ {z : ℂ | 0 < z.re}, q τ z = 0)
    (hq_bdd : ∀ τ : ℝ, 0 ≤ τ → ∀ z : ℂ, 0 ≤ z.re → q τ z = 0 → ‖z‖ ≤ R)
    (h0 : ∀ z : ℂ, q 0 z = 0 → z.re < 0)
    (himag : ∀ τ : ℝ, 0 ≤ τ → ∀ ω : ℝ, q τ (Complex.I * (ω : ℂ)) ≠ 0) :
    ∀ τ : ℝ, 0 ≤ τ → ∀ z : ℂ, q τ z = 0 → z.re < 0 := by
  intro τ₁ hτ₁ z₁ hz₁
  by_contra hge
  push Not at hge
  let S : Set ℝ := {τ ∈ Icc 0 τ₁ | ∃ z : ℂ, 0 ≤ z.re ∧ q τ z = 0}
  have hS_ne : S.Nonempty := ⟨τ₁, ⟨hτ₁, le_rfl⟩, z₁, hge, hz₁⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hτ ↦ hτ.1.1⟩
  let τs : ℝ := sInf S
  have hτs_nonneg : 0 ≤ τs := le_csInf hS_ne fun _ hτ ↦ hτ.1.1
  have hτs_le : τs ≤ τ₁ := csInf_le hS_bdd ⟨⟨hτ₁, le_rfl⟩, z₁, hge, hz₁⟩
  obtain ⟨u, _, hu_tend, hu_mem⟩ := exists_seq_tendsto_sInf hS_ne hS_bdd
  have hK : IsCompact {z : ℂ | 0 ≤ z.re ∧ ‖z‖ ≤ R} := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) R) ?_ ?_
    · exact (isClosed_le continuous_const Complex.continuous_re).inter
        (isClosed_le continuous_norm continuous_const)
    · intro z hz
      simpa only [Metric.mem_closedBall, dist_zero_right] using hz.2
  choose zs hzs_re hzs_eq using fun n ↦ (hu_mem n).2
  have hzs_K : ∀ n, zs n ∈ {z : ℂ | 0 ≤ z.re ∧ ‖z‖ ≤ R} := fun n ↦
    ⟨hzs_re n, hq_bdd (u n) (hu_mem n).1.1 (zs n) (hzs_re n) (hzs_eq n)⟩
  obtain ⟨z₀, hz₀_K, φ, hφ_mono, hφ_tend⟩ := hK.isSeqCompact hzs_K
  have hz₀_eq : q τs z₀ = 0 := by
    have hpair : Tendsto (fun k ↦ (u (φ k), zs (φ k))) atTop (𝓝 (τs, z₀)) := by
      rw [nhds_prod_eq]
      exact (hu_tend.comp hφ_mono.tendsto_atTop).prodMk hφ_tend
    have hcomp : Tendsto (fun k ↦ q (u (φ k)) (zs (φ k))) atTop (𝓝 (q τs z₀)) := by
      simpa only [Function.comp_def, Function.uncurry_apply_pair] using
        hq_cont.continuousAt.tendsto.comp hpair
    exact tendsto_nhds_unique hcomp (tendsto_const_nhds.congr fun k ↦ (hzs_eq (φ k)).symm)
  have hτs_pos : 0 < τs := by
    refine lt_of_le_of_ne hτs_nonneg fun h0eq ↦ ?_
    have hz₀_lt := h0 z₀ (h0eq ▸ hz₀_eq)
    linarith [hz₀_K.1]
  have hz₀_re_pos : 0 < z₀.re := by
    refine lt_of_le_of_ne hz₀_K.1 fun hre0 ↦ ?_
    have hzim : z₀ = Complex.I * (z₀.im : ℂ) := by
      apply Complex.ext <;> simp [hre0.symm]
    exact himag τs hτs_nonneg z₀.im (hzim ▸ hz₀_eq)
  let Ω : Set ℂ := {z : ℂ | 0 < z.re}
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_re
  have hΩ_conv : Convex ℝ Ω := by
    intro x hx y hy a b ha hb hab
    have hx_re : 0 < x.re := hx
    have hy_re : 0 < y.re := hy
    change 0 < (a • x + b • y).re
    rw [Complex.add_re, Complex.real_smul, Complex.real_smul, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1, zero_mul, zero_add, one_mul]
      exact hy_re
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx_re) (mul_nonneg hb hy_re.le)
  have hΩ_conn : IsPreconnected Ω := hΩ_conv.isPreconnected
  let τseq : ℕ → ℝ := fun k ↦ τs - τs / ((k : ℝ) + 2)
  have hτseq_tend : Tendsto τseq atTop (𝓝 τs) := by
    have hdiv : Tendsto (fun k : ℕ ↦ τs / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [sub_zero] using tendsto_const_nhds.sub hdiv
  have hτseq_mem : ∀ k : ℕ, τseq k ∈ Ico 0 τs := fun k ↦ by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith
    refine ⟨?_, ?_⟩
    · dsimp only [τseq]
      have hle : τs / ((k : ℝ) + 2) ≤ τs / 2 :=
        div_le_div_of_nonneg_left hτs_pos.le (by norm_num) hk2
      linarith
    · dsimp only [τseq]
      linarith [div_pos hτs_pos (by linarith : (0 : ℝ) < (k : ℝ) + 2)]
  have hF : ∀ᶠ k in atTop, DifferentiableOn ℂ (q (τseq k)) Ω :=
    Eventually.of_forall fun k ↦ hq_diff (τseq k) (hτseq_mem k).1
  have hconv : TendstoLocallyUniformlyOn (fun k z ↦ q (τseq k) z) (q τs) atTop Ω :=
    tendstoLocallyUniformlyOn_of_continuous_uncurry hq_cont hτseq_tend Ω
  have hev := TauCeti.hurwitz_eventually_exists_eq_zero hΩ_open hΩ_conn hF hconv
    hz₀_re_pos hz₀_eq (hq_nc τs hτs_nonneg) zero_lt_one
  obtain ⟨k, ⟨z, ⟨hz_re, _⟩, hz_eq⟩⟩ := hev.exists
  have hk_S : τseq k ∈ S :=
    ⟨⟨(hτseq_mem k).1, (hτseq_mem k).2.le.trans hτs_le⟩, z, hz_re.le, hz_eq⟩
  exact absurd (csInf_le hS_bdd hk_S) (not_le.mpr (hτseq_mem k).2)

/-- **D-partition delay-independent stability criterion**: if $A + B$ is Hurwitz stable and the
characteristic quasi-polynomial has no purely imaginary roots $i \omega$ ($\omega \in \mathbb{R}$)
for any $\tau \ge 0$, then the retarded system $(A, B)$ is delay-independent stable. -/
theorem isDelayIndepStable_of_forall_imag_ne_zero {A B : Matrix ι ι ℝ}
    (h0 : (A + B).IsHurwitzStable)
    (himag : ∀ ω : ℝ, ∀ τ : ℝ, 0 ≤ τ → delayCharQuasipoly A B τ (Complex.I * (ω : ℂ)) ≠ 0) :
    IsDelayIndepStable A B := by
  let R : ℝ := ∑ i : ι, ∑ j : ι, (|A i j| + |B i j|)
  have hR_nonneg : 0 ≤ R :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have hnc : ∀ τ : ℝ, 0 ≤ τ → ¬ ∀ z ∈ {z : ℂ | 0 < z.re}, delayCharQuasipoly A B τ z = 0 := by
    intro τ hτ hall
    have hzero := hall ((R + 1 : ℝ) : ℂ) (by simp only [mem_ofPred_eq, Complex.ofReal_re]; linarith)
    have hle := norm_le_of_delayCharQuasipoly_eq_zero_of_re_nonneg hτ
      (by simp only [Complex.ofReal_re]; linarith) hzero
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at hle
    linarith
  intro τ hτ z hz
  exact forall_re_neg_of_homotopy_no_imag_roots (q := delayCharQuasipoly A B) (R := R)
    (contDiff_uncurry_delayCharQuasipoly A B).continuous
    (fun s _ ↦ (differentiable_delayCharQuasipoly A B s).differentiableOn)
    hnc (fun s hs w hwre hw ↦ norm_le_of_delayCharQuasipoly_eq_zero_of_re_nonneg hs hwre hw)
    ((isDelayAsympStable_zero_iff A B).mpr h0) (fun s hs ω ↦ himag ω s hs) τ hτ z hz

end DPartition

section TransverseCrossing

/-- **Transverse imaginary crossing via the implicit function theorem**: if $q(\tau, z)$ is
$C^1$ near $(\tau_0, i \omega_0)$, complex-differentiable in $z$ at $i\omega_0$ with
$\partial_z q(\tau_0, i\omega_0) = d_z \ne 0$, has $\tau$-derivative $d_\tau$ at $\tau_0$,
vanishes at $(\tau_0, i\omega_0)$, and satisfies $\mathrm{Re}(-(d_\tau / d_z)) > 0$, then for every
$\delta > 0$ there exist $\tau \in (\tau_0, \tau_0 + \delta)$ and $z \in \mathbb{C}$ with
$\mathrm{Re}(z) > 0$ and $q(\tau, z) = 0$. -/
theorem exists_root_re_pos_of_transverse_crossing {q : ℝ → ℂ → ℂ} {τ₀ ω₀ : ℝ} {dτ dz : ℂ}
    (hq_cd : ContDiffAt ℝ 1 (Function.uncurry q) (τ₀, Complex.I * (ω₀ : ℂ)))
    (hq_z : HasDerivAt (q τ₀) dz (Complex.I * (ω₀ : ℂ)))
    (hq_τ : HasDerivAt (fun τ ↦ q τ (Complex.I * (ω₀ : ℂ))) dτ τ₀)
    (hq_zero : q τ₀ (Complex.I * (ω₀ : ℂ)) = 0)
    (hdz_ne : dz ≠ 0) (hcross : 0 < (-(dτ / dz)).re) :
    ∀ δ > 0, ∃ τ ∈ Set.Ioo τ₀ (τ₀ + δ), ∃ z : ℂ, 0 < z.re ∧ q τ z = 0 := by
  let z₀ : ℂ := Complex.I * (ω₀ : ℂ)
  let f : ℝ × ℂ → ℂ := Function.uncurry q
  let mulDz : ℂ →L[ℝ] ℂ :=
    { toLinearMap := LinearMap.mul ℝ ℂ dz
      cont := continuous_const.mul continuous_id }
  let invDz : ℂ →L[ℝ] ℂ :=
    { toLinearMap := LinearMap.mul ℝ ℂ dz⁻¹
      cont := continuous_const.mul continuous_id }
  let equivDz : ℂ ≃L[ℝ] ℂ :=
    ContinuousLinearEquiv.ofContinuousLinearMap mulDz invDz
      (by
        ext w
        change dz * (dz⁻¹ * w) = w
        rw [← mul_assoc, mul_inv_cancel₀ hdz_ne, one_mul])
      (by
        ext w
        change dz⁻¹ * (dz * w) = w
        rw [← mul_assoc, inv_mul_cancel₀ hdz_ne, one_mul])
  have hfd_inr : (equivDz : ℂ →L[ℝ] ℂ) = fderiv ℝ f (τ₀, z₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℂ := by
    have h_line : HasFDerivAt (q τ₀) mulDz z₀ := by
      have h1 : HasFDerivAt (q τ₀) (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) dz) z₀ :=
        hq_z.hasFDerivAt
      convert h1.restrictScalars ℝ using 1
      ext w
      change dz * w = w * dz
      ring
    have h_diff := (hq_cd.differentiableAt one_ne_zero).hasFDerivAt
    have h_comp : HasFDerivAt (fun z ↦ f (τ₀, z))
        (fderiv ℝ f (τ₀, z₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℂ) z₀ :=
      h_diff.comp z₀ (hasFDerivAt_prodMk_right τ₀ z₀)
    exact (h_comp.unique h_line).symm
  have hinv_inr : (fderiv ℝ f (τ₀, z₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℂ).IsInvertible :=
    ⟨equivDz, hfd_inr⟩
  let lam : ℝ → ℂ := hq_cd.implicitFunction one_ne_zero hinv_inr
  have hlam0 : lam τ₀ = z₀ := hq_cd.implicitFunction_apply_self one_ne_zero hinv_inr
  have hlam_ev : ∀ᶠ τ in 𝓝 τ₀, q τ (lam τ) = 0 := by
    simpa [f, z₀, hq_zero] using hq_cd.eventually_apply_implicitFunction one_ne_zero hinv_inr
  have hlam_cd : ContDiffAt ℝ 1 lam τ₀ := hq_cd.contDiffAt_implicitFunction one_ne_zero hinv_inr
  have hlam_diff : DifferentiableAt ℝ lam τ₀ := hlam_cd.differentiableAt one_ne_zero
  have hlam_deriv : HasDerivAt lam (-(dτ / dz)) τ₀ := by
    have hL : HasDerivAt lam (deriv lam τ₀) τ₀ := hlam_diff.hasDerivAt
    have h_diff := (hq_cd.differentiableAt one_ne_zero).hasFDerivAt
    have h_pair : HasDerivAt (fun τ ↦ (τ, lam τ)) (1, deriv lam τ₀) τ₀ :=
      (hasDerivAt_id τ₀).prodMk hL
    have h_diff' : HasFDerivAt f (fderiv ℝ f (τ₀, z₀)) (τ₀, lam τ₀) := hlam0.symm ▸ h_diff
    have h_comp : HasDerivAt (fun τ ↦ q τ (lam τ))
        (fderiv ℝ f (τ₀, z₀) (1, deriv lam τ₀)) τ₀ := by
      simpa only [Function.comp_def, f, Function.uncurry_apply_pair] using
        h_diff'.comp_hasDerivAt τ₀ h_pair
    have h_zero_deriv : HasDerivAt (fun τ ↦ q τ (lam τ)) 0 τ₀ :=
      (hasDerivAt_const τ₀ (0 : ℂ)).congr_of_eventuallyEq hlam_ev
    have h_sum_zero : fderiv ℝ f (τ₀, z₀) (1, deriv lam τ₀) = 0 :=
      h_comp.unique h_zero_deriv
    have h_inl : fderiv ℝ f (τ₀, z₀) (1, 0) = dτ := by
      have h_diff'' : HasFDerivAt f (fderiv ℝ f (τ₀, z₀)) (τ₀, z₀) := h_diff
      have h_left : HasDerivAt (fun τ ↦ f (τ, z₀))
          ((fderiv ℝ f (τ₀, z₀) ∘L ContinuousLinearMap.inl ℝ ℝ ℂ) (1 : ℝ)) τ₀ := by
        simpa only [Function.comp_def] using
          (h_diff''.comp τ₀ (hasFDerivAt_prodMk_left τ₀ z₀)).hasDerivAt
      exact h_left.unique hq_τ
    have h_inr_apply : fderiv ℝ f (τ₀, z₀) (0, deriv lam τ₀) = dz * deriv lam τ₀ := by
      change (fderiv ℝ f (τ₀, z₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℂ) (deriv lam τ₀) =
        mulDz (deriv lam τ₀)
      exact congrArg (fun T : ℂ →L[ℝ] ℂ ↦ T (deriv lam τ₀)) hfd_inr.symm
    have h_split : fderiv ℝ f (τ₀, z₀) (1, deriv lam τ₀) =
        fderiv ℝ f (τ₀, z₀) (1, 0) + fderiv ℝ f (τ₀, z₀) (0, deriv lam τ₀) := by
      rw [← map_add]
      congr 1
      ext <;> simp
    rw [h_split, h_inl, h_inr_apply] at h_sum_zero
    have h_eq : deriv lam τ₀ = -(dτ / dz) := by
      field_simp [hdz_ne]
      linear_combination h_sum_zero
    exact h_eq ▸ hL
  have hre_deriv : HasDerivAt (fun τ ↦ (lam τ).re) (-(dτ / dz)).re τ₀ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ₀ hlam_deriv
  have hre_pos : ∀ᶠ τ in 𝓝[>] τ₀, 0 < (lam τ).re := by
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hre_deriv).mono_left
      (nhdsWithin_mono τ₀ fun _ ht ↦ ne_of_gt (mem_Ioi.mp ht))
    have hmem : ∀ᶠ τ in 𝓝[>] τ₀, 0 < slope (fun τ ↦ (lam τ).re) τ₀ τ :=
      hslope.eventually (Ioi_mem_nhds hcross)
    filter_upwards [hmem, self_mem_nhdsWithin] with τ hτ_slope hτ_gt
    have hsub : 0 < τ - τ₀ := sub_pos.mpr (mem_Ioi.mp hτ_gt)
    have hre0 : (lam τ₀).re = 0 := by simp [hlam0, z₀]
    rw [slope_def_field, hre0, sub_zero, div_pos_iff_of_pos_right hsub] at hτ_slope
    exact hτ_slope
  intro δ hδ
  have h_Ioo : Set.Ioo τ₀ (τ₀ + δ) ∈ 𝓝[>] τ₀ := Ioo_mem_nhdsGT (by linarith)
  have h_all := hre_pos.and ((hlam_ev.filter_mono nhdsWithin_le_nhds).and h_Ioo)
  obtain ⟨τ, hτ_re, hτ_eq, hτ_Ioo⟩ := h_all.exists
  exact ⟨τ, hτ_Ioo, lam τ, hτ_re, hτ_eq⟩

/-- **Transverse crossing for retarded LTI systems**: if `delayCharQuasipoly A B τ₀ (I * ω₀) = 0`,
its $z$-derivative `dz` at `I * ω₀` is nonzero, and `(-(dτ / dz)).re > 0`, then roots enter the
open right half-plane for $\tau > \tau_0$ arbitrarily close to $\tau_0$, refuting delay-independent
stability. -/
theorem exists_delay_root_re_pos_of_transverse_crossing {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} {τ₀ ω₀ : ℝ} {dτ dz : ℂ}
    (hq_z : HasDerivAt (delayCharQuasipoly A B τ₀) dz (Complex.I * (ω₀ : ℂ)))
    (hq_τ : HasDerivAt (fun τ ↦ delayCharQuasipoly A B τ (Complex.I * (ω₀ : ℂ))) dτ τ₀)
    (hq_zero : delayCharQuasipoly A B τ₀ (Complex.I * (ω₀ : ℂ)) = 0)
    (hdz_ne : dz ≠ 0) (hcross : 0 < (-(dτ / dz)).re) :
    ∀ δ > 0, ∃ τ ∈ Set.Ioo τ₀ (τ₀ + δ), ∃ z : ℂ, 0 < z.re ∧ delayCharQuasipoly A B τ z = 0 :=
  exists_root_re_pos_of_transverse_crossing
    ((contDiff_uncurry_delayCharQuasipoly A B).contDiffAt.of_le (by simp))
    hq_z hq_τ hq_zero hdz_ne hcross

/-- Combined zero-delay stability and transverse crossing criterion for `ODE.IsDelayDepStable`. -/
theorem isDelayDepStable_of_transverse_crossing {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} {τ₀ ω₀ : ℝ} {dτ dz : ℂ} (h0_stab : (A + B).IsHurwitzStable)
    (hτ₀ : 0 ≤ τ₀)
    (hq_z : HasDerivAt (delayCharQuasipoly A B τ₀) dz (Complex.I * (ω₀ : ℂ)))
    (hq_τ : HasDerivAt (fun τ ↦ delayCharQuasipoly A B τ (Complex.I * (ω₀ : ℂ))) dτ τ₀)
    (hq_zero : delayCharQuasipoly A B τ₀ (Complex.I * (ω₀ : ℂ)) = 0)
    (hdz_ne : dz ≠ 0) (hcross : 0 < (-(dτ / dz)).re) :
    IsDelayDepStable A B := by
  refine ⟨(isDelayAsympStable_zero_iff A B).mpr h0_stab, ?_⟩
  obtain ⟨τ, hτ_Ioo, z, hz_re, hz_eq⟩ :=
    exists_delay_root_re_pos_of_transverse_crossing hq_z hq_τ hq_zero hdz_ne hcross 1 zero_lt_one
  refine ⟨τ, hτ₀.trans_lt hτ_Ioo.1, fun hst ↦ absurd (hst z hz_eq) (not_lt.mpr hz_re.le)⟩

end TransverseCrossing

section Witnesses

private lemma delayCharQuasipoly_fin_one (a b τ : ℝ) (z : ℂ) :
    delayCharQuasipoly (Matrix.of fun _ _ : Fin 1 ↦ a) (Matrix.of fun _ _ : Fin 1 ↦ b) τ z =
      (a : ℂ) + (b : ℂ) * Complex.exp (-z * (τ : ℂ)) - z := by
  simp only [delayCharQuasipoly_def, delayCharMatrix_def, Matrix.det_fin_one, Matrix.sub_apply,
    Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    ↓reduceIte, mul_one, Matrix.of_apply, Complex.coe_algebraMap]
  ring

/-- Positive delay-independent witness: $x'(t) = -2 x(t) + x(t - \tau)$ is delay-independent
stable (`A = (-2)`, `B = (1)`). -/
theorem isDelayIndepStable_scalar_witness :
    IsDelayIndepStable (Matrix.of fun _ _ : Fin 1 ↦ (-2 : ℝ))
      (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ)) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -2
  let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  have h0 : (A + B).IsHurwitzStable := by
    rw [isHurwitzStable_iff]
    intro z hz
    have hchar : (A + B).charpoly = X + C 1 := by
      rw [Matrix.charpoly, Matrix.det_fin_one]
      simp only [Matrix.charmatrix_apply_eq, Matrix.add_apply, A, B, Matrix.of_apply,
        show (-2 : ℝ) + 1 = -1 by norm_num, map_neg, map_one, sub_neg_eq_add]
    rw [hchar, map_add, aeval_X, aeval_C] at hz
    have hzx : z = -1 := eq_neg_of_add_eq_zero_left hz
    simp [hzx]
  refine isDelayIndepStable_of_forall_imag_ne_zero h0 fun ω τ _ hq ↦ ?_
  rw [delayCharQuasipoly_fin_one] at hq
  have heq : (Complex.I * (ω : ℂ) + 2 : ℂ) =
      Complex.exp (-(Complex.I * (ω : ℂ)) * (τ : ℂ)) := by
    push_cast at hq ⊢; linear_combination -hq
  have hnorm1 : ‖Complex.I * (ω : ℂ) + 2‖ =
      ‖Complex.exp (-(Complex.I * (ω : ℂ)) * (τ : ℂ))‖ := congrArg norm heq
  have hnorm_exp : ‖Complex.exp (-(Complex.I * (ω : ℂ)) * (τ : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  have hnorm_ge : 2 ≤ ‖Complex.I * (ω : ℂ) + 2‖ := by
    have hre : (Complex.I * (ω : ℂ) + 2).re = 2 := by simp
    have := Complex.abs_re_le_norm (Complex.I * (ω : ℂ) + 2)
    rw [hre, abs_of_pos zero_lt_two] at this
    exact this
  linarith

/-- Positive delay-dependent crossing witness: $x'(t) = -x(t) - 2 x(t - \tau)$ is Hurwitz stable
at $\tau = 0$, vanishes at $\omega_0 = \sqrt{3}$, $\tau_0 = 2\pi/(3\sqrt{3})$, has strictly
positive crossing velocity, and is delay-dependent stable. -/
theorem isDelayDepStable_scalar_witness :
    IsDelayDepStable (Matrix.of fun _ _ : Fin 1 ↦ (-1 : ℝ))
      (Matrix.of fun _ _ : Fin 1 ↦ (-2 : ℝ)) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -1
  let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -2
  have h0 : (A + B).IsHurwitzStable := by
    rw [isHurwitzStable_iff]
    intro z hz
    have hchar : (A + B).charpoly = X + C 3 := by
      rw [Matrix.charpoly, Matrix.det_fin_one]
      simp only [Matrix.charmatrix_apply_eq, Matrix.add_apply, A, B, Matrix.of_apply,
        show (-1 : ℝ) + -2 = -3 by norm_num, map_neg, map_ofNat, sub_neg_eq_add]
    rw [hchar, map_add, aeval_X, aeval_C] at hz
    have hzx : z = -3 := eq_neg_of_add_eq_zero_left hz
    simp [hzx]
  let ω₀ : ℝ := Real.sqrt 3
  let τ₀ : ℝ := 2 * Real.pi / (3 * ω₀)
  have hω₀_pos : 0 < ω₀ := Real.sqrt_pos.mpr (by norm_num)
  have hω₀_sq : ω₀ ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hτ₀_nonneg : 0 ≤ τ₀ := by positivity
  have hang : ω₀ * τ₀ = 2 * Real.pi / 3 := by
    dsimp [τ₀]; field_simp [hω₀_pos.ne']
  have hexp_eq : Complex.exp (-(Complex.I * (ω₀ : ℂ)) * (τ₀ : ℂ)) =
      (-(1 / 2 : ℝ) : ℂ) - ((ω₀ / 2 : ℝ) : ℂ) * Complex.I := by
    have harg : -(Complex.I * (ω₀ : ℂ)) * (τ₀ : ℂ) =
        ((-(2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I := by
      rw [← hang]; push_cast; ring
    rw [harg, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    have hcos : Complex.cos ((2 * Real.pi / 3 : ℝ) : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by
      norm_cast
      rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
    have hsin : Complex.sin ((2 * Real.pi / 3 : ℝ) : ℂ) = ((ω₀ / 2 : ℝ) : ℂ) := by
      norm_cast
      rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_three]
    rw [hcos, hsin]
    push_cast
    ring
  have hq_zero : delayCharQuasipoly A B τ₀ (Complex.I * (ω₀ : ℂ)) = 0 := by
    dsimp only [A, B]
    rw [delayCharQuasipoly_fin_one, hexp_eq]
    push_cast
    ring
  have heval_fn : ∀ τ z, delayCharQuasipoly A B τ z =
      -1 - 2 * Complex.exp (-z * (τ : ℂ)) - z := fun τ z ↦ by
    dsimp only [A, B]
    rw [delayCharQuasipoly_fin_one]; push_cast; ring
  let dz : ℂ := 2 * (τ₀ : ℂ) * Complex.exp (-(Complex.I * (ω₀ : ℂ)) * (τ₀ : ℂ)) - 1
  let dτ : ℂ := 2 * (Complex.I * (ω₀ : ℂ)) * Complex.exp (-(Complex.I * (ω₀ : ℂ)) * (τ₀ : ℂ))
  have hq_z : HasDerivAt (delayCharQuasipoly A B τ₀) dz (Complex.I * (ω₀ : ℂ)) := by
    have hfn : delayCharQuasipoly A B τ₀ =
        fun z ↦ -1 - 2 * Complex.exp (-z * (τ₀ : ℂ)) - z := funext (heval_fn τ₀)
    rw [hfn]
    have h_inner : HasDerivAt (fun z : ℂ ↦ -z * (τ₀ : ℂ)) (-1 * (τ₀ : ℂ))
        (Complex.I * (ω₀ : ℂ)) :=
      (hasDerivAt_id (Complex.I * (ω₀ : ℂ))).neg.mul_const (τ₀ : ℂ)
    have h_exp : HasDerivAt (fun z : ℂ ↦ Complex.exp (-z * (τ₀ : ℂ)))
        (Complex.exp (-(Complex.I * (ω₀ : ℂ)) * (τ₀ : ℂ)) * (-1 * (τ₀ : ℂ)))
        (Complex.I * (ω₀ : ℂ)) :=
      (Complex.hasDerivAt_exp (-(Complex.I * (ω₀ : ℂ)) * (τ₀ : ℂ))).comp (Complex.I * (ω₀ : ℂ))
        h_inner
    have hd := ((hasDerivAt_const _ (-1 : ℂ)).sub (h_exp.const_mul 2)).sub (hasDerivAt_id _)
    convert hd using 1
    · ext z; simp only [Pi.sub_apply, id_eq]
    · ring
  have hq_τ : HasDerivAt (fun τ ↦ delayCharQuasipoly A B τ (Complex.I * (ω₀ : ℂ))) dτ τ₀ := by
    have hfn : (fun τ ↦ delayCharQuasipoly A B τ (Complex.I * (ω₀ : ℂ))) =
        fun τ : ℝ ↦ -1 - 2 * Complex.exp (-(Complex.I * (ω₀ : ℂ)) * (τ : ℂ)) -
          (Complex.I * (ω₀ : ℂ)) :=
      funext fun τ ↦ heval_fn τ (Complex.I * (ω₀ : ℂ))
    rw [hfn]
    have h_inner : HasDerivAt (fun τ : ℝ ↦ -(Complex.I * (ω₀ : ℂ)) * (τ : ℂ))
        (-(Complex.I * (ω₀ : ℂ)) * 1) τ₀ :=
      (Complex.ofRealCLM.hasDerivAt (x := τ₀)).const_mul (-(Complex.I * (ω₀ : ℂ)))
    have h_exp : HasDerivAt (fun τ : ℝ ↦ Complex.exp (-(Complex.I * (ω₀ : ℂ)) * (τ : ℂ)))
        (Complex.exp (-(Complex.I * (ω₀ : ℂ)) * (τ₀ : ℂ)) * (-(Complex.I * (ω₀ : ℂ)) * 1)) τ₀ :=
      (Complex.hasDerivAt_exp (-(Complex.I * (ω₀ : ℂ)) * (τ₀ : ℂ))).comp τ₀ h_inner
    have hd := ((hasDerivAt_const τ₀ (-1 : ℂ)).sub (h_exp.const_mul 2)).sub
      (hasDerivAt_const τ₀ (Complex.I * (ω₀ : ℂ)))
    convert hd using 1
    ring
  have hdz_val : dz = ((-(τ₀ + 1) : ℝ) : ℂ) - ((ω₀ * τ₀ : ℝ) : ℂ) * Complex.I := by
    dsimp [dz]
    rw [hexp_eq]
    push_cast
    ring
  have hdτ_val : dτ = ((ω₀ ^ 2 : ℝ) : ℂ) - (ω₀ : ℂ) * Complex.I := by
    dsimp [dτ]
    rw [hexp_eq]
    rw [show (2 * (Complex.I * (ω₀ : ℂ)) *
        ((-(1 / 2 : ℝ) : ℂ) - ((ω₀ / 2 : ℝ) : ℂ) * Complex.I) : ℂ) =
        -(Complex.I * (ω₀ : ℂ)) - Complex.I ^ 2 * ((ω₀ : ℂ) ^ 2) by push_cast; ring,
      Complex.I_sq]
    push_cast
    ring
  have hdz_ne : dz ≠ 0 := by
    intro h0_dz
    have hre := congrArg Complex.re h0_dz
    rw [hdz_val] at hre
    simp at hre
    linarith
  have hcross : 0 < (-(dτ / dz)).re := by
    have hnum : (-(dτ * starRingEnd ℂ dz)).re = ω₀ ^ 2 * (τ₀ + 1) - ω₀ ^ 2 * τ₀ := by
      rw [hdz_val, hdτ_val]
      simp only [Complex.neg_re, Complex.mul_re, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.neg_im, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    have hnum_pos : 0 < (-(dτ * starRingEnd ℂ dz)).re := by
      rw [hnum, hω₀_sq]
      linarith
    have hmul : dz * starRingEnd ℂ dz = (Complex.normSq dz : ℂ) := by
      rw [Complex.mul_conj]
    have hnz : (Complex.normSq dz : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hdz_ne).ne'
    have hdiv : -(dτ / dz) = (-(dτ * starRingEnd ℂ dz)) * ((Complex.normSq dz)⁻¹ : ℝ) := by
      rw [Complex.ofReal_inv]
      apply (mul_left_inj' hdz_ne).mp
      calc
        -(dτ / dz) * dz = -dτ := by rw [neg_mul, div_mul_cancel₀ _ hdz_ne]
        _ = -((dτ * (dz * starRingEnd ℂ dz)) * (Complex.normSq dz : ℂ)⁻¹) := by
          rw [hmul, mul_assoc, mul_inv_cancel₀ hnz, mul_one]
        _ = (-(dτ * starRingEnd ℂ dz)) * ((Complex.normSq dz : ℂ))⁻¹ * dz := by ring
    rw [hdiv, Complex.re_mul_ofReal]
    exact mul_pos hnum_pos (inv_pos.mpr (Complex.normSq_pos.mpr hdz_ne))
  exact isDelayDepStable_of_transverse_crossing h0 hτ₀_nonneg hq_z hq_τ hq_zero hdz_ne hcross

/-- Negative witness: $x'(t) = x(t)$ has positive eigenvalue $\lambda = 1$ at $\tau = 0$ and
therefore fails delay-independent stability. -/
theorem not_isDelayIndepStable_scalar_unstable_witness :
    ¬ IsDelayIndepStable (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ))
      (Matrix.of fun _ _ : Fin 1 ↦ (0 : ℝ)) := by
  intro h
  have hroot : delayCharQuasipoly (Matrix.of fun _ _ : Fin 1 ↦ (1 : ℝ))
      (Matrix.of fun _ _ : Fin 1 ↦ (0 : ℝ)) 0 1 = 0 := by
    rw [delayCharQuasipoly_fin_one]
    norm_num
  have hlt := h 0 le_rfl 1 hroot
  norm_num at hlt

end Witnesses

end ODE

end
