module

public import PaperLib.Analysis.PDE.ZeroCurvatureNLS

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Zakharov–Shabat Lax Eigenfunctions, Monodromy Conservation, and AKNS Squared Eigenfunctions

Two-component Zakharov–Shabat Lax eigenfunctions for focusing cubic nonlinear Schrödinger (NLS)
potentials, spinor phase-gauge covariance and anti-linear symplectic conjugation, periodic
monodromy Lax dynamics and trace conservation, and the Ablowitz–Kaup–Newell–Segur (AKNS) squared
eigenfunction symmetry theorem around an arbitrary spatially $C^1$ potential.

## Main declarations

- `PDE.IsZSLaxEigenfunction`, `PDE.IsShiftedZSLaxEigenfunction`,
  `PDE.zsSpinorPhaseGauge`, `PDE.isZSLaxEigenfunction_phaseGauge_iff`,
  `PDE.zsSpinorConj`, `PDE.IsShiftedZSLaxEigenfunction.spinorConj`,
  `PDE.IsZSLaxEigenfunction.spinorConj`.
- `PDE.hasEntryDerivAt_monodromy`, `PDE.hasDerivAt_monodromy_trace_zero`,
  `PDE.monodromy_trace_eq`.
- `PDE.spinorHadamard`, `PDE.aknsPairPlus`, `PDE.aknsPairMinus`,
  `PDE.isLinearizedShiftedNLS_aknsPairPlus`, `PDE.isLinearizedShiftedNLS_aknsPairMinus`,
  `PDE.isLinearizedNLS_aknsPairPlus`, `PDE.isLinearizedNLS_aknsPairMinus`.
- `PDE.exists_nonzero_and_not_isShiftedZSLaxEigenfunction`.

## References

* P. G. Grinevich, P. M. Santini, *The linear and nonlinear instability of the Akhmediev
  breather*, arXiv:2011.11402 (2020) (source licensed under CC0 1.0).
-/

public section
noncomputable section

namespace PDE

open Filter Set TauCeti
open scoped Matrix Topology

/-! ### 1. Zakharov–Shabat Lax eigenfunctions, spinor gauge, and symplectic conjugation -/

/-- Two-component spinor solution of the unshifted Zakharov–Shabat Lax system for potential $u$ at
spectral parameter $\lambda$. -/
def IsZSLaxEigenfunction (u : ℝ → ℝ → ℂ) (lam : ℂ) (ψ : ℝ → ℝ → Fin 2 → ℂ) : Prop :=
  ∀ t x : ℝ, ∀ i : Fin 2,
    HasDerivAt (fun y ↦ ψ t y i) ((zsLaxX (u t x) lam).mulVec (ψ t x) i) x ∧
      HasDerivAt (fun s ↦ ψ s x i) ((zsLaxT (u t x) (deriv (u t) x) lam).mulVec (ψ t x) i) t

/-- Two-component spinor solution of the background-shifted Zakharov–Shabat Lax system for
potential $u$ at spectral parameter $\lambda$. -/
def IsShiftedZSLaxEigenfunction (u : ℝ → ℝ → ℂ) (lam : ℂ) (ψ : ℝ → ℝ → Fin 2 → ℂ) : Prop :=
  ∀ t x : ℝ, ∀ i : Fin 2,
    HasDerivAt (fun y ↦ ψ t y i) ((zsLaxX (u t x) lam).mulVec (ψ t x) i) x ∧
      HasDerivAt (fun s ↦ ψ s x i) ((zsShiftedLaxT (u t x) (deriv (u t) x) lam).mulVec (ψ t x) i) t

/-- Definitional unfolding of `PDE.IsZSLaxEigenfunction`. -/
lemma isZSLaxEigenfunction_def (u : ℝ → ℝ → ℂ) (lam : ℂ) (ψ : ℝ → ℝ → Fin 2 → ℂ) :
    IsZSLaxEigenfunction u lam ψ = (∀ t x : ℝ, ∀ i : Fin 2,
      HasDerivAt (fun y ↦ ψ t y i) ((zsLaxX (u t x) lam).mulVec (ψ t x) i) x ∧
        HasDerivAt (fun s ↦ ψ s x i)
          ((zsLaxT (u t x) (deriv (u t) x) lam).mulVec (ψ t x) i) t) := by rfl

/-- Equivalence characterization of `PDE.IsZSLaxEigenfunction`. -/
@[grind =] lemma isZSLaxEigenfunction_iff {u : ℝ → ℝ → ℂ} {lam : ℂ} {ψ : ℝ → ℝ → Fin 2 → ℂ} :
    IsZSLaxEigenfunction u lam ψ ↔ ∀ t x : ℝ, ∀ i : Fin 2,
      HasDerivAt (fun y ↦ ψ t y i) ((zsLaxX (u t x) lam).mulVec (ψ t x) i) x ∧
        HasDerivAt (fun s ↦ ψ s x i)
          ((zsLaxT (u t x) (deriv (u t) x) lam).mulVec (ψ t x) i) t := by rfl

/-- Definitional unfolding of `PDE.IsShiftedZSLaxEigenfunction`. -/
lemma isShiftedZSLaxEigenfunction_def (u : ℝ → ℝ → ℂ) (lam : ℂ) (ψ : ℝ → ℝ → Fin 2 → ℂ) :
    IsShiftedZSLaxEigenfunction u lam ψ = (∀ t x : ℝ, ∀ i : Fin 2,
      HasDerivAt (fun y ↦ ψ t y i) ((zsLaxX (u t x) lam).mulVec (ψ t x) i) x ∧
        HasDerivAt (fun s ↦ ψ s x i)
          ((zsShiftedLaxT (u t x) (deriv (u t) x) lam).mulVec (ψ t x) i) t) := by rfl

/-- Equivalence characterization of `PDE.IsShiftedZSLaxEigenfunction`. -/
@[grind =] lemma isShiftedZSLaxEigenfunction_iff {u : ℝ → ℝ → ℂ} {lam : ℂ}
    {ψ : ℝ → ℝ → Fin 2 → ℂ} :
    IsShiftedZSLaxEigenfunction u lam ψ ↔ ∀ t x : ℝ, ∀ i : Fin 2,
      HasDerivAt (fun y ↦ ψ t y i) ((zsLaxX (u t x) lam).mulVec (ψ t x) i) x ∧
        HasDerivAt (fun s ↦ ψ s x i)
          ((zsShiftedLaxT (u t x) (deriv (u t) x) lam).mulVec (ψ t x) i) t := by rfl

private lemma nlsPhaseGauge_self_neg (ω : ℝ) (u : ℝ → ℝ → ℂ) :
    nlsPhaseGauge ω (nlsPhaseGauge (-ω) u) = u := by
  rw [nlsPhaseGauge_comp, add_neg_cancel, nlsPhaseGauge_zero]

private lemma hasDerivAt_cexp_I_freq (ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ)))
      (Complex.I * (ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) t :=
  ((Complex.hasDerivAt_exp _).comp t (by
    simpa only [id_eq, Complex.ofReal_one, mul_one] using
      (hasDerivAt_id t).ofReal_comp.const_mul (Complex.I * (ω : ℂ)))).congr_deriv (mul_comm _ _)

private lemma deriv_nlsPhaseGauge_space (ω : ℝ) (u : ℝ → ℝ → ℂ) (t x : ℝ) :
    deriv (nlsPhaseGauge ω u t) x =
      Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * deriv (u t) x := by
  set c : ℂ := Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))
  have hc : c ≠ 0 := Complex.exp_ne_zero _
  by_cases hdiff : DifferentiableAt ℝ (u t) x
  · rw [show nlsPhaseGauge ω u t = fun y ↦ c * u t y from
      funext fun y ↦ nlsPhaseGauge_apply ω u t y]
    exact (hdiff.hasDerivAt.const_mul c).deriv
  · have hndiff : ¬ DifferentiableAt ℝ (nlsPhaseGauge ω u t) x := fun hg ↦
      hdiff ((hg.const_mul c⁻¹).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
        dsimp only; rw [nlsPhaseGauge_apply]; exact (inv_mul_cancel_left₀ hc (u t y)).symm))
    rw [deriv_zero_of_not_differentiableAt hndiff, deriv_zero_of_not_differentiableAt hdiff,
      mul_zero]

private lemma conj_cexp_I_mul_mul (ω t : ℝ) :
    starRingEnd ℂ (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) =
      Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) := by rw [← Complex.exp_conj]; simp

private lemma hasDerivAt_conj_comp {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s ↦ starRingEnd ℂ (f s)) (starRingEnd ℂ f') x :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hf

private lemma coe_norm_sq_eq_mul_conj (z : ℂ) : (‖z‖ : ℂ) ^ 2 = z * starRingEnd ℂ z := by
  exact_mod_cast (show ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq])

private def zsLaxTAux (α : ℝ) (u ux lam : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  zsLaxT u ux lam + ((α : ℂ) * Complex.I) • zsPauli3

private def IsZSLaxAux (α : ℝ) (u : ℝ → ℝ → ℂ) (lam : ℂ) (ψ : ℝ → ℝ → Fin 2 → ℂ) : Prop :=
  ∀ t x : ℝ, ∀ i : Fin 2,
    HasDerivAt (fun y ↦ ψ t y i) ((zsLaxX (u t x) lam).mulVec (ψ t x) i) x ∧
      HasDerivAt (fun s ↦ ψ s x i) ((zsLaxTAux α (u t x) (deriv (u t) x) lam).mulVec (ψ t x) i) t

private lemma isZSLaxEigenfunction_iff_aux {u : ℝ → ℝ → ℂ} {lam : ℂ} {ψ : ℝ → ℝ → Fin 2 → ℂ} :
    IsZSLaxEigenfunction u lam ψ ↔ IsZSLaxAux 0 u lam ψ := by
  simp only [IsZSLaxEigenfunction, IsZSLaxAux, zsLaxTAux, Complex.ofReal_zero, zero_mul,
    zero_smul, add_zero]

private lemma isShiftedZSLaxEigenfunction_iff_aux {u : ℝ → ℝ → ℂ} {lam : ℂ}
    {ψ : ℝ → ℝ → Fin 2 → ℂ} :
    IsShiftedZSLaxEigenfunction u lam ψ ↔ IsZSLaxAux (-1) u lam ψ := by
  simp only [IsShiftedZSLaxEigenfunction, IsZSLaxAux, zsLaxTAux, zsShiftedLaxT_def,
    Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, neg_smul, sub_eq_add_neg]

private lemma IsZSLaxAux.add {α : ℝ} {u : ℝ → ℝ → ℂ} {lam : ℂ} {ψ φ : ℝ → ℝ → Fin 2 → ℂ}
    (hψ : IsZSLaxAux α u lam ψ) (hφ : IsZSLaxAux α u lam φ) : IsZSLaxAux α u lam (ψ + φ) :=
  fun t x i ↦ by simpa only [Pi.add_apply, Matrix.mulVec_add] using
    ⟨(hψ t x i).1.add (hφ t x i).1, (hψ t x i).2.add (hφ t x i).2⟩

private lemma IsZSLaxAux.neg {α : ℝ} {u : ℝ → ℝ → ℂ} {lam : ℂ} {ψ : ℝ → ℝ → Fin 2 → ℂ}
    (hψ : IsZSLaxAux α u lam ψ) : IsZSLaxAux α u lam (-ψ) := fun t x i ↦ by
  simpa only [Pi.neg_apply, Matrix.mulVec_neg] using ⟨(hψ t x i).1.neg, (hψ t x i).2.neg⟩

private lemma IsZSLaxAux.smul {α : ℝ} {u : ℝ → ℝ → ℂ} {lam : ℂ} {ψ : ℝ → ℝ → Fin 2 → ℂ}
    (hψ : IsZSLaxAux α u lam ψ) (c : ℂ) : IsZSLaxAux α u lam (c • ψ) := fun t x i ↦ by
  simpa only [Pi.smul_apply, Matrix.mulVec_smul, smul_eq_mul] using
    ⟨(hψ t x i).1.const_mul c, (hψ t x i).2.const_mul c⟩

section LaxEigenAPI
variable {u : ℝ → ℝ → ℂ} {lam : ℂ} {ψ φ : ℝ → ℝ → Fin 2 → ℂ}

/-- The identically zero spinor solves `PDE.IsZSLaxEigenfunction u lam`. -/
@[simp] lemma isZSLaxEigenfunction_zero (u : ℝ → ℝ → ℂ) (lam : ℂ) : IsZSLaxEigenfunction u lam 0 :=
  fun _ _ _ ↦ by
    simpa only [Pi.zero_apply, Matrix.mulVec_zero] using
      ⟨hasDerivAt_const _ 0, hasDerivAt_const _ 0⟩

/-- The identically zero spinor solves `PDE.IsShiftedZSLaxEigenfunction u lam`. -/
@[simp] lemma isShiftedZSLaxEigenfunction_zero (u : ℝ → ℝ → ℂ) (lam : ℂ) :
    IsShiftedZSLaxEigenfunction u lam 0 := fun _ _ _ ↦ by
  simpa only [Pi.zero_apply, Matrix.mulVec_zero] using ⟨hasDerivAt_const _ 0, hasDerivAt_const _ 0⟩

/-- Sum of two solutions of `PDE.IsZSLaxEigenfunction u lam`. -/
theorem IsZSLaxEigenfunction.add (hψ : IsZSLaxEigenfunction u lam ψ)
    (hφ : IsZSLaxEigenfunction u lam φ) : IsZSLaxEigenfunction u lam (ψ + φ) :=
  isZSLaxEigenfunction_iff_aux.mpr
    ((isZSLaxEigenfunction_iff_aux.mp hψ).add (isZSLaxEigenfunction_iff_aux.mp hφ))

/-- Negation of a solution of `PDE.IsZSLaxEigenfunction u lam`. -/
theorem IsZSLaxEigenfunction.neg (hψ : IsZSLaxEigenfunction u lam ψ) :
    IsZSLaxEigenfunction u lam (-ψ) :=
  isZSLaxEigenfunction_iff_aux.mpr (isZSLaxEigenfunction_iff_aux.mp hψ).neg

/-- Difference of two solutions of `PDE.IsZSLaxEigenfunction u lam`. -/
theorem IsZSLaxEigenfunction.sub (hψ : IsZSLaxEigenfunction u lam ψ)
    (hφ : IsZSLaxEigenfunction u lam φ) : IsZSLaxEigenfunction u lam (ψ - φ) := by
  simpa only [sub_eq_add_neg] using hψ.add hφ.neg

/-- Complex scalar multiple of a solution of `PDE.IsZSLaxEigenfunction u lam`. -/
theorem IsZSLaxEigenfunction.smul (hψ : IsZSLaxEigenfunction u lam ψ) (c : ℂ) :
    IsZSLaxEigenfunction u lam (c • ψ) :=
  isZSLaxEigenfunction_iff_aux.mpr ((isZSLaxEigenfunction_iff_aux.mp hψ).smul c)

/-- Sum of two solutions of `PDE.IsShiftedZSLaxEigenfunction u lam`. -/
theorem IsShiftedZSLaxEigenfunction.add (hψ : IsShiftedZSLaxEigenfunction u lam ψ)
    (hφ : IsShiftedZSLaxEigenfunction u lam φ) : IsShiftedZSLaxEigenfunction u lam (ψ + φ) :=
  isShiftedZSLaxEigenfunction_iff_aux.mpr
    ((isShiftedZSLaxEigenfunction_iff_aux.mp hψ).add (isShiftedZSLaxEigenfunction_iff_aux.mp hφ))

/-- Negation of a solution of `PDE.IsShiftedZSLaxEigenfunction u lam`. -/
theorem IsShiftedZSLaxEigenfunction.neg (hψ : IsShiftedZSLaxEigenfunction u lam ψ) :
    IsShiftedZSLaxEigenfunction u lam (-ψ) :=
  isShiftedZSLaxEigenfunction_iff_aux.mpr (isShiftedZSLaxEigenfunction_iff_aux.mp hψ).neg

/-- Difference of two solutions of `PDE.IsShiftedZSLaxEigenfunction u lam`. -/
theorem IsShiftedZSLaxEigenfunction.sub (hψ : IsShiftedZSLaxEigenfunction u lam ψ)
    (hφ : IsShiftedZSLaxEigenfunction u lam φ) : IsShiftedZSLaxEigenfunction u lam (ψ - φ) := by
  simpa only [sub_eq_add_neg] using hψ.add hφ.neg

/-- Complex scalar multiple of a solution of `PDE.IsShiftedZSLaxEigenfunction u lam`. -/
theorem IsShiftedZSLaxEigenfunction.smul (hψ : IsShiftedZSLaxEigenfunction u lam ψ) (c : ℂ) :
    IsShiftedZSLaxEigenfunction u lam (c • ψ) :=
  isShiftedZSLaxEigenfunction_iff_aux.mpr ((isShiftedZSLaxEigenfunction_iff_aux.mp hψ).smul c)

end LaxEigenAPI

/-- Spinor phase gauge $\mathrm{diag}(e^{i t}, e^{-i t}) v$. -/
def zsSpinorPhaseGauge (t : ℝ) (v : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![Complex.exp (Complex.I * t) * v 0, Complex.exp (-Complex.I * t) * v 1]

/-- Definitional unfolding of `PDE.zsSpinorPhaseGauge`. -/
lemma zsSpinorPhaseGauge_def (t : ℝ) (v : Fin 2 → ℂ) : zsSpinorPhaseGauge t v =
    ![Complex.exp (Complex.I * t) * v 0, Complex.exp (-Complex.I * t) * v 1] := by rfl

/-- Component `0` of `PDE.zsSpinorPhaseGauge`. -/
@[simp, grind =] lemma zsSpinorPhaseGauge_apply_zero (t : ℝ) (v : Fin 2 → ℂ) :
    zsSpinorPhaseGauge t v 0 = Complex.exp (Complex.I * t) * v 0 := by rfl

/-- Component `1` of `PDE.zsSpinorPhaseGauge`. -/
@[simp, grind =] lemma zsSpinorPhaseGauge_apply_one (t : ℝ) (v : Fin 2 → ℂ) :
    zsSpinorPhaseGauge t v 1 = Complex.exp (-Complex.I * t) * v 1 := by rfl

/-- `PDE.zsSpinorPhaseGauge` at $t = 0$ is the identity on $\mathbb{C}^2$. -/
@[simp, grind =] lemma zsSpinorPhaseGauge_zero_time (v : Fin 2 → ℂ) : zsSpinorPhaseGauge 0 v = v :=
  by ext i; fin_cases i <;> simp

/-- Composition law for `PDE.zsSpinorPhaseGauge`. -/
lemma zsSpinorPhaseGauge_comp (t₁ t₂ : ℝ) (v : Fin 2 → ℂ) :
    zsSpinorPhaseGauge t₁ (zsSpinorPhaseGauge t₂ v) = zsSpinorPhaseGauge (t₁ + t₂) v := by
  ext i; fin_cases i <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, zsSpinorPhaseGauge_apply_zero,
      zsSpinorPhaseGauge_apply_one, Complex.ofReal_add, ← mul_assoc, ← Complex.exp_add] <;>
    congr 2 <;> ring

/-- Inverse cancellation for `PDE.zsSpinorPhaseGauge`. -/
@[simp, grind =] lemma zsSpinorPhaseGauge_neg_self (t : ℝ) (v : Fin 2 → ℂ) :
    zsSpinorPhaseGauge (-t) (zsSpinorPhaseGauge t v) = v := by
  rw [zsSpinorPhaseGauge_comp, neg_add_cancel, zsSpinorPhaseGauge_zero_time]

private lemma zsSpinorPhaseGauge_self_neg (t : ℝ) (v : Fin 2 → ℂ) :
    zsSpinorPhaseGauge t (zsSpinorPhaseGauge (-t) v) = v := by
  rw [zsSpinorPhaseGauge_comp, add_neg_cancel, zsSpinorPhaseGauge_zero_time]

private lemma mulVec_fin_two_zero (M : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    M.mulVec v 0 = M 0 0 * v 0 + M 0 1 * v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma mulVec_fin_two_one (M : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    M.mulVec v 1 = M 1 0 * v 0 + M 1 1 * v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma isZSLaxAux_phaseGauge_of {α c : ℝ} {u : ℝ → ℝ → ℂ} {lam : ℂ}
    {ψ : ℝ → ℝ → Fin 2 → ℂ} (h : IsZSLaxAux (α - c) u lam ψ) :
    IsZSLaxAux α (nlsPhaseGauge (2 * c) u) lam (fun t x ↦ zsSpinorPhaseGauge (c * t) (ψ t x)) := by
  intro t x i
  have hexp_pos : Complex.exp (Complex.I * 2 * (c : ℂ) * (t : ℂ)) *
      Complex.exp (-Complex.I * (c : ℂ) * (t : ℂ)) =
      Complex.exp (Complex.I * (c : ℂ) * (t : ℂ)) := by rw [← Complex.exp_add]; congr 1; ring
  have hexp_neg : Complex.exp (-Complex.I * 2 * (c : ℂ) * (t : ℂ)) *
      Complex.exp (Complex.I * (c : ℂ) * (t : ℂ)) =
      Complex.exp (-Complex.I * (c : ℂ) * (t : ℂ)) := by rw [← Complex.exp_add]; congr 1; ring
  have hd_pos : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (c : ℂ) * (s : ℂ)))
      (Complex.I * (c : ℂ) * Complex.exp (Complex.I * (c : ℂ) * (t : ℂ))) t :=
    hasDerivAt_cexp_I_freq c t
  have hd_neg : HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * (c : ℂ) * (s : ℂ)))
      (-Complex.I * (c : ℂ) * Complex.exp (-Complex.I * (c : ℂ) * (t : ℂ))) t :=
    ((hasDerivAt_cexp_I_freq (-c) t).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by dsimp only; congr 1; push_cast; ring)).congr_deriv (by
      rw [show Complex.I * ((-c : ℝ) : ℂ) * (t : ℂ) = -Complex.I * (c : ℂ) * (t : ℂ) by
        push_cast; ring]; push_cast; ring)
  fin_cases i
  · dsimp only [Fin.zero_eta]; obtain ⟨hx0, ht0⟩ := h t x 0
    simp only [zsSpinorPhaseGauge_apply_zero, Complex.ofReal_mul, ← mul_assoc]
    refine ⟨(hx0.const_mul (Complex.exp (Complex.I * (c : ℂ) * (t : ℂ)))).congr_deriv ?_,
      (hd_pos.fun_mul ht0).congr_deriv ?_⟩
    · rw [mulVec_fin_two_zero, mulVec_fin_two_zero]
      simp only [Fin.isValue, zsSpinorPhaseGauge_apply_zero, zsSpinorPhaseGauge_apply_one,
        zsLaxX_zero_zero, zsLaxX_zero_one, nlsPhaseGauge_apply]
      push_cast; simp only [← mul_assoc]
      linear_combination -(Complex.I * u t x * ψ t x 1) * hexp_pos
    · simp only [Fin.isValue, mulVec_fin_two_zero, zsLaxTAux, Matrix.add_apply, Matrix.smul_apply,
        zsLaxT_zero_zero, zsLaxT_zero_one, zsPauli3_zero_zero, zsPauli3_zero_one, smul_eq_mul,
        zsSpinorPhaseGauge_apply_zero, zsSpinorPhaseGauge_apply_one]
      rw [norm_nlsPhaseGauge, deriv_nlsPhaseGauge_space, nlsPhaseGauge_apply]
      push_cast; simp only [← mul_assoc]
      linear_combination -((2 * Complex.I * lam * u t x - deriv (u t) x) * ψ t x 1) * hexp_pos
  · dsimp only [Fin.mk_one]; obtain ⟨hx1, ht1⟩ := h t x 1
    simp only [zsSpinorPhaseGauge_apply_one, Complex.ofReal_mul, ← mul_assoc]
    refine ⟨(hx1.const_mul (Complex.exp (-Complex.I * (c : ℂ) * (t : ℂ)))).congr_deriv ?_,
      (hd_neg.fun_mul ht1).congr_deriv ?_⟩
    · rw [mulVec_fin_two_one, mulVec_fin_two_one]
      simp only [Fin.isValue, zsSpinorPhaseGauge_apply_zero, zsSpinorPhaseGauge_apply_one,
        zsLaxX_one_zero, zsLaxX_one_one, nlsPhaseGauge_apply, map_mul, conj_cexp_I_mul_mul]
      push_cast; simp only [← mul_assoc]
      linear_combination -(Complex.I * starRingEnd ℂ (u t x) * ψ t x 0) * hexp_neg
    · simp only [Fin.isValue, mulVec_fin_two_one, zsLaxTAux, Matrix.add_apply, Matrix.smul_apply,
        zsLaxT_one_zero, zsLaxT_one_one, zsPauli3_one_zero, zsPauli3_one_one, smul_eq_mul,
        zsSpinorPhaseGauge_apply_zero, zsSpinorPhaseGauge_apply_one]
      rw [norm_nlsPhaseGauge, deriv_nlsPhaseGauge_space, nlsPhaseGauge_apply]
      simp only [map_mul, conj_cexp_I_mul_mul]; push_cast; simp only [← mul_assoc]
      linear_combination -((2 * Complex.I * lam * starRingEnd ℂ (u t x) +
        starRingEnd ℂ (deriv (u t) x)) * ψ t x 0) * hexp_neg

/-- Spinor phase-gauge equivalence between unshifted Lax eigenfunctions for $\mathcal{G}_2(u)$ and
background-shifted Lax eigenfunctions for $u$ at the same spectral parameter $\lambda$. -/
theorem isZSLaxEigenfunction_phaseGauge_iff {u : ℝ → ℝ → ℂ} {lam : ℂ}
    {ψ : ℝ → ℝ → Fin 2 → ℂ} :
    IsZSLaxEigenfunction (nlsPhaseGauge 2 u) lam (fun t x ↦ zsSpinorPhaseGauge t (ψ t x)) ↔
      IsShiftedZSLaxEigenfunction u lam ψ := by
  rw [isZSLaxEigenfunction_iff_aux, isShiftedZSLaxEigenfunction_iff_aux]
  constructor
  · intro hg
    have hg' : IsZSLaxAux (-1 - -1) (nlsPhaseGauge 2 u) lam
        (fun t x ↦ zsSpinorPhaseGauge t (ψ t x)) := by
      simpa only [sub_neg_eq_add, neg_add_cancel] using hg
    simpa only [mul_neg, mul_one, neg_one_mul, nlsPhaseGauge_neg_self,
      zsSpinorPhaseGauge_neg_self] using isZSLaxAux_phaseGauge_of hg'
  · intro hsh
    have hsh' : IsZSLaxAux (0 - 1) u lam ψ := by simpa only [zero_sub] using hsh
    simpa only [mul_one, one_mul] using isZSLaxAux_phaseGauge_of hsh'

/-- Anti-linear symplectic spinor conjugate $v^\sharp = (-\overline{v_1}, \overline{v_0})^T$. -/
def zsSpinorConj (v : Fin 2 → ℂ) : Fin 2 → ℂ := ![-starRingEnd ℂ (v 1), starRingEnd ℂ (v 0)]

/-- Definitional unfolding of `PDE.zsSpinorConj`. -/
lemma zsSpinorConj_def (v : Fin 2 → ℂ) :
    zsSpinorConj v = ![-starRingEnd ℂ (v 1), starRingEnd ℂ (v 0)] := by rfl

/-- Component `0` of `PDE.zsSpinorConj`. -/
@[simp, grind =]
lemma zsSpinorConj_apply_zero (v : Fin 2 → ℂ) : zsSpinorConj v 0 = -starRingEnd ℂ (v 1) := by rfl

/-- Component `1` of `PDE.zsSpinorConj`. -/
@[simp, grind =]
lemma zsSpinorConj_apply_one (v : Fin 2 → ℂ) : zsSpinorConj v 1 = starRingEnd ℂ (v 0) := by rfl

/-- `PDE.zsSpinorConj` satisfies $(v^\sharp)^\sharp = -v$. -/
@[simp, grind =]
lemma zsSpinorConj_zsSpinorConj (v : Fin 2 → ℂ) : zsSpinorConj (zsSpinorConj v) = -v := by
  ext i; fin_cases i <;> simp

private lemma IsZSLaxAux.spinorConj {α : ℝ} {u : ℝ → ℝ → ℂ} {lam : ℂ}
    {ψ : ℝ → ℝ → Fin 2 → ℂ} (hψ : IsZSLaxAux α u lam ψ) :
    IsZSLaxAux α u (starRingEnd ℂ lam) (fun t x ↦ zsSpinorConj (ψ t x)) := by
  intro t x i; fin_cases i
  · dsimp only [Fin.zero_eta]; obtain ⟨hx1, ht1⟩ := hψ t x 1
    refine ⟨(hasDerivAt_conj_comp hx1).neg.congr_deriv ?_,
      (hasDerivAt_conj_comp ht1).neg.congr_deriv ?_⟩
    · rw [mulVec_fin_two_zero, mulVec_fin_two_one]; simp [map_add, map_mul, Complex.conj_I]
    · rw [mulVec_fin_two_zero, mulVec_fin_two_one]
      simp [zsLaxTAux, map_add, map_sub, map_mul, map_ofNat, Complex.conj_I]; ring
  · dsimp only [Fin.mk_one]; obtain ⟨hx0, ht0⟩ := hψ t x 0
    refine ⟨(hasDerivAt_conj_comp hx0).congr_deriv ?_, (hasDerivAt_conj_comp ht0).congr_deriv ?_⟩
    · rw [mulVec_fin_two_zero, mulVec_fin_two_one]; simp [map_add, map_mul, Complex.conj_I]; ring
    · rw [mulVec_fin_two_zero, mulVec_fin_two_one]
      simp [zsLaxTAux, map_add, map_sub, map_mul, map_ofNat, Complex.conj_I]; ring

/-- Symplectic spinor conjugation maps background-shifted Zakharov–Shabat Lax eigenfunctions at
$\lambda$ to background-shifted Lax eigenfunctions at $\bar{\lambda}$. -/
theorem IsShiftedZSLaxEigenfunction.spinorConj {u : ℝ → ℝ → ℂ} {lam : ℂ}
    {ψ : ℝ → ℝ → Fin 2 → ℂ} (hψ : IsShiftedZSLaxEigenfunction u lam ψ) :
    IsShiftedZSLaxEigenfunction u (starRingEnd ℂ lam) (fun t x ↦ zsSpinorConj (ψ t x)) :=
  isShiftedZSLaxEigenfunction_iff_aux.mpr (isShiftedZSLaxEigenfunction_iff_aux.mp hψ).spinorConj

/-- Symplectic spinor conjugation maps unshifted Zakharov–Shabat Lax eigenfunctions at $\lambda$ to
unshifted Lax eigenfunctions at $\bar{\lambda}$. -/
theorem IsZSLaxEigenfunction.spinorConj {u : ℝ → ℝ → ℂ} {lam : ℂ}
    {ψ : ℝ → ℝ → Fin 2 → ℂ} (hψ : IsZSLaxEigenfunction u lam ψ) :
    IsZSLaxEigenfunction u (starRingEnd ℂ lam) (fun t x ↦ zsSpinorConj (ψ t x)) :=
  isZSLaxEigenfunction_iff_aux.mpr (isZSLaxEigenfunction_iff_aux.mp hψ).spinorConj

/-! ### 2. Periodic monodromy Lax equation and trace conservation -/

private def adjTwo (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![A 1 1, -A 0 1; -A 1 0, A 0 0]

private lemma inv_eq_det_inv_smul_adjTwo {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsUnit A.det) :
    A⁻¹ = A.det⁻¹ • adjTwo A := by
  have hadj : A * adjTwo A = A.det • 1 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
    fin_cases i <;> fin_cases j <;> simp [adjTwo] <;> ring
  calc
    A⁻¹ = A.det⁻¹ • (A⁻¹ * A * adjTwo A) := by
      rw [Matrix.mul_assoc, hadj, Matrix.mul_smul, smul_smul,
        inv_mul_cancel₀ (isUnit_iff_ne_zero.mp hA), one_smul, Matrix.mul_one]
    _ = A.det⁻¹ • adjTwo A := by rw [Matrix.nonsing_inv_mul A hA, Matrix.one_mul]

private lemma hasEntryDerivAt_inv_fin_two {A : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {A' : Matrix (Fin 2) (Fin 2) ℂ} {x : ℝ}
    (hdet : ∀ y : ℝ, IsUnit (A y).det) (hA : Matrix.HasEntryDerivAt A A' x) :
    Matrix.HasEntryDerivAt (fun y ↦ (A y)⁻¹) (-(A x)⁻¹ * A' * (A x)⁻¹) x := by
  have hd_diff : DifferentiableAt ℝ (fun y ↦ (A y).det) x := by
    rw [show (fun y ↦ (A y).det) = fun y ↦ A y 0 0 * A y 1 1 - A y 0 1 * A y 1 0 from
      funext fun y ↦ Matrix.det_fin_two (A y)]
    exact ((hA.apply 0 0).differentiableAt.mul (hA.apply 1 1).differentiableAt).sub
      ((hA.apply 0 1).differentiableAt.mul (hA.apply 1 0).differentiableAt)
  let B' : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ deriv (fun y ↦ (A y)⁻¹ i j) x
  have hB : Matrix.HasEntryDerivAt (fun y ↦ (A y)⁻¹) B' x := by
    rw [Matrix.hasEntryDerivAt_iff]; intro i j; refine DifferentiableAt.hasDerivAt ?_
    rw [show (fun y ↦ (A y)⁻¹ i j) = fun y ↦ ((A y).det)⁻¹ * adjTwo (A y) i j from
      funext fun y ↦ by rw [inv_eq_det_inv_smul_adjTwo (hdet y), Matrix.smul_apply, smul_eq_mul]]
    refine (hd_diff.inv (isUnit_iff_ne_zero.mp (hdet x))).mul ?_
    fin_cases i <;> fin_cases j <;> simp [adjTwo, (hA.apply _ _).differentiableAt]
  have hprod : Matrix.HasEntryDerivAt (fun y ↦ (A y)⁻¹ * A y) 0 x := by
    rw [show (fun y ↦ (A y)⁻¹ * A y) = fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) from
      funext fun y ↦ Matrix.nonsing_inv_mul (A y) (hdet y)]
    exact Matrix.HasEntryDerivAt.const 1 x
  have hzero : B' * A x + (A x)⁻¹ * A' = 0 :=
    Matrix.ext fun i j ↦ ((hB.mul hA).apply i j).unique (hprod.apply i j)
  exact hB.congr_deriv <| by
    rw [show B' = (B' * A x) * (A x)⁻¹ by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv (A x) (hdet x), Matrix.mul_one],
      eq_neg_of_add_eq_zero_left hzero]; simp only [Matrix.neg_mul]

section Monodromy
variable {M N Φ Φt : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ} {L t : ℝ}

/-- Monodromy Lax equation: along a $2 \times 2$ fundamental matrix $\Phi(t, x)$ solving
$\partial_x \Phi = M \Phi$ with $\Phi(t, 0) = I_2$, $\det \Phi(t, x)$ invertible, temporal
derivative $\Phi_t$, homogeneous spatial compatibility
$\partial_x (\Phi_t - N \Phi) = M (\Phi_t - N \Phi)$, and spatial periodicity $N(t, L) = N(t, 0)$,
the monodromy matrix satisfies $\partial_t \Phi(t, L) = N(t, 0) \Phi(t, L) - \Phi(t, L) N(t, 0)$. -/
theorem hasEntryDerivAt_monodromy (hΦ0 : ∀ s : ℝ, Φ s 0 = 1) (hdet : ∀ x : ℝ, IsUnit (Φ t x).det)
    (hΦx : ∀ x : ℝ, Matrix.HasEntryDerivAt (Φ t) (M t x * Φ t x) x)
    (hΦt : ∀ x : ℝ, Matrix.HasEntryDerivAt (fun s ↦ Φ s x) (Φt t x) t)
    (hΨx : ∀ x : ℝ, Matrix.HasEntryDerivAt (fun y ↦ Φt t y - N t y * Φ t y)
      (M t x * (Φt t x - N t x * Φ t x)) x) (hN : N t L = N t 0) :
    Matrix.HasEntryDerivAt (fun s ↦ Φ s L) (N t 0 * Φ t L - Φ t L * N t 0) t := by
  let Ψ : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun y ↦ Φt t y - N t y * Φ t y
  have hconst_deriv : ∀ x : ℝ, Matrix.HasEntryDerivAt (fun y ↦ (Φ t y)⁻¹ * Ψ y) 0 x := fun x ↦ by
    have hinv : Matrix.HasEntryDerivAt (fun y ↦ (Φ t y)⁻¹) (-(Φ t x)⁻¹ * M t x) x :=
      (hasEntryDerivAt_inv_fin_two hdet (hΦx x)).congr_deriv (by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv (Φ t x) (hdet x),
          Matrix.mul_one])
    exact (hinv.mul (hΨx x)).congr_deriv
      (by simp only [Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel])
  have hconst : (Φ t L)⁻¹ * Ψ L = (Φ t 0)⁻¹ * Ψ 0 := Matrix.ext fun i j ↦
    is_const_of_deriv_eq_zero (fun x ↦ ((hconst_deriv x).apply i j).differentiableAt)
      (fun x ↦ ((hconst_deriv x).apply i j).deriv) L 0
  have hΦt0 : Φt t 0 = 0 := by
    have h1 : Matrix.HasEntryDerivAt (fun s ↦ Φ s 0) 0 t := by
      simpa only [funext hΦ0] using Matrix.HasEntryDerivAt.const (1 : Matrix (Fin 2) (Fin 2) ℂ) t
    exact Matrix.ext fun i j ↦ ((hΦt 0).apply i j).unique (h1.apply i j)
  have hΨ0 : (Φ t 0)⁻¹ * Ψ 0 = -N t 0 := by
    simp only [Ψ, hΦ0 t, hΦt0, inv_one, Matrix.one_mul, Matrix.mul_one, zero_sub]
  have hΨL : Ψ L = -Φ t L * N t 0 := by
    rw [show Ψ L = Φ t L * ((Φ t L)⁻¹ * Ψ L) by
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv (Φ t L) (hdet L), Matrix.one_mul],
      hconst, hΨ0, Matrix.mul_neg, Matrix.neg_mul]
  have hsub : Φt t L - N t 0 * Φ t L = -(Φ t L * N t 0) := by
    simpa only [Ψ, hN, Matrix.neg_mul] using hΨL
  exact (hΦt L).congr_deriv <| eq_of_sub_eq_zero <| by
    rw [show Φt t L - (N t 0 * Φ t L - Φ t L * N t 0) =
      (Φt t L - N t 0 * Φ t L) + Φ t L * N t 0 by abel, hsub, neg_add_cancel]

/-- Pointwise vanishing of the time derivative of the periodic monodromy trace
$\partial_t \mathrm{tr}\,\Phi(t, L) = 0$. -/
theorem hasDerivAt_monodromy_trace_zero (hΦ0 : ∀ s : ℝ, Φ s 0 = 1)
    (hdet : ∀ x : ℝ, IsUnit (Φ t x).det)
    (hΦx : ∀ x : ℝ, Matrix.HasEntryDerivAt (Φ t) (M t x * Φ t x) x)
    (hΦt : ∀ x : ℝ, Matrix.HasEntryDerivAt (fun s ↦ Φ s x) (Φt t x) t)
    (hΨx : ∀ x : ℝ, Matrix.HasEntryDerivAt (fun y ↦ Φt t y - N t y * Φ t y)
      (M t x * (Φt t x - N t x * Φ t x)) x) (hN : N t L = N t 0) :
    HasDerivAt (fun s ↦ (Φ s L).trace) 0 t :=
  (hasEntryDerivAt_monodromy hΦ0 hdet hΦx hΦt hΨx hN).trace.congr_deriv
    (by rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self])

/-- Conservation of the periodic monodromy trace $\mathrm{tr}\,\Phi(t, L) =
\mathrm{tr}\,\Phi(0, L)$ for all $t \in \mathbb{R}$. -/
theorem monodromy_trace_eq (hΦ0 : ∀ t : ℝ, Φ t 0 = 1) (hdet : ∀ t x : ℝ, IsUnit (Φ t x).det)
    (hΦx : ∀ t x : ℝ, Matrix.HasEntryDerivAt (Φ t) (M t x * Φ t x) x)
    (hΦt : ∀ t x : ℝ, Matrix.HasEntryDerivAt (fun s ↦ Φ s x) (Φt t x) t)
    (hΨx : ∀ t x : ℝ, Matrix.HasEntryDerivAt (fun y ↦ Φt t y - N t y * Φ t y)
      (M t x * (Φt t x - N t x * Φ t x)) x) (hN : ∀ t : ℝ, N t L = N t 0) (t : ℝ) :
    (Φ t L).trace = (Φ 0 L).trace := by
  have hd : ∀ s : ℝ, HasDerivAt (fun r ↦ (Φ r L).trace) 0 s := fun s ↦
    hasDerivAt_monodromy_trace_zero hΦ0 (hdet s) (hΦx s) (hΦt s) (hΨx s) (hN s)
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

end Monodromy

/-! ### 3. AKNS squared eigenfunctions and linearized NLS symmetries -/

section AKNSPairings
/-- Componentwise Hadamard product $a \circ b = (a_0 b_0, a_1 b_1)^T$ of complex spinors. -/
def spinorHadamard (a b : Fin 2 → ℂ) : Fin 2 → ℂ := ![a 0 * b 0, a 1 * b 1]

/-- Definitional unfolding of `PDE.spinorHadamard`. -/
lemma spinorHadamard_def (a b : Fin 2 → ℂ) : spinorHadamard a b = ![a 0 * b 0, a 1 * b 1] := by rfl

/-- Component `0` of `PDE.spinorHadamard`. -/
@[simp, grind =] lemma spinorHadamard_apply_zero (a b : Fin 2 → ℂ) :
    spinorHadamard a b 0 = a 0 * b 0 := by rfl

/-- Component `1` of `PDE.spinorHadamard`. -/
@[simp, grind =] lemma spinorHadamard_apply_one (a b : Fin 2 → ℂ) :
    spinorHadamard a b 1 = a 1 * b 1 := by rfl

/-- Commutativity of `PDE.spinorHadamard`. -/
lemma spinorHadamard_comm (a b : Fin 2 → ℂ) : spinorHadamard a b = spinorHadamard b a := by
  ext i; fin_cases i <;> simp [mul_comm]

/-- Positive AKNS squared-eigenfunction pairing $\langle a, b \rangle_+ = a_0 b_0 +
\overline{a_1 b_1}$. -/
def aknsPairPlus (a b : Fin 2 → ℂ) : ℂ := a 0 * b 0 + starRingEnd ℂ (a 1 * b 1)

/-- Negative AKNS squared-eigenfunction pairing $\langle a, b \rangle_- =
i(a_0 b_0 - \overline{a_1 b_1})$. -/
def aknsPairMinus (a b : Fin 2 → ℂ) : ℂ := Complex.I * (a 0 * b 0 - starRingEnd ℂ (a 1 * b 1))

/-- Definitional unfolding of `PDE.aknsPairPlus`. -/
lemma aknsPairPlus_def (a b : Fin 2 → ℂ) :
    aknsPairPlus a b = a 0 * b 0 + starRingEnd ℂ (a 1 * b 1) := by rfl

/-- Definitional unfolding of `PDE.aknsPairMinus`. -/
lemma aknsPairMinus_def (a b : Fin 2 → ℂ) :
    aknsPairMinus a b = Complex.I * (a 0 * b 0 - starRingEnd ℂ (a 1 * b 1)) := by rfl

/-- Left zero absorption for `PDE.aknsPairPlus`. -/
@[simp, grind =] lemma aknsPairPlus_zero_left (b : Fin 2 → ℂ) : aknsPairPlus 0 b = 0 := by
  simp [aknsPairPlus_def]

/-- Right zero absorption for `PDE.aknsPairPlus`. -/
@[simp, grind =] lemma aknsPairPlus_zero_right (a : Fin 2 → ℂ) : aknsPairPlus a 0 = 0 := by
  simp [aknsPairPlus_def]

/-- Left zero absorption for `PDE.aknsPairMinus`. -/
@[simp, grind =] lemma aknsPairMinus_zero_left (b : Fin 2 → ℂ) : aknsPairMinus 0 b = 0 := by
  simp [aknsPairMinus_def]

/-- Right zero absorption for `PDE.aknsPairMinus`. -/
@[simp, grind =] lemma aknsPairMinus_zero_right (a : Fin 2 → ℂ) : aknsPairMinus a 0 = 0 := by
  simp [aknsPairMinus_def]

/-- Symmetry $\langle a, b \rangle_+ = \langle b, a \rangle_+$ of `PDE.aknsPairPlus`. -/
lemma aknsPairPlus_comm (a b : Fin 2 → ℂ) : aknsPairPlus a b = aknsPairPlus b a := by
  simp only [aknsPairPlus_def, mul_comm]

/-- Symmetry $\langle a, b \rangle_- = \langle b, a \rangle_-$ of `PDE.aknsPairMinus`. -/
lemma aknsPairMinus_comm (a b : Fin 2 → ℂ) : aknsPairMinus a b = aknsPairMinus b a := by
  simp only [aknsPairMinus_def, mul_comm]

/-- Bridge expressing `PDE.aknsPairPlus` through `PDE.spinorHadamard`. -/
lemma aknsPairPlus_eq_spinorHadamard (a b : Fin 2 → ℂ) :
    aknsPairPlus a b = spinorHadamard a b 0 + starRingEnd ℂ (spinorHadamard a b 1) := by rfl

/-- Bridge expressing `PDE.aknsPairMinus` through `PDE.spinorHadamard`. -/
lemma aknsPairMinus_eq_spinorHadamard (a b : Fin 2 → ℂ) :
    aknsPairMinus a b =
      Complex.I * (spinorHadamard a b 0 - starRingEnd ℂ (spinorHadamard a b 1)) := by rfl

/-- Scaling the first spinor by $i$ converts `PDE.aknsPairPlus` into
`PDE.aknsPairMinus`: $\langle i a, b \rangle_+ = \langle a, b \rangle_-$. -/
@[simp, grind =] lemma aknsPairPlus_I_smul (a b : Fin 2 → ℂ) :
    aknsPairPlus (Complex.I • a) b = aknsPairMinus a b := by
  simp only [aknsPairPlus_def, aknsPairMinus_def, Pi.smul_apply, smul_eq_mul, map_mul,
    Complex.conj_I]; ring
end AKNSPairings

private lemma contDiff_one_spinor_space {u : ℝ → ℝ → ℂ} {lam : ℂ} {ψ : ℝ → ℝ → Fin 2 → ℂ}
    (hu : ∀ t : ℝ, ContDiff ℝ 1 (u t)) (hψ : IsShiftedZSLaxEigenfunction u lam ψ)
    (t : ℝ) (i : Fin 2) : ContDiff ℝ 1 (fun y ↦ ψ t y i) := by
  have hdiff : ∀ j : Fin 2, Differentiable ℝ (fun y ↦ ψ t y j) :=
    fun j y ↦ (hψ t y j).1.differentiableAt
  have hcont : ∀ j : Fin 2, Continuous (fun y ↦ ψ t y j) := fun j ↦ (hdiff j).continuous
  rw [contDiff_one_iff_deriv]; refine ⟨hdiff i, ?_⟩
  rw [show deriv (fun y ↦ ψ t y i) = fun y ↦ (zsLaxX (u t y) lam).mulVec (ψ t y) i from
    funext fun y ↦ (hψ t y i).1.deriv]
  fin_cases i
  · dsimp only [Fin.zero_eta]
    rw [show (fun y ↦ (zsLaxX (u t y) lam).mulVec (ψ t y) 0) =
        fun y ↦ -Complex.I * lam * ψ t y 0 + Complex.I * u t y * ψ t y 1 from
      funext fun y ↦ by rw [mulVec_fin_two_zero, zsLaxX_zero_zero, zsLaxX_zero_one]]
    exact (continuous_const.mul (hcont 0)).add
      ((continuous_const.mul (hu t).continuous).mul (hcont 1))
  · dsimp only [Fin.mk_one]
    rw [show (fun y ↦ (zsLaxX (u t y) lam).mulVec (ψ t y) 1) =
        fun y ↦ Complex.I * starRingEnd ℂ (u t y) * ψ t y 0 + Complex.I * lam * ψ t y 1 from
      funext fun y ↦ by rw [mulVec_fin_two_one, zsLaxX_one_zero, zsLaxX_one_one]]
    exact ((continuous_const.mul (Complex.continuous_conj.comp (hu t).continuous)).mul
      (hcont 0)).add (continuous_const.mul (hcont 1))

private lemma aknsTopProd_pde {u : ℝ → ℝ → ℂ} {lam : ℂ} {ψ φ : ℝ → ℝ → Fin 2 → ℂ}
    (hu : ∀ t : ℝ, ContDiff ℝ 1 (u t)) (hψ : IsShiftedZSLaxEigenfunction u lam ψ)
    (hφ : IsShiftedZSLaxEigenfunction u lam φ) :
    let f : ℝ → ℝ → ℂ := fun t x ↦ ψ t x 0 * φ t x 0
    (∀ t x : ℝ, DifferentiableAt ℝ (fun s ↦ f s x) t) ∧ (∀ t : ℝ, ContDiff ℝ 2 (f t)) ∧
      ∀ t x : ℝ, Complex.I * deriv (fun s ↦ f s x) t + iteratedDeriv 2 (f t) x =
        -((4 * ‖u t x‖ ^ 2 - 2 : ℝ) : ℂ) * f t x - 2 * (u t x) ^ 2 * (ψ t x 1 * φ t x 1) := by
  intro f
  let h : ℝ → ℝ → ℂ := fun t x ↦ ψ t x 1 * φ t x 0 + ψ t x 0 * φ t x 1
  have hdf_x : ∀ t x : ℝ, HasDerivAt (f t)
      (-2 * Complex.I * lam * f t x + Complex.I * u t x * h t x) x := fun t x ↦
    ((hψ t x 0).1.mul (hφ t x 0).1).congr_deriv (by
      simp only [f, h, mulVec_fin_two_zero, zsLaxX_zero_zero, zsLaxX_zero_one]; ring)
  have hdh_x : ∀ t x : ℝ, HasDerivAt (h t)
      (2 * Complex.I * starRingEnd ℂ (u t x) * f t x +
        2 * Complex.I * u t x * (ψ t x 1 * φ t x 1)) x := fun t x ↦
    (((hψ t x 1).1.mul (hφ t x 0).1).add ((hψ t x 0).1.mul (hφ t x 1).1)).congr_deriv (by
      simp only [f, mulVec_fin_two_zero, mulVec_fin_two_one, zsLaxX_zero_zero, zsLaxX_zero_one,
        zsLaxX_one_zero, zsLaxX_one_one]; ring)
  have hdf_t : ∀ t x : ℝ, HasDerivAt (fun s ↦ f s x)
      (2 * (-2 * Complex.I * lam ^ 2 + Complex.I * (‖u t x‖ ^ 2 - 1 : ℝ)) * f t x +
        (2 * Complex.I * lam * u t x - deriv (u t) x) * h t x) t := fun t x ↦
    ((hψ t x 0).2.mul (hφ t x 0).2).congr_deriv (by
      simp only [f, h, mulVec_fin_two_zero, zsShiftedLaxT_zero_zero, zsShiftedLaxT_zero_one]; ring)
  have hf_c1 : ∀ t : ℝ, ContDiff ℝ 1 (f t) := fun t ↦
    (contDiff_one_spinor_space hu hψ t 0).mul (contDiff_one_spinor_space hu hφ t 0)
  have hh_c1 : ∀ t : ℝ, ContDiff ℝ 1 (h t) := fun t ↦
    ((contDiff_one_spinor_space hu hψ t 1).mul (contDiff_one_spinor_space hu hφ t 0)).add
      ((contDiff_one_spinor_space hu hψ t 0).mul (contDiff_one_spinor_space hu hφ t 1))
  have hder_f_eq : ∀ t : ℝ, deriv (f t) =
      fun x ↦ -2 * Complex.I * lam * f t x + Complex.I * u t x * h t x :=
    fun t ↦ funext fun x ↦ (hdf_x t x).deriv
  have hf_c2 : ∀ t : ℝ, ContDiff ℝ 2 (f t) := fun t ↦ by
    rw [show (2 : WithTop ℕ∞) = ((1 + 1 : ℕ) : WithTop ℕ∞) from rfl,
      contDiff_nat_succ_iff_contDiff_one_iteratedDeriv]
    refine ⟨hf_c1 t, ?_⟩; rw [iteratedDeriv_one, hder_f_eq t]
    exact (contDiff_const.mul (hf_c1 t)).add ((contDiff_const.mul (hu t)).mul (hh_c1 t))
  refine ⟨fun t x ↦ (hdf_t t x).differentiableAt, hf_c2, fun t x ↦ ?_⟩
  have hdu_x : HasDerivAt (u t) (deriv (u t) x) x :=
    ((hu t).differentiable one_ne_zero x).hasDerivAt
  have hdf_xx : HasDerivAt (deriv (f t))
      ((-2 * Complex.I * lam) * (-2 * Complex.I * lam * f t x + Complex.I * u t x * h t x) +
        ((Complex.I * deriv (u t) x) * h t x + (Complex.I * u t x) *
          (2 * Complex.I * starRingEnd ℂ (u t x) * f t x +
            2 * Complex.I * u t x * (ψ t x 1 * φ t x 1)))) x := by
    rw [hder_f_eq t]
    exact ((hdf_x t x).const_mul (-2 * Complex.I * lam)).fun_add
      ((hdu_x.const_mul Complex.I).fun_mul (hdh_x t x))
  rw [(hdf_t t x).deriv, iteratedDeriv_succ, iteratedDeriv_one, hdf_xx.deriv]
  push_cast; rw [coe_norm_sq_eq_mul_conj]
  linear_combination ((4 * u t x * starRingEnd ℂ (u t x) - 2) * f t x +
    2 * (u t x) ^ 2 * (ψ t x 1 * φ t x 1)) * Complex.I_mul_I

private def spinorSwapConj (v : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![starRingEnd ℂ (v 1), starRingEnd ℂ (v 0)]

private lemma isShiftedZSLaxEigenfunction_spinorSwapConj {u : ℝ → ℝ → ℂ} {lam : ℂ}
    {ψ : ℝ → ℝ → Fin 2 → ℂ} (hψ : IsShiftedZSLaxEigenfunction u lam ψ) :
    IsShiftedZSLaxEigenfunction (-u) (starRingEnd ℂ lam) (fun t x ↦ spinorSwapConj (ψ t x)) := by
  have hneg_u : IsShiftedZSLaxEigenfunction (-u) lam (fun t x ↦ ![-ψ t x 0, ψ t x 1]) := by
    intro t x i; have hdu : deriv ((-u) t) x = -deriv (u t) x := deriv.neg; fin_cases i
    · dsimp only [Fin.zero_eta, Matrix.cons_val_zero]; obtain ⟨hx0, ht0⟩ := hψ t x 0
      refine ⟨hx0.neg.congr_deriv ?_, ht0.neg.congr_deriv ?_⟩
      · simp [mulVec_fin_two_zero]; ring
      · rw [hdu]; simp [mulVec_fin_two_zero]; ring
    · dsimp only [Fin.mk_one, Matrix.cons_val_one]; obtain ⟨hx1, ht1⟩ := hψ t x 1
      refine ⟨hx1.congr_deriv ?_, ht1.congr_deriv ?_⟩
      · simp [mulVec_fin_two_one]
      · rw [hdu]; simp [mulVec_fin_two_one]; ring
  convert hneg_u.spinorConj.neg using 1
  ext t x i; fin_cases i <;> simp [spinorSwapConj, zsSpinorConj]

section AKNSSquared
variable {u : ℝ → ℝ → ℂ} {lam : ℂ} {ψ φ : ℝ → ℝ → Fin 2 → ℂ}

/-- **AKNS squared-eigenfunction symmetry theorem (background-shifted, $+$ branch)**: around any
spatially $C^1$ potential $u$, if $\psi$ and $\varphi$ solve
`PDE.IsShiftedZSLaxEigenfunction u lam` at the same spectral parameter $\lambda \in \mathbb{C}$,
then $(t, x) \mapsto \langle \psi(t, x), \varphi(t, x) \rangle_+$ solves
`PDE.IsLinearizedShiftedNLS u`. -/
theorem isLinearizedShiftedNLS_aknsPairPlus (hu : ∀ t : ℝ, ContDiff ℝ 1 (u t))
    (hψ : IsShiftedZSLaxEigenfunction u lam ψ) (hφ : IsShiftedZSLaxEigenfunction u lam φ) :
    IsLinearizedShiftedNLS u (fun t x ↦ aknsPairPlus (ψ t x) (φ t x)) := by
  obtain ⟨hf_dt, hf_c2, hf_pde⟩ := aknsTopProd_pde hu hψ hφ
  obtain ⟨hg_dt, hg_c2, hg_pde⟩ := aknsTopProd_pde (fun t ↦ (hu t).neg)
    (isShiftedZSLaxEigenfunction_spinorSwapConj hψ)
    (isShiftedZSLaxEigenfunction_spinorSwapConj hφ)
  let f : ℝ → ℝ → ℂ := fun t x ↦ ψ t x 0 * φ t x 0
  let g : ℝ → ℝ → ℂ := fun t x ↦ starRingEnd ℂ (ψ t x 1) * starRingEnd ℂ (φ t x 1)
  rw [show (fun t x ↦ aknsPairPlus (ψ t x) (φ t x)) = f + g from
    funext fun _ ↦ funext fun _ ↦ by simp only [aknsPairPlus_def, f, g, Pi.add_apply, map_mul]]
  refine isLinearizedShiftedNLS_iff.mpr
    ⟨fun t x ↦ (hf_dt t x).add (hg_dt t x), fun t ↦ (hf_c2 t).add (hg_c2 t), fun t x ↦ ?_⟩
  have hdt : deriv (fun s ↦ (f + g) s x) t = deriv (fun s ↦ f s x) t + deriv (fun s ↦ g s x) t :=
    ((hf_dt t x).hasDerivAt.fun_add (hg_dt t x).hasDerivAt).deriv
  have hdx : iteratedDeriv 2 ((f + g) t) x =
      iteratedDeriv 2 (f t) x + iteratedDeriv 2 (g t) x :=
    iteratedDeriv_add (hf_c2 t).contDiffAt (hg_c2 t).contDiffAt
  have hg_pde' : Complex.I * deriv (fun s ↦ g s x) t + iteratedDeriv 2 (g t) x =
      -((4 * ‖u t x‖ ^ 2 - 2 : ℝ) : ℂ) * g t x - 2 * (u t x) ^ 2 * starRingEnd ℂ (f t x) := by
    simpa only [g, f, spinorSwapConj, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.neg_apply,
      norm_neg, neg_sq, map_mul] using hg_pde t x
  rw [hdt, hdx, mul_add]
  have hsum : (Complex.I * deriv (fun s ↦ f s x) t + Complex.I * deriv (fun s ↦ g s x) t) +
      (iteratedDeriv 2 (f t) x + iteratedDeriv 2 (g t) x) =
      (Complex.I * deriv (fun s ↦ f s x) t + iteratedDeriv 2 (f t) x) +
        (Complex.I * deriv (fun s ↦ g s x) t + iteratedDeriv 2 (g t) x) := by ring
  rw [hsum, hf_pde t x, hg_pde']
  simp only [Pi.add_apply, g, f, map_add, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring

/-- **AKNS squared-eigenfunction symmetry theorem (background-shifted, $-$ branch)**: around any
spatially $C^1$ potential $u$, if $\psi$ and $\varphi$ solve
`PDE.IsShiftedZSLaxEigenfunction u lam`, then
$(t, x) \mapsto \langle \psi(t, x), \varphi(t, x) \rangle_-$ solves
`PDE.IsLinearizedShiftedNLS u`. -/
theorem isLinearizedShiftedNLS_aknsPairMinus (hu : ∀ t : ℝ, ContDiff ℝ 1 (u t))
    (hψ : IsShiftedZSLaxEigenfunction u lam ψ) (hφ : IsShiftedZSLaxEigenfunction u lam φ) :
    IsLinearizedShiftedNLS u (fun t x ↦ aknsPairMinus (ψ t x) (φ t x)) := by
  simpa only [Pi.smul_apply, aknsPairPlus_I_smul] using
    isLinearizedShiftedNLS_aknsPairPlus hu (hψ.smul Complex.I) hφ

/-- **AKNS squared-eigenfunction symmetry theorem (unshifted, $+$ branch)**: around any spatially
$C^1$ potential $u$, if $\psi$ and $\varphi$ solve `PDE.IsZSLaxEigenfunction u lam`, then
$(t, x) \mapsto \langle \psi(t, x), \varphi(t, x) \rangle_+$ solves `PDE.IsLinearizedNLS u`. -/
theorem isLinearizedNLS_aknsPairPlus (hu : ∀ t : ℝ, ContDiff ℝ 1 (u t))
    (hψ : IsZSLaxEigenfunction u lam ψ) (hφ : IsZSLaxEigenfunction u lam φ) :
    IsLinearizedNLS u (fun t x ↦ aknsPairPlus (ψ t x) (φ t x)) := by
  let u₀ := nlsPhaseGauge (-2) u
  let ψ₀ : ℝ → ℝ → Fin 2 → ℂ := fun t x ↦ zsSpinorPhaseGauge (-t) (ψ t x)
  let φ₀ : ℝ → ℝ → Fin 2 → ℂ := fun t x ↦ zsSpinorPhaseGauge (-t) (φ t x)
  have hu₀ : ∀ t : ℝ, ContDiff ℝ 1 (u₀ t) := fun t ↦ by
    rw [show u₀ t = fun y ↦ Complex.exp (Complex.I * ((-2 : ℝ) : ℂ) * (t : ℂ)) * u t y from
      funext fun _ ↦ nlsPhaseGauge_apply _ _ _ _]
    exact contDiff_const.mul (hu t)
  have hψ₀ : IsShiftedZSLaxEigenfunction u₀ lam ψ₀ := by
    rw [← isZSLaxEigenfunction_phaseGauge_iff]
    simpa only [u₀, ψ₀, nlsPhaseGauge_self_neg, zsSpinorPhaseGauge_self_neg] using hψ
  have hφ₀ : IsShiftedZSLaxEigenfunction u₀ lam φ₀ := by
    rw [← isZSLaxEigenfunction_phaseGauge_iff]
    simpa only [u₀, φ₀, nlsPhaseGauge_self_neg, zsSpinorPhaseGauge_self_neg] using hφ
  have hsh :=
    isLinearizedNLS_nlsPhaseGauge_iff.mpr (isLinearizedShiftedNLS_aknsPairPlus hu₀ hψ₀ hφ₀)
  have hg_eq : nlsPhaseGauge 2 (fun t x ↦ aknsPairPlus (ψ₀ t x) (φ₀ t x)) =
      fun t x ↦ aknsPairPlus (ψ t x) (φ t x) := by
    ext t x
    simp only [nlsPhaseGauge_apply, ψ₀, φ₀, aknsPairPlus_def, zsSpinorPhaseGauge_apply_zero,
      zsSpinorPhaseGauge_apply_one, Complex.ofReal_neg, map_mul, Complex.ofReal_ofNat,
      ← Complex.exp_conj, map_neg, neg_neg, Complex.conj_I, Complex.conj_ofReal]
    have hprod : Complex.exp (Complex.I * 2 * (t : ℂ)) *
        (Complex.exp (Complex.I * -(t : ℂ)) * Complex.exp (Complex.I * -(t : ℂ))) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_add]; convert Complex.exp_zero; ring
    linear_combination (ψ t x 0 * φ t x 0 +
      starRingEnd ℂ (ψ t x 1) * starRingEnd ℂ (φ t x 1)) * hprod
  simpa only [u₀, nlsPhaseGauge_self_neg, hg_eq] using hsh

/-- **AKNS squared-eigenfunction symmetry theorem (unshifted, $-$ branch)**: around any spatially
$C^1$ potential $u$, if $\psi$ and $\varphi$ solve `PDE.IsZSLaxEigenfunction u lam`, then
$(t, x) \mapsto \langle \psi(t, x), \varphi(t, x) \rangle_-$ solves `PDE.IsLinearizedNLS u`. -/
theorem isLinearizedNLS_aknsPairMinus (hu : ∀ t : ℝ, ContDiff ℝ 1 (u t))
    (hψ : IsZSLaxEigenfunction u lam ψ) (hφ : IsZSLaxEigenfunction u lam φ) :
    IsLinearizedNLS u (fun t x ↦ aknsPairMinus (ψ t x) (φ t x)) := by
  simpa only [Pi.smul_apply, aknsPairPlus_I_smul] using
    isLinearizedNLS_aknsPairPlus hu (hψ.smul Complex.I) hφ

end AKNSSquared

/-! ### 4. Non-vacuity and sharpness witnesses -/

private lemma not_isZSLaxAux_time_fst (α : ℝ) (u : ℝ → ℝ → ℂ) (lam : ℂ) :
    ¬ IsZSLaxAux α u lam (fun t _ ↦ ![(t : ℂ), (0 : ℂ)]) := fun h ↦ by
  have ht : HasDerivAt (fun s : ℝ ↦ (s : ℂ))
      ((zsLaxTAux α (u 0 0) (deriv (u 0) 0) lam).mulVec (![(0 : ℂ), (0 : ℂ)]) 0) 0 := by
    simpa only [Matrix.cons_val_zero, Complex.ofReal_zero] using (h 0 0 0).2
  have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) 0 := by
    simpa only [id_eq, Complex.ofReal_one, mul_one] using (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have h0 : (1 : ℂ) = 0 := by simpa [mulVec_fin_two_zero] using h1.unique ht
  exact one_ne_zero h0

/-- **Non-vacuity and non-tautology witnesses for Zakharov–Shabat Lax eigenfunctions**: around
$u = 1$ at $\lambda = 0$, a nowhere-vanishing spinor solves `PDE.IsShiftedZSLaxEigenfunction`,
whereas $(t, x) \mapsto (t, 0)^T$ violates both Lax predicates for every $(u, \lambda)$. -/
theorem exists_nonzero_and_not_isShiftedZSLaxEigenfunction :
    (∃ ψ : ℝ → ℝ → Fin 2 → ℂ, IsShiftedZSLaxEigenfunction (fun _ _ ↦ 1) 0 ψ ∧
      ∀ t x : ℝ, ψ t x ≠ 0) ∧
    ∀ (u : ℝ → ℝ → ℂ) (lam : ℂ),
      ∃ φ : ℝ → ℝ → Fin 2 → ℂ, ¬ IsShiftedZSLaxEigenfunction u lam φ ∧
        ¬ IsZSLaxEigenfunction u lam φ := by
  refine ⟨⟨fun _ x ↦ ![Complex.exp (Complex.I * x), Complex.exp (Complex.I * x)], ?_, ?_⟩,
    fun u lam ↦ ⟨fun t _ ↦ ![(t : ℂ), (0 : ℂ)],
      fun h ↦ not_isZSLaxAux_time_fst (-1) u lam (isShiftedZSLaxEigenfunction_iff_aux.mp h),
      fun h ↦ not_isZSLaxAux_time_fst 0 u lam (isZSLaxEigenfunction_iff_aux.mp h)⟩⟩
  · intro t x i
    have hdx : HasDerivAt (fun y : ℝ ↦ Complex.exp (Complex.I * (y : ℂ)))
        (Complex.I * Complex.exp (Complex.I * (x : ℂ))) x := by
      simpa only [Complex.ofReal_one, mul_one] using hasDerivAt_cexp_I_freq 1 x
    fin_cases i <;> refine ⟨hdx.congr_deriv ?_, (hasDerivAt_const t _).congr_deriv ?_⟩ <;>
      simp [mulVec_fin_two_zero, mulVec_fin_two_one, deriv_const]
  · intro t x h0; exact Complex.exp_ne_zero (Complex.I * x) (congrFun h0 0)

end PDE

end
