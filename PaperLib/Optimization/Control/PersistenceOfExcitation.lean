module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuous-Time Persistence of Excitation and RLS Information Integrals

This module formalizes continuous-time persistence of excitation (PE) for vector-valued signals
$\omega : \mathbb{R} \to (n \to \mathbb{R})$ over arbitrary finite index types $n$, together with
the variation-of-constants information matrix integral
$$Q(t) = e^{-\beta t} Q_0 + \int_0^t e^{-\beta (t - \tau)} \omega(\tau)\omega(\tau)^\top \, d\tau$$
solving $\dot{Q} = -\beta Q + \omega\omega^\top$, matrix-inverse differentiation along covariance
updates $\dot{P} = \beta P - P\omega\omega^\top P$, and uniform lower and upper quadratic bounds
on $Q(t)$ and $P(t) = Q(t)^{-1}$ under persistence of excitation and signal boundedness.

## Main declarations

* **Persistence of excitation**: `Matrix.IsContinuousPersistentlyExciting`,
  `Matrix.isContinuousPersistentlyExciting_def`, `Matrix.isContinuousPersistentlyExciting_iff`.
* **RLS information matrix integral**: `Matrix.rlsInfoIntegral`, `Matrix.rlsInfoIntegral_def`,
  `Matrix.rlsInfoIntegral_zero`, `Matrix.isSymm_rlsInfoIntegral`,
  `Matrix.posDef_rlsInfoIntegral`, `Matrix.hasDerivAt_rlsInfoIntegral`.
* **Matrix inverse derivatives**: `Matrix.hasDerivAt_inv`, `Matrix.hasDerivAt_inv_of_rlsCov`.
* **Uniform PE and boundedness estimates**:
  `Matrix.rlsInfoIntegral_ge_of_isContinuousPersistentlyExciting`,
  `Matrix.rlsInfoIntegral_le_of_bounded`, `Matrix.inv_rlsInfoIntegral_bounds`.
* **Witnesses**: `Matrix.planarHarmonicSig`, `Matrix.constUnitSig`,
  `Matrix.isContinuousPersistentlyExciting_cos_sin`, and
  `Matrix.not_isContinuousPersistentlyExciting_const`.

## References

* Nursefa Zengin, Baris Fidan, Ladan Khoshnevisan, *Lyapunov Analysis of Least Squares Based
  Direct Adaptive Control*, arXiv:2007.08578 (2020) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set

namespace Matrix

/-! ### 1. Continuous-time persistence of excitation -/

section PE

variable {n : Type*} [Fintype n]

/-- A real vector-valued signal `ω : ℝ → (n → ℝ)` is *continuously persistently exciting* with
excitation level `α₀ > 0` and window length `T₀ > 0` if for every `t ≥ 0` and every direction
`v : n → ℝ`,
$$\alpha_0 T_0 (v \cdot v) \le \int_t^{t + T_0} (\omega(\tau) \cdot v)^2 \, d\tau.$$ -/
@[expose] def IsContinuousPersistentlyExciting (ω : ℝ → n → ℝ) (α₀ T₀ : ℝ) : Prop :=
  0 < α₀ ∧ 0 < T₀ ∧
    ∀ t : ℝ, 0 ≤ t → ∀ v : n → ℝ,
      α₀ * T₀ * (v ⬝ᵥ v) ≤ ∫ τ in t..(t + T₀), (ω τ ⬝ᵥ v) ^ 2

/-- Definitional formula for `Matrix.IsContinuousPersistentlyExciting`. -/
theorem isContinuousPersistentlyExciting_def (ω : ℝ → n → ℝ) (α₀ T₀ : ℝ) :
    IsContinuousPersistentlyExciting ω α₀ T₀ =
      (0 < α₀ ∧ 0 < T₀ ∧
        ∀ t : ℝ, 0 ≤ t → ∀ v : n → ℝ,
          α₀ * T₀ * (v ⬝ᵥ v) ≤ ∫ τ in t..(t + T₀), (ω τ ⬝ᵥ v) ^ 2) := rfl

/-- Characterization of `Matrix.IsContinuousPersistentlyExciting`. -/
@[simp]
theorem isContinuousPersistentlyExciting_iff {ω : ℝ → n → ℝ} {α₀ T₀ : ℝ} :
    IsContinuousPersistentlyExciting ω α₀ T₀ ↔
      0 < α₀ ∧ 0 < T₀ ∧
        ∀ t : ℝ, 0 ≤ t → ∀ v : n → ℝ,
          α₀ * T₀ * (v ⬝ᵥ v) ≤ ∫ τ in t..(t + T₀), (ω τ ⬝ᵥ v) ^ 2 := Iff.rfl

end PE

/-! ### 2. Continuous-time RLS information matrix integral and derivatives -/

section RLSInfo

open scoped Matrix.Norms.L2Operator

/-- Variation-of-constants information matrix integral
$$Q(t) = e^{-\beta t} Q_0 + \int_0^t e^{-\beta (t - \tau)} \omega(\tau)\omega(\tau)^\top \, d\tau$$
solving $\dot{Q}(t) = -\beta Q(t) + \omega(t)\omega(t)^\top$ with initial condition $Q(0) = Q_0$. -/
@[expose] noncomputable def rlsInfoIntegral {n : Type*} [Fintype n] [DecidableEq n]
    (Q₀ : Matrix n n ℝ) (ω : ℝ → n → ℝ) (β t : ℝ) : Matrix n n ℝ :=
  Real.exp (-β * t) • Q₀ +
    ∫ τ in (0 : ℝ)..t, Real.exp (-β * (t - τ)) • vecMulVec (ω τ) (ω τ)

/-- Definitional formula for `Matrix.rlsInfoIntegral`. -/
theorem rlsInfoIntegral_def {n : Type*} [Fintype n] [DecidableEq n] (Q₀ : Matrix n n ℝ)
    (ω : ℝ → n → ℝ) (β t : ℝ) :
    rlsInfoIntegral Q₀ ω β t =
      Real.exp (-β * t) • Q₀ +
        ∫ τ in (0 : ℝ)..t, Real.exp (-β * (t - τ)) • vecMulVec (ω τ) (ω τ) := rfl

/-- At `t = 0`, `Matrix.rlsInfoIntegral` equals the initial information matrix `Q₀`. -/
@[simp]
theorem rlsInfoIntegral_zero {n : Type*} [Fintype n] [DecidableEq n] (Q₀ : Matrix n n ℝ)
    (ω : ℝ → n → ℝ) (β : ℝ) :
    rlsInfoIntegral Q₀ ω β 0 = Q₀ := by
  simp [rlsInfoIntegral_def]

private def entryCLM {n : Type*} (i j : n) :
    Matrix n n ℝ →L[ℝ] ℝ :=
  { toFun := fun M ↦ M i j
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := (continuous_apply j).comp (continuous_apply i) }

private def quadFormCLM {n : Type*} [Fintype n] (v : n → ℝ) :
    Matrix n n ℝ →L[ℝ] ℝ :=
  { toFun := fun M ↦ v ⬝ᵥ (M *ᵥ v)
    map_add' := fun M N ↦ by rw [Matrix.add_mulVec, dotProduct_add]
    map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec, dotProduct_smul]
    cont := Continuous.dotProduct continuous_const (continuous_id.matrix_mulVec continuous_const) }

private lemma dotProduct_vecMulVec_self_mulVec {n : Type*} [Fintype n] (u v : n → ℝ) :
    v ⬝ᵥ (vecMulVec u u *ᵥ v) = (u ⬝ᵥ v) ^ 2 := by
  rw [vecMulVec_mulVec]
  simp [dotProduct_smul, dotProduct_comm, sq]

private lemma continuous_vecMulVec_self {n : Type*} {ω : ℝ → n → ℝ} (hω : Continuous ω) :
    Continuous (fun τ : ℝ ↦ vecMulVec (ω τ) (ω τ)) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [vecMulVec_apply]
  exact ((continuous_apply i).comp hω).mul ((continuous_apply j).comp hω)

private lemma continuous_exp_smul_vecMulVec {n : Type*} {ω : ℝ → n → ℝ} (hω : Continuous ω)
    (β t : ℝ) :
    Continuous (fun τ : ℝ ↦ Real.exp (-β * (t - τ)) • vecMulVec (ω τ) (ω τ)) :=
  (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).smul
    (continuous_vecMulVec_self hω)

private lemma rlsInfoIntegral_eq_exp_smul_add {n : Type*} [Fintype n] [DecidableEq n]
    (Q₀ : Matrix n n ℝ) (ω : ℝ → n → ℝ) (β t : ℝ) :
    rlsInfoIntegral Q₀ ω β t =
      Real.exp (-β * t) •
        (Q₀ + ∫ τ in (0 : ℝ)..t, Real.exp (β * τ) • vecMulVec (ω τ) (ω τ)) := by
  rw [rlsInfoIntegral_def, smul_add, add_right_inj]
  have hcongr : (fun τ : ℝ ↦ Real.exp (-β * (t - τ)) • vecMulVec (ω τ) (ω τ)) =
      (fun τ : ℝ ↦ Real.exp (-β * t) • (Real.exp (β * τ) • vecMulVec (ω τ) (ω τ))) := by
    ext τ
    rw [smul_smul, ← Real.exp_add, show -β * t + β * τ = -β * (t - τ) by ring]
  rw [hcongr, intervalIntegral.integral_smul]

/-- Symmetry of `Matrix.rlsInfoIntegral` when `Q₀` is symmetric and `ω` is continuous. -/
theorem isSymm_rlsInfoIntegral {n : Type*} [Fintype n] [DecidableEq n] {Q₀ : Matrix n n ℝ}
    (hQ₀ : Q₀.IsSymm) {ω : ℝ → n → ℝ} (hω : Continuous ω) (β t : ℝ) :
    (rlsInfoIntegral Q₀ ω β t).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, rlsInfoIntegral_def, Matrix.add_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  have hsym0 : Q₀ j i = Q₀ i j := hQ₀.apply i j
  have hint := (continuous_exp_smul_vecMulVec hω β t).intervalIntegrable (μ := volume) 0 t
  have hij := ((entryCLM i j).intervalIntegral_comp_comm hint).symm
  have hji := ((entryCLM j i).intervalIntegral_comp_comm hint).symm
  rw [hsym0]
  congr 1
  refine hji.trans ((intervalIntegral.integral_congr fun τ _ ↦ ?_).trans hij.symm)
  change Real.exp (-β * (t - τ)) * (ω τ j * ω τ i) = Real.exp (-β * (t - τ)) * (ω τ i * ω τ j)
  ring

/-- Positive definiteness of `Matrix.rlsInfoIntegral Q₀ ω β t` for all `t ≥ 0` whenever `Q₀` is
positive definite and `ω` is continuous. -/
theorem posDef_rlsInfoIntegral {n : Type*} [Fintype n] [DecidableEq n] {Q₀ : Matrix n n ℝ}
    (hQ₀ : Q₀.PosDef) {ω : ℝ → n → ℝ} (hω : Continuous ω) (β : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (rlsInfoIntegral Q₀ ω β t).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_iff_isSymm.mpr (isSymm_rlsInfoIntegral hQ₀.1 hω β t), fun v hv ↦ ?_⟩
  rw [star_trivial, rlsInfoIntegral_def, Matrix.add_mulVec, dotProduct_add,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have h1 : 0 < Real.exp (-β * t) * (v ⬝ᵥ (Q₀ *ᵥ v)) :=
    mul_pos (Real.exp_pos _) (by simpa [star_trivial] using hQ₀.dotProduct_mulVec_pos hv)
  have hint := (continuous_exp_smul_vecMulVec hω β t).intervalIntegrable (μ := volume) 0 t
  have hcomm : v ⬝ᵥ ((∫ τ in (0 : ℝ)..t, Real.exp (-β * (t - τ)) • vecMulVec (ω τ) (ω τ)) *ᵥ v) =
      ∫ τ in (0 : ℝ)..t, Real.exp (-β * (t - τ)) * (ω τ ⬝ᵥ v) ^ 2 := by
    refine ((quadFormCLM v).intervalIntegral_comp_comm hint).symm.trans
      (intervalIntegral.integral_congr fun τ _ ↦ ?_)
    simp [quadFormCLM, dotProduct_vecMulVec_self_mulVec]
  rw [hcomm]
  have h2 : 0 ≤ ∫ τ in (0 : ℝ)..t, Real.exp (-β * (t - τ)) * (ω τ ⬝ᵥ v) ^ 2 :=
    intervalIntegral.integral_nonneg ht fun τ _ ↦ mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
  linarith

/-- Differentiation identity for `Matrix.rlsInfoIntegral`:
$$\frac{d}{dt} Q(t) = -\beta Q(t) + \omega(t)\omega(t)^\top.$$ -/
theorem hasDerivAt_rlsInfoIntegral {n : Type*} [Fintype n] [DecidableEq n]
    (Q₀ : Matrix n n ℝ) {ω : ℝ → n → ℝ} (hω : Continuous ω) (β t : ℝ) :
    HasDerivAt (rlsInfoIntegral Q₀ ω β)
      (-β • rlsInfoIntegral Q₀ ω β t + vecMulVec (ω t) (ω t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-β * s)) (-β * Real.exp (-β * t)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -β * s) (-β) t := by
      simpa using (hasDerivAt_id t).const_mul (-β)
    refine ((Real.hasDerivAt_exp (-β * t)).comp t hlin).congr_deriv ?_
    ring
  let f : ℝ → Matrix n n ℝ := fun τ ↦ Real.exp (β * τ) • vecMulVec (ω τ) (ω τ)
  have hf_cont : Continuous f :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (continuous_vecMulVec_self hω)
  have h2 : HasDerivAt
      (fun s : ℝ ↦ Q₀ + ∫ τ in (0 : ℝ)..s, f τ) (f t) t := by
    have hi := intervalIntegral.integral_hasDerivAt_right
      (hf_cont.intervalIntegrable (μ := volume) 0 t)
      hf_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hf_cont.continuousAt
    exact hi.const_add Q₀
  have hprod : HasDerivAt
      (fun s : ℝ ↦ Real.exp (-β * s) • (Q₀ + ∫ τ in (0 : ℝ)..s, f τ))
      (Real.exp (-β * t) • f t + (-β * Real.exp (-β * t)) • (Q₀ + ∫ τ in (0 : ℝ)..t, f τ)) t :=
    h1.smul h2
  have hfun : (fun s : ℝ ↦ Real.exp (-β * s) • (Q₀ + ∫ τ in (0 : ℝ)..s, f τ)) =
      rlsInfoIntegral Q₀ ω β :=
    (funext (rlsInfoIntegral_eq_exp_smul_add Q₀ ω β)).symm
  rw [hfun] at hprod
  refine hprod.congr_deriv ?_
  rw [rlsInfoIntegral_eq_exp_smul_add Q₀ ω β t]
  dsimp only [f]
  rw [smul_add, smul_smul, smul_smul, ← Real.exp_add]
  have hexp0 : -β * t + β * t = 0 := by ring
  rw [hexp0, Real.exp_zero, one_smul, add_comm]
  congr 1
  rw [← smul_add, mul_comm (-β) (Real.exp (-β * t))]

end RLSInfo

section MatrixInvDeriv

open scoped Matrix.Norms.L2Operator

/-- Derivative of the matrix inverse $t \mapsto P(t)^{-1}$:
$$\frac{d}{dt}\bigl(P(t)^{-1}\bigr) = -P(t)^{-1} \dot{P}(t) P(t)^{-1}.$$ -/
theorem hasDerivAt_inv {n : Type*} [Fintype n] [DecidableEq n] {P : ℝ → Matrix n n ℝ}
    {P' : Matrix n n ℝ} {t : ℝ} (hP : HasDerivAt P P' t) (hunit : IsUnit (P t)) :
    HasDerivAt (fun s : ℝ ↦ (P s)⁻¹) (-(P t)⁻¹ * P' * (P t)⁻¹) t := by
  let u : (Matrix n n ℝ)ˣ := hunit.unit
  have hu : (u : Matrix n n ℝ) = P t := IsUnit.unit_spec hunit
  have hi := (hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt_of_eq t hP hu
  have hfun : Ring.inverse ∘ P = fun s : ℝ ↦ (P s)⁻¹ := by
    ext s i j
    exact congrFun (congrFun (Matrix.nonsing_inv_eq_ringInverse (P s)).symm i) j
  rw [hfun] at hi
  refine hi.congr_deriv ?_
  simp [Matrix.nonsing_inv_eq_ringInverse, hu, neg_mul, Matrix.mul_assoc]

/-- If $P(t)$ is invertible at time $t$ and satisfies the RLS covariance update
$\dot{P}(t) = \beta P(t) - P(t) \omega(t) \omega(t)^\top P(t)$, then $Q(t) = P(t)^{-1}$ satisfies
$$\dot{Q}(t) = -\beta Q(t) + \omega(t)\omega(t)^\top.$$ -/
theorem hasDerivAt_inv_of_rlsCov {n : Type*} [Fintype n] [DecidableEq n]
    {P : ℝ → Matrix n n ℝ} {ω : ℝ → n → ℝ} {β t : ℝ} (hunit : IsUnit (P t))
    (hP_deriv : HasDerivAt P (β • P t - P t * vecMulVec (ω t) (ω t) * P t) t) :
    HasDerivAt (fun s : ℝ ↦ (P s)⁻¹) (-β • (P t)⁻¹ + vecMulVec (ω t) (ω t)) t := by
  refine (hasDerivAt_inv hP_deriv hunit).congr_deriv ?_
  let u : (Matrix n n ℝ)ˣ := hunit.unit
  have hu : (u : Matrix n n ℝ) = P t := IsUnit.unit_spec hunit
  have hPin : (P t)⁻¹ * P t = 1 := by
    rw [← hu, nonsing_inv_eq_ringInverse, Ring.inverse_unit]
    exact Units.inv_mul u
  have hPout : P t * (P t)⁻¹ = 1 := by
    rw [← hu, nonsing_inv_eq_ringInverse, Ring.inverse_unit]
    exact Units.mul_inv u
  have h1 : (P t)⁻¹ * (β • P t) * (P t)⁻¹ = β • (P t)⁻¹ := by
    rw [Matrix.mul_smul, hPin, smul_one_mul]
  have h2 : (P t)⁻¹ * (P t * vecMulVec (ω t) (ω t) * P t) * (P t)⁻¹ =
      vecMulVec (ω t) (ω t) := by
    calc (P t)⁻¹ * (P t * vecMulVec (ω t) (ω t) * P t) * (P t)⁻¹
        = ((P t)⁻¹ * P t) * vecMulVec (ω t) (ω t) * (P t * (P t)⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = vecMulVec (ω t) (ω t) := by rw [hPin, hPout, one_mul, mul_one]
  calc -(P t)⁻¹ * (β • P t - P t * vecMulVec (ω t) (ω t) * P t) * (P t)⁻¹
      = -((P t)⁻¹ * (β • P t - P t * vecMulVec (ω t) (ω t) * P t) * (P t)⁻¹) := by
        rw [neg_mul, neg_mul]
    _ = -((P t)⁻¹ * (β • P t) * (P t)⁻¹ -
          (P t)⁻¹ * (P t * vecMulVec (ω t) (ω t) * P t) * (P t)⁻¹) := by
        rw [Matrix.mul_sub, Matrix.sub_mul]
    _ = -(β • (P t)⁻¹ - vecMulVec (ω t) (ω t)) := by rw [h1, h2]
    _ = -β • (P t)⁻¹ + vecMulVec (ω t) (ω t) := by
        rw [neg_sub, sub_eq_add_neg, add_comm, neg_smul]

end MatrixInvDeriv

/-! ### 3. Uniform quadratic bounds under persistence of excitation and boundedness -/

section Bounds

open scoped Matrix.Norms.L2Operator

private lemma dotProduct_self_nonneg {n : Type*} [Fintype n] (v : n → ℝ) : 0 ≤ v ⬝ᵥ v := by
  simp only [dotProduct]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

private lemma dotProduct_sq_le_mul {n : Type*} [Fintype n] (u v : n → ℝ) :
    (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  simpa only [dotProduct, sq] using
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v)

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma quadForm_rlsInfoIntegral {Q₀ : Matrix n n ℝ} {ω : ℝ → n → ℝ}
    (hω : Continuous ω) (β t : ℝ) (v : n → ℝ) :
    v ⬝ᵥ (rlsInfoIntegral Q₀ ω β t *ᵥ v) =
      Real.exp (-β * t) * (v ⬝ᵥ (Q₀ *ᵥ v)) +
        ∫ τ in (0 : ℝ)..t, Real.exp (-β * (t - τ)) * (ω τ ⬝ᵥ v) ^ 2 := by
  rw [rlsInfoIntegral_def, Matrix.add_mulVec, dotProduct_add,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  have hint := (continuous_exp_smul_vecMulVec hω β t).intervalIntegrable (μ := volume) 0 t
  refine ((quadFormCLM v).intervalIntegral_comp_comm hint).symm.trans
    (intervalIntegral.integral_congr fun τ _ ↦ ?_)
  simp [quadFormCLM, dotProduct_vecMulVec_self_mulVec]

/-- **Uniform lower quadratic bound on $Q(t)$ under persistence of excitation**: if $Q_0$ satisfies
$v^\top Q_0 v \ge q_{\min} (v \cdot v)$ with $q_{\min} > 0$, $\beta \ge 0$, and $\omega$ is
continuous and persistently exciting with parameters $\alpha_0, T_0 > 0$, then for every $t \ge 0$
and $v : n \to \mathbb{R}$,
$$v^\top Q(t) v \ge \min\{\alpha_0 T_0,\, q_{\min}\} e^{-\beta T_0} (v \cdot v).$$ -/
theorem rlsInfoIntegral_ge_of_isContinuousPersistentlyExciting
    {Q₀ : Matrix n n ℝ} {qmin : ℝ} (hqmin : 0 < qmin)
    (hQ₀_lb : ∀ v : n → ℝ, qmin * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Q₀ *ᵥ v))
    {ω : ℝ → n → ℝ} (hω : Continuous ω) {α₀ T₀ : ℝ}
    (hpe : IsContinuousPersistentlyExciting ω α₀ T₀)
    {β : ℝ} (hβ : 0 ≤ β) {t : ℝ} (ht : 0 ≤ t) (v : n → ℝ) :
    min (α₀ * T₀) qmin * Real.exp (-β * T₀) * (v ⬝ᵥ v) ≤
      v ⬝ᵥ (rlsInfoIntegral Q₀ ω β t *ᵥ v) := by
  obtain ⟨hα₀, hT₀, hpe_bound⟩ := hpe
  rw [quadForm_rlsInfoIntegral hω β t v]
  have hvv : 0 ≤ v ⬝ᵥ v := dotProduct_self_nonneg v
  have hQ₀_nn : 0 ≤ v ⬝ᵥ (Q₀ *ᵥ v) :=
    (mul_nonneg hqmin.le hvv).trans (hQ₀_lb v)
  have hint_nn : ∀ a b : ℝ, a ≤ b →
      0 ≤ ∫ τ in a..b, Real.exp (-β * (t - τ)) * (ω τ ⬝ᵥ v) ^ 2 :=
    fun a b hab ↦ intervalIntegral.integral_nonneg hab fun τ _ ↦
      mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
  rcases le_total t T₀ with htT₀ | hT₀t
  · have hexp_le : Real.exp (-β * T₀) ≤ Real.exp (-β * t) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h1 : qmin * Real.exp (-β * T₀) * (v ⬝ᵥ v) ≤
        Real.exp (-β * t) * (v ⬝ᵥ (Q₀ *ᵥ v)) := by
      calc qmin * Real.exp (-β * T₀) * (v ⬝ᵥ v)
          = Real.exp (-β * T₀) * (qmin * (v ⬝ᵥ v)) := by ring
        _ ≤ Real.exp (-β * T₀) * (v ⬝ᵥ (Q₀ *ᵥ v)) :=
          mul_le_mul_of_nonneg_left (hQ₀_lb v) (Real.exp_nonneg _)
        _ ≤ Real.exp (-β * t) * (v ⬝ᵥ (Q₀ *ᵥ v)) :=
          mul_le_mul_of_nonneg_right hexp_le hQ₀_nn
    have hmin : min (α₀ * T₀) qmin * Real.exp (-β * T₀) * (v ⬝ᵥ v) ≤
        qmin * Real.exp (-β * T₀) * (v ⬝ᵥ v) := by
      have hmin_le : min (α₀ * T₀) qmin ≤ qmin := min_le_right _ _
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hmin_le (Real.exp_nonneg _)) hvv
    linarith [hint_nn 0 t ht]
  · let g : ℝ → ℝ := fun τ ↦ Real.exp (-β * (t - τ)) * (ω τ ⬝ᵥ v) ^ 2
    have hdot_cont : Continuous (fun τ : ℝ ↦ (ω τ ⬝ᵥ v) ^ 2) :=
      (Continuous.dotProduct hω continuous_const).pow 2
    have hg_cont : Continuous g :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
        hdot_cont
    have hsplit : ∫ τ in (0 : ℝ)..t, g τ =
        (∫ τ in (0 : ℝ)..(t - T₀), g τ) + ∫ τ in (t - T₀)..t, g τ :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable 0 (t - T₀))
        (hg_cont.intervalIntegrable (t - T₀) t)).symm
    have htail_lb : Real.exp (-β * T₀) * ∫ τ in (t - T₀)..t, (ω τ ⬝ᵥ v) ^ 2 ≤
        ∫ τ in (t - T₀)..t, g τ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (μ := volume) (by linarith)
        ((hdot_cont.intervalIntegrable (t - T₀) t).const_mul _)
        (hg_cont.intervalIntegrable (t - T₀) t) fun τ hτ ↦ ?_
      have hexp_le : Real.exp (-β * T₀) ≤ Real.exp (-β * (t - τ)) :=
        Real.exp_le_exp.mpr (by nlinarith [hτ.1])
      exact mul_le_mul_of_nonneg_right hexp_le (sq_nonneg _)
    have hpe_sub := hpe_bound (t - T₀) (by linarith) v
    have hshift : (t - T₀) + T₀ = t := sub_add_cancel t T₀
    rw [hshift] at hpe_sub
    have hmin_le : min (α₀ * T₀) qmin ≤ α₀ * T₀ := min_le_left _ _
    have h2 : min (α₀ * T₀) qmin * Real.exp (-β * T₀) * (v ⬝ᵥ v) ≤
        ∫ τ in (t - T₀)..t, g τ := by
      calc min (α₀ * T₀) qmin * Real.exp (-β * T₀) * (v ⬝ᵥ v)
          ≤ α₀ * T₀ * Real.exp (-β * T₀) * (v ⬝ᵥ v) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hmin_le (Real.exp_nonneg _)) hvv
        _ = Real.exp (-β * T₀) * (α₀ * T₀ * (v ⬝ᵥ v)) := by ring
        _ ≤ Real.exp (-β * T₀) * ∫ τ in (t - T₀)..t, (ω τ ⬝ᵥ v) ^ 2 :=
            mul_le_mul_of_nonneg_left hpe_sub (Real.exp_nonneg _)
        _ ≤ ∫ τ in (t - T₀)..t, g τ := htail_lb
    have h0_nn : 0 ≤ Real.exp (-β * t) * (v ⬝ᵥ (Q₀ *ᵥ v)) :=
      mul_nonneg (Real.exp_nonneg _) hQ₀_nn
    have hfirst_nn : 0 ≤ ∫ τ in (0 : ℝ)..(t - T₀), g τ := hint_nn 0 (t - T₀) (by linarith)
    change Real.exp (-β * t) * (v ⬝ᵥ (Q₀ *ᵥ v)) + ∫ τ in (0 : ℝ)..t, g τ ≥ _
    linarith

/-- **Uniform upper quadratic bound on $Q(t)$ under regressor boundedness**: if $Q_0$ satisfies
$v^\top Q_0 v \le q_{\max} (v \cdot v)$ with $0 \le q_{\max}$, $\beta > 0$, and $\omega$ is
continuous with $\omega(\tau) \cdot \omega(\tau) \le B$ for all $\tau \ge 0$ ($0 \le B$), then
for every $t \ge 0$ and $v : n \to \mathbb{R}$,
$$v^\top Q(t) v \le \left(q_{\max} + \frac{B}{\beta}\right) (v \cdot v).$$ -/
theorem rlsInfoIntegral_le_of_bounded
    {Q₀ : Matrix n n ℝ} {qmax : ℝ} (hqmax : 0 ≤ qmax)
    (hQ₀_ub : ∀ v : n → ℝ, v ⬝ᵥ (Q₀ *ᵥ v) ≤ qmax * (v ⬝ᵥ v))
    {ω : ℝ → n → ℝ} (hω : Continuous ω) {B : ℝ} (hB : 0 ≤ B)
    (hω_bd : ∀ τ : ℝ, 0 ≤ τ → ω τ ⬝ᵥ ω τ ≤ B)
    {β : ℝ} (hβ : 0 < β) {t : ℝ} (ht : 0 ≤ t) (v : n → ℝ) :
    v ⬝ᵥ (rlsInfoIntegral Q₀ ω β t *ᵥ v) ≤ (qmax + B / β) * (v ⬝ᵥ v) := by
  rw [quadForm_rlsInfoIntegral hω β t v]
  have hvv : 0 ≤ v ⬝ᵥ v := dotProduct_self_nonneg v
  have hQ₀_ub_nn : 0 ≤ qmax * (v ⬝ᵥ v) := mul_nonneg hqmax hvv
  have hexp_le_one : Real.exp (-β * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have h1 : Real.exp (-β * t) * (v ⬝ᵥ (Q₀ *ᵥ v)) ≤ qmax * (v ⬝ᵥ v) := by
    calc Real.exp (-β * t) * (v ⬝ᵥ (Q₀ *ᵥ v))
        ≤ Real.exp (-β * t) * (qmax * (v ⬝ᵥ v)) :=
          mul_le_mul_of_nonneg_left (hQ₀_ub v) (Real.exp_nonneg _)
      _ ≤ 1 * (qmax * (v ⬝ᵥ v)) :=
          mul_le_mul_of_nonneg_right hexp_le_one hQ₀_ub_nn
      _ = qmax * (v ⬝ᵥ v) := one_mul _
  let g : ℝ → ℝ := fun τ ↦ Real.exp (-β * (t - τ)) * (ω τ ⬝ᵥ v) ^ 2
  let h : ℝ → ℝ := fun τ ↦ (B * (v ⬝ᵥ v)) * Real.exp (-β * (t - τ))
  have hg_cont : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
      ((Continuous.dotProduct hω continuous_const).pow 2)
  have hh_cont : Continuous h :=
    continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
  have h2 : ∫ τ in (0 : ℝ)..t, g τ ≤ (B / β) * (v ⬝ᵥ v) := by
    have hmono : ∫ τ in (0 : ℝ)..t, g τ ≤ ∫ τ in (0 : ℝ)..t, h τ := by
      refine intervalIntegral.integral_mono_on (μ := volume) ht (hg_cont.intervalIntegrable 0 t)
        (hh_cont.intervalIntegrable 0 t) fun τ hτ ↦ ?_
      have hcs : (ω τ ⬝ᵥ v) ^ 2 ≤ B * (v ⬝ᵥ v) :=
        (dotProduct_sq_le_mul (ω τ) v).trans
          (mul_le_mul_of_nonneg_right (hω_bd τ hτ.1) hvv)
      dsimp only [g, h]
      rw [mul_comm (B * (v ⬝ᵥ v))]
      exact mul_le_mul_of_nonneg_left hcs (Real.exp_nonneg _)
    have heval : ∫ τ in (0 : ℝ)..t, h τ =
        (B * (v ⬝ᵥ v)) * ((1 - Real.exp (-β * t)) / β) := by
      dsimp only [h]
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hderiv : ∀ τ ∈ uIcc (0 : ℝ) t,
          HasDerivAt (fun s : ℝ ↦ Real.exp (-β * (t - s)) / β)
            (Real.exp (-β * (t - τ))) τ := fun τ _ ↦ by
        have hlin : HasDerivAt (fun s : ℝ ↦ -β * (t - s)) β τ := by
          have hs : HasDerivAt (fun s : ℝ ↦ t - s) (-1) τ := by
            simpa using (hasDerivAt_id τ).const_sub t
          simpa using hs.const_mul (-β)
        refine (((Real.hasDerivAt_exp (-β * (t - τ))).comp τ hlin).div_const β).congr_deriv ?_
        field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable 0 t)]
      simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]
      field_simp
    have hfrac_le : (1 - Real.exp (-β * t)) / β ≤ 1 / β := by
      apply div_le_div_of_nonneg_right _ hβ.le
      linarith [Real.exp_pos (-β * t)]
    calc ∫ τ in (0 : ℝ)..t, g τ
        ≤ (B * (v ⬝ᵥ v)) * ((1 - Real.exp (-β * t)) / β) := hmono.trans_eq heval
      _ ≤ (B * (v ⬝ᵥ v)) * (1 / β) :=
          mul_le_mul_of_nonneg_left hfrac_le (mul_nonneg hB hvv)
      _ = (B / β) * (v ⬝ᵥ v) := by ring
  change Real.exp (-β * t) * (v ⬝ᵥ (Q₀ *ᵥ v)) + ∫ τ in (0 : ℝ)..t, g τ ≤ _
  linarith

/-- **Quadratic bounds on the inverse matrix $Q^{-1}$**: if $Q$ is symmetric positive definite and
satisfies $\gamma_1 (w \cdot w) \le w^\top Q w \le \gamma_2 (w \cdot w)$ for all
$w : n \to \mathbb{R}$ with $0 < \gamma_1$ and $0 < \gamma_2$, then for every
$v : n \to \mathbb{R}$,
$$\gamma_2^{-1} (v \cdot v) \le v^\top Q^{-1} v \le \gamma_1^{-1} (v \cdot v).$$ -/
theorem inv_rlsInfoIntegral_bounds {Q : Matrix n n ℝ} (hQ : Q.PosDef)
    {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hlb : ∀ w : n → ℝ, γ₁ * (w ⬝ᵥ w) ≤ w ⬝ᵥ (Q *ᵥ w))
    (hub : ∀ w : n → ℝ, w ⬝ᵥ (Q *ᵥ w) ≤ γ₂ * (w ⬝ᵥ w))
    (v : n → ℝ) :
    γ₂⁻¹ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Q⁻¹ *ᵥ v) ∧ v ⬝ᵥ (Q⁻¹ *ᵥ v) ≤ γ₁⁻¹ * (v ⬝ᵥ v) := by
  let u : (Matrix n n ℝ)ˣ := hQ.isUnit.unit
  have hu : (u : Matrix n n ℝ) = Q := IsUnit.unit_spec hQ.isUnit
  have hQQinv : Q * Q⁻¹ = 1 := by
    rw [← hu, nonsing_inv_eq_ringInverse, Ring.inverse_unit]
    exact Units.mul_inv u
  have hQ_symm : Q.IsSymm := hQ.1
  have hQ_nonneg : ∀ z : n → ℝ, 0 ≤ z ⬝ᵥ (Q *ᵥ z) := fun z ↦ by
    simpa [star_trivial] using hQ.posSemidef.dotProduct_mulVec_nonneg z
  have hsym_bilin : ∀ a b : n → ℝ, a ⬝ᵥ (Q *ᵥ b) = b ⬝ᵥ (Q *ᵥ a) := fun a b ↦ by
    rw [dotProduct_mulVec, ← vecMul_transpose, hQ_symm.eq, dotProduct_comm]
  let w : n → ℝ := Q⁻¹ *ᵥ v
  have hQw : Q *ᵥ w = v := by
    dsimp only [w]
    rw [mulVec_mulVec, hQQinv, one_mulVec]
  have hwQw : w ⬝ᵥ (Q *ᵥ w) = v ⬝ᵥ (Q⁻¹ *ᵥ v) := by
    rw [hQw, dotProduct_comm]
  constructor
  · let z : n → ℝ := w - γ₂⁻¹ • v
    have hz : 0 ≤ z ⬝ᵥ (Q *ᵥ z) := hQ_nonneg z
    have hexpand : z ⬝ᵥ (Q *ᵥ z) =
        v ⬝ᵥ (Q⁻¹ *ᵥ v) - 2 * γ₂⁻¹ * (v ⬝ᵥ v) + γ₂⁻¹ ^ 2 * (v ⬝ᵥ (Q *ᵥ v)) := by
      dsimp only [z]
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, hwQw, hQw, hsym_bilin w v, hQw]
      ring
    have hub_v := hub v
    have hsq_le : γ₂⁻¹ ^ 2 * (v ⬝ᵥ (Q *ᵥ v)) ≤ γ₂⁻¹ * (v ⬝ᵥ v) := by
      calc γ₂⁻¹ ^ 2 * (v ⬝ᵥ (Q *ᵥ v))
          ≤ γ₂⁻¹ ^ 2 * (γ₂ * (v ⬝ᵥ v)) :=
            mul_le_mul_of_nonneg_left hub_v (sq_nonneg _)
        _ = γ₂⁻¹ * (v ⬝ᵥ v) := by field_simp
    linarith
  · let z : n → ℝ := w - γ₁⁻¹ • v
    have hz : 0 ≤ z ⬝ᵥ z := dotProduct_self_nonneg z
    have hexpand : z ⬝ᵥ z =
        w ⬝ᵥ w - 2 * γ₁⁻¹ * (v ⬝ᵥ (Q⁻¹ *ᵥ v)) + γ₁⁻¹ ^ 2 * (v ⬝ᵥ v) := by
      dsimp only [z]
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        dotProduct_comm w v]
      dsimp only [w]
      ring
    have hlb_w := hlb w
    rw [hwQw] at hlb_w
    have hmul : 0 ≤ γ₁ * (z ⬝ᵥ z) := mul_nonneg hγ₁.le hz
    rw [hexpand] at hmul
    have hsimp : γ₁ * (w ⬝ᵥ w - 2 * γ₁⁻¹ * (v ⬝ᵥ (Q⁻¹ *ᵥ v)) + γ₁⁻¹ ^ 2 * (v ⬝ᵥ v)) =
        γ₁ * (w ⬝ᵥ w) - 2 * (v ⬝ᵥ (Q⁻¹ *ᵥ v)) + γ₁⁻¹ * (v ⬝ᵥ v) := by
      field_simp
    rw [hsimp] at hmul
    linarith

end Bounds

/-! ### 4. Positive and negative witnesses on `Fin 2` -/

section Witnesses

/-- Planar harmonic test signal $t \mapsto (\cos t, \sin t)$ on `Fin 2`. -/
noncomputable def planarHarmonicSig (t : ℝ) : Fin 2 → ℝ :=
  fun i ↦ match i with | 0 => Real.cos t | 1 => Real.sin t

/-- Constant rank-one test signal $t \mapsto (1, 0)$ on `Fin 2`. -/
def constUnitSig (_ : ℝ) : Fin 2 → ℝ :=
  fun i ↦ match i with | 0 => 1 | 1 => 0

/-- **Active PE witness on `Fin 2`**: the harmonic signal $\omega(t) = (\cos t, \sin t)$ is
continuously persistently exciting with $\alpha_0 = 1/2$ and $T_0 = 2\pi$, since over any
$[t, t + 2\pi]$ we have
$\int_t^{t+2\pi} (v_0 \cos\tau + v_1 \sin\tau)^2\,d\tau = \pi (v_0^2 + v_1^2)$. -/
theorem isContinuousPersistentlyExciting_cos_sin :
    IsContinuousPersistentlyExciting planarHarmonicSig (1 / 2) (2 * Real.pi) := by
  refine ⟨by norm_num, Real.two_pi_pos, fun t _ (v : Fin 2 → ℝ) ↦ ?_⟩
  have hvv : v ⬝ᵥ v = v 0 ^ 2 + v 1 ^ 2 := by
    simp [dotProduct, Fin.sum_univ_two, sq]
  have hdot : ∀ τ : ℝ, planarHarmonicSig τ ⬝ᵥ v = v 0 * Real.cos τ + v 1 * Real.sin τ := by
    intro τ
    simp [planarHarmonicSig, dotProduct, Fin.sum_univ_two, mul_comm]
  let F : ℝ → ℝ := fun τ ↦
    ((v 0 ^ 2 + v 1 ^ 2) / 2) * τ +
      ((v 0 ^ 2 - v 1 ^ 2) / 4) * Real.sin (2 * τ) -
      ((v 0 * v 1) / 2) * Real.cos (2 * τ)
  have hF_deriv : ∀ τ ∈ uIcc t (t + 2 * Real.pi),
      HasDerivAt F ((planarHarmonicSig τ ⬝ᵥ v) ^ 2) τ := by
    intro τ _
    rw [hdot τ]
    have h2τ : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 τ := by
      simpa using (hasDerivAt_id τ).const_mul (2 : ℝ)
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * s)) (Real.cos (2 * τ) * 2) τ :=
      (Real.hasDerivAt_sin (2 * τ)).comp τ h2τ
    have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (2 * s)) (-Real.sin (2 * τ) * 2) τ :=
      (Real.hasDerivAt_cos (2 * τ)).comp τ h2τ
    have hd1 := (hasDerivAt_id τ).const_mul ((v 0 ^ 2 + v 1 ^ 2) / 2)
    have hd2 := hsin.const_mul ((v 0 ^ 2 - v 1 ^ 2) / 4)
    have hd3 := hcos.const_mul ((v 0 * v 1) / 2)
    refine ((hd1.add hd2).sub hd3).congr_deriv ?_
    rw [Real.cos_two_mul, Real.sin_two_mul]
    linear_combination -v 1 ^ 2 * Real.cos_sq_add_sin_sq τ
  have hint : IntervalIntegrable (fun τ ↦ (planarHarmonicSig τ ⬝ᵥ v) ^ 2) volume t
      (t + 2 * Real.pi) := by
    have hc : Continuous (fun τ ↦ (planarHarmonicSig τ ⬝ᵥ v) ^ 2) := by
      simp_rw [hdot]
      exact ((continuous_const.mul Real.continuous_cos).add
        (continuous_const.mul Real.continuous_sin)).pow 2
    exact hc.intervalIntegrable t (t + 2 * Real.pi)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint]
  have hsin_per : Real.sin (2 * (t + 2 * Real.pi)) = Real.sin (2 * t) := by
    have : 2 * (t + 2 * Real.pi) = 2 * t + (2 : ℕ) * (2 * Real.pi) := by push_cast; ring
    rw [this, Real.sin_add_nat_mul_two_pi]
  have hcos_per : Real.cos (2 * (t + 2 * Real.pi)) = Real.cos (2 * t) := by
    have : 2 * (t + 2 * Real.pi) = 2 * t + (2 : ℕ) * (2 * Real.pi) := by push_cast; ring
    rw [this, Real.cos_add_nat_mul_two_pi]
  dsimp only [F]
  rw [hsin_per, hcos_per, hvv]
  ring_nf
  exact le_rfl

/-- **Sharpness counterexample**: the constant signal $\omega(t) = (1, 0)$ on `Fin 2` is not
continuously persistently exciting for any $\alpha_0, T_0 > 0$, since it vanishes identically along
$v = (0, 1)$. -/
theorem not_isContinuousPersistentlyExciting_const (α₀ T₀ : ℝ) :
    ¬ IsContinuousPersistentlyExciting (constUnitSig : ℝ → Fin 2 → ℝ) α₀ T₀ := by
  rintro ⟨hα₀, hT₀, hbound⟩
  let v : Fin 2 → ℝ := fun i ↦ match i with | 0 => 0 | 1 => 1
  have h0 := hbound 0 le_rfl v
  have hdot : ∀ τ : ℝ, constUnitSig τ ⬝ᵥ v = 0 := fun _ ↦ by
    simp [constUnitSig, v, dotProduct, Fin.sum_univ_two]
  have hvv : v ⬝ᵥ v = 1 := by
    simp [v, dotProduct, Fin.sum_univ_two]
  simp only [hdot, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    intervalIntegral.integral_zero, hvv, mul_one] at h0
  nlinarith [mul_pos hα₀ hT₀]

end Witnesses

end Matrix
