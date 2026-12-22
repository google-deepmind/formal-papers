/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Control.Riccati.ContinuousExistence
public import PaperLib.Optimization.Control.TransferFunction
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Basic

import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.Sqrt

/-!
# MIMO Continuous-Time Transfer Functions, Doyle–Stein Identity, and LTR Filter CARE

Frequency-domain transfer matrices, observer-based dynamic compensators, the Doyle–Stein
algebraic factorization identity, loop-transfer error bounds, asymptotic loop transfer recovery
(LTR), and LTR Kalman filter continuous-time algebraic Riccati equation (CARE) scaling and
existence in Lean with standard axioms:

1. **MIMO continuous-time transfer functions & observer compensators**:
   - `Matrix.mimoTransferFun` ($G(s) = C (s I - A)^{-1} B$) with `_def`, `@[simp, grind =] _apply`,
     ring-homomorphism functoriality (`Matrix.mimoTransferFun_map`), and specialization to
     `Matrix.sisoTransferFun` on `Fin 1` (`Matrix.mimoTransferFun_fin_one_eq_sisoTransferFun`).
   - `Matrix.observerCompensatorTF`
     ($K_{\mathrm{obs}}(s) = K_{\mathrm{fb}} (s I - A + B K_{\mathrm{fb}} + H C)^{-1} H$)
     with `_def`, `@[simp, grind =] _apply`, and functoriality (`Matrix.observerCompensatorTF_map`).
2. **Doyle–Stein algebraic identity, asymptotic loop transfer recovery & LTR filter CARE**:
   - `Matrix.doyleSteinFilterGain` ($M_H(s) = H (I + C \Phi(s) H)^{-1}$), exact factorization
     `Matrix.observerCompensatorTF_eq_doyleStein`, non-matching impossibility for nonempty output
     spaces `Matrix.doyleSteinFilterGain_ne_mul_mimoTransferFun_inv`, exact finite-gain
     loop-transfer residual `Matrix.observerCompensatorTF_mul_mimoTransferFun_sub`, and high-gain
     complex asymptotic loop transfer recovery
     `Matrix.tendsto_observerCompensatorTF_mul_mimoTransferFun_atTop`.
   - Filter CARE $q^{-2}$ scaling (`Matrix.filterCARE_div_sq`), high-gain filter covariance limit
     `Matrix.tendsto_filterGain_mul_noise_mul_transpose_atTop`, and existence, uniqueness, positive
     definiteness, and filter stabilization `Matrix.existsUnique_posDef_ltrFilterCARE`.

## Main declarations

- `Matrix.mimoTransferFun`, `Matrix.mimoTransferFun_def`, `Matrix.mimoTransferFun_apply`,
  `Matrix.mimoTransferFun_map`, `Matrix.mimoTransferFun_fin_one_eq_sisoTransferFun`.
- `Matrix.observerCompensatorTF`, `Matrix.observerCompensatorTF_def`,
  `Matrix.observerCompensatorTF_apply`, `Matrix.observerCompensatorTF_map`.
- `Matrix.doyleSteinFilterGain`, `Matrix.doyleSteinFilterGain_def`,
  `Matrix.doyleSteinFilterGain_apply`, `Matrix.observerCompensatorTF_eq_doyleStein`,
  `Matrix.doyleSteinFilterGain_ne_mul_mimoTransferFun_inv`,
  `Matrix.observerCompensatorTF_mul_mimoTransferFun_sub`,
  `Matrix.tendsto_observerCompensatorTF_mul_mimoTransferFun_atTop`,
  `Matrix.filterCARE_div_sq`, `Matrix.tendsto_filterGain_mul_noise_mul_transpose_atTop`,
  `Matrix.existsUnique_posDef_ltrFilterCARE`.

## References

* Pratik Vernekar, *Nonlinear Feedback Linearization and LQG/LTR Control: A Comparative Study
  for a Single-Machine Infinite-Bus System*, arXiv:2502.10889 (2025) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Filter
open scoped Matrix Topology

namespace Matrix

/-! ### Private Algebraic and Topological Helpers -/

section PrivateHelpers

private lemma matrix_inv_map {n K L : Type*} [Fintype n] [DecidableEq n]
    [Field K] [Field L] (f : K →+* L) (M : Matrix n n K) :
    (M.map f)⁻¹ = (M⁻¹).map f := by
  have hdet : (M.map f).det = f M.det := by
    rw [← RingHom.mapMatrix_apply f M, ← RingHom.map_det]
  have hadj : (M.map f).adjugate = M.adjugate.map f := by
    rw [← RingHom.mapMatrix_apply f M, ← RingHom.map_adjugate, RingHom.mapMatrix_apply]
  ext i j
  rw [Matrix.inv_def, Matrix.inv_def, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul, hdet, hadj, Matrix.map_apply, map_mul]
  congr 1
  by_cases h : M.det = 0
  · simp [h]
  · simp [Ring.inverse_eq_inv', map_inv₀]

private lemma matrix_map_sub_smul_one {n K L : Type*} [DecidableEq n]
    [Field K] [Field L] (f : K →+* L) (A : Matrix n n K) (s : K) :
    (s • (1 : Matrix n n K) - A).map f = f s • (1 : Matrix n n L) - A.map f := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

private lemma inv_smul_matrix {m K : Type*} [Fintype m] [DecidableEq m] [Field K]
    {c : K} (hc : c ≠ 0) {X : Matrix m m K} (hX : IsUnit X.det) :
    (c • X)⁻¹ = c⁻¹ • X⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
    Matrix.mul_nonsing_inv X hX]

private lemma inv_mul_nonsing_inv_mul {m K : Type*} [Fintype m] [DecidableEq m] [Field K]
    (M : Matrix m m K) : M⁻¹ * M * M⁻¹ = M⁻¹ := by
  by_cases h : IsUnit M.det
  · rw [Matrix.nonsing_inv_mul M h, Matrix.one_mul]
  · have hdet : M.det = 0 := not_ne_iff.mp (mt isUnit_iff_ne_zero.mpr h)
    have hinv : M⁻¹ = 0 := by simp [Matrix.inv_def, hdet]
    simp [hinv]

private lemma continuous_matrix_ofReal (a b : Type*) :
    Continuous (fun M : Matrix a b ℝ ↦ M.map (algebraMap ℝ ℂ)) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_apply i))

private lemma tendsto_matrix_mul {α m n p R : Type*} {l : Filter α}
    [Fintype n] [Mul R] [AddCommMonoid R] [TopologicalSpace R]
    [ContinuousAdd R] [ContinuousMul R]
    {F : α → Matrix m n R} {G : α → Matrix n p R} {A : Matrix m n R} {B : Matrix n p R}
    (hF : Filter.Tendsto F l (𝓝 A)) (hG : Filter.Tendsto G l (𝓝 B)) :
    Filter.Tendsto (fun x ↦ F x * G x) l (𝓝 (A * B)) :=
  (continuous_fst.matrix_mul continuous_snd).continuousAt.tendsto.comp (hF.prodMk_nhds hG)

private lemma tendsto_finset_sum {α ι M : Type*} {l : Filter α}
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    (s : Finset ι) {f : ι → α → M} {a : ι → M}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (𝓝 (a i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma isUnit_det_map_ofReal {m : Type*} [Fintype m] [DecidableEq m]
    {N : Matrix m m ℝ} (hN : IsUnit N.det) :
    IsUnit (N.map (algebraMap ℝ ℂ)).det := by
  rw [← RingHom.mapMatrix_apply (algebraMap ℝ ℂ) N, ← RingHom.map_det]
  exact hN.map (algebraMap ℝ ℂ)

private lemma posSemidef_mul_mul_transpose {n m : Type*} [Finite n] [Fintype m]
    (B : Matrix n m ℝ) {V : Matrix m m ℝ} (hV : V.PosSemidef) :
    (B * V * Bᵀ).PosSemidef := by
  have : Fintype n := Fintype.ofFinite n
  have h : B * V * Bᵀ = (Bᵀ)ᴴ * V * Bᵀ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  rw [h]
  exact hV.conjTranspose_mul_mul_same Bᵀ

private lemma posDef_add_posSemidef {n : Type*} [Finite n]
    {P Q : Matrix n n ℝ} (hP : P.PosDef) (hQ : Q.PosSemidef) :
    (P + Q).PosDef := by
  have : Fintype n := Fintype.ofFinite n
  refine PosDef.of_dotProduct_mulVec_pos (hP.isHermitian.add hQ.isHermitian) fun x hx ↦ ?_
  rw [Matrix.add_mulVec, dotProduct_add]
  have h1 : 0 < star x ⬝ᵥ (P *ᵥ x) := hP.dotProduct_mulVec_pos hx
  have h2 : 0 ≤ star x ⬝ᵥ (Q *ᵥ x) := hQ.dotProduct_mulVec_nonneg x
  linarith

private lemma isControllable_of_isUnit_det {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) (hB : IsUnit B.det) : IsControllable A B := by
  rw [isControllable_real_iff_pbh]
  intro lam v hv _ hBv
  have hunit : IsUnit (Bᵀ.map (algebraMap ℝ ℂ)).det := by
    rw [← RingHom.mapMatrix_apply (algebraMap ℝ ℂ) Bᵀ, ← RingHom.map_det, Matrix.det_transpose]
    exact hB.map (algebraMap ℝ ℂ)
  exact hv (Matrix.eq_zero_of_mulVec_eq_zero hunit.ne_zero hBv)

end PrivateHelpers

/-! ### Section 1: MIMO Continuous-Time Transfer Functions & Observer Compensators -/

section MIMOTransferFunctions

variable {n m p K : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- The continuous-time MIMO transfer function matrix
`G(s) = C * (s • 1 - A)⁻¹ * B : Matrix p m K`. -/
noncomputable def mimoTransferFun (A : Matrix n n K) (B : Matrix n m K)
    (C : Matrix p n K) (s : K) : Matrix p m K :=
  C * (s • (1 : Matrix n n K) - A)⁻¹ * B

/-- Definitional formula for `Matrix.mimoTransferFun`. -/
theorem mimoTransferFun_def (A : Matrix n n K) (B : Matrix n m K)
    (C : Matrix p n K) (s : K) :
    mimoTransferFun A B C s = C * (s • (1 : Matrix n n K) - A)⁻¹ * B := rfl

/-- Entrywise evaluation of `Matrix.mimoTransferFun`. -/
@[simp, grind =]
lemma mimoTransferFun_apply (A : Matrix n n K) (B : Matrix n m K)
    (C : Matrix p n K) (s : K) (i : p) (j : m) :
    mimoTransferFun A B C s i j = (C * (s • (1 : Matrix n n K) - A)⁻¹ * B) i j := rfl

/-- Functoriality of `Matrix.mimoTransferFun` under a field homomorphism `f : K →+* L`. -/
theorem mimoTransferFun_map {L : Type*} [Field L] (f : K →+* L)
    (A : Matrix n n K) (B : Matrix n m K) (C : Matrix p n K) (s : K) :
    mimoTransferFun (A.map f) (B.map f) (C.map f) (f s) =
      (mimoTransferFun A B C s).map f := by
  rw [mimoTransferFun_def, mimoTransferFun_def, ← matrix_map_sub_smul_one f A s,
    matrix_inv_map, ← Matrix.map_mul, ← Matrix.map_mul]

/-- Specialization of `Matrix.mimoTransferFun` to `1 × 1` SISO systems equals
`Matrix.sisoTransferFun`. -/
theorem mimoTransferFun_fin_one_eq_sisoTransferFun (A : Matrix n n K)
    (B : Matrix n (Fin 1) K) (C : Matrix (Fin 1) n K) (s : K) :
    mimoTransferFun A B C s 0 0 = sisoTransferFun A (fun i ↦ B i 0) (C 0) s := by
  rw [mimoTransferFun_def, sisoTransferFun_def, Matrix.mul_assoc, Matrix.mul_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- The observer-based dynamic compensator transfer function
`K_obs(s) = K_fb * (s • 1 - A + B * K_fb + H * C)⁻¹ * H : Matrix m p K`. -/
noncomputable def observerCompensatorTF [Fintype m] [Fintype p]
    (A : Matrix n n K) (B : Matrix n m K) (C : Matrix p n K)
    (K_fb : Matrix m n K) (H : Matrix n p K) (s : K) : Matrix m p K :=
  K_fb * (s • (1 : Matrix n n K) - A + B * K_fb + H * C)⁻¹ * H

/-- Definitional formula for `Matrix.observerCompensatorTF`. -/
theorem observerCompensatorTF_def [Fintype m] [Fintype p]
    (A : Matrix n n K) (B : Matrix n m K) (C : Matrix p n K)
    (K_fb : Matrix m n K) (H : Matrix n p K) (s : K) :
    observerCompensatorTF A B C K_fb H s =
      K_fb * (s • (1 : Matrix n n K) - A + B * K_fb + H * C)⁻¹ * H := rfl

/-- Entrywise evaluation of `Matrix.observerCompensatorTF`. -/
@[simp, grind =]
lemma observerCompensatorTF_apply [Fintype m] [Fintype p]
    (A : Matrix n n K) (B : Matrix n m K) (C : Matrix p n K)
    (K_fb : Matrix m n K) (H : Matrix n p K) (s : K) (i : m) (j : p) :
    observerCompensatorTF A B C K_fb H s i j =
      (K_fb * (s • (1 : Matrix n n K) - A + B * K_fb + H * C)⁻¹ * H) i j := rfl

/-- Functoriality of `Matrix.observerCompensatorTF` under a field homomorphism `f : K →+* L`. -/
theorem observerCompensatorTF_map [Fintype m] [Fintype p] {L : Type*} [Field L] (f : K →+* L)
    (A : Matrix n n K) (B : Matrix n m K) (C : Matrix p n K)
    (K_fb : Matrix m n K) (H : Matrix n p K) (s : K) :
    observerCompensatorTF (A.map f) (B.map f) (C.map f) (K_fb.map f) (H.map f) (f s) =
      (observerCompensatorTF A B C K_fb H s).map f := by
  rw [observerCompensatorTF_def, observerCompensatorTF_def]
  have harg :
      f s • (1 : Matrix n n L) - A.map f + B.map f * K_fb.map f + H.map f * C.map f =
        (s • (1 : Matrix n n K) - A + B * K_fb + H * C).map f := by
    ext i j
    by_cases hij : i = j <;> simp [hij, Matrix.mul_apply]
  rw [harg, matrix_inv_map, ← Matrix.map_mul, ← Matrix.map_mul]

end MIMOTransferFunctions

/-! ### Section 2: Doyle–Stein Algebraic Identity, LTR Asymptotics, and Filter CARE -/

section DoyleSteinAndLTR

section AlgebraicIdentity

variable {n m p K : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- The Doyle–Stein frequency-domain filter gain matrix
`M_H(s) = H * (1 + C * (s • 1 - A)⁻¹ * H)⁻¹ : Matrix n p K`. -/
noncomputable def doyleSteinFilterGain [Fintype p] [DecidableEq p]
    (A : Matrix n n K) (C : Matrix p n K) (H : Matrix n p K) (s : K) : Matrix n p K :=
  H * ((1 : Matrix p p K) + C * (s • (1 : Matrix n n K) - A)⁻¹ * H)⁻¹

/-- Definitional formula for `Matrix.doyleSteinFilterGain`. -/
theorem doyleSteinFilterGain_def [Fintype p] [DecidableEq p]
    (A : Matrix n n K) (C : Matrix p n K) (H : Matrix n p K) (s : K) :
    doyleSteinFilterGain A C H s =
      H * ((1 : Matrix p p K) + C * (s • (1 : Matrix n n K) - A)⁻¹ * H)⁻¹ := rfl

/-- Entrywise evaluation of `Matrix.doyleSteinFilterGain`. -/
@[simp, grind =]
lemma doyleSteinFilterGain_apply [Fintype p] [DecidableEq p]
    (A : Matrix n n K) (C : Matrix p n K) (H : Matrix n p K) (s : K) (i : n) (j : p) :
    doyleSteinFilterGain A C H s i j =
      (H * ((1 : Matrix p p K) + C * (s • (1 : Matrix n n K) - A)⁻¹ * H)⁻¹) i j := rfl

private lemma woodbury_left_inv {a b R : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [CommRing R]
    (U : Matrix a b R) (V : Matrix b a R) (hUV : IsUnit (1 + V * U).det) :
    (1 - U * (1 + V * U)⁻¹ * V) * (1 + U * V) = 1 := by
  set M := (1 + V * U)⁻¹
  have hM : M * (1 + V * U) = 1 := Matrix.nonsing_inv_mul (1 + V * U) hUV
  calc
    (1 - U * M * V) * (1 + U * V)
        = 1 + U * V - U * (M * (1 + V * U)) * V := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul,
            Matrix.mul_one, Matrix.mul_assoc]
          abel
    _ = 1 + U * V - U * V := by rw [hM, Matrix.mul_one]
    _ = 1 := add_sub_cancel_right 1 (U * V)

private lemma woodbury_right_inv {a b R : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [CommRing R]
    (U : Matrix a b R) (V : Matrix b a R) (hUV : IsUnit (1 + V * U).det) :
    (1 + U * V) * (1 - U * (1 + V * U)⁻¹ * V) = 1 := by
  set M := (1 + V * U)⁻¹
  have hM : (1 + V * U) * M = 1 := Matrix.mul_nonsing_inv (1 + V * U) hUV
  calc
    (1 + U * V) * (1 - U * M * V)
        = 1 + U * V - U * ((1 + V * U) * M) * V := by
          simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
            Matrix.mul_one, Matrix.mul_assoc]
    _ = 1 + U * V - U * V := by rw [hM, Matrix.mul_one]
    _ = 1 := add_sub_cancel_right 1 (U * V)

private lemma isUnit_det_one_add_mul_of_comm {a b R : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [CommRing R]
    (U : Matrix a b R) (V : Matrix b a R) (hUV : IsUnit (1 + V * U).det) :
    IsUnit (1 + U * V).det := by
  refine IsUnit.of_mul_eq_one (1 - U * (1 + V * U)⁻¹ * V).det ?_
  rw [← Matrix.det_mul, woodbury_right_inv U V hUV, Matrix.det_one]

/-- **Doyle–Stein algebraic identity**: factoring `s • 1 - A + B * K_fb + H * C` via the open-loop
resolvent `Φ = (s • 1 - A)⁻¹`, the Doyle–Stein filter gain `M_H = H * (1 + C * Φ * H)⁻¹`, and the
return-difference matrix `Δ = 1 + K_fb * Φ * B - K_fb * Φ * M_H * C * Φ * B`. -/
theorem observerCompensatorTF_eq_doyleStein [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p]
    (A : Matrix n n K) (B : Matrix n m K) (C : Matrix p n K)
    (K_fb : Matrix m n K) (H : Matrix n p K) (s : K)
    (hA : IsUnit (s • (1 : Matrix n n K) - A).det)
    (hH : IsUnit (1 + C * (s • (1 : Matrix n n K) - A)⁻¹ * H).det)
    (hΔ : IsUnit (1 + K_fb * (s • (1 : Matrix n n K) - A)⁻¹ * B -
      K_fb * (s • (1 : Matrix n n K) - A)⁻¹ * doyleSteinFilterGain A C H s * C *
        (s • (1 : Matrix n n K) - A)⁻¹ * B).det) :
    let Φ := (s • (1 : Matrix n n K) - A)⁻¹
    let MH := doyleSteinFilterGain A C H s
    let Δ := 1 + K_fb * Φ * B - K_fb * Φ * MH * C * Φ * B
    IsUnit (s • (1 : Matrix n n K) - A + B * K_fb + H * C).det ∧
      observerCompensatorTF A B C K_fb H s = Δ⁻¹ * K_fb * Φ * MH := by
  set S₀ : Matrix n n K := s • (1 : Matrix n n K) - A
  set Φ : Matrix n n K := S₀⁻¹
  set Q : Matrix p p K := 1 + C * Φ * H
  set MH : Matrix n p K := H * Q⁻¹
  set R : Matrix n n K := Φ - Φ * MH * C * Φ
  set Δ : Matrix m m K := 1 + K_fb * Φ * B - K_fb * Φ * MH * C * Φ * B
  have hS₀_mul : S₀ * Φ = 1 := Matrix.mul_nonsing_inv S₀ hA
  have hQ_unit : IsUnit (1 + C * (Φ * H)).det := by
    dsimp only [Q] at hH
    simpa only [Matrix.mul_assoc] using hH
  have hIΦHC_unit : IsUnit (1 + Φ * H * C).det :=
    isUnit_det_one_add_mul_of_comm (Φ * H) C hQ_unit
  have hS₁_fac : S₀ + H * C = S₀ * (1 + Φ * H * C) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hS₀_mul,
      Matrix.one_mul]
  have hS₁_unit : IsUnit (S₀ + H * C).det := by
    rw [hS₁_fac, Matrix.det_mul]
    exact hA.mul hIΦHC_unit
  have hR_inv : (1 + Φ * H * C)⁻¹ * Φ = R := by
    have hL : (1 - (Φ * H) * (1 + C * (Φ * H))⁻¹ * C) = (1 + Φ * H * C)⁻¹ :=
      (Matrix.inv_eq_left_inv (woodbury_left_inv (Φ * H) C hQ_unit)).symm
    rw [← hL]
    simp only [R, MH, Q, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
  have hS₁_inv : (S₀ + H * C)⁻¹ = R := by
    refine Matrix.inv_eq_right_inv ?_
    calc
      (S₀ + H * C) * R = S₀ * (1 + Φ * H * C) * ((1 + Φ * H * C)⁻¹ * Φ) := by
        rw [hS₁_fac, hR_inv]
      _ = S₀ * ((1 + Φ * H * C) * (1 + Φ * H * C)⁻¹) * Φ := by
        simp only [Matrix.mul_assoc]
      _ = S₀ * 1 * Φ := by rw [Matrix.mul_nonsing_inv _ hIΦHC_unit]
      _ = 1 := by rw [Matrix.mul_one, hS₀_mul]
  have hRH : R * H = Φ * MH := by
    have hQ_inv : Q⁻¹ * (1 + C * Φ * H) = 1 := Matrix.nonsing_inv_mul Q hH
    have hsub1 : MH * (Q - 1) = MH * Q - MH := by rw [Matrix.mul_sub, Matrix.mul_one]
    have hMHQ : MH * Q = H := by
      dsimp only [MH]
      rw [Matrix.mul_assoc, hQ_inv, Matrix.mul_one]
    calc
      R * H = Φ * (H - MH * (C * Φ * H)) := by
        simp only [R, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      _ = Φ * (H - MH * (Q - 1)) := by
        have hsub : C * Φ * H = Q - 1 := by simp [Q]
        rw [hsub]
      _ = Φ * (H - (MH * Q - MH)) := by rw [hsub1]
      _ = Φ * (H - (H - MH)) := by rw [hMHQ]
      _ = Φ * MH := by rw [sub_sub_cancel]
  have hKRB : K_fb * R * B = K_fb * Φ * B - K_fb * Φ * MH * C * Φ * B := by
    simp only [R, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hΔ_eq : 1 + K_fb * R * B = Δ := by rw [hKRB, ← add_sub_assoc]
  have hΔ_assoc : IsUnit (1 + K_fb * (R * B)).det := by
    rw [← Matrix.mul_assoc, hΔ_eq]
    exact hΔ
  have hIRBK_unit : IsUnit (1 + R * B * K_fb).det :=
    isUnit_det_one_add_mul_of_comm (R * B) K_fb hΔ_assoc
  have hS₂_eq : s • (1 : Matrix n n K) - A + B * K_fb + H * C =
      (S₀ + H * C) * (1 + R * B * K_fb) := by
    have h1 : s • (1 : Matrix n n K) - A + B * K_fb + H * C = (S₀ + H * C) + B * K_fb := by
      dsimp only [S₀]
      abel
    rw [h1, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← hS₁_inv, Matrix.mul_nonsing_inv _ hS₁_unit, Matrix.one_mul]
  have hS₂_unit : IsUnit (s • (1 : Matrix n n K) - A + B * K_fb + H * C).det := by
    rw [hS₂_eq, Matrix.det_mul]
    exact hS₁_unit.mul hIRBK_unit
  refine ⟨hS₂_unit, ?_⟩
  have hIRBK_inv : (1 + R * B * K_fb)⁻¹ = 1 - R * B * Δ⁻¹ * K_fb := by
    refine Matrix.inv_eq_right_inv ?_
    have hwood := woodbury_right_inv (R * B) K_fb hΔ_assoc
    simpa only [← Matrix.mul_assoc, hΔ_eq] using hwood
  have hS₂_inv : (s • (1 : Matrix n n K) - A + B * K_fb + H * C)⁻¹ =
      (1 - R * B * Δ⁻¹ * K_fb) * R := by
    refine Matrix.inv_eq_right_inv ?_
    calc
      (s • (1 : Matrix n n K) - A + B * K_fb + H * C) * ((1 - R * B * Δ⁻¹ * K_fb) * R)
          = (S₀ + H * C) * ((1 + R * B * K_fb) * (1 + R * B * K_fb)⁻¹) * R := by
            rw [hS₂_eq, hIRBK_inv]
            simp only [Matrix.mul_assoc]
      _ = (S₀ + H * C) * 1 * R := by rw [Matrix.mul_nonsing_inv _ hIRBK_unit]
      _ = (S₀ + H * C) * (S₀ + H * C)⁻¹ := by rw [Matrix.mul_one, hS₁_inv]
      _ = 1 := Matrix.mul_nonsing_inv _ hS₁_unit
  have hK_left : K_fb * (1 - R * B * Δ⁻¹ * K_fb) = Δ⁻¹ * K_fb := by
    have hsub : K_fb * R * B = Δ - 1 := by rw [← hΔ_eq]; simp
    have h1 : (1 - (Δ - 1) * Δ⁻¹) = Δ⁻¹ := by
      rw [Matrix.sub_mul, Matrix.mul_nonsing_inv Δ hΔ, Matrix.one_mul]
      abel
    calc
      K_fb * (1 - R * B * Δ⁻¹ * K_fb)
          = 1 * K_fb - (K_fb * R * B) * Δ⁻¹ * K_fb := by
            simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
      _ = (1 - (K_fb * R * B) * Δ⁻¹) * K_fb :=
            (Matrix.sub_mul 1 ((K_fb * R * B) * Δ⁻¹) K_fb).symm
      _ = (1 - (Δ - 1) * Δ⁻¹) * K_fb := by rw [hsub]
      _ = Δ⁻¹ * K_fb := by rw [h1]
  rw [observerCompensatorTF_def, hS₂_inv]
  calc
    K_fb * ((1 - R * B * Δ⁻¹ * K_fb) * R) * H
        = (K_fb * (1 - R * B * Δ⁻¹ * K_fb)) * (R * H) := by
          simp only [Matrix.mul_assoc]
    _ = Δ⁻¹ * K_fb * (Φ * MH) := by rw [hK_left, hRH]
    _ = Δ⁻¹ * K_fb * Φ * MH := by simp only [Matrix.mul_assoc]

/-- **Impossibility of exact finite-gain Doyle–Stein matching for nonempty output spaces**:
whenever `m` is nonempty and `mimoTransferFun A B C s` is invertible, no finite observer gain
`H : Matrix n m K` satisfies `doyleSteinFilterGain A C H s = B * (mimoTransferFun A B C s)⁻¹`. -/
theorem doyleSteinFilterGain_ne_mul_mimoTransferFun_inv
    [Fintype m] [DecidableEq m] [Nonempty m]
    (A : Matrix n n K) (B : Matrix n m K) (C : Matrix m n K)
    (H : Matrix n m K) (s : K)
    (hG : IsUnit (mimoTransferFun A B C s).det) :
    doyleSteinFilterGain A C H s ≠ B * (mimoTransferFun A B C s)⁻¹ := by
  intro hMH
  set Φ := (s • (1 : Matrix n n K) - A)⁻¹
  set X := C * Φ * H
  let i₀ : m := Classical.arbitrary m
  have hmul := congrArg (fun M : Matrix n m K ↦ C * Φ * M) hMH
  have hlhs : C * Φ * doyleSteinFilterGain A C H s = X * (1 + X)⁻¹ := by
    rw [doyleSteinFilterGain_def]
    simp only [X, Φ, Matrix.mul_assoc]
  have hrhs : C * Φ * (B * (mimoTransferFun A B C s)⁻¹) = 1 := by
    calc
      C * Φ * (B * (mimoTransferFun A B C s)⁻¹)
          = (C * Φ * B) * (mimoTransferFun A B C s)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = mimoTransferFun A B C s * (mimoTransferFun A B C s)⁻¹ := rfl
      _ = 1 := Matrix.mul_nonsing_inv (mimoTransferFun A B C s) hG
  rw [hlhs, hrhs] at hmul
  by_cases hX : IsUnit (1 + X).det
  · have hmul2 := congrArg (fun M : Matrix m m K ↦ M * (1 + X)) hmul
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul (1 + X) hX, Matrix.mul_one,
      Matrix.one_mul] at hmul2
    have hdiag := congrFun (congrFun hmul2 i₀) i₀
    simp only [Matrix.add_apply, Matrix.one_apply_eq] at hdiag
    exact zero_ne_one (calc (0 : K) = X i₀ i₀ - X i₀ i₀ := (sub_self _).symm
      _ = (1 + X i₀ i₀) - X i₀ i₀ := by rw [← hdiag]
      _ = 1 := add_sub_cancel_right _ _)
  · have hdet0 : (1 + X).det = 0 := not_ne_iff.mp (mt isUnit_iff_ne_zero.mpr hX)
    have hinv0 : (1 + X)⁻¹ = 0 := by simp [Matrix.inv_def, hdet0]
    rw [hinv0, Matrix.mul_zero] at hmul
    have hdiag := congrFun (congrFun hmul i₀) i₀
    simp only [Matrix.zero_apply, Matrix.one_apply_eq] at hdiag
    exact zero_ne_one hdiag

/-- **Exact finite-gain loop-transfer residual for square plants**: writing the Doyle–Stein
matching error as `E := doyleSteinFilterGain A C H s - B * (mimoTransferFun A B C s)⁻¹`,
the difference between the observer loop transfer matrix and the state-feedback loop transfer
matrix satisfies `observerCompensatorTF A B C K_fb H s * G - K_fb * Φ * B =
Δ⁻¹ * K_fb * Φ * (E * G) * (1 + K_fb * Φ * B)`. -/
theorem observerCompensatorTF_mul_mimoTransferFun_sub
    [Fintype m] [DecidableEq m]
    (A : Matrix n n K) (B : Matrix n m K) (C : Matrix m n K)
    (K_fb : Matrix m n K) (H : Matrix n m K) (s : K)
    (hA : IsUnit (s • (1 : Matrix n n K) - A).det)
    (hH : IsUnit (1 + C * (s • (1 : Matrix n n K) - A)⁻¹ * H).det)
    (hG : IsUnit (mimoTransferFun A B C s).det)
    (hΔ : IsUnit (1 + K_fb * (s • (1 : Matrix n n K) - A)⁻¹ * B -
      K_fb * (s • (1 : Matrix n n K) - A)⁻¹ * doyleSteinFilterGain A C H s * C *
        (s • (1 : Matrix n n K) - A)⁻¹ * B).det) :
    let Φ := (s • (1 : Matrix n n K) - A)⁻¹
    let G := mimoTransferFun A B C s
    let MH := doyleSteinFilterGain A C H s
    let E := MH - B * G⁻¹
    let Δ := 1 + K_fb * Φ * B - K_fb * Φ * MH * C * Φ * B
    observerCompensatorTF A B C K_fb H s * G - K_fb * Φ * B =
      Δ⁻¹ * K_fb * Φ * (E * G) * (1 + K_fb * Φ * B) := by
  intro Φ G MH E Δ
  have hobs : observerCompensatorTF A B C K_fb H s = Δ⁻¹ * K_fb * Φ * MH :=
    (observerCompensatorTF_eq_doyleStein A B C K_fb H s hA hH hΔ).2
  have hG_def : C * Φ * B = G := rfl
  have hG_inv : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G hG
  have hMHG : MH * G = B + E * G := by
    calc
      MH * G = (B * G⁻¹ + E) * G := by simp only [E, add_sub_cancel]
      _ = B * (G⁻¹ * G) + E * G := by rw [Matrix.add_mul, Matrix.mul_assoc]
      _ = B + E * G := by rw [hG_inv, Matrix.mul_one]
  have hΔ_eq : Δ = 1 - K_fb * Φ * (E * G) := by
    have hmid : K_fb * Φ * MH * C * Φ * B = K_fb * Φ * (MH * G) := by
      rw [Matrix.mul_assoc (K_fb * Φ * MH) C Φ, Matrix.mul_assoc (K_fb * Φ * MH) (C * Φ) B,
        hG_def, Matrix.mul_assoc (K_fb * Φ) MH G]
    calc
      Δ = 1 + K_fb * Φ * B - K_fb * Φ * (B + E * G) := by dsimp only [Δ]; rw [hmid, hMHG]
      _ = 1 - K_fb * Φ * (E * G) := by rw [Matrix.mul_add]; abel
  have hΔ_inv : Δ⁻¹ * Δ = 1 := Matrix.nonsing_inv_mul Δ hΔ
  have hring (R P Q : Matrix m m K) :
      R * (P + Q) - R * ((1 - Q) * P) = R * Q * (1 + P) := by
    rw [Matrix.mul_add, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_add,
      Matrix.mul_one, Matrix.mul_assoc R Q P, ← Matrix.mul_assoc R Q P]
    abel
  have hLHS : Δ⁻¹ * K_fb * Φ * MH * G = Δ⁻¹ * (K_fb * Φ * B + K_fb * Φ * (E * G)) := by
    calc
      Δ⁻¹ * K_fb * Φ * MH * G
          = (Δ⁻¹ * K_fb * Φ) * (MH * G) := Matrix.mul_assoc (Δ⁻¹ * K_fb * Φ) MH G
      _ = Δ⁻¹ * (K_fb * Φ * (MH * G)) := by
          rw [Matrix.mul_assoc (Δ⁻¹ * K_fb) Φ (MH * G), Matrix.mul_assoc Δ⁻¹ K_fb (Φ * (MH * G)),
            ← Matrix.mul_assoc K_fb Φ (MH * G)]
      _ = Δ⁻¹ * (K_fb * Φ * (B + E * G)) := by rw [hMHG]
      _ = Δ⁻¹ * (K_fb * Φ * B + K_fb * Φ * (E * G)) := by rw [Matrix.mul_add]
  have hP : K_fb * Φ * B = Δ⁻¹ * ((1 - K_fb * Φ * (E * G)) * (K_fb * Φ * B)) := by
    rw [← Matrix.mul_assoc, ← hΔ_eq, hΔ_inv, Matrix.one_mul]
  have hmain := hring Δ⁻¹ (K_fb * Φ * B) (K_fb * Φ * (E * G))
  rw [← hP, ← hLHS] at hmain
  rw [hobs, hmain]
  rw [← Matrix.mul_assoc Δ⁻¹ (K_fb * Φ) (E * G), ← Matrix.mul_assoc Δ⁻¹ K_fb Φ]

end AlgebraicIdentity

section AsymptoticsAndFilterCARE

/-- **Asymptotic Doyle–Stein loop transfer recovery**: if `N : Matrix m m ℝ` is invertible and
`q⁻¹ • H q → B * N` as `q → +∞`, then at every `s : ℂ` off the poles and transmission zeros of
`(A, B, C)`:
(a) `doyleSteinFilterGain Aℂ Cℂ (Hℂ q) s → Bℂ * (mimoTransferFun Aℂ Bℂ Cℂ s)⁻¹`,
(b) `s • 1 - Aℂ + Bℂ * Kℂ + Hℂ q * Cℂ` is eventually invertible, and
(c) `observerCompensatorTF Aℂ Bℂ Cℂ Kℂ (Hℂ q) s * mimoTransferFun Aℂ Bℂ Cℂ s →
Kℂ * (s • 1 - Aℂ)⁻¹ * Bℂ`. -/
theorem tendsto_observerCompensatorTF_mul_mimoTransferFun_atTop
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ) (K_fb : Matrix m n ℝ)
    (H : ℝ → Matrix n m ℝ) {N : Matrix m m ℝ} (hN : IsUnit N.det)
    (hH : Filter.Tendsto (fun q : ℝ ↦ q⁻¹ • H q) Filter.atTop (𝓝 (B * N)))
    {s : ℂ}
    (hsA : IsUnit (s • (1 : Matrix n n ℂ) - A.map (algebraMap ℝ ℂ)).det)
    (hsG : IsUnit (mimoTransferFun (A.map (algebraMap ℝ ℂ))
      (B.map (algebraMap ℝ ℂ)) (C.map (algebraMap ℝ ℂ)) s).det) :
    let Aℂ := A.map (algebraMap ℝ ℂ)
    let Bℂ := B.map (algebraMap ℝ ℂ)
    let Cℂ := C.map (algebraMap ℝ ℂ)
    let Kℂ := K_fb.map (algebraMap ℝ ℂ)
    Filter.Tendsto
      (fun q : ℝ ↦ doyleSteinFilterGain Aℂ Cℂ ((H q).map (algebraMap ℝ ℂ)) s)
      Filter.atTop (𝓝 (Bℂ * (mimoTransferFun Aℂ Bℂ Cℂ s)⁻¹)) ∧
    (∀ᶠ q in Filter.atTop,
      IsUnit (s • (1 : Matrix n n ℂ) - Aℂ + Bℂ * Kℂ +
        ((H q).map (algebraMap ℝ ℂ)) * Cℂ).det) ∧
    Filter.Tendsto
      (fun q : ℝ ↦
        observerCompensatorTF Aℂ Bℂ Cℂ Kℂ ((H q).map (algebraMap ℝ ℂ)) s *
          mimoTransferFun Aℂ Bℂ Cℂ s)
      Filter.atTop (𝓝 (Kℂ * (s • (1 : Matrix n n ℂ) - Aℂ)⁻¹ * Bℂ)) := by
  intro Aℂ Bℂ Cℂ Kℂ
  set Nℂ : Matrix m m ℂ := N.map (algebraMap ℝ ℂ)
  set Φ : Matrix n n ℂ := (s • (1 : Matrix n n ℂ) - Aℂ)⁻¹
  set G : Matrix m m ℂ := mimoTransferFun Aℂ Bℂ Cℂ s
  let Hℂ : ℝ → Matrix n m ℂ := fun q ↦ (H q).map (algebraMap ℝ ℂ)
  let W : ℝ → Matrix n m ℂ := fun q ↦ (q : ℂ)⁻¹ • Hℂ q
  let Xq : ℝ → Matrix m m ℂ := fun q ↦ (q : ℂ)⁻¹ • (1 : Matrix m m ℂ) + Cℂ * Φ * W q
  have hW_eq : (fun q : ℝ ↦ (q⁻¹ • H q).map (algebraMap ℝ ℂ)) = W := by
    funext q
    ext i j
    simp [W, Hℂ]
  have hBN_eq : (B * N).map (algebraMap ℝ ℂ) = Bℂ * Nℂ := by
    rw [Matrix.map_mul]
  have hW : Filter.Tendsto W Filter.atTop (𝓝 (Bℂ * Nℂ)) := by
    rw [← hW_eq, ← hBN_eq]
    exact (continuous_matrix_ofReal n m).continuousAt.tendsto.comp hH
  have hqinv : Filter.Tendsto (fun q : ℝ ↦ (q : ℂ)⁻¹) Filter.atTop (𝓝 0) := by
    have h0 : Filter.Tendsto (fun q : ℝ ↦ ((q⁻¹ : ℝ) : ℂ)) Filter.atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_inv_atTop_zero
    simpa using h0
  have hX : Filter.Tendsto Xq Filter.atTop (𝓝 (G * Nℂ)) := by
    have hlim_eq : (0 : ℂ) • (1 : Matrix m m ℂ) + Cℂ * Φ * (Bℂ * Nℂ) = G * Nℂ := by
      rw [zero_smul, zero_add]
      simp only [G, mimoTransferFun_def, Φ, Matrix.mul_assoc]
    rw [← hlim_eq]
    exact (hqinv.smul tendsto_const_nhds).add
      (tendsto_matrix_mul tendsto_const_nhds hW)
  have hNℂ : IsUnit Nℂ.det := isUnit_det_map_ofReal hN
  have hGN : IsUnit (G * Nℂ).det := by
    rw [Matrix.det_mul]
    exact hsG.mul hNℂ
  have hX_det : Filter.Tendsto (fun q : ℝ ↦ (Xq q).det) Filter.atTop (𝓝 (G * Nℂ).det) :=
    continuous_id.matrix_det.continuousAt.tendsto.comp hX
  have hX_unit : ∀ᶠ q : ℝ in Filter.atTop, IsUnit (Xq q).det :=
    (hX_det.eventually (isOpen_ne.mem_nhds hGN.ne_zero)).mono fun _ h ↦
      isUnit_iff_ne_zero.mpr h
  have hX_inv : Filter.Tendsto (fun q : ℝ ↦ (Xq q)⁻¹) Filter.atTop (𝓝 (G * Nℂ)⁻¹) :=
    (continuousAt_matrix_inv (G * Nℂ)
      (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hGN.ne_zero)).tendsto.comp hX
  have hq_pos : ∀ᶠ q : ℝ in Filter.atTop, (0 : ℝ) < q := eventually_gt_atTop 0
  have hH_unit : ∀ᶠ q : ℝ in Filter.atTop,
      IsUnit (1 + Cℂ * Φ * Hℂ q).det := by
    filter_upwards [hq_pos, hX_unit] with q hq hXq
    have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
    have hHq : Hℂ q = (q : ℂ) • W q := by
      dsimp only [W]
      rw [smul_smul, mul_inv_cancel₀ hqc, one_smul]
    have h1 : 1 + Cℂ * Φ * Hℂ q = (q : ℂ) • Xq q := by
      dsimp only [Xq]
      rw [hHq, Matrix.mul_smul, smul_add, smul_smul, mul_inv_cancel₀ hqc, one_smul]
    rw [h1, Matrix.det_smul]
    exact ((IsUnit.mk0 (q : ℂ) hqc).pow (Fintype.card m)).mul hXq
  have hMH_eq : ∀ᶠ q : ℝ in Filter.atTop,
      doyleSteinFilterGain Aℂ Cℂ (Hℂ q) s = W q * (Xq q)⁻¹ := by
    filter_upwards [hq_pos, hX_unit] with q hq hXq
    have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
    have hHq : Hℂ q = (q : ℂ) • W q := by
      dsimp only [W]
      rw [smul_smul, mul_inv_cancel₀ hqc, one_smul]
    have h1 : 1 + Cℂ * Φ * Hℂ q = (q : ℂ) • Xq q := by
      dsimp only [Xq]
      rw [hHq, Matrix.mul_smul, smul_add, smul_smul, mul_inv_cancel₀ hqc, one_smul]
    rw [doyleSteinFilterGain_def, h1, inv_smul_matrix hqc hXq, hHq, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hqc, one_smul]
  have hGN_inv : (Bℂ * Nℂ) * (G * Nℂ)⁻¹ = Bℂ * G⁻¹ := by
    have hinv : (G * Nℂ)⁻¹ = Nℂ⁻¹ * G⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      calc
        (G * Nℂ) * (Nℂ⁻¹ * G⁻¹) = G * (Nℂ * Nℂ⁻¹) * G⁻¹ := by simp only [Matrix.mul_assoc]
        _ = G * 1 * G⁻¹ := by rw [Matrix.mul_nonsing_inv Nℂ hNℂ]
        _ = 1 := by rw [Matrix.mul_one, Matrix.mul_nonsing_inv G hsG]
    calc
      (Bℂ * Nℂ) * (G * Nℂ)⁻¹ = Bℂ * (Nℂ * Nℂ⁻¹) * G⁻¹ := by
        rw [hinv]
        simp only [Matrix.mul_assoc]
      _ = Bℂ * G⁻¹ := by rw [Matrix.mul_nonsing_inv Nℂ hNℂ, Matrix.mul_one]
  have hMH_lim : Filter.Tendsto (fun q : ℝ ↦ doyleSteinFilterGain Aℂ Cℂ (Hℂ q) s)
      Filter.atTop (𝓝 (Bℂ * G⁻¹)) := by
    rw [← hGN_inv]
    exact (tendsto_matrix_mul hW hX_inv).congr' (hMH_eq.mono fun _ h ↦ h.symm)
  refine ⟨hMH_lim, ?_⟩
  let Δ : ℝ → Matrix m m ℂ := fun q ↦
    1 + Kℂ * Φ * Bℂ - Kℂ * Φ * doyleSteinFilterGain Aℂ Cℂ (Hℂ q) s * Cℂ * Φ * Bℂ
  have hΔ_lim : Filter.Tendsto Δ Filter.atTop (𝓝 (1 : Matrix m m ℂ)) := by
    have hlim_eq :
        1 + Kℂ * Φ * Bℂ - Kℂ * Φ * (Bℂ * G⁻¹) * Cℂ * Φ * Bℂ = (1 : Matrix m m ℂ) := by
      have hsub : Kℂ * Φ * (Bℂ * G⁻¹) * Cℂ * Φ * Bℂ = Kℂ * Φ * Bℂ := by
        calc
          Kℂ * Φ * (Bℂ * G⁻¹) * Cℂ * Φ * Bℂ
              = Kℂ * Φ * Bℂ * (G⁻¹ * (Cℂ * Φ * Bℂ)) := by simp only [Matrix.mul_assoc]
          _ = Kℂ * Φ * Bℂ * (G⁻¹ * G) := rfl
          _ = Kℂ * Φ * Bℂ := by rw [Matrix.nonsing_inv_mul G hsG, Matrix.mul_one]
      rw [hsub, add_sub_cancel_right]
    rw [← hlim_eq]
    refine tendsto_const_nhds.sub ?_
    exact tendsto_matrix_mul
      (tendsto_matrix_mul
        (tendsto_matrix_mul (tendsto_const_nhds (x := Kℂ * Φ)) hMH_lim)
        (tendsto_const_nhds (x := Cℂ)))
      (tendsto_const_nhds (x := Φ))
      |> fun h ↦ tendsto_matrix_mul h (tendsto_const_nhds (x := Bℂ))
  have hΔ_det : Filter.Tendsto (fun q : ℝ ↦ (Δ q).det) Filter.atTop (𝓝 (1 : ℂ)) := by
    have hdet : Filter.Tendsto (fun q : ℝ ↦ (Δ q).det) Filter.atTop
        (𝓝 (1 : Matrix m m ℂ).det) :=
      continuous_id.matrix_det.continuousAt.tendsto.comp hΔ_lim
    simpa only [Matrix.det_one] using hdet
  have hΔ_unit : ∀ᶠ q : ℝ in Filter.atTop, IsUnit (Δ q).det :=
    (hΔ_det.eventually (isOpen_ne.mem_nhds one_ne_zero)).mono fun _ h ↦
      isUnit_iff_ne_zero.mpr h
  have hone_inv : (1 : Matrix m m ℂ)⁻¹ = 1 := Matrix.inv_eq_left_inv (Matrix.one_mul 1)
  have hΔ_inv : Filter.Tendsto (fun q : ℝ ↦ (Δ q)⁻¹) Filter.atTop (𝓝 (1 : Matrix m m ℂ)) := by
    have hcont : ContinuousAt Ring.inverse (1 : Matrix m m ℂ).det := by
      rw [Ring.inverse_eq_inv', Matrix.det_one]
      exact continuousAt_inv₀ one_ne_zero
    have hinv : Filter.Tendsto (fun q : ℝ ↦ (Δ q)⁻¹) Filter.atTop
        (𝓝 (1 : Matrix m m ℂ)⁻¹) :=
      (continuousAt_matrix_inv (1 : Matrix m m ℂ) hcont).tendsto.comp hΔ_lim
    simpa only [hone_inv] using hinv
  have hDS : ∀ᶠ q : ℝ in Filter.atTop,
      IsUnit (s • (1 : Matrix n n ℂ) - Aℂ + Bℂ * Kℂ + Hℂ q * Cℂ).det ∧
        observerCompensatorTF Aℂ Bℂ Cℂ Kℂ (Hℂ q) s =
          (Δ q)⁻¹ * Kℂ * Φ * doyleSteinFilterGain Aℂ Cℂ (Hℂ q) s := by
    filter_upwards [hH_unit, hΔ_unit] with q hHq hΔq
    exact observerCompensatorTF_eq_doyleStein Aℂ Bℂ Cℂ Kℂ (Hℂ q) s hsA hHq hΔq
  refine ⟨hDS.mono fun _ h ↦ h.1, ?_⟩
  have hprod_eq : ∀ᶠ q : ℝ in Filter.atTop,
      observerCompensatorTF Aℂ Bℂ Cℂ Kℂ (Hℂ q) s * G =
        (Δ q)⁻¹ * Kℂ * Φ * doyleSteinFilterGain Aℂ Cℂ (Hℂ q) s * G :=
    hDS.mono fun _ h ↦ by rw [h.2]
  have hprod_lim :
      Filter.Tendsto
        (fun q : ℝ ↦ (Δ q)⁻¹ * Kℂ * Φ * doyleSteinFilterGain Aℂ Cℂ (Hℂ q) s * G)
        Filter.atTop (𝓝 (Kℂ * Φ * Bℂ)) := by
    have hlim_eq :
        (1 : Matrix m m ℂ) * Kℂ * Φ * (Bℂ * G⁻¹) * G = Kℂ * Φ * Bℂ := by
      rw [Matrix.one_mul]
      calc
        Kℂ * Φ * (Bℂ * G⁻¹) * G
            = Kℂ * Φ * Bℂ * (G⁻¹ * G) := by simp only [Matrix.mul_assoc]
        _ = Kℂ * Φ * Bℂ := by rw [Matrix.nonsing_inv_mul G hsG, Matrix.mul_one]
    rw [← hlim_eq]
    exact tendsto_matrix_mul
      (tendsto_matrix_mul
        (tendsto_matrix_mul (tendsto_matrix_mul hΔ_inv tendsto_const_nhds) tendsto_const_nhds)
        hMH_lim)
      tendsto_const_nhds
  exact hprod_lim.congr' (hprod_eq.mono fun _ h ↦ h.symm)

/-- **$q^{-2}$ scaling of the LTR filter CARE**: dividing
`A * Ψ + Ψ * Aᵀ + V10 + q ^ 2 • (B * V * Bᵀ) - Ψ * Cᵀ * V2⁻¹ * C * Ψ = 0` by `q ^ 2` (`q ≠ 0`). -/
theorem filterCARE_div_sq {n m p : Type*} [Fintype n] [Fintype m] [Fintype p] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (V10 : Matrix n n ℝ) (V : Matrix m m ℝ) (V2 : Matrix p p ℝ)
    (Ψ : Matrix n n ℝ) {q : ℝ} (hq : q ≠ 0)
    (hCARE : A * Ψ + Ψ * Aᵀ + V10 + q ^ 2 • (B * V * Bᵀ) -
      Ψ * Cᵀ * V2⁻¹ * C * Ψ = 0) :
    A * ((q ^ 2)⁻¹ • Ψ) + ((q ^ 2)⁻¹ • Ψ) * Aᵀ + (q ^ 2)⁻¹ • V10 + B * V * Bᵀ -
      (q⁻¹ • Ψ) * Cᵀ * V2⁻¹ * C * (q⁻¹ • Ψ) = 0 := by
  have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
  have h1 : (q ^ 2)⁻¹ • (q ^ 2 • (B * V * Bᵀ)) = B * V * Bᵀ := by
    rw [smul_smul, inv_mul_cancel₀ hq2, one_smul]
  have h2 : q⁻¹ • (q⁻¹ • (Ψ * Cᵀ * V2⁻¹ * C * Ψ)) =
      (q ^ 2)⁻¹ • (Ψ * Cᵀ * V2⁻¹ * C * Ψ) := by
    rw [smul_smul, ← mul_inv, ← sq]
  calc
    A * ((q ^ 2)⁻¹ • Ψ) + ((q ^ 2)⁻¹ • Ψ) * Aᵀ + (q ^ 2)⁻¹ • V10 + B * V * Bᵀ -
        (q⁻¹ • Ψ) * Cᵀ * V2⁻¹ * C * (q⁻¹ • Ψ)
        = (q ^ 2)⁻¹ • (A * Ψ + Ψ * Aᵀ + V10 + q ^ 2 • (B * V * Bᵀ) -
            Ψ * Cᵀ * V2⁻¹ * C * Ψ) := by
          simp only [smul_add, smul_sub, Matrix.mul_smul, Matrix.smul_mul, h1, h2]
    _ = 0 := by rw [hCARE, smul_zero]

/-- **High-gain filter covariance limit**: if `Ψ q` is symmetric and solves the filter CARE for
large `q`, `H q = Ψ q * Cᵀ * V2⁻¹` with `V2.IsSymm`, and `(q ^ 2)⁻¹ • Ψ q → 0`, then
`(q ^ 2)⁻¹ • (H q * V2 * (H q)ᵀ) → B * V * Bᵀ` as `q → +∞`. -/
theorem tendsto_filterGain_mul_noise_mul_transpose_atTop
    {n m p : Type*} [Fintype n] [Fintype m] [Fintype p] [DecidableEq p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (V10 : Matrix n n ℝ) (V : Matrix m m ℝ) {V2 : Matrix p p ℝ} (hV2 : V2.IsSymm)
    (Ψ : ℝ → Matrix n n ℝ) (H : ℝ → Matrix n p ℝ)
    (hΨ_symm : ∀ᶠ q in Filter.atTop, (Ψ q).IsSymm)
    (hCARE : ∀ᶠ q in Filter.atTop,
      A * Ψ q + Ψ q * Aᵀ + V10 + q ^ 2 • (B * V * Bᵀ) -
        Ψ q * Cᵀ * V2⁻¹ * C * Ψ q = 0)
    (hH : ∀ᶠ q in Filter.atTop, H q = Ψ q * Cᵀ * V2⁻¹)
    (hlim : Filter.Tendsto (fun q : ℝ ↦ (q ^ 2)⁻¹ • Ψ q) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun q : ℝ ↦ (q ^ 2)⁻¹ • (H q * V2 * (H q)ᵀ))
      Filter.atTop (𝓝 (B * V * Bᵀ)) := by
  have hV2_inv_tr : (V2⁻¹)ᵀ = V2⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hV2.eq]
  have hev : ∀ᶠ q : ℝ in Filter.atTop,
      (q ^ 2)⁻¹ • (H q * V2 * (H q)ᵀ) =
        A * ((q ^ 2)⁻¹ • Ψ q) + ((q ^ 2)⁻¹ • Ψ q) * Aᵀ + (q ^ 2)⁻¹ • V10 + B * V * Bᵀ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hΨ_symm, hCARE, hH] with q hq hsymm hc hHq
    have hH_tr : (H q)ᵀ = V2⁻¹ * C * Ψ q := by
      rw [hHq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hV2_inv_tr, hsymm.eq, Matrix.mul_assoc]
    have hHVH : H q * V2 * (H q)ᵀ = Ψ q * Cᵀ * V2⁻¹ * C * Ψ q := by
      calc
        H q * V2 * (H q)ᵀ
            = (Ψ q * Cᵀ * V2⁻¹) * V2 * (H q)ᵀ := by rw [hHq]
        _ = (Ψ q * Cᵀ * V2⁻¹) * V2 * (V2⁻¹ * C * Ψ q) := by rw [hH_tr]
        _ = Ψ q * Cᵀ * (V2⁻¹ * V2 * V2⁻¹) * C * Ψ q := by simp only [Matrix.mul_assoc]
        _ = Ψ q * Cᵀ * V2⁻¹ * C * Ψ q := by rw [inv_mul_nonsing_inv_mul]
    have hdiv := filterCARE_div_sq A B C V10 V V2 (Ψ q) hq.ne' hc
    have hquad :
        (q ^ 2)⁻¹ • (Ψ q * Cᵀ * V2⁻¹ * C * Ψ q) =
          (q⁻¹ • Ψ q) * Cᵀ * V2⁻¹ * C * (q⁻¹ • Ψ q) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [← mul_inv, ← sq]
    rw [hHVH, hquad]
    exact (sub_eq_zero.mp hdiv).symm
  have hq2_inv : Filter.Tendsto (fun q : ℝ ↦ (q ^ 2)⁻¹) Filter.atTop (𝓝 0) := by
    have h0 : Filter.Tendsto (fun q : ℝ ↦ (q⁻¹) ^ 2) Filter.atTop (𝓝 ((0 : ℝ) ^ 2)) :=
      tendsto_inv_atTop_zero.pow 2
    simpa only [inv_pow, zero_pow (by norm_num : 2 ≠ 0)] using h0
  have hRHS :
      Filter.Tendsto
        (fun q : ℝ ↦
          A * ((q ^ 2)⁻¹ • Ψ q) + ((q ^ 2)⁻¹ • Ψ q) * Aᵀ + (q ^ 2)⁻¹ • V10 + B * V * Bᵀ)
        Filter.atTop (𝓝 (B * V * Bᵀ)) := by
    refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
    have hlim_ij : ∀ a b : n,
        Filter.Tendsto (fun q : ℝ ↦ (q ^ 2)⁻¹ * Ψ q a b) Filter.atTop (𝓝 0) :=
      fun a b ↦ tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hlim a) b
    have hs1 :
        Filter.Tendsto
          (fun q : ℝ ↦ (q ^ 2)⁻¹ * ∑ k : n, A i k * Ψ q k j)
          Filter.atTop (𝓝 0) := by
      have h1 :
          Filter.Tendsto
            (fun q : ℝ ↦ ∑ k : n, A i k * ((q ^ 2)⁻¹ * Ψ q k j))
            Filter.atTop (𝓝 0) := by
        simpa using tendsto_finset_sum Finset.univ fun k _ ↦
          (tendsto_const_nhds (x := A i k)).mul (hlim_ij k j)
      refine h1.congr fun q ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ mul_left_comm _ _ _
    have hs2 :
        Filter.Tendsto
          (fun q : ℝ ↦ (q ^ 2)⁻¹ * ∑ k : n, Ψ q i k * A j k)
          Filter.atTop (𝓝 0) := by
      have h2 :
          Filter.Tendsto
            (fun q : ℝ ↦ ∑ k : n, ((q ^ 2)⁻¹ * Ψ q i k) * A j k)
            Filter.atTop (𝓝 0) := by
        simpa using tendsto_finset_sum Finset.univ fun k _ ↦
          (hlim_ij i k).mul (tendsto_const_nhds (x := A j k))
      refine h2.congr fun q ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _
    have hs3 :
        Filter.Tendsto (fun q : ℝ ↦ (q ^ 2)⁻¹ * V10 i j) Filter.atTop (𝓝 0) := by
      simpa using hq2_inv.mul (tendsto_const_nhds (x := V10 i j))
    have hsum := ((hs1.add hs2).add hs3).add (tendsto_const_nhds (x := (B * V * Bᵀ) i j))
    simpa [Matrix.mul_apply] using hsum
  exact hRHS.congr' (hev.mono fun _ h ↦ h.symm)

/-- **Existence, uniqueness, positive definiteness, and stabilization of the LTR filter CARE**:
for `V10.PosDef`, `V.PosSemidef`, `V2.PosDef`, and `IsContinuousDetectable A C`, for every `q : ℝ`
there exists a unique `Ψ.PosDef` solving
`A * Ψ + Ψ * Aᵀ + (V10 + q ^ 2 • (B * V * Bᵀ)) - Ψ * Cᵀ * V2⁻¹ * C * Ψ = 0`, and
`(A - (Ψ * Cᵀ * V2⁻¹) * C).IsHurwitzStable`. -/
theorem existsUnique_posDef_ltrFilterCARE
    {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p] [DecidableEq p]
    {A : Matrix n n ℝ} (B : Matrix n m ℝ) {C : Matrix p n ℝ}
    {V10 : Matrix n n ℝ} {V : Matrix m m ℝ} {V2 : Matrix p p ℝ}
    (hV10 : V10.PosDef) (hV : V.PosSemidef) (hV2 : V2.PosDef)
    (hdet : IsContinuousDetectable A C) (q : ℝ) :
    (∃! Ψ : Matrix n n ℝ, Ψ.PosDef ∧
      A * Ψ + Ψ * Aᵀ + (V10 + q ^ 2 • (B * V * Bᵀ)) -
        Ψ * Cᵀ * V2⁻¹ * C * Ψ = 0) ∧
    ∀ Ψ : Matrix n n ℝ, Ψ.PosDef →
      A * Ψ + Ψ * Aᵀ + (V10 + q ^ 2 • (B * V * Bᵀ)) -
        Ψ * Cᵀ * V2⁻¹ * C * Ψ = 0 →
      (A - (Ψ * Cᵀ * V2⁻¹) * C).IsHurwitzStable := by
  have hQ_pos : (V10 + q ^ 2 • (B * V * Bᵀ)).PosDef :=
    posDef_add_posSemidef hV10 ((posSemidef_mul_mul_transpose B hV).smul (sq_nonneg q))
  obtain ⟨G, hG⟩ := hQ_pos.exists_generalLinearGroup_mul_transpose_eq
  set Bq : Matrix n n ℝ := (G : Matrix n n ℝ)
  have hctrl : IsControllable A Bq :=
    isControllable_of_isUnit_det A Bq (Matrix.GeneralLinearGroup.det G).isUnit
  obtain ⟨huniq, hstab⟩ := existsUnique_posDef_dualCARE_of_isControllable hV2 hctrl hdet
  have heq_iff : ∀ Ψ : Matrix n n ℝ,
      A * Ψ + Ψ * Aᵀ - Ψ * Cᵀ * V2⁻¹ * C * Ψ + Bq * Bqᵀ = 0 ↔
        A * Ψ + Ψ * Aᵀ + (V10 + q ^ 2 • (B * V * Bᵀ)) -
          Ψ * Cᵀ * V2⁻¹ * C * Ψ = 0 := fun Ψ ↦ by
    rw [hG]
    have hrew :
        A * Ψ + Ψ * Aᵀ - Ψ * Cᵀ * V2⁻¹ * C * Ψ + (V10 + q ^ 2 • (B * V * Bᵀ)) =
          A * Ψ + Ψ * Aᵀ + (V10 + q ^ 2 • (B * V * Bᵀ)) - Ψ * Cᵀ * V2⁻¹ * C * Ψ := by
      abel
    rw [hrew]
  refine ⟨?_, fun Ψ hΨ_pos hΨ_eq ↦ ?_⟩
  · exact (existsUnique_congr (fun Ψ ↦ and_congr_right fun _ ↦ heq_iff Ψ)).mp huniq
  · simpa only [Matrix.mul_assoc] using hstab Ψ hΨ_pos ((heq_iff Ψ).mpr hΨ_eq)

end AsymptoticsAndFilterCARE

end DoyleSteinAndLTR

end Matrix
