/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Complex.LeviForm.Basic
public import TauCeti.Analysis.Complex.LeviForm.Laplacian
public import TauCeti.Analysis.Complex.LeviForm.MaximumPrinciple
public import TauCeti.Analysis.Complex.LeviForm.MeanValue
public import TauCeti.Analysis.Complex.LeviForm.RealTrace

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Wirtinger Calculus, Matrix Calculus, and Yau's Pointwise Maximum Principle

Euclidean complex calculus engine for Yau's 1978 $C^2$ Laplacian estimate:
1. Wirtinger operators `wDel`, `wDelBar`, Clairaut commutation, Levi matrix `leviMat`, and Kähler
   symmetries (`WirtingerCalculus`).
2. Matrix smoothness, Jacobi's formula for `log det`, and simultaneous diagonalization
   (`MatrixCalculus`).
3. Yau's pointwise maximum principle inequality and algebraic eigenvalue bound (`YauPointwise`).
-/

noncomputable section

open Complex Filter Matrix Metric Set Topology
open scoped ComplexConjugate ComplexOrder ContDiff

namespace TauCeti.YauCalc

/-! ### Part 1: Wirtinger calculus, Levi matrix, and Clairaut symmetries -/

@[expose] public section WirtingerDefs

variable {n : ℕ}

/-- Standard `k`-th complex coordinate basis vector in `Fin n → ℂ`. -/
abbrev eVec (k : Fin n) : Fin n → ℂ := Pi.single k (1 : ℂ)

/-- First-order holomorphic Wirtinger derivative `∂/∂z_k` of a complex-valued function on
`Fin n → ℂ`. -/
def wDel (k : Fin n) (F : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (fderiv ℝ F z (eVec k) - Complex.I * fderiv ℝ F z (Complex.I • eVec k))

/-- First-order anti-holomorphic Wirtinger derivative `∂/∂z̄_k` of a complex-valued function on
`Fin n → ℂ`. -/
def wDelBar (k : Fin n) (F : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (fderiv ℝ F z (eVec k) + Complex.I * fderiv ℝ F z (Complex.I • eVec k))

/-- Hermitian Levi matrix `(leviForm h z (eVec i) (eVec j))_{i, j}` of a real function `h` on
`Fin n → ℂ`. -/
def leviMat (h : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j ↦ leviForm h z (eVec i) (eVec j)

end WirtingerDefs

public section WirtingerCalculus

variable {n : ℕ}

/-- Defining equation of the standard `k`-th complex coordinate basis vector `eVec k`. -/
lemma eVec_def (k : Fin n) : eVec k = Pi.single k (1 : ℂ) := rfl

/-- Defining equation of the holomorphic Wirtinger derivative `wDel`. -/
lemma wDel_def (k : Fin n) (F : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    wDel k F z =
      (2 : ℂ)⁻¹ * (fderiv ℝ F z (eVec k) - Complex.I * fderiv ℝ F z (Complex.I • eVec k)) := rfl

/-- Defining equation of the anti-holomorphic Wirtinger derivative `wDelBar`. -/
lemma wDelBar_def (k : Fin n) (F : (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    wDelBar k F z =
      (2 : ℂ)⁻¹ * (fderiv ℝ F z (eVec k) + Complex.I * fderiv ℝ F z (Complex.I • eVec k)) := rfl

/-- Defining equation of the `(i, j)`-entry of the Levi matrix `leviMat`. -/
lemma leviMat_def (h : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) (i j : Fin n) :
    leviMat h z i j = leviForm h z (eVec i) (eVec j) := rfl

/-- `wDel` depends only on the germ of `F` at `z`. -/
lemma wDel_congr_of_eventuallyEq {k : Fin n} {F G : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hFG : F =ᶠ[𝓝 z] G) : wDel k F z = wDel k G z := by
  simp only [wDel, hFG.fderiv_eq]

/-- `wDelBar` depends only on the germ of `F` at `z`. -/
lemma wDelBar_congr_of_eventuallyEq {k : Fin n} {F G : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hFG : F =ᶠ[𝓝 z] G) : wDelBar k F z = wDelBar k G z := by
  simp only [wDelBar, hFG.fderiv_eq]

/-- `wDel` lowers `ContDiffAt` regularity by one order. -/
lemma contDiffAt_wDel {k : Fin n} {m : ℕ} {F : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hF : ContDiffAt ℝ (m + 1 : ℕ) F z) : ContDiffAt ℝ m (wDel k F) z := by
  have hd : ContDiffAt ℝ m (fderiv ℝ F) z :=
    hF.fderiv_right (m := (m : WithTop ℕ∞)) (by norm_cast)
  have h1 : ContDiffAt ℝ m (fun y ↦ fderiv ℝ F y (eVec k)) z :=
    (ContinuousLinearMap.apply ℝ ℂ (eVec k)).contDiff.contDiffAt.comp z hd
  have h2 : ContDiffAt ℝ m (fun y ↦ fderiv ℝ F y (Complex.I • eVec k)) z :=
    (ContinuousLinearMap.apply ℝ ℂ (Complex.I • eVec k)).contDiff.contDiffAt.comp z hd
  exact contDiffAt_const.mul (h1.sub (contDiffAt_const.mul h2))

/-- `wDelBar` lowers `ContDiffAt` regularity by one order. -/
lemma contDiffAt_wDelBar {k : Fin n} {m : ℕ} {F : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hF : ContDiffAt ℝ (m + 1 : ℕ) F z) : ContDiffAt ℝ m (wDelBar k F) z := by
  have hd : ContDiffAt ℝ m (fderiv ℝ F) z :=
    hF.fderiv_right (m := (m : WithTop ℕ∞)) (by norm_cast)
  have h1 : ContDiffAt ℝ m (fun y ↦ fderiv ℝ F y (eVec k)) z :=
    (ContinuousLinearMap.apply ℝ ℂ (eVec k)).contDiff.contDiffAt.comp z hd
  have h2 : ContDiffAt ℝ m (fun y ↦ fderiv ℝ F y (Complex.I • eVec k)) z :=
    (ContinuousLinearMap.apply ℝ ℂ (Complex.I • eVec k)).contDiff.contDiffAt.comp z hd
  exact contDiffAt_const.mul (h1.add (contDiffAt_const.mul h2))

/-- `wDel` of a constant function is zero. -/
@[simp] lemma wDel_const (k : Fin n) (c : ℂ) (z : Fin n → ℂ) : wDel k (fun _ ↦ c) z = 0 := by
  simp [wDel]

/-- `wDelBar` of a constant function is zero. -/
@[simp] lemma wDelBar_const (k : Fin n) (c : ℂ) (z : Fin n → ℂ) :
    wDelBar k (fun _ ↦ c) z = 0 := by
  simp [wDelBar]

/-- Additivity of `wDel`. -/
lemma wDel_add {k : Fin n} {F G : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    wDel k (fun y ↦ F y + G y) z = wDel k F z + wDel k G z := by
  simp only [wDel, fderiv_fun_add hF hG, add_apply]; ring

/-- Additivity of `wDelBar`. -/
lemma wDelBar_add {k : Fin n} {F G : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    wDelBar k (fun y ↦ F y + G y) z = wDelBar k F z + wDelBar k G z := by
  simp only [wDelBar, fderiv_fun_add hF hG, add_apply]; ring

/-- Scalar multiplication rule for `wDel`. -/
lemma wDel_const_mul {k : Fin n} (c : ℂ) {F : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hF : DifferentiableAt ℝ F z) :
    wDel k (fun y ↦ c * F y) z = c * wDel k F z := by
  have h : fderiv ℝ (fun y ↦ c * F y) z = c • fderiv ℝ F z := by
    have := fderiv_fun_const_smul (𝕜 := ℝ) (c := c) hF
    simpa [smul_eq_mul] using this
  simp only [wDel, h, smul_apply, smul_eq_mul]; ring

/-- Scalar multiplication rule for `wDelBar`. -/
lemma wDelBar_const_mul {k : Fin n} (c : ℂ) {F : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hF : DifferentiableAt ℝ F z) :
    wDelBar k (fun y ↦ c * F y) z = c * wDelBar k F z := by
  have h : fderiv ℝ (fun y ↦ c * F y) z = c • fderiv ℝ F z := by
    have := fderiv_fun_const_smul (𝕜 := ℝ) (c := c) hF
    simpa [smul_eq_mul] using this
  simp only [wDelBar, h, smul_apply, smul_eq_mul]; ring

/-- Linearity of `wDel` over finite sums. -/
lemma wDel_sum {ι : Type*} (s : Finset ι) {k : Fin n} {F : ι → (Fin n → ℂ) → ℂ}
    {z : Fin n → ℂ} (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) z) :
    wDel k (fun y ↦ ∑ i ∈ s, F i y) z = ∑ i ∈ s, wDel k (F i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wDel_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [wDel_add (hF a (Finset.mem_insert_self _ _))
        (DifferentiableAt.fun_sum fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]

/-- Linearity of `wDelBar` over finite sums. -/
lemma wDelBar_sum {ι : Type*} (s : Finset ι) {k : Fin n} {F : ι → (Fin n → ℂ) → ℂ}
    {z : Fin n → ℂ} (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) z) :
    wDelBar k (fun y ↦ ∑ i ∈ s, F i y) z = ∑ i ∈ s, wDelBar k (F i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wDelBar_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [wDelBar_add (hF a (Finset.mem_insert_self _ _))
        (DifferentiableAt.fun_sum fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]

/-- Product rule for `wDel`. -/
lemma wDel_mul {k : Fin n} {F G : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    wDel k (fun y ↦ F y * G y) z = F z * wDel k G z + G z * wDel k F z := by
  have hm := fderiv_fun_mul hF hG
  simp only [wDel, hm, add_apply, smul_apply, smul_eq_mul]; ring

/-- Product rule for `wDelBar`. -/
lemma wDelBar_mul {k : Fin n} {F G : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    wDelBar k (fun y ↦ F y * G y) z = F z * wDelBar k G z + G z * wDelBar k F z := by
  have hm := fderiv_fun_mul hF hG
  simp only [wDelBar, hm, add_apply, smul_apply, smul_eq_mul]; ring

/-- Conjugation rule `∂_k (star F) = star (∂̄_k F)`. -/
lemma wDel_star {k : Fin n} {F : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hF : DifferentiableAt ℝ F z) :
    wDel k (fun y ↦ star (F y)) z = star (wDelBar k F z) := by
  have hcomp : fderiv ℝ (fun y ↦ star (F y)) z =
      Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ F z) :=
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hF.hasFDerivAt).fderiv
  rw [wDel, wDelBar, hcomp]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, star_def, map_mul, map_add, map_inv₀, map_ofNat, Complex.conj_I]
  ring

/-- Conjugation rule `∂̄_k (star F) = star (∂_k F)`. -/
lemma wDelBar_star {k : Fin n} {F : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hF : DifferentiableAt ℝ F z) :
    wDelBar k (fun y ↦ star (F y)) z = star (wDel k F z) := by
  have h := wDel_star (k := k) (F := fun y ↦ star (F y)) (z := z)
    (Complex.conjCLE.differentiableAt.comp z hF)
  simpa [star_star] using congrArg star h.symm

private lemma fderiv_ofReal_comp {h : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ}
    (hh : DifferentiableAt ℝ h z) (v : Fin n → ℂ) :
    fderiv ℝ (fun y ↦ (h y : ℂ)) z v = (fderiv ℝ h z v : ℂ) := by
  have hc := (Complex.ofRealCLM.hasFDerivAt.comp z hh.hasFDerivAt).fderiv
  exact congrArg (fun L : (Fin n → ℂ) →L[ℝ] ℂ ↦ L v) hc

private lemma wDel_ofReal_apply {k : Fin n} {h : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ}
    (hh : DifferentiableAt ℝ h z) :
    wDel k (fun y ↦ (h y : ℂ)) z =
      (2 : ℂ)⁻¹ * ((fderiv ℝ h z (eVec k) : ℂ) -
        Complex.I * (fderiv ℝ h z (Complex.I • eVec k) : ℂ)) := by
  simp only [wDel, fderiv_ofReal_comp hh]

private lemma wDelBar_ofReal_eq_star_wDel {k : Fin n} {h : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ}
    (hh : DifferentiableAt ℝ h z) :
    wDelBar k (fun y ↦ (h y : ℂ)) z = star (wDel k (fun y ↦ (h y : ℂ)) z) := by
  have h1 := wDelBar_star (k := k) (F := fun y ↦ (h y : ℂ)) (z := z)
    (Complex.ofRealCLM.differentiableAt.comp z hh)
  simpa using h1

private lemma fderiv_wDel_apply {k : Fin n} {F : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hF : ContDiffAt ℝ 2 F z) (v : Fin n → ℂ) :
    fderiv ℝ (wDel k F) z v =
      (2 : ℂ)⁻¹ * (fderiv ℝ (fderiv ℝ F) z v (eVec k) -
        Complex.I * fderiv ℝ (fderiv ℝ F) z v (Complex.I • eVec k)) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ F) z :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h1 : HasFDerivAt (fun y ↦ fderiv ℝ F y (eVec k))
      ((ContinuousLinearMap.apply ℝ ℂ (eVec k)).comp (fderiv ℝ (fderiv ℝ F) z)) z :=
    (ContinuousLinearMap.apply ℝ ℂ (eVec k)).hasFDerivAt.comp z hd.hasFDerivAt
  have h2 : HasFDerivAt (fun y ↦ fderiv ℝ F y (Complex.I • eVec k))
      ((ContinuousLinearMap.apply ℝ ℂ (Complex.I • eVec k)).comp (fderiv ℝ (fderiv ℝ F) z)) z :=
    (ContinuousLinearMap.apply ℝ ℂ (Complex.I • eVec k)).hasFDerivAt.comp z hd.hasFDerivAt
  have h3 : HasFDerivAt (wDel k F)
      ((2 : ℂ)⁻¹ • (((ContinuousLinearMap.apply ℝ ℂ (eVec k)).comp
          (fderiv ℝ (fderiv ℝ F) z)) -
        Complex.I • ((ContinuousLinearMap.apply ℝ ℂ (Complex.I • eVec k)).comp
          (fderiv ℝ (fderiv ℝ F) z)))) z := by
    have hb := (h1.sub (h2.const_smul Complex.I)).const_smul (2 : ℂ)⁻¹
    have heq : (fun y ↦ (2 : ℂ)⁻¹ • (fderiv ℝ F y (eVec k) -
        Complex.I • fderiv ℝ F y (Complex.I • eVec k))) = wDel k F := by
      funext y; simp [wDel, smul_eq_mul]
    exact heq ▸ hb
  have heq := congrArg (fun L : (Fin n → ℂ) →L[ℝ] ℂ ↦ L v) h3.fderiv
  simpa [smul_eq_mul] using heq

private lemma fderiv_wDelBar_apply {k : Fin n} {F : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hF : ContDiffAt ℝ 2 F z) (v : Fin n → ℂ) :
    fderiv ℝ (wDelBar k F) z v =
      (2 : ℂ)⁻¹ * (fderiv ℝ (fderiv ℝ F) z v (eVec k) +
        Complex.I * fderiv ℝ (fderiv ℝ F) z v (Complex.I • eVec k)) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ F) z :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h1 : HasFDerivAt (fun y ↦ fderiv ℝ F y (eVec k))
      ((ContinuousLinearMap.apply ℝ ℂ (eVec k)).comp (fderiv ℝ (fderiv ℝ F) z)) z :=
    (ContinuousLinearMap.apply ℝ ℂ (eVec k)).hasFDerivAt.comp z hd.hasFDerivAt
  have h2 : HasFDerivAt (fun y ↦ fderiv ℝ F y (Complex.I • eVec k))
      ((ContinuousLinearMap.apply ℝ ℂ (Complex.I • eVec k)).comp (fderiv ℝ (fderiv ℝ F) z)) z :=
    (ContinuousLinearMap.apply ℝ ℂ (Complex.I • eVec k)).hasFDerivAt.comp z hd.hasFDerivAt
  have h3 : HasFDerivAt (wDelBar k F)
      ((2 : ℂ)⁻¹ • (((ContinuousLinearMap.apply ℝ ℂ (eVec k)).comp
          (fderiv ℝ (fderiv ℝ F) z)) +
        Complex.I • ((ContinuousLinearMap.apply ℝ ℂ (Complex.I • eVec k)).comp
          (fderiv ℝ (fderiv ℝ F) z)))) z := by
    have hb := (h1.add (h2.const_smul Complex.I)).const_smul (2 : ℂ)⁻¹
    have heq : (fun y ↦ (2 : ℂ)⁻¹ • (fderiv ℝ F y (eVec k) +
        Complex.I • fderiv ℝ F y (Complex.I • eVec k))) = wDelBar k F := by
      funext y; simp [wDelBar, smul_eq_mul]
    exact heq ▸ hb
  have heq := congrArg (fun L : (Fin n → ℂ) →L[ℝ] ℂ ↦ L v) h3.fderiv
  rw [heq]; simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, smul_eq_mul]

/-- For a `C²` real function `h`, `∂/∂z̄_i (∂/∂z_j h)` equals `leviForm h z (eVec i) (eVec j)`. -/
lemma wDelBar_wDel_ofReal_eq_leviForm {i j : Fin n} {h : (Fin n → ℂ) → ℝ}
    {z : Fin n → ℂ} (hh : ContDiffAt ℝ 2 h z) :
    wDelBar i (wDel j (fun y ↦ (h y : ℂ))) z = leviForm h z (eVec i) (eVec j) := by
  have hC : ContDiffAt ℝ 2 (fun y ↦ (h y : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z hh
  have h2 (u v : Fin n → ℂ) :
      fderiv ℝ (fderiv ℝ (fun y ↦ (h y : ℂ))) z u v = (fderiv ℝ (fderiv ℝ h) z u v : ℂ) := by
    have h1 : fderiv ℝ (fun y ↦ (h y : ℂ)) =ᶠ[𝓝 z]
        fun y ↦ Complex.ofRealCLM.comp (fderiv ℝ h y) := by
      filter_upwards [hh.eventually (by simp)] with y hy
      ext w; exact fderiv_ofReal_comp (hy.differentiableAt two_ne_zero) w
    rw [h1.fderiv_eq]
    let compL : ((Fin n → ℂ) →L[ℝ] ℝ) →L[ℝ] ((Fin n → ℂ) →L[ℝ] ℂ) :=
      ContinuousLinearMap.compL ℝ (Fin n → ℂ) ℝ ℂ Complex.ofRealCLM
    have hd : DifferentiableAt ℝ (fderiv ℝ h) z :=
      (hh.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hc := (compL.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
    have hEq := congrArg (fun L : (Fin n → ℂ) →L[ℝ] ((Fin n → ℂ) →L[ℝ] ℂ) ↦ L u v) hc
    simpa [compL, Function.comp_def] using hEq
  simp only [wDelBar, fderiv_wDel_apply hC, h2]
  apply Complex.ext
  · simp [re_leviForm_apply]; ring
  · simp [im_leviForm_apply]; ring

/-- Clairaut commutation: `∂_k ∂_l F = ∂_l ∂_k F` for `C²` functions. -/
lemma wDel_wDel_comm {k l : Fin n} {F : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hF : ContDiffAt ℝ 2 F z) : wDel k (wDel l F) z = wDel l (wDel k F) z := by
  have hsym := hF.isSymmSndFDerivAt (by simp)
  simp only [wDel, fderiv_wDel_apply hF]
  rw [hsym (eVec k) (eVec l), hsym (eVec k) (Complex.I • eVec l),
    hsym (Complex.I • eVec k) (eVec l), hsym (Complex.I • eVec k) (Complex.I • eVec l)]
  ring

/-- Clairaut commutation: `∂̄_k ∂̄_l F = ∂̄_l ∂̄_k F` for `C²` functions. -/
lemma wDelBar_wDelBar_comm {k l : Fin n} {F : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hF : ContDiffAt ℝ 2 F z) : wDelBar k (wDelBar l F) z = wDelBar l (wDelBar k F) z := by
  have hsym := hF.isSymmSndFDerivAt (by simp)
  simp only [wDelBar, fderiv_wDelBar_apply hF]
  rw [hsym (eVec k) (eVec l), hsym (eVec k) (Complex.I • eVec l),
    hsym (Complex.I • eVec k) (eVec l), hsym (Complex.I • eVec k) (Complex.I • eVec l)]
  ring

/-- Clairaut commutation: `∂_k ∂̄_l F = ∂̄_l ∂_k F` for `C²` functions. -/
lemma wDel_wDelBar_comm {k l : Fin n} {F : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hF : ContDiffAt ℝ 2 F z) : wDel k (wDelBar l F) z = wDelBar l (wDel k F) z := by
  have hsym := hF.isSymmSndFDerivAt (by simp)
  simp only [wDel, wDelBar, fderiv_wDelBar_apply hF, fderiv_wDel_apply hF]
  rw [hsym (eVec k) (eVec l), hsym (eVec k) (Complex.I • eVec l),
    hsym (Complex.I • eVec k) (eVec l), hsym (Complex.I • eVec k) (Complex.I • eVec l)]
  ring

/-- Smoothness of the Levi matrix entries of a `C^{m+2}` real function. -/
lemma contDiffAt_leviMat_entry {m : ℕ} {h : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ}
    (hh : ContDiffAt ℝ (m + 2 : ℕ) h z) (i j : Fin n) :
    ContDiffAt ℝ m (fun y ↦ leviMat h y i j) z := by
  have hC : ContDiffAt ℝ ((m + 1) + 1 : ℕ) (fun y ↦ (h y : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z hh
  have heq : (fun y ↦ leviMat h y i j) =ᶠ[𝓝 z] wDelBar i (wDel j (fun y ↦ (h y : ℂ))) := by
    have hne : ((m + 2 : ℕ) : WithTop ℕ∞) ≠ ∞ := by
      intro h0
      exact ENat.natCast_ne_top (m + 2) (WithTop.coe_injective h0)
    filter_upwards [hh.eventually hne] with y hy
    exact (wDelBar_wDel_ofReal_eq_leviForm (hy.of_le (by norm_cast; omega))).symm
  exact (contDiffAt_wDelBar (contDiffAt_wDel hC)).congr_of_eventuallyEq heq

/-- The Levi matrix of a `C²` real function is Hermitian. -/
lemma isHermitian_leviMat {h : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ}
    (hh : ContDiffAt ℝ 2 h z) : (leviMat h z).IsHermitian := by
  have hsym := hh.isSymmSndFDerivAt (by simp)
  ext i j
  simp only [Matrix.conjTranspose_apply, leviMat, Complex.star_def]
  apply Complex.ext
  · simp [re_leviForm_apply, hsym (eVec j) (eVec i),
      hsym (Complex.I • eVec j) (Complex.I • eVec i)]
  · simp [im_leviForm_apply, hsym (Complex.I • eVec j) (eVec i),
      hsym (eVec j) (Complex.I • eVec i)]; ring

/-- Third-order Kähler symmetry of a Levi matrix: `∂_k g_{i j} = ∂_j g_{i k}` for `C³`
potentials. -/
lemma wDel_leviMat_symm {h : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ}
    (hh : ContDiffAt ℝ 3 h z) (k i j : Fin n) :
    wDel k (fun y ↦ leviMat h y i j) z = wDel j (fun y ↦ leviMat h y i k) z := by
  have hC : ContDiffAt ℝ 3 (fun y ↦ (h y : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z hh
  have heq1 : (fun y ↦ leviMat h y i j) =ᶠ[𝓝 z] wDelBar i (wDel j (fun y ↦ (h y : ℂ))) := by
    filter_upwards [hh.eventually (by simp)] with y hy
    exact (wDelBar_wDel_ofReal_eq_leviForm (hy.of_le (by norm_num))).symm
  have heq2 : (fun y ↦ leviMat h y i k) =ᶠ[𝓝 z] wDelBar i (wDel k (fun y ↦ (h y : ℂ))) := by
    filter_upwards [hh.eventually (by simp)] with y hy
    exact (wDelBar_wDel_ofReal_eq_leviForm (hy.of_le (by norm_num))).symm
  rw [wDel_congr_of_eventuallyEq heq1, wDel_congr_of_eventuallyEq heq2]
  have hdj : ContDiffAt ℝ 2 (wDel j (fun y ↦ (h y : ℂ))) z := contDiffAt_wDel hC
  have hdk : ContDiffAt ℝ 2 (wDel k (fun y ↦ (h y : ℂ))) z := contDiffAt_wDel hC
  rw [wDel_wDelBar_comm hdj, wDel_wDelBar_comm hdk]
  refine wDelBar_congr_of_eventuallyEq ?_
  filter_upwards [hC.eventually (by simp)] with y hy
  exact wDel_wDel_comm (hy.of_le (by norm_num))

/-- If both `wDel k F z = 0` and `wDelBar k F z = 0` for all `k`, then `fderiv ℝ F z = 0`. -/
lemma fderiv_eq_zero_of_wDel_wDelBar_eq_zero {F : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hdel : ∀ k : Fin n, wDel k F z = 0) (hdbar : ∀ k : Fin n, wDelBar k F z = 0) :
    fderiv ℝ F z = 0 := by
  ext v
  have hv : v = ∑ k : Fin n, ((v k).re • eVec k + (v k).im • (Complex.I • eVec k)) := by
    ext j
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, eVec, Pi.single_apply,
      Complex.real_smul, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact (Complex.re_add_im (v j)).symm
  have h1 (k : Fin n) : fderiv ℝ F z (eVec k) = 0 := by
    have ha := hdel k; have hb := hdbar k
    simp only [wDel, wDelBar] at ha hb
    linear_combination ha + hb
  have h2 (k : Fin n) : fderiv ℝ F z (Complex.I • eVec k) = 0 := by
    have ha := hdel k; have hb := hdbar k
    simp only [wDel, wDelBar] at ha hb
    have hI : Complex.I * fderiv ℝ F z (Complex.I • eVec k) = 0 := by
      linear_combination hb - ha
    exact (mul_eq_zero.mp hI).resolve_left Complex.I_ne_zero
  rw [hv, map_sum]
  simp only [map_add, map_smul, h1, h2, smul_zero, add_zero, Finset.sum_const_zero, zero_apply]

end WirtingerCalculus

/-! ### Part 2: Matrix calculus (`inv`, `det`, Jacobi's formula, simultaneous diagonalization) -/

section MatrixCalculus

variable {n : ℕ}

private lemma contDiffAt_finset_prod {ι : Type*} (s : Finset ι) {m : ℕ}
    {f : ι → (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : ∀ i ∈ s, ContDiffAt ℝ m (f i) z) :
    ContDiffAt ℝ m (fun y ↦ ∏ i ∈ s, f i y) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiffAt_const
  | insert a s ha ih =>
    have heq : (fun y ↦ ∏ i ∈ insert a s, f i y) = fun y ↦ f a y * ∏ i ∈ s, f i y := by
      funext y; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self _ _)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma differentiableAt_finset_prod {ι : Type*} (s : Finset ι)
    {f : ι → (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) :
    DifferentiableAt ℝ (fun y ↦ ∏ i ∈ s, f i y) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun y ↦ ∏ i ∈ insert a s, f i y) = fun y ↦ f a y * ∏ i ∈ s, f i y := by
      funext y; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self _ _)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma contDiffAt_det {m : ℕ} {M : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {z : Fin n → ℂ} (hM : ∀ i j, ContDiffAt ℝ m (fun y ↦ M y i j) z) :
    ContDiffAt ℝ m (fun y ↦ (M y).det) z := by
  have heq : (fun y ↦ (M y).det) =
      fun y ↦ ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, M y (σ i) i := by
    funext y; exact Matrix.det_apply' (M y)
  rw [heq]
  exact ContDiffAt.sum fun σ _ ↦
    contDiffAt_const.mul (contDiffAt_finset_prod Finset.univ fun i _ ↦ hM (σ i) i)

private lemma contDiffAt_adjugate {m : ℕ} {M : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {z : Fin n → ℂ} (hM : ∀ i j, ContDiffAt ℝ m (fun y ↦ M y i j) z) (i j : Fin n) :
    ContDiffAt ℝ m (fun y ↦ (M y).adjugate i j) z := by
  have heq : (fun y ↦ (M y).adjugate i j) =
      fun y ↦ ((M y).updateRow j (Pi.single i 1)).det := by
    funext y; exact Matrix.adjugate_apply (M y) i j
  rw [heq]
  refine contDiffAt_det fun r s ↦ ?_
  by_cases hr : r = j
  · subst hr; simp only [Matrix.updateRow_self]; exact contDiffAt_const
  · simp only [Matrix.updateRow_ne hr]; exact hM r s

private lemma contDiffAt_matrix_inv {m : ℕ} {M : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {z : Fin n → ℂ} (hM : ∀ i j, ContDiffAt ℝ m (fun y ↦ M y i j) z)
    (hdet : (M z).det ≠ 0) (i j : Fin n) :
    ContDiffAt ℝ m (fun y ↦ (M y)⁻¹ i j) z := by
  have heq : (fun y ↦ (M y)⁻¹ i j) = fun y ↦ ((M y).det)⁻¹ * (M y).adjugate i j := by
    funext y; simp [Matrix.inv_def, smul_eq_mul]
  rw [heq]
  exact ((contDiffAt_det hM).inv hdet).mul (contDiffAt_adjugate hM i j)

private lemma fderiv_prod_finset {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) (v : Fin n → ℂ) :
    fderiv ℝ (fun y ↦ ∏ i ∈ s, f i y) z v =
      ∑ i ∈ s, (∏ j ∈ s.erase i, f j z) * fderiv ℝ (f i) z v := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : DifferentiableAt ℝ (f a) z := hf a (Finset.mem_insert_self _ _)
    have hfs : DifferentiableAt ℝ (fun y ↦ ∏ i ∈ s, f i y) z :=
      differentiableAt_finset_prod s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hmul : fderiv ℝ (fun y ↦ ∏ i ∈ insert a s, f i y) z v =
        f a z * fderiv ℝ (fun y ↦ ∏ i ∈ s, f i y) z v +
          (∏ i ∈ s, f i z) * fderiv ℝ (f a) z v := by
      have heq : (fun y ↦ ∏ i ∈ insert a s, f i y) =
          fun y ↦ f a y * ∏ i ∈ s, f i y := by
        funext y; exact Finset.prod_insert ha
      rw [heq, fderiv_fun_mul hfa hfs]
      simp [smul_eq_mul]
    rw [hmul, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hia : a ≠ i := fun h ↦ ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hia, Finset.prod_insert (by simp [ha]), mul_assoc]

/-- Jacobi's formula for the real Fréchet derivative of `det M` at an invertible point. -/
private lemma fderiv_det_apply {M : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ} {z : Fin n → ℂ}
    (hM : ∀ i j, DifferentiableAt ℝ (fun y ↦ M y i j) z) (hdet : (M z).det ≠ 0)
    (v : Fin n → ℂ) :
    fderiv ℝ (fun y ↦ (M y).det) z v =
      (M z).det * ∑ p : Fin n, ∑ q : Fin n, (M z)⁻¹ q p *
        fderiv ℝ (fun y ↦ M y p q) z v := by
  have hdet_eq : (fun y ↦ (M y).det) =
      fun y ↦ ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ p : Fin n, M y p (σ p) := by
    funext y; rw [← Matrix.det_transpose, Matrix.det_apply']; rfl
  rw [hdet_eq, fderiv_fun_sum fun σ _ ↦
      (differentiableAt_finset_prod Finset.univ fun p _ ↦ hM p (σ p)).const_mul _]
  simp only [sum_apply]
  have hterm (σ : Equiv.Perm (Fin n)) :
      fderiv ℝ (fun y ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ p : Fin n, M y p (σ p)) z v =
        ∑ p : Fin n, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ((∏ r ∈ Finset.univ.erase p, M z r (σ r)) * fderiv ℝ (fun y ↦ M y p (σ p)) z v) := by
    have hd : DifferentiableAt ℝ (fun y ↦ ∏ p : Fin n, M y p (σ p)) z :=
      differentiableAt_finset_prod Finset.univ fun p _ ↦ hM p (σ p)
    have hcm := fderiv_fun_const_smul (𝕜 := ℝ) (c := ((Equiv.Perm.sign σ : ℤ) : ℂ)) hd
    have hcm' : fderiv ℝ (fun y ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ p : Fin n, M y p (σ p)) z v =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * fderiv ℝ (fun y ↦ ∏ p : Fin n, M y p (σ p)) z v := by
      simpa [smul_eq_mul] using congrArg (fun L : (Fin n → ℂ) →L[ℝ] ℂ ↦ L v) hcm
    rw [hcm', fderiv_prod_finset Finset.univ (fun p _ ↦ hM p (σ p)) v, Finset.mul_sum]
  simp_rw [hterm]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hrow : ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ((∏ r ∈ Finset.univ.erase p, M z r (σ r)) * fderiv ℝ (fun y ↦ M y p (σ p)) z v) =
      ((M z).updateRow p (fun q ↦ fderiv ℝ (fun y ↦ M y p q) z v)).det := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    congr 1
    let N := (M z).updateRow p (fun q ↦ fderiv ℝ (fun y ↦ M y p q) z v)
    change (∏ r ∈ Finset.univ.erase p, M z r (σ r)) * fderiv ℝ (fun y ↦ M y p (σ p)) z v =
      ∏ r : Fin n, N r (σ r)
    rw [mul_comm, ← Finset.mul_prod_erase Finset.univ (fun r ↦ N r (σ r)) (Finset.mem_univ p)]
    congr 1
    · simp only [N, Matrix.updateRow_self]
    · refine Finset.prod_congr rfl fun r hr ↦ ?_
      simp only [N, Matrix.updateRow_ne (Finset.ne_of_mem_erase hr)]
  rw [hrow, Matrix.det_eq_sum_mul_adjugate_row _ p, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Matrix.updateRow_self]
  have hadj : ((M z).updateRow p (fun q ↦ fderiv ℝ (fun y ↦ M y p q) z v)).adjugate q p =
      (M z).adjugate q p := by
    rw [Matrix.adjugate_apply, Matrix.adjugate_apply, Matrix.updateRow_idem]
  rw [hadj]
  have hinv : (M z).det * (M z)⁻¹ q p = (M z).adjugate q p := by
    simp [Matrix.inv_def, smul_eq_mul, mul_inv_cancel_left₀ hdet]
  rw [← hinv]; ring

/-- Jacobi's formula for the holomorphic Wirtinger derivative `wDel k (det M)`. -/
private lemma wDel_det {k : Fin n} {M : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ} {z : Fin n → ℂ}
    (hM : ∀ i j, DifferentiableAt ℝ (fun y ↦ M y i j) z) (hdet : (M z).det ≠ 0) :
    wDel k (fun y ↦ (M y).det) z =
      (M z).det * ∑ p : Fin n, ∑ q : Fin n, (M z)⁻¹ q p * wDel k (fun y ↦ M y p q) z := by
  simp only [wDel, fderiv_det_apply hM hdet, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring

private lemma inv_diagonal_of_pos {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i) :
    (Matrix.diagonal (fun i ↦ (lam i : ℂ)))⁻¹ = Matrix.diagonal (fun i ↦ ((lam i : ℂ)⁻¹)) := by
  refine Matrix.inv_eq_right_inv ?_
  ext a b
  by_cases hab : a = b
  · subst hab
    have hne : (lam a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hlam a).ne'
    simp [hne]
  · simp [hab]

/-- First derivative of `M⁻¹` at a diagonal matrix `M 0 = diag(lam)`. -/
private lemma wDelBar_matrix_inv_diag {k : Fin n} {M : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    (hM : ∀ i j, ContDiffAt ℝ 1 (fun y ↦ M y i j) 0)
    (hM0 : M 0 = Matrix.diagonal (fun i ↦ (lam i : ℂ))) (q p : Fin n) :
    wDelBar k (fun y ↦ (M y)⁻¹ q p) 0 =
      - ((lam q : ℂ)⁻¹ * (lam p : ℂ)⁻¹) * wDelBar k (fun y ↦ M y q p) 0 := by
  have hdet0 : (M 0).det ≠ 0 := by
    rw [hM0, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Complex.ofReal_ne_zero.mpr (hlam i).ne'
  have hMinv0 : (M 0)⁻¹ = Matrix.diagonal (fun i ↦ ((lam i : ℂ)⁻¹)) := by
    rw [hM0, inv_diagonal_of_pos hlam]
  have hdet_ev : ∀ᶠ y in 𝓝 (0 : Fin n → ℂ), (M y).det ≠ 0 :=
    (contDiffAt_det hM).continuousAt.eventually_ne hdet0
  have hprod : (fun y ↦ ∑ r : Fin n, (M y)⁻¹ q r * M y r p) =ᶠ[𝓝 (0 : Fin n → ℂ)]
      fun _ ↦ (if q = p then (1 : ℂ) else 0) := by
    filter_upwards [hdet_ev] with y hy
    have hmul : (M y)⁻¹ * M y = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hy)
    have hent := congrFun (congrFun hmul q) p
    simpa [Matrix.mul_apply, Matrix.one_apply] using hent
  have h0 : wDelBar k (fun y ↦ ∑ r : Fin n, (M y)⁻¹ q r * M y r p) 0 = 0 := by
    rw [wDelBar_congr_of_eventuallyEq hprod, wDelBar_const]
  have hinv_diff (r : Fin n) : DifferentiableAt ℝ (fun y ↦ (M y)⁻¹ q r) 0 :=
    (contDiffAt_matrix_inv hM hdet0 q r).differentiableAt one_ne_zero
  have hM_diff (r : Fin n) : DifferentiableAt ℝ (fun y ↦ M y r p) 0 :=
    (hM r p).differentiableAt one_ne_zero
  rw [wDelBar_sum Finset.univ fun r _ ↦ (hinv_diff r).fun_mul (hM_diff r)] at h0
  rw [Finset.sum_congr rfl fun r _ ↦ wDelBar_mul (hinv_diff r) (hM_diff r)] at h0
  rw [hMinv0, hM0] at h0
  simp only [Matrix.diagonal_apply, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
  have hlamp : (lam p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hlam p).ne'
  have hlamq : (lam q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hlam q).ne'
  have heq : (lam p : ℂ) * wDelBar k (fun y ↦ (M y)⁻¹ q p) 0 =
      -(lam q : ℂ)⁻¹ * wDelBar k (fun y ↦ M y q p) 0 := by
    linear_combination h0
  calc wDelBar k (fun y ↦ (M y)⁻¹ q p) 0
      = (lam p : ℂ)⁻¹ * ((lam p : ℂ) * wDelBar k (fun y ↦ (M y)⁻¹ q p) 0) := by
          field_simp [hlamp]
    _ = -((lam q : ℂ)⁻¹ * (lam p : ℂ)⁻¹) * wDelBar k (fun y ↦ M y q p) 0 := by
          rw [heq]; ring

/-- First and second Wirtinger derivatives of `M⁻¹` at `0` when `M 0 = 1` and `DM(0) = 0`. -/
private lemma wDel_wDelBar_matrix_inv_of_id {k : Fin n}
    {M : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    (hM : ∀ i j, ContDiffAt ℝ 2 (fun y ↦ M y i j) 0)
    (hM0 : M 0 = 1) (hdM0 : ∀ i j, fderiv ℝ (fun y ↦ M y i j) 0 = 0) :
    (∀ i j, wDel k (fun y ↦ (M y)⁻¹ i j) 0 = 0 ∧ wDelBar k (fun y ↦ (M y)⁻¹ i j) 0 = 0) ∧
    (∀ i j, wDelBar k (wDel k (fun y ↦ (M y)⁻¹ i j)) 0 =
      - wDelBar k (wDel k (fun y ↦ M y i j)) 0) := by
  have hdet0 : (M 0).det ≠ 0 := by simp [hM0]
  have hMinv0 : (M 0)⁻¹ = 1 := by simp [hM0]
  have hdet_ev : ∀ᶠ y in 𝓝 (0 : Fin n → ℂ), (M y).det ≠ 0 :=
    (contDiffAt_det hM).continuousAt.eventually_ne hdet0
  have hM1 (i j : Fin n) : ContDiffAt ℝ 1 (fun y ↦ M y i j) 0 := (hM i j).of_le (by norm_num)
  have hMinv2 (i j : Fin n) : ContDiffAt ℝ 2 (fun y ↦ (M y)⁻¹ i j) 0 :=
    contDiffAt_matrix_inv hM hdet0 i j
  have hd_zero (i j : Fin n) :
      wDel k (fun y ↦ M y i j) 0 = 0 ∧ wDelBar k (fun y ↦ M y i j) 0 = 0 := by
    simp [wDel, wDelBar, hdM0 i j]
  have hinv_dbar (i j : Fin n) : wDelBar k (fun y ↦ (M y)⁻¹ i j) 0 = 0 := by
    have hdiag : M 0 = Matrix.diagonal (fun _ : Fin n ↦ ((1 : ℝ) : ℂ)) := by
      ext a b; simp [hM0, Matrix.one_apply, Matrix.diagonal_apply]
    have h :=
      wDelBar_matrix_inv_diag (k := k) (lam := fun _ ↦ 1) (fun _ ↦ zero_lt_one) hM1 hdiag i j
    rw [(hd_zero i j).2, mul_zero] at h
    exact h
  have hprod_ev (i j : Fin n) :
      (fun y ↦ ∑ r : Fin n, M y i r * (M y)⁻¹ r j) =ᶠ[𝓝 (0 : Fin n → ℂ)]
        fun _ ↦ (if i = j then (1 : ℂ) else 0) := by
    filter_upwards [hdet_ev] with y hy
    have hmul : M y * (M y)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hy)
    have hent := congrFun (congrFun hmul i) j
    simpa [Matrix.mul_apply, Matrix.one_apply] using hent
  have hdel_prod (i j : Fin n) :
      (fun y ↦ ∑ r : Fin n, (M y i r * wDel k (fun z ↦ (M z)⁻¹ r j) y +
        (M y)⁻¹ r j * wDel k (fun z ↦ M z i r) y)) =ᶠ[𝓝 (0 : Fin n → ℂ)] fun _ ↦ (0 : ℂ) := by
    have hMall : ∀ᶠ y in 𝓝 (0 : Fin n → ℂ), ∀ a b, DifferentiableAt ℝ (fun z ↦ M z a b) y := by
      have : ∀ a b, ∀ᶠ y in 𝓝 (0 : Fin n → ℂ), DifferentiableAt ℝ (fun z ↦ M z a b) y :=
        fun a b ↦ ((hM a b).eventually (by simp)).mono fun y hy ↦ hy.differentiableAt two_ne_zero
      exact Filter.eventually_all.mpr fun a ↦ Filter.eventually_all.mpr fun b ↦ this a b
    have hInvAll : ∀ᶠ y in 𝓝 (0 : Fin n → ℂ), ∀ a b,
        DifferentiableAt ℝ (fun z ↦ (M z)⁻¹ a b) y := by
      have : ∀ a b, ∀ᶠ y in 𝓝 (0 : Fin n → ℂ), DifferentiableAt ℝ (fun z ↦ (M z)⁻¹ a b) y :=
        fun a b ↦ ((hMinv2 a b).eventually (by simp)).mono fun y hy ↦
          hy.differentiableAt two_ne_zero
      exact Filter.eventually_all.mpr fun a ↦ Filter.eventually_all.mpr fun b ↦ this a b
    filter_upwards [(hprod_ev i j).eventually_nhds, hMall, hInvAll] with y hy hMy hIy
    have h0 : wDel k (fun z ↦ ∑ r : Fin n, M z i r * (M z)⁻¹ r j) y = 0 := by
      rw [wDel_congr_of_eventuallyEq hy, wDel_const]
    rw [wDel_sum Finset.univ fun r _ ↦ (hMy i r).fun_mul (hIy r j)] at h0
    rw [← h0]
    exact Finset.sum_congr rfl fun r _ ↦ (wDel_mul (hMy i r) (hIy r j)).symm
  have hinv_del (i j : Fin n) : wDel k (fun y ↦ (M y)⁻¹ i j) 0 = 0 := by
    have h0 := (hdel_prod i j).self_of_nhds
    simp only [hM0, Matrix.one_apply, (hd_zero _ _).1, mul_zero, add_zero, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h0
    exact h0
  refine ⟨fun i j ↦ ⟨hinv_del i j, hinv_dbar i j⟩, fun i j ↦ ?_⟩
  have h0 : wDelBar k (fun y ↦ ∑ r : Fin n, (M y i r * wDel k (fun z ↦ (M z)⁻¹ r j) y +
      (M y)⁻¹ r j * wDel k (fun z ↦ M z i r) y)) 0 = 0 := by
    rw [wDelBar_congr_of_eventuallyEq (hdel_prod i j), wDelBar_const]
  have hd_term (r : Fin n) :
      DifferentiableAt ℝ (fun y ↦ M y i r * wDel k (fun z ↦ (M z)⁻¹ r j) y +
        (M y)⁻¹ r j * wDel k (fun z ↦ M z i r) y) 0 :=
    (((hM i r).differentiableAt two_ne_zero).fun_mul
      ((contDiffAt_wDel (hMinv2 r j)).differentiableAt one_ne_zero)).fun_add
    (((hMinv2 r j).differentiableAt two_ne_zero).fun_mul
      ((contDiffAt_wDel (hM i r)).differentiableAt one_ne_zero))
  rw [wDelBar_sum Finset.univ fun r _ ↦ hd_term r] at h0
  have hsplit (r : Fin n) :
      wDelBar k (fun y ↦ M y i r * wDel k (fun z ↦ (M z)⁻¹ r j) y +
        (M y)⁻¹ r j * wDel k (fun z ↦ M z i r) y) 0 =
      (if i = r then (1 : ℂ) else 0) * wDelBar k (wDel k (fun z ↦ (M z)⁻¹ r j)) 0 +
      (if r = j then (1 : ℂ) else 0) * wDelBar k (wDel k (fun z ↦ M z i r)) 0 := by
    rw [wDelBar_add (((hM i r).differentiableAt two_ne_zero).fun_mul
        ((contDiffAt_wDel (hMinv2 r j)).differentiableAt one_ne_zero))
      (((hMinv2 r j).differentiableAt two_ne_zero).fun_mul
        ((contDiffAt_wDel (hM i r)).differentiableAt one_ne_zero)),
      wDelBar_mul ((hM i r).differentiableAt two_ne_zero)
        ((contDiffAt_wDel (hMinv2 r j)).differentiableAt one_ne_zero),
      wDelBar_mul ((hMinv2 r j).differentiableAt two_ne_zero)
        ((contDiffAt_wDel (hM i r)).differentiableAt one_ne_zero),
      hMinv0, hM0]
    simp only [Matrix.one_apply, (hd_zero _ _).1, (hd_zero _ _).2,
      hinv_del, hinv_dbar, mul_zero, add_zero]
  simp_rw [hsplit] at h0
  simp only [Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
  linear_combination h0

/-- Second Wirtinger derivative of `log (det M).re` for a Hermitian matrix function `M` that is
positive diagonal at `0`. -/
private lemma leviForm_log_det_diag {a : Fin n}
    {M : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ} {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    (hM : ∀ i j, ContDiffAt ℝ 2 (fun y ↦ M y i j) 0)
    (hHerm : ∀ᶠ y in 𝓝 (0 : Fin n → ℂ), (M y).IsHermitian)
    (hM0 : M 0 = Matrix.diagonal (fun i ↦ (lam i : ℂ))) :
    (leviForm (fun y ↦ Real.log (M y).det.re) 0 (eVec a) (eVec a)).re =
      ∑ p : Fin n, (lam p)⁻¹ * (wDelBar a (wDel a (fun y ↦ M y p p)) 0).re -
        ∑ p : Fin n, ∑ q : Fin n, (lam p * lam q)⁻¹ * ‖wDel a (fun y ↦ M y p q) 0‖ ^ 2 := by
  have hdet0 : (M 0).det = ((∏ i : Fin n, lam i : ℝ) : ℂ) := by
    rw [hM0, Matrix.det_diagonal]; simp
  have hprod_pos : 0 < ∏ i : Fin n, lam i := Finset.prod_pos fun i _ ↦ hlam i
  have hdet0_ne : (M 0).det ≠ 0 := by
    rw [hdet0]; exact Complex.ofReal_ne_zero.mpr hprod_pos.ne'
  have hdet_real : ∀ᶠ y in 𝓝 (0 : Fin n → ℂ), (M y).det = (((M y).det.re : ℝ) : ℂ) := by
    filter_upwards [hHerm] with y hy
    have hconj : star (M y).det = (M y).det := by
      rw [← Matrix.det_conjTranspose, hy.eq]
    exact (Complex.conj_eq_iff_re.mp hconj).symm
  have hdet0_re_pos : 0 < (M 0).det.re := by rw [hdet0, Complex.ofReal_re]; exact hprod_pos
  have hdet_re_pos : ∀ᶠ y in 𝓝 (0 : Fin n → ℂ), 0 < (M y).det.re := by
    have hcont : ContinuousAt (fun y ↦ (M y).det.re) 0 :=
      Complex.continuous_re.continuousAt.comp (contDiffAt_det hM).continuousAt
    exact hcont.eventually (Ioi_mem_nhds hdet0_re_pos)
  have hdet_re_c2 : ContDiffAt ℝ 2 (fun y ↦ (M y).det.re) 0 :=
    Complex.reCLM.contDiff.contDiffAt.comp 0 (contDiffAt_det hM)
  have hlog_c2 : ContDiffAt ℝ 2 (fun y ↦ Real.log (M y).det.re) 0 :=
    hdet_re_c2.log hdet0_re_pos.ne'
  have hMinv2 (i j : Fin n) : ContDiffAt ℝ 2 (fun y ↦ (M y)⁻¹ i j) 0 :=
    contDiffAt_matrix_inv hM hdet0_ne i j
  have hdel_log : wDel a (fun y ↦ (Real.log (M y).det.re : ℂ)) =ᶠ[𝓝 (0 : Fin n → ℂ)]
      fun y ↦ ∑ p : Fin n, ∑ q : Fin n, (M y)⁻¹ q p * wDel a (fun z ↦ M z p q) y := by
    have hMall : ∀ᶠ y in 𝓝 (0 : Fin n → ℂ), ∀ i j, DifferentiableAt ℝ (fun z ↦ M z i j) y := by
      have : ∀ i j, ∀ᶠ y in 𝓝 (0 : Fin n → ℂ), DifferentiableAt ℝ (fun z ↦ M z i j) y :=
        fun i j ↦ ((hM i j).eventually (by simp)).mono fun y hy ↦ hy.differentiableAt two_ne_zero
      exact Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ this i j
    filter_upwards [hdet_real.eventually_nhds, hdet_re_pos, hdet_re_c2.eventually (by simp),
      hMall] with y hy_real hy_pos hy_c2 hMy
    have hy_real0 : (M y).det = (((M y).det.re : ℝ) : ℂ) := hy_real.self_of_nhds
    have hy_det_ne : (M y).det ≠ 0 := by
      rw [hy_real0]; exact Complex.ofReal_ne_zero.mpr hy_pos.ne'
    have hlog_d : DifferentiableAt ℝ (fun z ↦ Real.log (M z).det.re) y :=
      (hy_c2.differentiableAt two_ne_zero).log hy_pos.ne'
    have hchain (v : Fin n → ℂ) :
        fderiv ℝ (fun z ↦ Real.log (M z).det.re) y v =
          ((M y).det.re)⁻¹ * fderiv ℝ (fun z ↦ (M z).det.re) y v := by
      have h1 := ((Real.hasDerivAt_log hy_pos.ne').hasFDerivAt.comp y
        (hy_c2.differentiableAt two_ne_zero).hasFDerivAt).fderiv
      have h2 := congrArg (fun L : (Fin n → ℂ) →L[ℝ] ℝ ↦ L v) h1
      simpa [Function.comp_def, smul_eq_mul, mul_comm] using h2
    have hre_fderiv (v : Fin n → ℂ) :
        (fderiv ℝ (fun z ↦ (M z).det.re) y v : ℂ) = fderiv ℝ (fun z ↦ (M z).det) y v := by
      have h1 : (fun z ↦ (M z).det) =ᶠ[𝓝 y] fun z ↦ (((M z).det.re : ℝ) : ℂ) := hy_real
      rw [h1.fderiv_eq, fderiv_ofReal_comp (hy_c2.differentiableAt two_ne_zero)]
    rw [wDel_ofReal_apply hlog_d, hchain, hchain]
    simp only [Complex.ofReal_mul, Complex.ofReal_inv, hre_fderiv]
    have hjac := wDel_det (k := a) hMy hy_det_ne
    have hfactor : (2 : ℂ)⁻¹ * (((M y).det.re : ℂ)⁻¹ * fderiv ℝ (fun z ↦ (M z).det) y (eVec a) -
        Complex.I * (((M y).det.re : ℂ)⁻¹ *
          fderiv ℝ (fun z ↦ (M z).det) y (Complex.I • eVec a))) =
        ((M y).det)⁻¹ * wDel a (fun z ↦ (M z).det) y := by
      calc (2 : ℂ)⁻¹ * (((M y).det.re : ℂ)⁻¹ * fderiv ℝ (fun z ↦ (M z).det) y (eVec a) -
            Complex.I * (((M y).det.re : ℂ)⁻¹ *
              fderiv ℝ (fun z ↦ (M z).det) y (Complex.I • eVec a)))
          = (((M y).det.re : ℂ))⁻¹ * wDel a (fun z ↦ (M z).det) y := by simp only [wDel]; ring
        _ = ((M y).det)⁻¹ * wDel a (fun z ↦ (M z).det) y := by rw [← hy_real0]
    rw [hfactor, hjac, inv_mul_cancel_left₀ hy_det_ne]
  have hlevi_eq : leviForm (fun y ↦ Real.log (M y).det.re) 0 (eVec a) (eVec a) =
      wDelBar a (fun y ↦ ∑ p : Fin n, ∑ q : Fin n, (M y)⁻¹ q p * wDel a (fun z ↦ M z p q) y) 0 := by
    rw [← wDelBar_wDel_ofReal_eq_leviForm hlog_c2, wDelBar_congr_of_eventuallyEq hdel_log]
  rw [hlevi_eq]
  have hd_inner (p q : Fin n) :
      DifferentiableAt ℝ (fun y ↦ (M y)⁻¹ q p * wDel a (fun z ↦ M z p q) y) 0 :=
    ((hMinv2 q p).differentiableAt two_ne_zero).fun_mul
      ((contDiffAt_wDel (hM p q)).differentiableAt one_ne_zero)
  have hsum_eq :
      wDelBar a (fun y ↦ ∑ p : Fin n, ∑ q : Fin n, (M y)⁻¹ q p * wDel a (fun z ↦ M z p q) y) 0 =
        ∑ p : Fin n, ∑ q : Fin n,
          ((M 0)⁻¹ q p * wDelBar a (wDel a (fun z ↦ M z p q)) 0 +
            wDel a (fun z ↦ M z p q) 0 * wDelBar a (fun y ↦ (M y)⁻¹ q p) 0) := by
    rw [wDelBar_sum Finset.univ fun p _ ↦ DifferentiableAt.fun_sum fun q _ ↦ hd_inner p q]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [wDelBar_sum Finset.univ fun q _ ↦ hd_inner p q]
    exact Finset.sum_congr rfl fun q _ ↦
      wDelBar_mul ((hMinv2 q p).differentiableAt two_ne_zero)
        ((contDiffAt_wDel (hM p q)).differentiableAt one_ne_zero)
  rw [hsum_eq]
  have hMinv0 : (M 0)⁻¹ = Matrix.diagonal (fun i ↦ ((lam i : ℂ)⁻¹)) := by
    rw [hM0, inv_diagonal_of_pos hlam]
  have hM1 (i j : Fin n) : ContDiffAt ℝ 1 (fun y ↦ M y i j) 0 := (hM i j).of_le (by norm_num)
  have hstar (p q : Fin n) :
      wDelBar a (fun y ↦ M y q p) 0 = star (wDel a (fun y ↦ M y p q) 0) := by
    have heq : (fun y ↦ M y q p) =ᶠ[𝓝 (0 : Fin n → ℂ)] fun y ↦ star (M y p q) := by
      filter_upwards [hHerm] with y hy
      have := congrFun (congrFun hy.eq q) p
      simpa [Matrix.conjTranspose_apply] using this.symm
    rw [wDelBar_congr_of_eventuallyEq heq, wDelBar_star ((hM p q).differentiableAt two_ne_zero)]
  have hsimp (p q : Fin n) :
      (M 0)⁻¹ q p * wDelBar a (wDel a (fun z ↦ M z p q)) 0 +
        wDel a (fun z ↦ M z p q) 0 * wDelBar a (fun y ↦ (M y)⁻¹ q p) 0 =
      (if q = p then (((lam p)⁻¹ : ℝ) : ℂ) else 0) * wDelBar a (wDel a (fun z ↦ M z p q)) 0 -
        (((lam p * lam q)⁻¹ * ‖wDel a (fun z ↦ M z p q) 0‖ ^ 2 : ℝ) : ℂ) := by
    rw [hMinv0, Matrix.diagonal_apply, wDelBar_matrix_inv_diag hlam hM1 hM0 q p, hstar p q]
    have hnorm : wDel a (fun z ↦ M z p q) 0 * star (wDel a (fun z ↦ M z p q) 0) =
        ((‖wDel a (fun z ↦ M z p q) 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    push_cast
    calc (if q = p then (lam q : ℂ)⁻¹ else 0) * wDelBar a (wDel a (fun z ↦ M z p q)) 0 +
          wDel a (fun z ↦ M z p q) 0 *
            (-((lam q : ℂ)⁻¹ * (lam p : ℂ)⁻¹) * star (wDel a (fun z ↦ M z p q) 0))
        = (if q = p then (lam p : ℂ)⁻¹ else 0) * wDelBar a (wDel a (fun z ↦ M z p q)) 0 -
            ((lam p : ℂ)⁻¹ * (lam q : ℂ)⁻¹) *
              (wDel a (fun z ↦ M z p q) 0 * star (wDel a (fun z ↦ M z p q) 0)) := by
            by_cases hqp : q = p <;> simp [hqp] <;> ring
      _ = _ := by rw [hnorm]; push_cast; ring
  simp_rw [hsimp]
  simp only [Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Complex.sub_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

/-- Simultaneous diagonalization of two positive-definite Hermitian complex matrices:
there exist `Q` and positive real `lam` such that `Qᴴ * A * Q = 1` and
`Qᴴ * B * Q = diag(lam)`. -/
public lemma exists_simultaneous_diag_posDef {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℂ) (lam : Fin n → ℝ),
      (∀ i, 0 < lam i) ∧ Qᴴ * A * Q = 1 ∧
      Qᴴ * B * Q = Matrix.diagonal (fun i ↦ (lam i : ℂ)) := by
  let U₁ : Matrix (Fin n) (Fin n) ℂ := hA.isHermitian.eigenvectorUnitary
  have hU₁_mul : U₁ᴴ * U₁ = 1 := by
    simpa [U₁, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have hU₁_spec :
      U₁ᴴ * A * U₁ = Matrix.diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : ℂ)) := by
    have h := hA.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    calc U₁ᴴ * A * U₁
        = U₁ᴴ * (U₁ * Matrix.diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : ℂ)) * U₁ᴴ) *
            U₁ := by
            simpa [U₁, Matrix.star_eq_conjTranspose, Function.comp_def] using
              congrArg (fun X ↦ U₁ᴴ * X * U₁) h
      _ = (U₁ᴴ * U₁) * Matrix.diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : ℂ)) *
            (U₁ᴴ * U₁) := by simp [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : ℂ)) := by
            rw [hU₁_mul, Matrix.one_mul, Matrix.mul_one]
  let D : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal (fun i ↦ ((Real.sqrt (hA.isHermitian.eigenvalues i))⁻¹ : ℂ))
  have hD_herm : Dᴴ = D := by
    ext i j; by_cases hij : i = j <;> simp [D, hij, eq_comm]
  let P : Matrix (Fin n) (Fin n) ℂ := U₁ * D
  have hP_A : Pᴴ * A * P = 1 := by
    calc Pᴴ * A * P
        = Dᴴ * (U₁ᴴ * A * U₁) * D := by
            simp [P, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = D * Matrix.diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : ℂ)) * D := by
            rw [hD_herm, hU₁_spec]
      _ = 1 := by
            ext i j
            simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
            by_cases hij : i = j
            · subst hij
              have hpos := hA.eigenvalues_pos i
              simp only [↓reduceIte]
              norm_cast
              rw [mul_comm _ (hA.isHermitian.eigenvalues i), mul_assoc,
                ← mul_inv, Real.mul_self_sqrt hpos.le, mul_inv_cancel₀ hpos.ne']
            · simp [hij]
  have hP_det : P.det ≠ 0 := by
    have h1 := congrArg Matrix.det hP_A
    simp only [Matrix.det_mul, Matrix.det_one] at h1
    exact fun h0 ↦ one_ne_zero (by rw [← h1, h0, mul_zero])
  have hPB : (Pᴴ * B * P).PosDef :=
    hB.conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_of_isUnit
        (Matrix.isUnit_iff_isUnit_det _ |>.mpr (isUnit_iff_ne_zero.mpr hP_det)))
  let U₂ : Matrix (Fin n) (Fin n) ℂ := hPB.isHermitian.eigenvectorUnitary
  have hU₂_mul : U₂ᴴ * U₂ = 1 := by
    simpa [U₂, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hPB.isHermitian.eigenvectorUnitary
  let Q : Matrix (Fin n) (Fin n) ℂ := P * U₂
  refine ⟨Q, hPB.isHermitian.eigenvalues, fun i ↦ hPB.eigenvalues_pos i, ?_, ?_⟩
  · calc Qᴴ * A * Q = U₂ᴴ * (Pᴴ * A * P) * U₂ := by
            simp [Q, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hP_A, Matrix.mul_one, hU₂_mul]
  · have h := hPB.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    calc Qᴴ * B * Q = U₂ᴴ * (Pᴴ * B * P) * U₂ := by
            simp [Q, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = U₂ᴴ * (U₂ * Matrix.diagonal (fun i ↦ (hPB.isHermitian.eigenvalues i : ℂ)) * U₂ᴴ) *
            U₂ := by
            simpa [U₂, Matrix.star_eq_conjTranspose, Function.comp_def] using
              congrArg (fun X ↦ U₂ᴴ * X * U₂) h
      _ = Matrix.diagonal (fun i ↦ (hPB.isHermitian.eigenvalues i : ℂ)) := by
            simp only [Matrix.mul_assoc, hU₂_mul, Matrix.mul_one]
            rw [← Matrix.mul_assoc U₂ᴴ, hU₂_mul, Matrix.one_mul]

end MatrixCalculus

/-! ### Part 3: Yau's pointwise maximum principle and algebraic eigenvalue bound -/

public section YauPointwise

variable {n : ℕ}

/-- Elementary algebraic step in Yau's $C^2$ estimate: from `∏ i, lam i = exp f₀` and
`∑ i, (lam i)⁻¹ ≤ K₀ + C₀ / ∑ i, lam i`, deduce an upper bound on `∑ i, lam i` (works for all
`n ≥ 1`). -/
lemma sum_le_of_prod_eq_of_inv_sum_le {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i)
    {f₀ K₀ C₀ : ℝ} (hK₀ : 0 ≤ K₀) (hC₀ : 0 ≤ C₀)
    (hprod : ∏ i : Fin n, lam i = Real.exp f₀)
    (hinv : ∑ i : Fin n, (lam i)⁻¹ ≤ K₀ + C₀ / (∑ i : Fin n, lam i)) :
    ∑ i : Fin n, lam i ≤ max 1 ((n : ℝ) * Real.exp f₀ * (K₀ + C₀) ^ (n - 1)) := by
  by_cases hS1 : ∑ i : Fin n, lam i ≤ 1
  · exact hS1.trans (le_max_left _ _)
  · push Not at hS1
    have hT : ∑ i : Fin n, (lam i)⁻¹ ≤ K₀ + C₀ := by
      linarith [div_le_self hC₀ hS1.le]
    have hterm (k : Fin n) : lam k ≤ Real.exp f₀ * (K₀ + C₀) ^ (n - 1) := by
      have hprod_split : lam k * ∏ j ∈ Finset.univ.erase k, lam j = Real.exp f₀ := by
        rw [Finset.mul_prod_erase Finset.univ lam (Finset.mem_univ k), hprod]
      have hprod_pos : 0 < ∏ j ∈ Finset.univ.erase k, lam j :=
        Finset.prod_pos fun j _ ↦ hlam j
      have hlamk : lam k = Real.exp f₀ * ∏ j ∈ Finset.univ.erase k, (lam j)⁻¹ := by
        rw [Finset.prod_inv_distrib, ← hprod_split, mul_assoc,
          mul_inv_cancel₀ hprod_pos.ne', mul_one]
      have hbound (j : Fin n) : (lam j)⁻¹ ≤ K₀ + C₀ :=
        (Finset.single_le_sum (fun m _ ↦ inv_nonneg.mpr (hlam m).le) (Finset.mem_univ j)).trans hT
      have hpow_gen : ∀ s : Finset (Fin n), ∏ j ∈ s, (lam j)⁻¹ ≤ (K₀ + C₀) ^ s.card := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
          exact mul_le_mul (hbound a) ih
            (Finset.prod_nonneg fun j _ ↦ inv_nonneg.mpr (hlam j).le) (add_nonneg hK₀ hC₀)
      have hpow : ∏ j ∈ Finset.univ.erase k, (lam j)⁻¹ ≤ (K₀ + C₀) ^ (n - 1) := by
        simpa using hpow_gen (Finset.univ.erase k)
      rw [hlamk]
      exact mul_le_mul_of_nonneg_left hpow (Real.exp_pos f₀).le
    have hsum : ∑ i : Fin n, lam i ≤ (n : ℝ) * Real.exp f₀ * (K₀ + C₀) ^ (n - 1) := by
      calc ∑ i : Fin n, lam i ≤ ∑ _i : Fin n, (Real.exp f₀ * (K₀ + C₀) ^ (n - 1)) :=
              Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (n : ℝ) * Real.exp f₀ * (K₀ + C₀) ^ (n - 1) := by simp [mul_assoc]
    exact hsum.trans (le_max_right _ _)

/-- Fourth-order Kähler symmetry for any `C²` Hermitian matrix function `g` satisfying the
third-order Kähler symmetry `∂_k g_{i j} = ∂_j g_{i k}` near `z`. -/
lemma wDelBar_wDel_diag_comm_of_symm {g : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {z : Fin n → ℂ} (hg : ∀ i j, ContDiffAt ℝ 2 (fun y ↦ g y i j) z)
    (hherm : ∀ᶠ y in 𝓝 z, (g y).IsHermitian)
    (hsymm : ∀ᶠ y in 𝓝 z, ∀ k i j, wDel k (fun x ↦ g x i j) y = wDel j (fun x ↦ g x i k) y)
    (k a : Fin n) :
    wDelBar k (wDel k (fun y ↦ g y a a)) z = wDelBar a (wDel a (fun y ↦ g y k k)) z := by
  have hdbar_symm : ∀ᶠ y in 𝓝 z, ∀ r i j,
      wDelBar r (fun x ↦ g x i j) y = wDelBar i (fun x ↦ g x r j) y := by
    have hdiff : ∀ᶠ y in 𝓝 z, ∀ i j, DifferentiableAt ℝ (fun x ↦ g x i j) y :=
      Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦
        ((hg i j).eventually (by simp)).mono fun y hy ↦ hy.differentiableAt two_ne_zero
    filter_upwards [hherm.eventually_nhds, hsymm, hdiff] with y hyh hys hyd
    intro r i j
    have hstar (s p q : Fin n) :
        wDelBar s (fun x ↦ g x p q) y = star (wDel s (fun x ↦ g x q p) y) := by
      have heq : (fun x ↦ g x p q) =ᶠ[𝓝 y] fun x ↦ star (g x q p) :=
        hyh.mono fun x hx ↦ by
          simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hx.eq p) q).symm
      rw [wDelBar_congr_of_eventuallyEq heq, wDelBar_star (hyd q p)]
    rw [hstar r i j, hstar i r j, hys r j i]
  have h1 : wDel k (fun y ↦ g y a a) =ᶠ[𝓝 z] wDel a (fun y ↦ g y a k) :=
    hsymm.mono fun y hy ↦ hy k a a
  have h2 : wDelBar k (fun y ↦ g y a k) =ᶠ[𝓝 z] wDelBar a (fun y ↦ g y k k) :=
    hdbar_symm.mono fun y hy ↦ hy k a k
  calc wDelBar k (wDel k (fun y ↦ g y a a)) z
      = wDelBar k (wDel a (fun y ↦ g y a k)) z := wDelBar_congr_of_eventuallyEq h1
    _ = wDel a (wDelBar k (fun y ↦ g y a k)) z := (wDel_wDelBar_comm (hg a k)).symm
    _ = wDel a (wDelBar a (fun y ↦ g y k k)) z := wDel_congr_of_eventuallyEq h2
    _ = wDelBar a (wDel a (fun y ↦ g y k k)) z := wDel_wDelBar_comm (hg k k)

/-- **Yau's 1978 Pointwise Maximum Principle Inequality** in Kähler normal coordinates at `0` on
`Fin n → ℂ`: if a Kähler Hermitian matrix `g` satisfies `g 0 = 1`, `Dg(0) = 0`,
`|∂̄_k ∂_k g_{a a}(0)| ≤ B_g`, `g' = g + leviMat ψ` satisfies `g' 0 = diag(lam)` (`lam i > 0`),
`det g' = exp(f) det g` near `0`, and `H(z) = log(tr(g⁻¹ g')) - A ψ(z)` has a local maximum at `0`,
then
`(∑ a, Re(leviForm f 0 e_a e_a) - n² B_g) / (∑ a, lam a) + (A - B_g) (∑ a, lam_a⁻¹) - A n ≤ 0`. -/
lemma yau_pointwise_max_principle_euclid (hn0 : 0 < n)
    {g : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ} {ψ f : (Fin n → ℂ) → ℝ}
    (hg_c2 : ∀ i j, ContDiffAt ℝ 2 (fun y ↦ g y i j) 0)
    (hg_herm : ∀ᶠ y in 𝓝 (0 : Fin n → ℂ), (g y).IsHermitian)
    (hg_symm : ∀ᶠ y in 𝓝 (0 : Fin n → ℂ), ∀ k i j,
      wDel k (fun z ↦ g z i j) y = wDel j (fun z ↦ g z i k) y)
    (hψ : ContDiffAt ℝ 4 ψ 0) (hf : ContDiffAt ℝ 2 f 0)
    {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i) {A B_g : ℝ}
    (hg0 : g 0 = 1)
    (hdg0 : ∀ i j, fderiv ℝ (fun y ↦ g y i j) 0 = 0)
    (hg'0 : g 0 + leviMat ψ 0 = Matrix.diagonal (fun i ↦ (lam i : ℂ)))
    (hma : ∀ᶠ y in 𝓝 (0 : Fin n → ℂ),
      (g y + leviMat ψ y).det = (Real.exp (f y) : ℂ) * (g y).det)
    (hcurv : ∀ a k : Fin n, |(wDelBar k (wDel k (fun y ↦ g y a a)) 0).re| ≤ B_g)
    (hmax : IsLocalMax
      (fun y ↦ Real.log (((g y)⁻¹ * (g y + leviMat ψ y)).trace.re) - A * ψ y) 0) :
    (∑ a : Fin n, (leviForm f 0 (eVec a) (eVec a)).re - (n : ℝ) ^ 2 * B_g) / (∑ a : Fin n, lam a) +
      (A - B_g) * (∑ a : Fin n, (lam a)⁻¹) - A * (n : ℝ) ≤ 0 := by
  let g' : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ := fun y ↦ g y + leviMat ψ y
  let S : (Fin n → ℂ) → ℝ := fun y ↦ ((g y)⁻¹ * g' y).trace.re
  let H : (Fin n → ℂ) → ℝ := fun y ↦ Real.log (S y) - A * ψ y
  have hψ_lev_c2 (i j : Fin n) : ContDiffAt ℝ 2 (fun y ↦ leviMat ψ y i j) 0 :=
    contDiffAt_leviMat_entry (m := 2) hψ i j
  have hg'_c2 (i j : Fin n) : ContDiffAt ℝ 2 (fun y ↦ g' y i j) 0 :=
    (hg_c2 i j).add (hψ_lev_c2 i j)
  have hg_det0 : (g 0).det ≠ 0 := by simp [hg0]
  have hginv_c2 (i j : Fin n) : ContDiffAt ℝ 2 (fun y ↦ (g y)⁻¹ i j) 0 :=
    contDiffAt_matrix_inv hg_c2 hg_det0 i j
  have hg'_herm : ∀ᶠ y in 𝓝 (0 : Fin n → ℂ), (g' y).IsHermitian := by
    filter_upwards [hg_herm, hψ.eventually (by simp)] with y hyg hyψ
    exact hyg.add (isHermitian_leviMat (hyψ.of_le (by norm_num)))
  have hg'_symm : ∀ᶠ y in 𝓝 (0 : Fin n → ℂ), ∀ k i j,
      wDel k (fun z ↦ g' z i j) y = wDel j (fun z ↦ g' z i k) y := by
    have hgd : ∀ᶠ y in 𝓝 (0 : Fin n → ℂ), ∀ i j, DifferentiableAt ℝ (fun z ↦ g z i j) y :=
      Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦
        ((hg_c2 i j).eventually (by simp)).mono fun y hy ↦ hy.differentiableAt two_ne_zero
    filter_upwards [hg_symm, hgd, hψ.eventually (by simp)] with y hys hygd hyψ
    intro k i j
    have hψd (a b : Fin n) : DifferentiableAt ℝ (fun z ↦ leviMat ψ z a b) y :=
      (contDiffAt_leviMat_entry (m := 2) hyψ a b).differentiableAt two_ne_zero
    change wDel k (fun z ↦ g z i j + leviMat ψ z i j) y =
      wDel j (fun z ↦ g z i k + leviMat ψ z i k) y
    rw [wDel_add (hygd i j) (hψd i j), wDel_add (hygd i k) (hψd i k),
      hys k i j, wDel_leviMat_symm (hyψ.of_le (by norm_num)) k i j]
  have hS0 : S 0 = ∑ a : Fin n, lam a := by
    dsimp only [S, g']
    rw [hg'0, hg0]
    simp [Matrix.trace, Matrix.diag]
  have hS0_pos : 0 < S 0 := by
    rw [hS0]
    exact Finset.sum_pos (fun a _ ↦ hlam a) ⟨⟨0, hn0⟩, Finset.mem_univ _⟩
  have hS_c2 : ContDiffAt ℝ 2 S 0 := by
    have htr : ContDiffAt ℝ 2 (fun y ↦ ((g y)⁻¹ * g' y).trace) 0 := by
      have heq : (fun y ↦ ((g y)⁻¹ * g' y).trace) =
          fun y ↦ ∑ a : Fin n, ∑ b : Fin n, (g y)⁻¹ a b * g' y b a := by
        funext y; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [heq]
      exact ContDiffAt.sum fun a _ ↦ ContDiffAt.sum fun b _ ↦ (hginv_c2 a b).mul (hg'_c2 b a)
    exact Complex.reCLM.contDiff.contDiffAt.comp 0 htr
  have hlogS_c2 : ContDiffAt ℝ 2 (fun y ↦ Real.log (S y)) 0 := hS_c2.log hS0_pos.ne'
  have hH_c2 : ContDiffAt ℝ 2 H 0 := hlogS_c2.sub (contDiffAt_const.mul (hψ.of_le (by norm_num)))
  -- Step 1: Maximum principle `∑_k lam_k⁻¹ Re(leviForm H 0 e_k e_k) ≤ 0`.
  have hmax_sum : ∑ k : Fin n, (lam k)⁻¹ * (leviForm H 0 (eVec k) (eVec k)).re ≤ 0 :=
    Finset.sum_nonpos fun k _ ↦
      mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (hlam k).le)
        (re_leviForm_nonpos_of_isLocalMax hH_c2 hmax (eVec k))
  -- Step 2: `S` is real-valued near `0`, so `(S y : ℂ) = ∑ a, ∑ b, (g y)⁻¹ a b * g' y b a`.
  have hS_real : ∀ᶠ y in 𝓝 (0 : Fin n → ℂ),
      (S y : ℂ) = ∑ a : Fin n, ∑ b : Fin n, (g y)⁻¹ a b * g' y b a := by
    have hdet_ev : ∀ᶠ y in 𝓝 (0 : Fin n → ℂ), (g y).det ≠ 0 :=
      (contDiffAt_det hg_c2).continuousAt.eventually_ne hg_det0
    filter_upwards [hg_herm, hg'_herm, hdet_ev] with y hyg hyg' hydet
    have hginv_herm : ((g y)⁻¹)ᴴ = (g y)⁻¹ := by
      have h1 : (g y)ᴴ * ((g y)⁻¹)ᴴ = 1 := by
        rw [← Matrix.conjTranspose_mul,
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hydet), Matrix.conjTranspose_one]
      rw [hyg.eq] at h1
      calc ((g y)⁻¹)ᴴ = ((g y)⁻¹ * g y) * ((g y)⁻¹)ᴴ := by
              rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hydet), Matrix.one_mul]
        _ = (g y)⁻¹ * (g y * ((g y)⁻¹)ᴴ) := by rw [Matrix.mul_assoc]
        _ = (g y)⁻¹ := by rw [h1, Matrix.mul_one]
    have hconj : star ((g y)⁻¹ * g' y).trace = ((g y)⁻¹ * g' y).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hginv_herm, hyg'.eq,
        Matrix.trace_mul_comm]
    have hre : (((g y)⁻¹ * g' y).trace.re : ℂ) = ((g y)⁻¹ * g' y).trace :=
      Complex.conj_eq_iff_re.mp hconj
    simpa [S, Matrix.trace, Matrix.diag, Matrix.mul_apply] using hre
  -- Step 3: First and second Wirtinger derivatives of `S` at `0`.
  have hginv_d := fun k : Fin n ↦ wDel_wDelBar_matrix_inv_of_id (k := k) hg_c2 hg0 hdg0
  have hdelS (k : Fin n) :
      wDel k (fun y ↦ (S y : ℂ)) 0 = ∑ a : Fin n, wDel k (fun y ↦ g' y a a) 0 := by
    rw [wDel_congr_of_eventuallyEq hS_real,
      wDel_sum Finset.univ fun a _ ↦ DifferentiableAt.fun_sum fun b _ ↦
        ((hginv_c2 a b).differentiableAt two_ne_zero).fun_mul
          ((hg'_c2 b a).differentiableAt two_ne_zero)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [wDel_sum Finset.univ fun b _ ↦
      ((hginv_c2 a b).differentiableAt two_ne_zero).fun_mul
        ((hg'_c2 b a).differentiableAt two_ne_zero)]
    rw [Finset.sum_congr rfl fun b _ ↦ wDel_mul ((hginv_c2 a b).differentiableAt two_ne_zero)
      ((hg'_c2 b a).differentiableAt two_ne_zero)]
    simp only [show (g 0)⁻¹ = 1 by simp [hg0], Matrix.one_apply,
      fun b ↦ ((hginv_d k).1 a b).1, mul_zero, add_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hddbarS (k : Fin n) :
      (leviForm S 0 (eVec k) (eVec k)).re =
        ∑ a : Fin n, (wDelBar k (wDel k (fun y ↦ g' y a a)) 0).re -
          ∑ a : Fin n, lam a * (wDelBar k (wDel k (fun y ↦ g y a a)) 0).re := by
    have hdelS_ev : wDel k (fun y ↦ (S y : ℂ)) =ᶠ[𝓝 (0 : Fin n → ℂ)]
        fun y ↦ ∑ a : Fin n, ∑ b : Fin n,
          ((g y)⁻¹ a b * wDel k (fun z ↦ g' z b a) y +
            g' y b a * wDel k (fun z ↦ (g z)⁻¹ a b) y) := by
      have hGinvAll : ∀ᶠ y in 𝓝 (0 : Fin n → ℂ), ∀ a b,
          DifferentiableAt ℝ (fun z ↦ (g z)⁻¹ a b) y := by
        have : ∀ a b, ∀ᶠ y in 𝓝 (0 : Fin n → ℂ), DifferentiableAt ℝ (fun z ↦ (g z)⁻¹ a b) y :=
          fun a b ↦ ((hginv_c2 a b).eventually (by simp)).mono fun y hy ↦
            hy.differentiableAt two_ne_zero
        exact Filter.eventually_all.mpr fun a ↦ Filter.eventually_all.mpr fun b ↦ this a b
      have hG'All : ∀ᶠ y in 𝓝 (0 : Fin n → ℂ), ∀ a b,
          DifferentiableAt ℝ (fun z ↦ g' z a b) y := by
        have : ∀ a b, ∀ᶠ y in 𝓝 (0 : Fin n → ℂ), DifferentiableAt ℝ (fun z ↦ g' z a b) y :=
          fun a b ↦ ((hg'_c2 a b).eventually (by simp)).mono fun y hy ↦
            hy.differentiableAt two_ne_zero
        exact Filter.eventually_all.mpr fun a ↦ Filter.eventually_all.mpr fun b ↦ this a b
      filter_upwards [hS_real.eventually_nhds, hGinvAll, hG'All] with y hy hIy hGy
      rw [wDel_congr_of_eventuallyEq hy,
        wDel_sum Finset.univ fun a _ ↦ DifferentiableAt.fun_sum fun b _ ↦
          (hIy a b).fun_mul (hGy b a)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [wDel_sum Finset.univ fun b _ ↦ (hIy a b).fun_mul (hGy b a)]
      exact Finset.sum_congr rfl fun b _ ↦ wDel_mul (hIy a b) (hGy b a)
    have hlevi : leviForm S 0 (eVec k) (eVec k) =
        wDelBar k (fun y ↦ ∑ a : Fin n, ∑ b : Fin n,
          ((g y)⁻¹ a b * wDel k (fun z ↦ g' z b a) y +
            g' y b a * wDel k (fun z ↦ (g z)⁻¹ a b) y)) 0 := by
      rw [← wDelBar_wDel_ofReal_eq_leviForm hS_c2, wDelBar_congr_of_eventuallyEq hdelS_ev]
    rw [hlevi]
    have hd_ab (a b : Fin n) :
        DifferentiableAt ℝ (fun y ↦ (g y)⁻¹ a b * wDel k (fun z ↦ g' z b a) y +
          g' y b a * wDel k (fun z ↦ (g z)⁻¹ a b) y) 0 :=
      (((hginv_c2 a b).differentiableAt two_ne_zero).fun_mul
        ((contDiffAt_wDel (hg'_c2 b a)).differentiableAt one_ne_zero)).fun_add
      (((hg'_c2 b a).differentiableAt two_ne_zero).fun_mul
        ((contDiffAt_wDel (hginv_c2 a b)).differentiableAt one_ne_zero))
    have hsum_ab :
        wDelBar k (fun y ↦ ∑ a : Fin n, ∑ b : Fin n,
            ((g y)⁻¹ a b * wDel k (fun z ↦ g' z b a) y +
              g' y b a * wDel k (fun z ↦ (g z)⁻¹ a b) y)) 0 =
          ∑ a : Fin n, ∑ b : Fin n,
            ((if a = b then (1 : ℂ) else 0) * wDelBar k (wDel k (fun z ↦ g' z b a)) 0 -
              (if b = a then (lam a : ℂ) else 0) * wDelBar k (wDel k (fun z ↦ g z a b)) 0) := by
      rw [wDelBar_sum Finset.univ fun a _ ↦ DifferentiableAt.fun_sum fun b _ ↦ hd_ab a b]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [wDelBar_sum Finset.univ fun b _ ↦ hd_ab a b]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [wDelBar_add (((hginv_c2 a b).differentiableAt two_ne_zero).fun_mul
          ((contDiffAt_wDel (hg'_c2 b a)).differentiableAt one_ne_zero))
        (((hg'_c2 b a).differentiableAt two_ne_zero).fun_mul
          ((contDiffAt_wDel (hginv_c2 a b)).differentiableAt one_ne_zero)),
        wDelBar_mul ((hginv_c2 a b).differentiableAt two_ne_zero)
          ((contDiffAt_wDel (hg'_c2 b a)).differentiableAt one_ne_zero),
        wDelBar_mul ((hg'_c2 b a).differentiableAt two_ne_zero)
          ((contDiffAt_wDel (hginv_c2 a b)).differentiableAt one_ne_zero)]
      simp only [show (g 0)⁻¹ = 1 by simp [hg0], Matrix.one_apply, g', hg'0,
        Matrix.diagonal_apply, ((hginv_d k).1 a b).1, ((hginv_d k).1 a b).2,
        (hginv_d k).2 a b, mul_zero, add_zero, mul_neg, sub_eq_add_neg]
      by_cases hab : b = a <;> simp [hab]
    rw [hsum_ab]
    simp only [Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.sub_re, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  -- Step 4: Monge–Ampère equation differentiated twice via Jacobi's formula.
  have hma_tr : ∑ k : Fin n, (lam k)⁻¹ * ∑ a : Fin n, (wDelBar k (wDel k (fun y ↦ g' y a a)) 0).re =
      ∑ a : Fin n, (leviForm f 0 (eVec a) (eVec a)).re +
        ∑ a : Fin n, ∑ p : Fin n, (wDelBar a (wDel a (fun y ↦ g y p p)) 0).re +
        ∑ a : Fin n, ∑ p : Fin n, ∑ q : Fin n,
          (lam p * lam q)⁻¹ * ‖wDel a (fun y ↦ g' y p q) 0‖ ^ 2 := by
    have hlog_eq : (fun y ↦ Real.log (g' y).det.re) =ᶠ[𝓝 (0 : Fin n → ℂ)]
        fun y ↦ f y + Real.log (g y).det.re := by
      have hg_re_pos : ∀ᶠ y in 𝓝 (0 : Fin n → ℂ), 0 < (g y).det.re := by
        have hcont : ContinuousAt (fun y ↦ (g y).det.re) 0 :=
          Complex.continuous_re.continuousAt.comp (contDiffAt_det hg_c2).continuousAt
        exact hcont.eventually (Ioi_mem_nhds (show 0 < (g 0).det.re by simp [hg0]))
      filter_upwards [hma, hg_herm, hg_re_pos] with y hyma hyherm hypos
      have hg_real : (g y).det = (((g y).det.re : ℝ) : ℂ) := by
        have hconj : star (g y).det = (g y).det := by
          rw [← Matrix.det_conjTranspose, hyherm.eq]
        exact (Complex.conj_eq_iff_re.mp hconj).symm
      have hre : (g' y).det.re = Real.exp (f y) * (g y).det.re := by
        have h1 : (g' y).det = ((Real.exp (f y) * (g y).det.re : ℝ) : ℂ) := by
          rw [Complex.ofReal_mul, ← hg_real]; exact hyma
        have h2 := congrArg Complex.re h1
        rw [Complex.ofReal_re] at h2
        exact h2
      rw [hre, Real.log_mul (Real.exp_pos _).ne' hypos.ne', Real.log_exp]
    have hlog_g_c2 : ContDiffAt ℝ 2 (fun y ↦ Real.log (g y).det.re) 0 :=
      (Complex.reCLM.contDiff.contDiffAt.comp 0 (contDiffAt_det hg_c2)).log (by simp [hg0])
    have hper_a (a : Fin n) :
        ∑ p : Fin n, (lam p)⁻¹ * (wDelBar a (wDel a (fun y ↦ g' y p p)) 0).re -
          ∑ p : Fin n, ∑ q : Fin n, (lam p * lam q)⁻¹ * ‖wDel a (fun y ↦ g' y p q) 0‖ ^ 2 =
        (leviForm f 0 (eVec a) (eVec a)).re +
          ∑ p : Fin n, (wDelBar a (wDel a (fun y ↦ g y p p)) 0).re := by
      have hL1 := leviForm_log_det_diag (a := a) hlam hg'_c2 hg'_herm hg'0
      have hdiag1 : g 0 = Matrix.diagonal (fun _ : Fin n ↦ ((1 : ℝ) : ℂ)) := by
        ext i j; simp [hg0, Matrix.one_apply, Matrix.diagonal_apply]
      have hL0 := leviForm_log_det_diag (a := a) (lam := fun _ ↦ 1) (fun _ ↦ zero_lt_one)
        hg_c2 hg_herm hdiag1
      have hd0_g (p q : Fin n) : wDel a (fun y ↦ g y p q) 0 = 0 := by
        dsimp only [wDel]; rw [hdg0 p q]; simp
      simp only [hd0_g, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, Finset.sum_const_zero, sub_zero, inv_one, one_mul] at hL0
      have hcongr : (leviForm (fun y ↦ Real.log (g' y).det.re) 0 (eVec a) (eVec a)).re =
          (leviForm f 0 (eVec a) (eVec a)).re +
            (leviForm (fun y ↦ Real.log (g y).det.re) 0 (eVec a) (eVec a)).re := by
        have hadd : (fun y ↦ f y + Real.log (g y).det.re) = f + (fun y ↦ Real.log (g y).det.re) :=
          rfl
        rw [leviForm_congr_of_eventuallyEq hlog_eq, hadd, leviForm_add hf hlog_g_c2]
        simp
      linarith
    have hsum_a := Finset.sum_congr (s₁ := Finset.univ) rfl fun a _ ↦ hper_a a
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum_a
    have hswap : ∑ k : Fin n, (lam k)⁻¹ * ∑ a : Fin n,
        (wDelBar k (wDel k (fun y ↦ g' y a a)) 0).re =
        ∑ a : Fin n, ∑ p : Fin n, (lam p)⁻¹ * (wDelBar a (wDel a (fun y ↦ g' y p p)) 0).re := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [wDelBar_wDel_diag_comm_of_symm hg'_c2 hg'_herm hg'_symm k a]
    linarith
  -- Step 5: Yau's third-derivative Cauchy–Schwarz inequality.
  have hCS : (S 0) ^ (-(2 : ℤ)) * ∑ k : Fin n, (lam k)⁻¹ * ‖wDel k (fun y ↦ (S y : ℂ)) 0‖ ^ 2 ≤
      (S 0)⁻¹ * ∑ a : Fin n, ∑ p : Fin n, ∑ q : Fin n,
        (lam p * lam q)⁻¹ * ‖wDel a (fun y ↦ g' y p q) 0‖ ^ 2 := by
    have hinner : ∑ k : Fin n, (lam k)⁻¹ * ‖wDel k (fun y ↦ (S y : ℂ)) 0‖ ^ 2 ≤
        S 0 * ∑ a : Fin n, ∑ p : Fin n, ∑ q : Fin n,
          (lam p * lam q)⁻¹ * ‖wDel a (fun y ↦ g' y p q) 0‖ ^ 2 := by
      have hk_bound (k : Fin n) :
          ‖wDel k (fun y ↦ (S y : ℂ)) 0‖ ^ 2 ≤
            S 0 * ∑ a : Fin n, (lam a)⁻¹ * ‖wDel k (fun y ↦ g' y a a) 0‖ ^ 2 := by
        rw [hdelS k, hS0]
        have htri : ‖∑ a : Fin n, wDel k (fun y ↦ g' y a a) 0‖ ≤
            ∑ a : Fin n, Real.sqrt (lam a) *
              ((Real.sqrt (lam a))⁻¹ * ‖wDel k (fun y ↦ g' y a a) 0‖) := by
          calc ‖∑ a : Fin n, wDel k (fun y ↦ g' y a a) 0‖
              ≤ ∑ a : Fin n, ‖wDel k (fun y ↦ g' y a a) 0‖ := norm_sum_le _ _
            _ = _ := Finset.sum_congr rfl fun a _ ↦ by
                rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (hlam a)).ne', one_mul]
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun a : Fin n ↦ Real.sqrt (lam a))
          (fun a : Fin n ↦ (Real.sqrt (lam a))⁻¹ * ‖wDel k (fun y ↦ g' y a a) 0‖)
        refine hsq.trans (hcs.trans_eq ?_)
        congr 1
        · exact Finset.sum_congr rfl fun a _ ↦ Real.sq_sqrt (hlam a).le
        · refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [mul_pow, inv_pow, Real.sq_sqrt (hlam a).le]
      calc ∑ k : Fin n, (lam k)⁻¹ * ‖wDel k (fun y ↦ (S y : ℂ)) 0‖ ^ 2
          ≤ ∑ k : Fin n, (lam k)⁻¹ * (S 0 * ∑ a : Fin n,
              (lam a)⁻¹ * ‖wDel k (fun y ↦ g' y a a) 0‖ ^ 2) :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hk_bound k)
              (inv_nonneg.mpr (hlam k).le)
        _ = ∑ k : Fin n, ∑ a : Fin n,
              S 0 * ((lam a * lam k)⁻¹ * ‖wDel k (fun y ↦ g' y a a) 0‖ ^ 2) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [mul_inv]; ring
        _ = S 0 * ∑ a : Fin n, ∑ k : Fin n,
              (lam a * lam k)⁻¹ * ‖wDel a (fun y ↦ g' y a k) 0‖ ^ 2 := by
            rw [Finset.sum_comm]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hg'_symm.self_of_nhds k a a]
        _ ≤ S 0 * ∑ a : Fin n, ∑ p : Fin n, ∑ q : Fin n,
              (lam p * lam q)⁻¹ * ‖wDel a (fun y ↦ g' y p q) 0‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ ?_) hS0_pos.le
            exact Finset.single_le_sum (f := fun p : Fin n ↦ ∑ q : Fin n,
                (lam p * lam q)⁻¹ * ‖wDel a (fun y ↦ g' y p q) 0‖ ^ 2)
              (fun p _ ↦ Finset.sum_nonneg fun q _ ↦
                mul_nonneg (inv_nonneg.mpr (mul_pos (hlam p) (hlam q)).le) (sq_nonneg _))
              (Finset.mem_univ a)
    have hpow : (S 0) ^ (-(2 : ℤ)) = (S 0)⁻¹ * (S 0)⁻¹ := by
      rw [_root_.zpow_neg, zpow_two, mul_inv]
    rw [hpow, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (by rwa [inv_mul_le_iff₀ hS0_pos]) (inv_nonneg.mpr hS0_pos.le)
  -- Step 6: Expand `leviForm H 0 (eVec k) (eVec k)` and combine with Steps 1–5.
  have hH_expand (k : Fin n) :
      (leviForm H 0 (eVec k) (eVec k)).re =
        (S 0)⁻¹ * (leviForm S 0 (eVec k) (eVec k)).re -
          (S 0) ^ (-(2 : ℤ)) * ‖wDel k (fun y ↦ (S y : ℂ)) 0‖ ^ 2 -
          A * (lam k - 1) := by
    have hH_sub : leviForm H 0 (eVec k) (eVec k) =
        leviForm (fun y ↦ Real.log (S y)) 0 (eVec k) (eVec k) -
          A * leviForm ψ 0 (eVec k) (eVec k) := by
      have heq : H = (fun y ↦ Real.log (S y)) + (-A) • ψ := by
        funext y; simp [H, sub_eq_add_neg]
      have hsc_c2 : ContDiffAt ℝ 2 ((-A) • ψ) 0 :=
        contDiffAt_const.smul (hψ.of_le (by norm_num))
      rw [heq, leviForm_add hlogS_c2 hsc_c2, leviForm_smul]
      simp [sub_eq_add_neg]
    have hψ_diag : (leviForm ψ 0 (eVec k) (eVec k)).re = lam k - 1 := by
      have hent := congrFun (congrFun hg'0 k) k
      simp only [Matrix.add_apply, hg0, Matrix.one_apply_eq, Matrix.diagonal_apply_eq,
        leviMat] at hent
      have hre := congrArg Complex.re hent
      simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re] at hre
      linarith
    have hlog_comp : (leviForm (fun y ↦ Real.log (S y)) 0 (eVec k) (eVec k)).re =
        (S 0)⁻¹ * (leviForm S 0 (eVec k) (eVec k)).re -
          (S 0) ^ (-(2 : ℤ)) * ‖wDel k (fun y ↦ (S y : ℂ)) 0‖ ^ 2 := by
      have hsc := leviForm_scalar_comp_apply (Real.contDiffAt_log.mpr hS0_pos.ne') hS_c2
        (eVec k) (eVec k)
      have hd1 : deriv Real.log (S 0) = (S 0)⁻¹ := Real.deriv_log (S 0)
      have hd2 : iteratedDeriv 2 Real.log (S 0) = -(S 0) ^ (-(2 : ℤ)) := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        have hev : deriv Real.log =ᶠ[𝓝 (S 0)] fun t : ℝ ↦ t⁻¹ := by
          filter_upwards [Ioi_mem_nhds hS0_pos] with t _; exact Real.deriv_log t
        rw [hev.deriv_eq, deriv_inv, _root_.zpow_neg, zpow_two, sq]
      have hext : StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ S 0) (eVec k) =
          (2 : ℂ) * wDel k (fun y ↦ (S y : ℂ)) 0 := by
        rw [StrongDual.extendRCLike_apply, wDel_ofReal_apply (hS_c2.differentiableAt two_ne_zero)]
        change ((fderiv ℝ S 0 (eVec k) : ℂ) - Complex.I * (fderiv ℝ S 0 (Complex.I • eVec k) : ℂ)) =
          (2 : ℂ) * ((2 : ℂ)⁻¹ * ((fderiv ℝ S 0 (eVec k) : ℂ) -
            Complex.I * (fderiv ℝ S 0 (Complex.I • eVec k) : ℂ)))
        ring
      have hre := congrArg Complex.re hsc
      rw [hd1, hd2, hext] at hre
      have hnorm : ((4 : ℂ)⁻¹ *
          (conj ((2 : ℂ) * wDel k (fun y ↦ (S y : ℂ)) 0) *
            ((2 : ℂ) * wDel k (fun y ↦ (S y : ℂ)) 0))) =
          ((‖wDel k (fun y ↦ (S y : ℂ)) 0‖ ^ 2 : ℝ) : ℂ) := by
        rw [map_mul, map_ofNat]
        have hcm : conj (wDel k (fun y ↦ (S y : ℂ)) 0) * wDel k (fun y ↦ (S y : ℂ)) 0 =
            ((‖wDel k (fun y ↦ (S y : ℂ)) 0‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.conj_mul', Complex.ofReal_pow]
        calc (4 : ℂ)⁻¹ * ((2 : ℂ) * conj (wDel k (fun y ↦ (S y : ℂ)) 0) *
              ((2 : ℂ) * wDel k (fun y ↦ (S y : ℂ)) 0))
            = conj (wDel k (fun y ↦ (S y : ℂ)) 0) * wDel k (fun y ↦ (S y : ℂ)) 0 := by ring
          _ = _ := hcm
      rw [hnorm] at hre
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_mul, sub_zero] at hre
      simpa [Function.comp_def, sub_eq_add_neg] using hre
    have hre := congrArg Complex.re hH_sub
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero] at hre
    rw [hre, hlog_comp, hψ_diag]
  -- Step 7: Sum `lam_k⁻¹ * hH_expand k` and apply curvature bounds `hcurv`.
  simp_rw [hH_expand, hddbarS] at hmax_sum
  have hcurv1 : -(n : ℝ) ^ 2 * B_g ≤
      ∑ a : Fin n, ∑ p : Fin n, (wDelBar a (wDel a (fun y ↦ g y p p)) 0).re := by
    calc -(n : ℝ) ^ 2 * B_g = ∑ _a : Fin n, ∑ _p : Fin n, (-B_g) := by simp [sq, mul_assoc]
      _ ≤ _ := Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun p _ ↦ (abs_le.mp (hcurv p a)).1
  have hcurv2 : -(B_g * (∑ k : Fin n, (lam k)⁻¹) * S 0) ≤
      -(∑ k : Fin n, (lam k)⁻¹ * ∑ a : Fin n,
          lam a * (wDelBar k (wDel k (fun y ↦ g y a a)) 0).re) := by
    have hup : ∑ k : Fin n, (lam k)⁻¹ * ∑ a : Fin n,
        lam a * (wDelBar k (wDel k (fun y ↦ g y a a)) 0).re ≤
        B_g * (∑ k : Fin n, (lam k)⁻¹) * S 0 := by
      calc _ ≤ ∑ k : Fin n, (lam k)⁻¹ * ∑ a : Fin n, lam a * B_g :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
                ((le_abs_self _).trans (hcurv a k)) (hlam a).le) (inv_nonneg.mpr (hlam k).le)
        _ = B_g * (∑ k : Fin n, (lam k)⁻¹) * S 0 := by simp only [← Finset.sum_mul, hS0]; ring
    linarith
  have hψ_sum : ∑ k : Fin n, (lam k)⁻¹ * (A * (lam k - 1)) =
      A * (n : ℝ) - A * ∑ k : Fin n, (lam k)⁻¹ := by
    have hterm (k : Fin n) : (lam k)⁻¹ * (A * (lam k - 1)) = A - A * (lam k)⁻¹ := by
      have hne := (hlam k).ne'; field_simp [hne]
    simp_rw [hterm]; simp [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  have halg : ∑ k : Fin n, (lam k)⁻¹ *
      ((S 0)⁻¹ * (∑ a : Fin n, (wDelBar k (wDel k (fun y ↦ g' y a a)) 0).re -
          ∑ a : Fin n, lam a * (wDelBar k (wDel k (fun y ↦ g y a a)) 0).re) -
        (S 0) ^ (-(2 : ℤ)) * ‖wDel k (fun y ↦ (S y : ℂ)) 0‖ ^ 2 - A * (lam k - 1)) =
      (S 0)⁻¹ * (∑ a : Fin n, (leviForm f 0 (eVec a) (eVec a)).re +
          ∑ a : Fin n, ∑ p : Fin n, (wDelBar a (wDel a (fun y ↦ g y p p)) 0).re -
          ∑ k : Fin n, (lam k)⁻¹ * ∑ a : Fin n,
            lam a * (wDelBar k (wDel k (fun y ↦ g y a a)) 0).re) +
        ((S 0)⁻¹ * ∑ a : Fin n, ∑ p : Fin n, ∑ q : Fin n,
            (lam p * lam q)⁻¹ * ‖wDel a (fun y ↦ g' y p q) 0‖ ^ 2 -
          (S 0) ^ (-(2 : ℤ)) * ∑ k : Fin n, (lam k)⁻¹ * ‖wDel k (fun y ↦ (S y : ℂ)) 0‖ ^ 2) +
        A * ∑ k : Fin n, (lam k)⁻¹ - A * (n : ℝ) := by
    have hsplit_sum : ∑ k : Fin n, (lam k)⁻¹ *
        ((S 0)⁻¹ * (∑ a : Fin n, (wDelBar k (wDel k (fun y ↦ g' y a a)) 0).re -
            ∑ a : Fin n, lam a * (wDelBar k (wDel k (fun y ↦ g y a a)) 0).re) -
          (S 0) ^ (-(2 : ℤ)) * ‖wDel k (fun y ↦ (S y : ℂ)) 0‖ ^ 2 - A * (lam k - 1)) =
        ∑ k : Fin n, (lam k)⁻¹ * ((S 0)⁻¹ *
            ∑ a : Fin n, (wDelBar k (wDel k (fun y ↦ g' y a a)) 0).re) -
          ∑ k : Fin n, (lam k)⁻¹ * ((S 0)⁻¹ *
            ∑ a : Fin n, lam a * (wDelBar k (wDel k (fun y ↦ g y a a)) 0).re) -
          ∑ k : Fin n, (lam k)⁻¹ *
            ((S 0) ^ (-(2 : ℤ)) * ‖wDel k (fun y ↦ (S y : ℂ)) 0‖ ^ 2) -
          ∑ k : Fin n, (lam k)⁻¹ * (A * (lam k - 1)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsplit_sum, hψ_sum]
    have hfac (F : Fin n → ℝ) (c : ℝ) :
        ∑ k : Fin n, (lam k)⁻¹ * (c * F k) = c * ∑ k : Fin n, (lam k)⁻¹ * F k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfac, hfac, hfac, hma_tr]; ring
  rw [halg] at hmax_sum
  have hS0_ne : S 0 ≠ 0 := hS0_pos.ne'
  have hlow : (∑ a : Fin n, (leviForm f 0 (eVec a) (eVec a)).re - (n : ℝ) ^ 2 * B_g) / S 0 -
      B_g * ∑ k : Fin n, (lam k)⁻¹ ≤
      (S 0)⁻¹ * (∑ a : Fin n, (leviForm f 0 (eVec a) (eVec a)).re +
        ∑ a : Fin n, ∑ p : Fin n, (wDelBar a (wDel a (fun y ↦ g y p p)) 0).re -
        ∑ k : Fin n, (lam k)⁻¹ * ∑ a : Fin n,
          lam a * (wDelBar k (wDel k (fun y ↦ g y a a)) 0).re) := by
    calc (∑ a : Fin n, (leviForm f 0 (eVec a) (eVec a)).re - (n : ℝ) ^ 2 * B_g) / S 0 -
            B_g * ∑ k : Fin n, (lam k)⁻¹
        = (S 0)⁻¹ * (∑ a : Fin n, (leviForm f 0 (eVec a) (eVec a)).re - (n : ℝ) ^ 2 * B_g -
            B_g * (∑ k : Fin n, (lam k)⁻¹) * S 0) := by field_simp [hS0_ne]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hS0_pos.le)
  rw [← hS0]
  linarith

end YauPointwise

end TauCeti.YauCalc
