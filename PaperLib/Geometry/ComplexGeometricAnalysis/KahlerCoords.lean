/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerRicci.Basic
public import PaperLib.Geometry.Complex.KahlerRicci.Models
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Kähler Holomorphic Coordinates: Wirtinger Calculus and Hermitian Forms

Complex-coordinate Wirtinger calculus and pointwise Hermitian form algebra on finite-dimensional
complex normed spaces `E`:

1. **Wirtinger calculus**: `wirtingerDel`, `wirtingerDelBar`, linearity, product rules, mixed
   partial commutativity, real second-order expansion `2 ∂_α ∂_{β̄} f`, Jacobi's formula
   `wirtingerDel_det`, and logarithmic determinant derivative `wirtingerDel_log_det_re`.
2. **Hermitian form algebra**: `hermMatrixOfForm`, `hermForm_eval_eq_sum`, positivity,
   `hermMatrixOfForm_compCLM`, standard diagonal two-forms `stdFormOfBasis`, and simultaneous
   diagonalization `exists_simultaneous_diag`.

## Main declarations

* `TauCeti.wirtingerDel`, `TauCeti.wirtingerDelBar`: Wirtinger partial derivatives in a complex
  basis.
* `TauCeti.wirtingerDel_det`, `TauCeti.wirtingerDel_log_det_re`: Jacobi's formula and logarithmic
  determinant derivative for smooth matrix-valued maps.
* `TauCeti.hermMatrixOfForm`, `TauCeti.hermMatrixOfForm_posDef`, `TauCeti.hermMatrixOfForm_compCLM`:
  Hermitian matrix of a real two-form in a complex basis and its pullback law.
* `TauCeti.exists_simultaneous_diag`: simultaneous congruence diagonalization of a positive
  definite and a Hermitian complex matrix.
-/

@[expose] public section
noncomputable section

open Bundle FiberBundle Filter Matrix MeasureTheory Module Set Topology VectorField
open scoped ContDiff ComplexConjugate ComplexOrder Manifold Matrix RealInnerProductSpace
open scoped TauCeti.ComplexManifold

namespace TauCeti

/-! ### Part 1: Wirtinger calculus in a complex basis -/

section WirtingerCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Wirtinger holomorphic partial derivative `∂_α f = (1/2)(D_{b α} f - i D_{i b α} f)` in a
complex basis `b`. -/
def wirtingerDel {ι : Type*} (b : Basis ι ℂ E) (α : ι) (f : E → ℂ) (z : E) : ℂ :=
  (2 : ℂ)⁻¹ * (fderiv ℝ f z (b α) - Complex.I * fderiv ℝ f z (Complex.I • b α))

/-- Wirtinger antiholomorphic partial derivative `∂_{ᾱ} f = (1/2)(D_{b α} f + i D_{i b α} f)` in a
complex basis `b`. -/
def wirtingerDelBar {ι : Type*} (b : Basis ι ℂ E) (α : ι) (f : E → ℂ) (z : E) : ℂ :=
  (2 : ℂ)⁻¹ * (fderiv ℝ f z (b α) + Complex.I * fderiv ℝ f z (Complex.I • b α))

theorem wirtingerDel_def {ι : Type*} (b : Basis ι ℂ E) (α : ι) (f : E → ℂ) (z : E) :
    wirtingerDel b α f z =
      (2 : ℂ)⁻¹ * (fderiv ℝ f z (b α) - Complex.I * fderiv ℝ f z (Complex.I • b α)) := rfl

theorem wirtingerDelBar_def {ι : Type*} (b : Basis ι ℂ E) (α : ι) (f : E → ℂ) (z : E) :
    wirtingerDelBar b α f z =
      (2 : ℂ)⁻¹ * (fderiv ℝ f z (b α) + Complex.I * fderiv ℝ f z (Complex.I • b α)) := rfl

@[simp]
theorem wirtingerDel_const {ι : Type*} (b : Basis ι ℂ E) (α : ι) (c : ℂ) (z : E) :
    wirtingerDel b α (fun _ ↦ c) z = 0 := by
  simp [wirtingerDel]

@[simp]
theorem wirtingerDelBar_const {ι : Type*} (b : Basis ι ℂ E) (α : ι) (c : ℂ) (z : E) :
    wirtingerDelBar b α (fun _ ↦ c) z = 0 := by
  simp [wirtingerDelBar]

theorem wirtingerDel_add {ι : Type*} (b : Basis ι ℂ E) (α : ι) {f g : E → ℂ} {z : E}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtingerDel b α (fun y ↦ f y + g y) z = wirtingerDel b α f z + wirtingerDel b α g z := by
  simp only [wirtingerDel, fderiv_fun_add hf hg, add_apply]; ring

theorem wirtingerDelBar_add {ι : Type*} (b : Basis ι ℂ E) (α : ι) {f g : E → ℂ} {z : E}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtingerDelBar b α (fun y ↦ f y + g y) z =
      wirtingerDelBar b α f z + wirtingerDelBar b α g z := by
  simp only [wirtingerDelBar, fderiv_fun_add hf hg, add_apply]; ring

theorem wirtingerDel_const_mul {ι : Type*} (b : Basis ι ℂ E) (α : ι) (c : ℂ) {f : E → ℂ} {z : E}
    (hf : DifferentiableAt ℝ f z) :
    wirtingerDel b α (fun y ↦ c * f y) z = c * wirtingerDel b α f z := by
  have h : fderiv ℝ (fun y ↦ c * f y) z = c • fderiv ℝ f z :=
    (hf.hasFDerivAt.const_mul c).fderiv
  simp only [wirtingerDel, h, smul_apply, smul_eq_mul]; ring

theorem wirtingerDelBar_const_mul {ι : Type*} (b : Basis ι ℂ E) (α : ι) (c : ℂ) {f : E → ℂ} {z : E}
    (hf : DifferentiableAt ℝ f z) :
    wirtingerDelBar b α (fun y ↦ c * f y) z = c * wirtingerDelBar b α f z := by
  have h : fderiv ℝ (fun y ↦ c * f y) z = c • fderiv ℝ f z :=
    (hf.hasFDerivAt.const_mul c).fderiv
  simp only [wirtingerDelBar, h, smul_apply, smul_eq_mul]; ring

theorem wirtingerDel_mul {ι : Type*} (b : Basis ι ℂ E) (α : ι) {f g : E → ℂ} {z : E}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtingerDel b α (fun y ↦ f y * g y) z =
      wirtingerDel b α f z * g z + f z * wirtingerDel b α g z := by
  simp only [wirtingerDel, fderiv_fun_mul hf hg, add_apply, smul_apply, smul_eq_mul]; ring

theorem wirtingerDelBar_mul {ι : Type*} (b : Basis ι ℂ E) (α : ι) {f g : E → ℂ} {z : E}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    wirtingerDelBar b α (fun y ↦ f y * g y) z =
      wirtingerDelBar b α f z * g z + f z * wirtingerDelBar b α g z := by
  simp only [wirtingerDelBar, fderiv_fun_mul hf hg, add_apply, smul_apply, smul_eq_mul]; ring

theorem wirtingerDel_sum {ι κ : Type*} (b : Basis ι ℂ E) (α : ι) (s : Finset κ)
    {f : κ → E → ℂ} {z : E} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) :
    wirtingerDel b α (fun y ↦ ∑ i ∈ s, f i y) z = ∑ i ∈ s, wirtingerDel b α (f i) z := by
  rw [wirtingerDel, fderiv_fun_sum hf]
  simp only [sum_apply, Finset.mul_sum, ← Finset.sum_sub_distrib, wirtingerDel]

theorem wirtingerDelBar_sum {ι κ : Type*} (b : Basis ι ℂ E) (α : ι) (s : Finset κ)
    {f : κ → E → ℂ} {z : E} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) :
    wirtingerDelBar b α (fun y ↦ ∑ i ∈ s, f i y) z = ∑ i ∈ s, wirtingerDelBar b α (f i) z := by
  rw [wirtingerDelBar, fderiv_fun_sum hf]
  simp only [sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib, wirtingerDelBar]

theorem star_wirtingerDel {ι : Type*} (b : Basis ι ℂ E) (α : ι) {f : E → ℂ} {z : E}
    (hf : DifferentiableAt ℝ f z) :
    star (wirtingerDel b α f z) = wirtingerDelBar b α (fun y ↦ star (f y)) z := by
  have hconj : fderiv ℝ (fun y ↦ star (f y)) z =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ f z) :=
    (Complex.conjCLE.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  rw [wirtingerDel, wirtingerDelBar, hconj]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
    Complex.star_def, map_mul, map_sub, map_inv₀, map_ofNat, Complex.conj_I, neg_mul,
    sub_neg_eq_add]

theorem star_wirtingerDelBar {ι : Type*} (b : Basis ι ℂ E) (α : ι) {f : E → ℂ} {z : E}
    (hf : DifferentiableAt ℝ f z) :
    star (wirtingerDelBar b α f z) = wirtingerDel b α (fun y ↦ star (f y)) z := by
  have h := star_wirtingerDel b α (f := fun y ↦ star (f y))
    (Complex.conjCLE.differentiableAt.comp z hf)
  simp only [star_star] at h
  exact (congrArg star h).symm.trans (star_star _)

theorem star_wirtingerDel_ofReal {ι : Type*} (b : Basis ι ℂ E) (α : ι) {f : E → ℝ} {z : E}
    (hf : DifferentiableAt ℝ f z) :
    star (wirtingerDel b α (fun y ↦ (f y : ℂ)) z) =
      wirtingerDelBar b α (fun y ↦ (f y : ℂ)) z := by
  have hdiff : DifferentiableAt ℝ (fun y ↦ (f y : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z hf
  simpa [Complex.star_def] using star_wirtingerDel b α hdiff

theorem wirtingerDel_add_wirtingerDelBar {ι : Type*} (b : Basis ι ℂ E) (α : ι) (f : E → ℂ)
    (z : E) :
    wirtingerDel b α f z + wirtingerDelBar b α f z = fderiv ℝ f z (b α) := by
  simp only [wirtingerDel, wirtingerDelBar]; ring

theorem wirtingerDelBar_sub_wirtingerDel {ι : Type*} (b : Basis ι ℂ E) (α : ι) (f : E → ℂ)
    (z : E) :
    wirtingerDelBar b α f z - wirtingerDel b α f z =
      Complex.I * fderiv ℝ f z (Complex.I • b α) := by
  simp only [wirtingerDel, wirtingerDelBar]; ring

/-- Explicit second-order expansion of `2 ∂_α ∂_{β̄} f` for a `C²` real-valued function `f`. -/
theorem two_mul_wirtingerDel_wirtingerDelBar_ofReal {ι : Type*} (b : Basis ι ℂ E) (α β : ι)
    {f : E → ℝ} {z : E} (hf : ContDiffAt ℝ 2 f z) :
    2 * wirtingerDel b α (wirtingerDelBar b β (fun y ↦ (f y : ℂ))) z =
      ((2⁻¹ * (fderiv ℝ (fderiv ℝ f) z (b α) (b β) +
          fderiv ℝ (fderiv ℝ f) z (Complex.I • b α) (Complex.I • b β)) : ℝ) : ℂ) +
        Complex.I * ((2⁻¹ * (fderiv ℝ (fderiv ℝ f) z (b α) (Complex.I • b β) -
          fderiv ℝ (fderiv ℝ f) z (Complex.I • b α) (b β)) : ℝ) : ℂ) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hev : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ f y :=
    (hf.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hbar_ev : wirtingerDelBar b β (fun y ↦ (f y : ℂ)) =ᶠ[𝓝 z]
      fun y ↦ (2 : ℂ)⁻¹ * (((fderiv ℝ f y (b β) : ℝ) : ℂ) +
        Complex.I * ((fderiv ℝ f y (Complex.I • b β) : ℝ) : ℂ)) := by
    filter_upwards [hev] with y hy
    have hcomp : fderiv ℝ (fun w ↦ (f w : ℂ)) y = Complex.ofRealCLM.comp (fderiv ℝ f y) :=
      (Complex.ofRealCLM.hasFDerivAt.comp y hy.hasFDerivAt).fderiv
    simp [wirtingerDelBar, hcomp]
  have h1 (v : E) : HasFDerivAt (fun y ↦ ((fderiv ℝ f y v : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) z)))
      z :=
    Complex.ofRealCLM.hasFDerivAt.comp z
      ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp z hd.hasFDerivAt)
  have hF : HasFDerivAt (fun y ↦ (2 : ℂ)⁻¹ * (((fderiv ℝ f y (b β) : ℝ) : ℂ) +
      Complex.I * ((fderiv ℝ f y (Complex.I • b β) : ℝ) : ℂ)))
      ((2 : ℂ)⁻¹ • (Complex.ofRealCLM.comp
          ((ContinuousLinearMap.apply ℝ ℝ (b β)).comp (fderiv ℝ (fderiv ℝ f) z)) +
        Complex.I • (Complex.ofRealCLM.comp
          ((ContinuousLinearMap.apply ℝ ℝ (Complex.I • b β)).comp
            (fderiv ℝ (fderiv ℝ f) z))))) z :=
    ((h1 (b β)).fun_add ((h1 (Complex.I • b β)).const_mul Complex.I)).const_mul (2 : ℂ)⁻¹
  have hfd : fderiv ℝ (wirtingerDelBar b β (fun y ↦ (f y : ℂ))) z =
      (2 : ℂ)⁻¹ • (Complex.ofRealCLM.comp
          ((ContinuousLinearMap.apply ℝ ℝ (b β)).comp (fderiv ℝ (fderiv ℝ f) z)) +
        Complex.I • (Complex.ofRealCLM.comp
          ((ContinuousLinearMap.apply ℝ ℝ (Complex.I • b β)).comp
            (fderiv ℝ (fderiv ℝ f) z)))) :=
    (hF.congr_of_eventuallyEq hbar_ev).fderiv
  rw [wirtingerDel, hfd]
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Symmetry of mixed Wirtinger derivatives `∂_α ∂_{β̄} f = ∂_{β̄} ∂_α f` for a `C²` map `f`. -/
theorem wirtingerDel_wirtingerDelBar_comm {ι : Type*} (b : Basis ι ℂ E) (α β : ι)
    {f : E → ℂ} {z : E} (hf : ContDiffAt ℝ 2 f z) :
    wirtingerDel b α (wirtingerDelBar b β f) z = wirtingerDelBar b β (wirtingerDel b α f) z := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hsym := hf.isSymmSndFDerivAt (by norm_num)
  have h1 (v : E) : HasFDerivAt (fun y ↦ fderiv ℝ f y v)
      ((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ f) z)) z :=
    (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp z hd.hasFDerivAt
  have hbar : fderiv ℝ (wirtingerDelBar b β f) z =
      (2 : ℂ)⁻¹ • ((ContinuousLinearMap.apply ℝ ℂ (b β)).comp (fderiv ℝ (fderiv ℝ f) z) +
        Complex.I • ((ContinuousLinearMap.apply ℝ ℂ (Complex.I • b β)).comp
          (fderiv ℝ (fderiv ℝ f) z))) :=
    (((h1 (b β)).fun_add ((h1 (Complex.I • b β)).const_mul Complex.I)).const_mul (2 : ℂ)⁻¹).fderiv
  have hdel : fderiv ℝ (wirtingerDel b α f) z =
      (2 : ℂ)⁻¹ • ((ContinuousLinearMap.apply ℝ ℂ (b α)).comp (fderiv ℝ (fderiv ℝ f) z) -
        Complex.I • ((ContinuousLinearMap.apply ℝ ℂ (Complex.I • b α)).comp
          (fderiv ℝ (fderiv ℝ f) z))) :=
    (((h1 (b α)).fun_sub ((h1 (Complex.I • b α)).const_mul Complex.I)).const_mul (2 : ℂ)⁻¹).fderiv
  rw [wirtingerDel, wirtingerDelBar, hbar, hdel]
  simp only [smul_apply, add_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, smul_eq_mul]
  rw [hsym (b β) (b α), hsym (Complex.I • b β) (b α), hsym (b β) (Complex.I • b α),
    hsym (Complex.I • b β) (Complex.I • b α)]
  ring

/-- Symmetry `∂_α ∂_β f = ∂_β ∂_α f` for a `C²` map `f`. -/
theorem wirtingerDel_wirtingerDel_comm {ι : Type*} (b : Basis ι ℂ E) (α β : ι)
    {f : E → ℂ} {z : E} (hf : ContDiffAt ℝ 2 f z) :
    wirtingerDel b α (wirtingerDel b β f) z = wirtingerDel b β (wirtingerDel b α f) z := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hsym := hf.isSymmSndFDerivAt (by norm_num)
  have h1 (v : E) : HasFDerivAt (fun y ↦ fderiv ℝ f y v)
      ((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ f) z)) z :=
    (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp z hd.hasFDerivAt
  have hdel (γ : ι) : fderiv ℝ (wirtingerDel b γ f) z =
      (2 : ℂ)⁻¹ • ((ContinuousLinearMap.apply ℝ ℂ (b γ)).comp (fderiv ℝ (fderiv ℝ f) z) -
        Complex.I • ((ContinuousLinearMap.apply ℝ ℂ (Complex.I • b γ)).comp
          (fderiv ℝ (fderiv ℝ f) z))) :=
    (((h1 (b γ)).fun_sub ((h1 (Complex.I • b γ)).const_mul Complex.I)).const_mul (2 : ℂ)⁻¹).fderiv
  rw [wirtingerDel, wirtingerDel, hdel β, hdel α]
  simp only [smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, smul_eq_mul]
  rw [hsym (b β) (b α), hsym (Complex.I • b β) (b α), hsym (b β) (Complex.I • b α),
    hsym (Complex.I • b β) (Complex.I • b α)]
  ring

private lemma differentiableAt_finset_prod {κ : Type*} (s : Finset κ)
    {g : κ → E → ℂ} {z : E} (hg : ∀ i ∈ s, DifferentiableAt ℝ (g i) z) :
    DifferentiableAt ℝ (fun y ↦ ∏ i ∈ s, g i y) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hstep : (fun y ↦ ∏ i ∈ insert a s, g i y) = fun y ↦ g a y * ∏ i ∈ s, g i y :=
      funext fun y ↦ Finset.prod_insert ha
    rw [hstep]
    exact (hg a (Finset.mem_insert_self a s)).fun_mul
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Wirtinger derivative of the matrix determinant (Jacobi's formula):
`∂_γ (det H) = ∑_α ∑_β (adj H)_{β α} ∂_γ H_{α β}`. -/
theorem wirtingerDel_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℂ E) (γ : ι) {H : E → Matrix ι ι ℂ} {z : E}
    (hH : ∀ i j, DifferentiableAt ℝ (fun y ↦ H y i j) z) :
    wirtingerDel b γ (fun y ↦ (H y).det) z =
      ∑ α, ∑ β, (H z).adjugate β α * wirtingerDel b γ (fun y ↦ H y α β) z := by
  have hdet_eq : (fun y ↦ (H y).det) =
      fun y ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) * ∏ i, H y (σ i) i := by
    funext y
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
  have hprod (σ : Equiv.Perm ι) :
      wirtingerDel b γ (fun y ↦ ∏ i : ι, H y (σ i) i) z =
        ∑ k : ι, wirtingerDel b γ (fun y ↦ H y (σ k) k) z *
          ∏ j ∈ Finset.univ.erase k, H z (σ j) j := by
    have hgen : ∀ s : Finset ι,
        wirtingerDel b γ (fun y ↦ ∏ i ∈ s, H y (σ i) i) z =
          ∑ k ∈ s, wirtingerDel b γ (fun y ↦ H y (σ k) k) z *
            ∏ j ∈ s.erase k, H z (σ j) j := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have hfa : DifferentiableAt ℝ (fun y ↦ H y (σ a) a) z := hH (σ a) a
        have hfs : DifferentiableAt ℝ (fun y ↦ ∏ i ∈ s, H y (σ i) i) z :=
          differentiableAt_finset_prod s fun i _ ↦ hH (σ i) i
        have hstep : (fun y ↦ ∏ i ∈ insert a s, H y (σ i) i) =
            fun y ↦ H y (σ a) a * ∏ i ∈ s, H y (σ i) i :=
          funext fun y ↦ Finset.prod_insert ha
        rw [hstep, wirtingerDel_mul b γ hfa hfs, ih, Finset.sum_insert ha, Finset.erase_insert ha,
          Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hne : a ≠ k := fun h ↦ ha (h ▸ hk)
        rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]
        ring
    exact hgen Finset.univ
  rw [hdet_eq, wirtingerDel_sum b γ _ (fun σ _ ↦
    (differentiableAt_finset_prod Finset.univ fun i _ ↦ hH (σ i) i).const_mul _)]
  have h1 : ∑ σ : Equiv.Perm ι, wirtingerDel b γ (fun y ↦ (Equiv.Perm.sign σ : ℂ) *
      ∏ i, H y (σ i) i) z =
      ∑ σ : Equiv.Perm ι, ∑ k : ι, (Equiv.Perm.sign σ : ℂ) *
        (wirtingerDel b γ (fun y ↦ H y (σ k) k) z *
          ∏ j ∈ Finset.univ.erase k, H z (σ j) j) := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [wirtingerDel_const_mul b γ _
        (differentiableAt_finset_prod Finset.univ fun i _ ↦ hH (σ i) i),
      hprod σ, Finset.mul_sum]
  rw [h1, Finset.sum_comm]
  have hadj (β α : ι) : (H z).adjugate β α =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm ι ↦ σ β = α),
        (Equiv.Perm.sign σ : ℂ) * ∏ j ∈ Finset.univ.erase β, H z (σ j) j := by
    rw [Matrix.adjugate_apply, Matrix.det_apply]
    have hupd (σ : Equiv.Perm ι) :
        Equiv.Perm.sign σ • ∏ j : ι, (H z).updateRow α (Pi.single β (1 : ℂ)) (σ j) j =
          if σ β = α then (Equiv.Perm.sign σ : ℂ) * ∏ j ∈ Finset.univ.erase β, H z (σ j) j
          else 0 := by
      rw [Units.smul_def, zsmul_eq_mul,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ β)]
      by_cases hσ : σ β = α
      · simp only [hσ, ↓reduceIte, Matrix.updateRow_self, Pi.single_eq_same, one_mul]
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hne : σ j ≠ α :=
          fun heq ↦ (Finset.ne_of_mem_erase hj) (σ.injective (heq.trans hσ.symm))
        rw [Matrix.updateRow_ne hne]
      · simp only [hσ, ↓reduceIte]
        have hmem : σ.symm α ∈ Finset.univ.erase β :=
          Finset.mem_erase.mpr
            ⟨fun h ↦ hσ (by simpa [h] using σ.apply_symm_apply α), Finset.mem_univ _⟩
        have hzero : ∏ j ∈ Finset.univ.erase β,
            (H z).updateRow α (Pi.single β (1 : ℂ)) (σ j) j = 0 := by
          refine Finset.prod_eq_zero hmem ?_
          rw [σ.apply_symm_apply, Matrix.updateRow_self,
            Pi.single_eq_of_ne (Finset.ne_of_mem_erase hmem)]
        rw [hzero, mul_zero, mul_zero]
    rw [Finset.sum_congr rfl fun σ _ ↦ hupd σ, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun α β ↦ (H z).adjugate β α * wirtingerDel b γ (fun y ↦ H y α β) z)]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hpart : ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) *
      (wirtingerDel b γ (fun y ↦ H y (σ β) β) z * ∏ j ∈ Finset.univ.erase β, H z (σ j) j) =
      ∑ α : ι, ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm ι ↦ σ β = α),
        (Equiv.Perm.sign σ : ℂ) *
          (wirtingerDel b γ (fun y ↦ H y (σ β) β) z *
            ∏ j ∈ Finset.univ.erase β, H z (σ j) j) :=
    (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun σ : Equiv.Perm ι ↦ σ β) (fun _ _ ↦ Finset.mem_univ _) _).symm
  rw [hpart]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [hadj β α, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  rw [Finset.mem_filter] at hσ
  rw [hσ.2]
  ring

/-- Logarithmic Wirtinger derivative of the determinant of an invertible matrix field with real
positive determinant: `∂_γ log((det H).re) = ∑_α ∑_β (H⁻¹)_{β α} ∂_γ H_{α β}`. -/
theorem wirtingerDel_log_det_re {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℂ E) (γ : ι) {H : E → Matrix ι ι ℂ} {z : E}
    (hH : ∀ i j, DifferentiableAt ℝ (fun y ↦ H y i j) z)
    (hre : ∀ᶠ y in 𝓝 z, (H y).det.im = 0) (hpos : 0 < (H z).det.re) :
    wirtingerDel b γ (fun y ↦ (Real.log (H y).det.re : ℂ)) z =
      ∑ α, ∑ β, (H z)⁻¹ β α * wirtingerDel b γ (fun y ↦ H y α β) z := by
  have hdet_diff : DifferentiableAt ℝ (fun y ↦ (H y).det) z := by
    have : (fun y ↦ (H y).det) =
        fun y ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) * ∏ i, H y (σ i) i := by
      funext y
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Units.smul_def, zsmul_eq_mul]
    rw [this]
    exact DifferentiableAt.fun_sum fun σ _ ↦
      (differentiableAt_finset_prod Finset.univ fun i _ ↦ hH (σ i) i).const_mul _
  have hre_diff : DifferentiableAt ℝ (fun y ↦ (H y).det.re) z :=
    Complex.reCLM.differentiableAt.comp z hdet_diff
  have hlog_fd : HasFDerivAt (fun y ↦ (Real.log (H y).det.re : ℂ))
      ((Complex.ofRealCLM.comp ((H z).det.re⁻¹ • fderiv ℝ (fun y ↦ (H y).det.re) z))) z := by
    have h1 : HasFDerivAt (fun y ↦ Real.log (H y).det.re)
        ((H z).det.re⁻¹ • fderiv ℝ (fun y ↦ (H y).det.re) z) z := by
      change HasFDerivAt (Real.log ∘ fun y ↦ (H y).det.re) _ z
      exact (Real.hasDerivAt_log hpos.ne').comp_hasFDerivAt z hre_diff.hasFDerivAt
    exact Complex.ofRealCLM.hasFDerivAt.comp z h1
  have hre_eq : (fun y ↦ ((H y).det.re : ℂ)) =ᶠ[𝓝 z] fun y ↦ (H y).det := by
    filter_upwards [hre] with y hy
    exact Complex.ext rfl (by simp [hy])
  have hfd_re : Complex.ofRealCLM.comp (fderiv ℝ (fun y ↦ (H y).det.re) z) =
      fderiv ℝ (fun y ↦ (H y).det) z := by
    have h1 : HasFDerivAt (fun y ↦ ((H y).det.re : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ (fun y ↦ (H y).det.re) z)) z :=
      Complex.ofRealCLM.hasFDerivAt.comp z hre_diff.hasFDerivAt
    exact (h1.congr_of_eventuallyEq hre_eq.symm).fderiv.symm
  have hdet_eq_re : ((H z).det.re : ℂ) = (H z).det := hre_eq.self_of_nhds
  have hlog_w : wirtingerDel b γ (fun y ↦ (Real.log (H y).det.re : ℂ)) z =
      (H z).det⁻¹ * wirtingerDel b γ (fun y ↦ (H y).det) z := by
    have hcomp (v : E) :
        (Complex.ofRealCLM.comp ((H z).det.re⁻¹ • fderiv ℝ (fun y ↦ (H y).det.re) z)) v =
          ((H z).det.re : ℂ)⁻¹ * fderiv ℝ (fun y ↦ (H y).det) z v := by
      have hv := congrArg (fun L : E →L[ℝ] ℂ ↦ L v) hfd_re
      simp only [ContinuousLinearMap.comp_apply, smul_apply,
        Complex.ofRealCLM_apply, smul_eq_mul] at hv ⊢
      rw [← hv]; push_cast; ring
    rw [wirtingerDel, wirtingerDel, hlog_fd.fderiv, hcomp (b γ), hcomp (Complex.I • b γ),
      hdet_eq_re]
    ring
  rw [hlog_w, wirtingerDel_det b γ hH, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hinv : (H z)⁻¹ β α = (H z).det⁻¹ * (H z).adjugate β α := by
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  rw [hinv]; ring

end WirtingerCalculus

/-! ### Part 2: Hermitian matrices and wedge-power ratios -/

section HermitianForms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Hermitian matrix `H_{α β} = η(e_α, i e_β) - i η(e_α, e_β)` of a real two-form `η` on `E` in a
complex basis `b`. -/
def hermMatrixOfForm {ι : Type*} (b : Basis ι ℂ E) (η : E [⋀^Fin 2]→L[ℝ] ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun α β ↦ (η ![b α, Complex.I • b β] : ℂ) - Complex.I * (η ![b α, b β] : ℂ)

theorem hermMatrixOfForm_apply {ι : Type*} (b : Basis ι ℂ E) (η : E [⋀^Fin 2]→L[ℝ] ℝ) (α β : ι) :
    hermMatrixOfForm b η α β =
      (η ![b α, Complex.I • b β] : ℂ) - Complex.I * (η ![b α, b β] : ℂ) := rfl

@[simp]
theorem hermMatrixOfForm_add {ι : Type*} (b : Basis ι ℂ E) (η₁ η₂ : E [⋀^Fin 2]→L[ℝ] ℝ) :
    hermMatrixOfForm b (η₁ + η₂) = hermMatrixOfForm b η₁ + hermMatrixOfForm b η₂ := by
  ext α β; simp [hermMatrixOfForm]; ring

@[simp]
theorem hermMatrixOfForm_sub {ι : Type*} (b : Basis ι ℂ E) (η₁ η₂ : E [⋀^Fin 2]→L[ℝ] ℝ) :
    hermMatrixOfForm b (η₁ - η₂) = hermMatrixOfForm b η₁ - hermMatrixOfForm b η₂ := by
  ext α β; simp [hermMatrixOfForm]; ring

@[simp]
theorem hermMatrixOfForm_neg {ι : Type*} (b : Basis ι ℂ E) (η : E [⋀^Fin 2]→L[ℝ] ℝ) :
    hermMatrixOfForm b (-η) = -hermMatrixOfForm b η := by
  ext α β; simp [hermMatrixOfForm]; ring

@[simp]
theorem hermMatrixOfForm_smul {ι : Type*} (b : Basis ι ℂ E) (c : ℝ) (η : E [⋀^Fin 2]→L[ℝ] ℝ) :
    hermMatrixOfForm b (c • η) = (c : ℂ) • hermMatrixOfForm b η := by
  ext α β; simp [hermMatrixOfForm]; ring

private lemma pair_add_left (η : E [⋀^Fin 2]→L[ℝ] ℝ) (x₁ x₂ y : E) :
    η ![x₁ + x₂, y] = η ![x₁, y] + η ![x₂, y] := by
  have h := η.map_update_add ![x₁, y] 0 x₁ x₂
  have h0 : Function.update ![x₁, y] 0 (x₁ + x₂) = ![x₁ + x₂, y] := by ext i; fin_cases i <;> rfl
  have h1 : Function.update ![x₁, y] 0 x₁ = ![x₁, y] := by ext i; fin_cases i <;> rfl
  have h2 : Function.update ![x₁, y] 0 x₂ = ![x₂, y] := by ext i; fin_cases i <;> rfl
  rw [h0, h1, h2] at h; exact h

private lemma pair_add_right (η : E [⋀^Fin 2]→L[ℝ] ℝ) (x y₁ y₂ : E) :
    η ![x, y₁ + y₂] = η ![x, y₁] + η ![x, y₂] := by
  have h := η.map_update_add ![x, y₁] 1 y₁ y₂
  have h0 : Function.update ![x, y₁] 1 (y₁ + y₂) = ![x, y₁ + y₂] := by ext i; fin_cases i <;> rfl
  have h1 : Function.update ![x, y₁] 1 y₁ = ![x, y₁] := by ext i; fin_cases i <;> rfl
  have h2 : Function.update ![x, y₁] 1 y₂ = ![x, y₂] := by ext i; fin_cases i <;> rfl
  rw [h0, h1, h2] at h; exact h

private lemma pair_smul_left (η : E [⋀^Fin 2]→L[ℝ] ℝ) (r : ℝ) (x y : E) :
    η ![r • x, y] = r * η ![x, y] := by
  have h := η.map_update_smul ![x, y] 0 r x
  have h0 : Function.update ![x, y] 0 (r • x) = ![r • x, y] := by ext i; fin_cases i <;> rfl
  have h1 : Function.update ![x, y] 0 x = ![x, y] := by ext i; fin_cases i <;> rfl
  rw [h0, h1] at h; exact h

private lemma pair_smul_right (η : E [⋀^Fin 2]→L[ℝ] ℝ) (r : ℝ) (x y : E) :
    η ![x, r • y] = r * η ![x, y] := by
  have h := η.map_update_smul ![x, y] 1 r y
  have h0 : Function.update ![x, y] 1 (r • y) = ![x, r • y] := by ext i; fin_cases i <;> rfl
  have h1 : Function.update ![x, y] 1 y = ![x, y] := by ext i; fin_cases i <;> rfl
  rw [h0, h1] at h; exact h

private lemma pair_neg_right (η : E [⋀^Fin 2]→L[ℝ] ℝ) (x y : E) :
    η ![x, -y] = -η ![x, y] := by
  simpa using pair_smul_right η (-1) x y

private lemma pair_swap (η : E [⋀^Fin 2]→L[ℝ] ℝ) (x y : E) :
    η ![y, x] = -η ![x, y] := by
  have h := η.map_swap ![x, y] (by decide : (0 : Fin 2) ≠ 1)
  have h0 : ![x, y] ∘ Equiv.swap (0 : Fin 2) 1 = ![y, x] := by ext i; fin_cases i <;> rfl
  rw [h0] at h; exact h

private lemma hermForm_smul_left {η : E [⋀^Fin 2]→L[ℝ] ℝ}
    (hinv : ∀ u v, η ![Complex.I • u, Complex.I • v] = η ![u, v]) (c : ℂ) (x y : E) :
    (η ![c • x, Complex.I • y] : ℂ) - Complex.I * (η ![c • x, y] : ℂ) =
      c * ((η ![x, Complex.I • y] : ℂ) - Complex.I * (η ![x, y] : ℂ)) := by
  have hJleft : η ![Complex.I • x, y] = -η ![x, Complex.I • y] := by
    have h := hinv x (Complex.I • y)
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, pair_neg_right] at h
    linarith
  rw [← Complex.re_smul_add_im_smul c x, pair_add_left, pair_add_left, pair_smul_left,
    pair_smul_left, pair_smul_left, pair_smul_left, hinv, hJleft]
  apply Complex.ext
  · simp
  · simp; ring

private lemma hermForm_smul_right {η : E [⋀^Fin 2]→L[ℝ] ℝ} (c : ℂ) (x y : E) :
    (η ![x, Complex.I • (c • y)] : ℂ) - Complex.I * (η ![x, c • y] : ℂ) =
      star c * ((η ![x, Complex.I • y] : ℂ) - Complex.I * (η ![x, y] : ℂ)) := by
  have hIc : Complex.I • (c • y) = c.re • (Complex.I • y) + (-c.im) • y := by
    conv_lhs => rw [← Complex.re_smul_add_im_smul c y]
    rw [smul_add, ← smul_comm (M := ℝ) (N := ℂ) c.re Complex.I y,
      ← smul_comm (M := ℝ) (N := ℂ) c.im Complex.I (Complex.I • y),
      smul_smul, Complex.I_mul_I, neg_one_smul, smul_neg, neg_smul]
  rw [hIc, pair_add_right, pair_smul_right, pair_smul_right,
    ← Complex.re_smul_add_im_smul c y, pair_add_right, pair_smul_right, pair_smul_right]
  apply Complex.ext
  · simp; ring
  · simp; ring

/-- For an `I`-invariant real two-form `η`, the associated sesquilinear pairing
`u, v ↦ η(u, i v) - i η(u, v)` is `ℂ`-linear in `u` and `ℂ`-antilinear in `v`. -/
theorem hermForm_eval_eq_sum {ι : Type*} [Fintype ι] (b : Basis ι ℂ E)
    {η : E [⋀^Fin 2]→L[ℝ] ℝ} (hinv : ∀ u v, η ![Complex.I • u, Complex.I • v] = η ![u, v])
    (u v : E) :
    (η ![u, Complex.I • v] : ℂ) - Complex.I * (η ![u, v] : ℂ) =
      ∑ α, ∑ β, b.repr u α * star (b.repr v β) * hermMatrixOfForm b η α β := by
  let L (y : E) : E →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦ (η ![x, Complex.I • y] : ℂ) - Complex.I * (η ![x, y] : ℂ)
      map_add' := fun x₁ x₂ ↦ by simp only [pair_add_left]; push_cast; ring
      map_smul' := fun c x ↦ hermForm_smul_left hinv c x y }
  let R (x : E) : E →ₛₗ[starRingEnd ℂ] ℂ :=
    { toFun := fun y ↦ (η ![x, Complex.I • y] : ℂ) - Complex.I * (η ![x, y] : ℂ)
      map_add' := fun y₁ y₂ ↦ by simp only [smul_add, pair_add_right]; push_cast; ring
      map_smul' := fun c y ↦ hermForm_smul_right c x y }
  calc L v u = L v (∑ α, b.repr u α • b α) := by rw [b.sum_repr u]
    _ = ∑ α, b.repr u α * R (b α) v := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [map_smul, smul_eq_mul]; rfl
    _ = ∑ α, b.repr u α * R (b α) (∑ β, b.repr v β • b β) := by rw [b.sum_repr v]
    _ = ∑ α, ∑ β, b.repr u α * star (b.repr v β) * hermMatrixOfForm b η α β := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [map_smulₛₗ, smul_eq_mul, ← mul_assoc]
        rfl

/-- The Hermitian matrix of an `I`-invariant real two-form is Hermitian. -/
theorem hermMatrixOfForm_isHermitian {ι : Type*} (b : Basis ι ℂ E)
    {η : E [⋀^Fin 2]→L[ℝ] ℝ} (hinv : ∀ u v, η ![Complex.I • u, Complex.I • v] = η ![u, v]) :
    (hermMatrixOfForm b η).IsHermitian := by
  ext α β
  have hsymm : η ![b β, Complex.I • b α] = η ![b α, Complex.I • b β] := by
    have h1 := hinv (b β) (Complex.I • b α)
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, pair_neg_right] at h1
    have h4 := hinv (Complex.I • b β) (b α)
    rw [smul_smul, Complex.I_mul_I, neg_one_smul] at h4
    have hneg_l : η ![-b β, Complex.I • b α] = -η ![b β, Complex.I • b α] := by
      simpa using pair_smul_left η (-1) (b β) (Complex.I • b α)
    rw [hneg_l] at h4
    linarith [pair_swap η (b α) (Complex.I • b β), pair_swap η (b β) (Complex.I • b α)]
  simp only [Matrix.conjTranspose_apply, hermMatrixOfForm_apply, Complex.star_def, map_sub,
    map_mul, Complex.conj_ofReal, Complex.conj_I, hsymm, pair_swap η (b α) (b β)]
  push_cast; ring

/-- The Hermitian matrix of an `I`-invariant two-form taming `I` is positive definite. -/
theorem hermMatrixOfForm_posDef {ι : Type*} [Finite ι] (b : Basis ι ℂ E)
    {η : E [⋀^Fin 2]→L[ℝ] ℝ} (hinv : ∀ u v, η ![Complex.I • u, Complex.I • v] = η ![u, v])
    (htame : ∀ v : E, v ≠ 0 → 0 < η ![v, Complex.I • v]) :
    (hermMatrixOfForm b η).PosDef := by
  cases nonempty_fintype ι
  classical
  refine (Matrix.posDef_iff_dotProduct_mulVec).2
    ⟨hermMatrixOfForm_isHermitian b hinv, fun x hx ↦ ?_⟩
  let u : E := b.repr.symm (Finsupp.equivFunOnFinite.symm (star x))
  have hrepr (α : ι) : b.repr u α = star (x α) := by
    simp [u]
  have hu : u ≠ 0 := by
    intro h0
    apply hx
    ext α
    have hrep : b.repr u α = 0 := by rw [h0, map_zero, zero_apply]
    rw [hrepr] at hrep
    exact star_eq_zero.mp hrep
  have hev := hermForm_eval_eq_sum b hinv u u
  have hdiag : η ![u, u] = 0 :=
    η.map_eq_zero_of_eq ![u, u] (by simp) (by decide : (0 : Fin 2) ≠ 1)
  simp only [hdiag, Complex.ofReal_zero, mul_zero, sub_zero, hrepr, star_star] at hev
  have hdot : star x ⬝ᵥ (hermMatrixOfForm b η).mulVec x = (η ![u, Complex.I • u] : ℂ) := by
    rw [hev]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    ring
  rw [hdot]
  exact_mod_cast htame u hu

/-- `hermMatrixOfForm` determines any `I`-invariant real two-form uniquely. -/
theorem eq_of_hermMatrixOfForm_eq {ι : Type*} [Finite ι] (b : Basis ι ℂ E)
    {η₁ η₂ : E [⋀^Fin 2]→L[ℝ] ℝ}
    (h1 : ∀ u v, η₁ ![Complex.I • u, Complex.I • v] = η₁ ![u, v])
    (h2 : ∀ u v, η₂ ![Complex.I • u, Complex.I • v] = η₂ ![u, v])
    (heq : hermMatrixOfForm b η₁ = hermMatrixOfForm b η₂) : η₁ = η₂ := by
  cases nonempty_fintype ι
  ext v
  have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
  rw [hv]
  have h := (hermForm_eval_eq_sum b h1 (v 0) (v 1)).trans
    (heq ▸ (hermForm_eval_eq_sum b h2 (v 0) (v 1)).symm)
  have him := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, zero_mul, one_mul, zero_add, zero_sub, neg_inj] at him
  exact him

/-- Basis-change formula for `hermMatrixOfForm`: if `A : E →L[ℂ] E` has matrix `P` in basis `b`
(`A (b α) = ∑_γ P γ α • b γ`), then pulling back `η` by `A` conjugates `H` to `Pᵀ H conj(P)`. -/
theorem hermMatrixOfForm_compCLM {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ E)
    {η : E [⋀^Fin 2]→L[ℝ] ℝ} (hinv : ∀ u v, η ![Complex.I • u, Complex.I • v] = η ![u, v])
    (A : E →L[ℂ] E) :
    hermMatrixOfForm b (η.compContinuousLinearMap (A.restrictScalars ℝ)) =
      (LinearMap.toMatrix b b A.toLinearMap)ᵀ * hermMatrixOfForm b η *
        (LinearMap.toMatrix b b A.toLinearMap).map star := by
  ext α β
  rw [hermMatrixOfForm_apply]
  have h1 : (η.compContinuousLinearMap (A.restrictScalars ℝ)) ![b α, Complex.I • b β] =
      η ![A (b α), Complex.I • A (b β)] := by
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
      ContinuousLinearMap.coe_restrictScalars']
    congr 1; ext i; fin_cases i <;> simp
  have h2 : (η.compContinuousLinearMap (A.restrictScalars ℝ)) ![b α, b β] =
      η ![A (b α), A (b β)] := by
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
      ContinuousLinearMap.coe_restrictScalars']
    congr 1; ext i; fin_cases i <;> simp
  rw [h1, h2, hermForm_eval_eq_sum b hinv (A (b α)) (A (b β))]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
    LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦ ?_
  ring

/-- The diagonal positive/Hermitian two-form `∑_k μ_k (dx_k ∧ dy_k)` in a complex basis `b`,
whose Hermitian matrix is `diag(μ)`. -/
def stdFormOfBasis {ι : Type*} [Fintype ι] (b : Basis ι ℂ E)
    [FiniteDimensional ℂ E] (μ : ι → ℝ) : E [⋀^Fin 2]→L[ℝ] ℝ :=
  ∑ k : ι, μ k •
    ContinuousAlternatingMap.wedge
      (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
        (Complex.reCLM.comp ((b.coord k).toContinuousLinearMap.restrictScalars ℝ)))
      (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
        (Complex.imCLM.comp ((b.coord k).toContinuousLinearMap.restrictScalars ℝ)))

theorem stdFormOfBasis_apply {ι : Type*} [Fintype ι]
    [FiniteDimensional ℂ E] (b : Basis ι ℂ E) (μ : ι → ℝ) (u v : E) :
    stdFormOfBasis b μ ![u, v] =
      ∑ k : ι, μ k * ((b.repr u k).re * (b.repr v k).im - (b.repr u k).im * (b.repr v k).re) := by
  simp only [stdFormOfBasis, sum_apply, smul_apply, smul_eq_mul,
    ContinuousAlternatingMap.wedge_apply_one_one,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    LinearMap.coe_toContinuousLinearMap', Complex.reCLM_apply, Complex.imCLM_apply,
    Basis.coord_apply, Matrix.cons_val_fin_one]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

theorem stdFormOfBasis_invariant {ι : Type*} [Fintype ι]
    [FiniteDimensional ℂ E] (b : Basis ι ℂ E) (μ : ι → ℝ) (u v : E) :
    stdFormOfBasis b μ ![Complex.I • u, Complex.I • v] = stdFormOfBasis b μ ![u, v] := by
  simp only [stdFormOfBasis_apply, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
    zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

theorem hermMatrixOfForm_stdFormOfBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    [FiniteDimensional ℂ E] (b : Basis ι ℂ E) (μ : ι → ℝ) :
    hermMatrixOfForm b (stdFormOfBasis b μ) = Matrix.diagonal (fun k ↦ (μ k : ℂ)) := by
  ext α β
  rw [hermMatrixOfForm_apply, stdFormOfBasis_apply, stdFormOfBasis_apply]
  simp only [Basis.repr_self, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Finsupp.single_apply, Matrix.diagonal_apply]
  by_cases h : α = β
  · subst h
    have h1 : ∑ k : ι, μ k *
        ((if k = α then (1 : ℂ) else 0).re * (Complex.I * if k = α then 1 else 0).im -
          (if k = α then (1 : ℂ) else 0).im * (Complex.I * if k = α then 1 else 0).re) = μ α := by
      rw [Finset.sum_eq_single α]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ α) h
    have h2 : ∑ k : ι, μ k *
        ((if k = α then (1 : ℂ) else 0).re * (if k = α then (1 : ℂ) else 0).im -
          (if k = α then (1 : ℂ) else 0).im * (if k = α then (1 : ℂ) else 0).re) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k = α <;> simp [hk]
    rw [h1, h2]; simp
  · have h1 : ∑ k : ι, μ k *
        ((if k = α then (1 : ℂ) else 0).re * (Complex.I * if k = β then 1 else 0).im -
          (if k = α then (1 : ℂ) else 0).im * (Complex.I * if k = β then 1 else 0).re) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hαk : k = α
      · subst hαk; simp [h]
      · simp [hαk]
    have h2 : ∑ k : ι, μ k *
        ((if k = α then (1 : ℂ) else 0).re * (if k = β then (1 : ℂ) else 0).im -
          (if k = α then (1 : ℂ) else 0).im * (if k = β then (1 : ℂ) else 0).re) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hαk : k = α
      · subst hαk; simp [h]
      · simp [hαk]
    rw [h1, h2]; simp [h]

/-- Simultaneous diagonalization of a positive-definite Hermitian matrix `H₁` and a Hermitian matrix
`H₂`: there exist an invertible matrix `P` and real eigenvalues `μ` such that
`Pᵀ H₁ conj(P) = 1` and `Pᵀ H₂ conj(P) = diag(μ)`. -/
theorem exists_simultaneous_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H₁ H₂ : Matrix ι ι ℂ} (h1 : H₁.PosDef) (h2 : H₂.IsHermitian) :
    ∃ (P : Matrix ι ι ℂ) (μ : ι → ℝ), IsUnit P ∧
      Pᵀ * H₁ * P.map star = 1 ∧ Pᵀ * H₂ * P.map star = Matrix.diagonal (fun i ↦ (μ i : ℂ)) := by
  have h1T : H₁ᵀ.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec] at h1 ⊢
    refine ⟨Matrix.isHermitian_transpose_iff.mpr h1.1, fun x hx ↦ ?_⟩
    have hx' : star x ≠ 0 := fun h ↦ hx (by simpa using congrArg star h)
    have hpos := h1.2 hx'
    have heq : star x ⬝ᵥ H₁ᵀ *ᵥ x = star (star x) ⬝ᵥ H₁ *ᵥ (star x) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply, star_star,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rwa [heq]
  let U₁ : Matrix ι ι ℂ := (h1T.1.eigenvectorUnitary : Matrix ι ι ℂ)
  let d : ι → ℝ := h1T.1.eigenvalues
  have hd_pos (i : ι) : 0 < d i := h1T.eigenvalues_pos i
  let D : Matrix ι ι ℂ := Matrix.diagonal fun i ↦ ((Real.sqrt (d i))⁻¹ : ℂ)
  let Q : Matrix ι ι ℂ := U₁ * D
  have hU₁_unit : IsUnit U₁ := Unitary.isUnit_coe
  have hD_unit : IsUnit D := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
      exact_mod_cast (inv_ne_zero (Real.sqrt_ne_zero'.mpr (hd_pos i))))
  have hQ_unit : IsUnit Q := hU₁_unit.mul hD_unit
  have hQ_H1 : Qᴴ * H₁ᵀ * Q = 1 := by
    have hspec : U₁ᴴ * H₁ᵀ * U₁ = Matrix.diagonal (RCLike.ofReal ∘ d) := by
      simpa [U₁, d, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
        Matrix.mul_assoc] using h1T.1.conjStarAlgAut_star_eigenvectorUnitary
    have hD_conj : Dᴴ = D := by
      ext i j
      by_cases h : i = j
      · subst h; simp [D]
      · simp [D, h, Ne.symm h]
    calc Qᴴ * H₁ᵀ * Q = Dᴴ * (U₁ᴴ * H₁ᵀ * U₁) * D := by
          simp [Q, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = D * Matrix.diagonal (RCLike.ofReal ∘ d) * D := by rw [hD_conj, hspec]
      _ = 1 := by
          ext i j
          simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply,
            Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
          by_cases h : i = j
          · subst h; simp only [↓reduceIte]
            norm_cast
            rw [mul_comm (Real.sqrt (d i))⁻¹, mul_assoc, ← mul_inv,
              Real.mul_self_sqrt (hd_pos i).le, mul_inv_cancel₀ (hd_pos i).ne']
          · simp [h]
  let M : Matrix ι ι ℂ := Qᴴ * H₂ᵀ * Q
  have hM : M.IsHermitian := by
    change (Qᴴ * H₂ᵀ * Q)ᴴ = Qᴴ * H₂ᵀ * Q
    have h2T : H₂ᵀᴴ = H₂ᵀ := (Matrix.isHermitian_transpose_iff.mpr h2).eq
    simp [Matrix.conjTranspose_mul, h2T, Matrix.mul_assoc]
  let U₂ : Matrix ι ι ℂ := (hM.eigenvectorUnitary : Matrix ι ι ℂ)
  let μ : ι → ℝ := hM.eigenvalues
  have hU₂_unit : IsUnit U₂ := Unitary.isUnit_coe
  let R : Matrix ι ι ℂ := Q * U₂
  have hR_unit : IsUnit R := hQ_unit.mul hU₂_unit
  have hU₂_mul : U₂ᴴ * U₂ = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hM.eigenvectorUnitary.property
  have hR_H1 : Rᴴ * H₁ᵀ * R = 1 := by
    calc Rᴴ * H₁ᵀ * R = U₂ᴴ * (Qᴴ * H₁ᵀ * Q) * U₂ := by
          simp [R, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = U₂ᴴ * 1 * U₂ := by rw [hQ_H1]
      _ = 1 := by simpa using hU₂_mul
  have hR_H2 : Rᴴ * H₂ᵀ * R = Matrix.diagonal (fun i ↦ (μ i : ℂ)) := by
    have hspec2 : U₂ᴴ * M * U₂ = Matrix.diagonal (fun i ↦ (μ i : ℂ)) := by
      simpa [U₂, μ, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
        Matrix.mul_assoc, Function.comp_def] using hM.conjStarAlgAut_star_eigenvectorUnitary
    calc Rᴴ * H₂ᵀ * R = U₂ᴴ * M * U₂ := by
          simp [R, M, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i ↦ (μ i : ℂ)) := hspec2
  have hRHT : (Rᴴ)ᵀ = R.map star := by ext i j; rfl
  refine ⟨R, μ, hR_unit, ?_, ?_⟩
  · have h1' := congrArg Matrix.transpose hR_H1
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one,
      hRHT, Matrix.mul_assoc] at h1'
    simpa [Matrix.mul_assoc] using h1'
  · have h2' := congrArg Matrix.transpose hR_H2
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      hRHT, Matrix.mul_assoc] at h2'
    simpa [Matrix.mul_assoc] using h2'

end HermitianForms

end TauCeti
