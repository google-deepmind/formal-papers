/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.PeanoBaker.MatrixRiccati
public import PaperLib.LinearAlgebra.Matrix.Woodbury

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Particular-Solution Möbius Superposition and Blow-Up Witnesses for Matrix Riccati Equations

Given a particular Carathéodory solution `Y` of the rectangular `n × m` matrix Riccati equation
`W' + W P W + W B - A W - Q = 0` with `Y(0) = 0`, the gauge transformation
`W = Y + E[A - Y P] * U * F[-(B + P Y)]` reduces the general equation with `W(0) = W₀` to the
homogeneous quadratic equation `U' + U * R * U = 0` with `U(0) = W₀` and Möbius kernel
`R = F[-(B + P Y)] * P * E[A - Y P]`. Combining Radon equivalence (`MatrixRiccati`) with the
nilpotent block evaluation (`LinearSystem`) yields the two-sided Möbius superposition law,
complemented by scalar, `1 × 2` rectangular, and trigonometric blow-up vs. global smoothness
witnesses.

## Main declarations

* `Matrix.isUnit_one_add_mul_iff_comm`,
  `Matrix.mul_ringInverse_one_add_eq_ringInverse_one_add_mul` (together with
  `Matrix.one_add_mul_inv_mul_eq` from `PaperLib.LinearAlgebra.Matrix.Woodbury`).
* `Matrix.riccatiMobiusKernel`, `Matrix.riccatiMobiusKernel_def`, `Matrix.riccatiMobiusSol`,
  `Matrix.riccatiMobiusSol_def`, `Matrix.riccatiMobiusSol_zero`.
* `Matrix.exists_isMatrixRiccatiSolOn_iff_forall_isUnit_mobius`,
  `Matrix.eqOn_riccatiMobiusSol_of_isMatrixRiccatiSolOn`,
  `Matrix.isClassicalMatrixRiccatiSolOn_riccatiMobiusSol`.
* `Matrix.scalarBlowup_riccatiWitness`, `Matrix.rectBlowup_riccatiWitness`,
  `Matrix.tanBlowup_smoothGlobal_riccatiWitness`.

## References

* Yimin Yan, *The General Solutions of Linear ODE and Riccati Equation*, arXiv:1006.4804 (2011)
  (source licensed under CC BY 3.0).
-/

public section

open Filter MeasureTheory Set
open scoped Interval Matrix Matrix.Norms.Operator Nat NNReal Topology

noncomputable section

namespace Matrix

attribute [local instance] Matrix.linftyOpTopologicalSpace

section Helpers

private def mobiusMulLM (l p q 𝕜 : Type*) [Fintype p] [RCLike 𝕜] :
    Matrix l p 𝕜 →ₗ[ℝ] Matrix p q 𝕜 →ₗ[ℝ] Matrix l q 𝕜 where
  toFun M :=
    { toFun := fun N ↦ M * N
      map_add' := fun X Y ↦ Matrix.mul_add M X Y
      map_smul' := fun c X ↦ Matrix.mul_smul M c X }
  map_add' M₁ M₂ := LinearMap.ext fun N ↦ Matrix.add_mul M₁ M₂ N
  map_smul' c M := LinearMap.ext fun N ↦ Matrix.smul_mul c M N

private def mobiusMulCLM (l p q 𝕜 : Type*) [Fintype l] [Fintype p] [Fintype q] [RCLike 𝕜] :
    Matrix l p 𝕜 →L[ℝ] Matrix p q 𝕜 →L[ℝ] Matrix l q 𝕜 :=
  LinearMap.mkContinuous₂ (mobiusMulLM l p q 𝕜) 1 fun M N ↦ by
    simpa only [mobiusMulLM, LinearMap.coe_mk, AddHom.coe_mk, one_mul] using
      Matrix.linfty_opNorm_mul M N

@[simp]
private lemma mobiusMulCLM_apply {l p q 𝕜 : Type*} [Fintype l] [Fintype p] [Fintype q] [RCLike 𝕜]
    (M : Matrix l p 𝕜) (N : Matrix p q 𝕜) : mobiusMulCLM l p q 𝕜 M N = M * N := rfl

private lemma mobius_ac_mul {l p q 𝕜 : Type*} [Fintype l] [Fintype p] [Fintype q] [RCLike 𝕜]
    {f : ℝ → Matrix l p 𝕜} {g : ℝ → Matrix p q 𝕜} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ f t * g t) a b :=
  (hf.prodMk hg).comp_of_contDiffAt
    fun _ _ ↦ (mobiusMulCLM l p q 𝕜).isBoundedBilinearMap.contDiff.contDiffAt

private lemma mobius_hasDerivAt_mul {l p q 𝕜 : Type*} [Fintype l] [Fintype p] [Fintype q]
    [RCLike 𝕜] {f : ℝ → Matrix l p 𝕜} {g : ℝ → Matrix p q 𝕜}
    {f' : Matrix l p 𝕜} {g' : Matrix p q 𝕜} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s * g s) (f' * g t + f t * g') t :=
  (((mobiusMulCLM l p q 𝕜).hasFDerivAt.comp_hasDerivAt t hf).clm_apply hg).congr_deriv (by simp)

private lemma mobius_bounded_mul {l p q 𝕜 : Type*} [Fintype l] [Fintype p] [Fintype q] [RCLike 𝕜]
    {f : ℝ → Matrix l p 𝕜} {g : ℝ → Matrix p q 𝕜} {a b : ℝ}
    (hf : PeanoBaker.IsBoundedIntegrableOn f a b) (hg : PeanoBaker.IsBoundedIntegrableOn g a b) :
    PeanoBaker.IsBoundedIntegrableOn (fun t ↦ f t * g t) a b := by
  obtain ⟨Cf, hCf0, hCf⟩ := hf.exists_nonneg_bound
  obtain ⟨Cg, _, hCg⟩ := hg.exists_nonneg_bound
  have hint : IntegrableOn (fun t ↦ f t * g t) (Icc a b) volume := by
    refine (hg.integrableOn.norm.const_mul (max Cf 0)).mono'
      ((mobiusMulCLM l p q 𝕜).isBoundedBilinearMap.continuous.comp_aestronglyMeasurable
        (hf.integrableOn.aestronglyMeasurable.prodMk hg.integrableOn.aestronglyMeasurable)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (Matrix.linfty_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right ((hCf t ht).trans (le_max_left Cf 0)) (norm_nonneg _))
  exact ⟨hf.le, hint, Cf * Cg, fun t ht ↦
    (Matrix.linfty_opNorm_mul _ _).trans
      (mul_le_mul (hCf t ht) (hCg t ht) (norm_nonneg _) hCf0)⟩

end Helpers

/-! ### Particular-solution Möbius superposition -/

section MobiusSuperposition

/-- Determinant-free Sylvester/Jacobson invertibility symmetry `IsUnit (1 + M * N) ↔
IsUnit (1 + N * M)` over any (possibly noncommutative) ring `R`. -/
theorem isUnit_one_add_mul_iff_comm {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Ring R] (M : Matrix m n R) (N : Matrix n m R) :
    IsUnit (1 + M * N) ↔ IsUnit (1 + N * M) := by
  simpa only [Matrix.mul_one, Matrix.one_mul] using
    Matrix.isUnit_add_mul_mul_iff_of_mul_eq_one (A₁ := (1 : Matrix m m R))
      (B₁ := (1 : Matrix m m R)) M (A₃ := (1 : Matrix n n R)) (B₃ := (1 : Matrix n n R)) N
      (Matrix.mul_one 1) (Matrix.mul_one 1) (Matrix.mul_one 1) (Matrix.mul_one 1)

/-- Determinant-free push-through identity `N * Ring.inverse (1 + M * N) =
Ring.inverse (1 + N * M) * N` over any (possibly noncommutative) ring `R` when `1 + M * N` is a
unit. -/
theorem mul_ringInverse_one_add_eq_ringInverse_one_add_mul {m n R : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Ring R]
    {M : Matrix m n R} {N : Matrix n m R} (h : IsUnit (1 + M * N)) :
    N * Ring.inverse (1 + M * N) = Ring.inverse (1 + N * M) * N := by
  have h' : IsUnit (1 + N * M) := (isUnit_one_add_mul_iff_comm M N).mp h
  have hmul : (1 + N * M) * (N * Ring.inverse (1 + M * N)) = N := by
    calc (1 + N * M) * (N * Ring.inverse (1 + M * N))
      _ = N * ((1 + M * N) * Ring.inverse (1 + M * N)) := by
          simp only [Matrix.one_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
      _ = N := by rw [Ring.mul_inverse_cancel _ h, Matrix.mul_one]
  have hleft := congrArg (Ring.inverse (1 + N * M) * ·) hmul
  simpa only [← Matrix.mul_assoc, Ring.inverse_mul_cancel _ h', Matrix.one_mul] using hleft

private lemma riccati_diff_alg {n m 𝕜 : Type*} [Fintype n] [Fintype m] [Ring 𝕜]
    (A : Matrix n n 𝕜) (B : Matrix m m 𝕜) (P : Matrix m n 𝕜) (Q Y W : Matrix n m 𝕜) :
    -(A - Y * P) * (W - Y) +
        ((A * W - W * B - W * P * W + Q) - (A * Y - Y * B - Y * P * Y + Q)) +
        (W - Y) * (B + P * Y) =
      -((W - Y) * P * (W - Y)) := by
  simp only [neg_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_assoc]
  abel

variable {n m 𝕜 : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] [RCLike 𝕜]

/-- Möbius kernel `R(t) = F[-(B + P Y)](t) * P(t) * E[A - Y P](t)`. -/
@[expose] def riccatiMobiusKernel (A : ℝ → Matrix n n 𝕜) (B : ℝ → Matrix m m 𝕜)
    (P : ℝ → Matrix m n 𝕜) (Y : ℝ → Matrix n m 𝕜) (t : ℝ) : Matrix m n 𝕜 :=
  TauCeti.dysonSeries (fun s ↦ -(B s + P s * Y s)) t * P t *
    TauCeti.dysonSeriesLeft (fun s ↦ A s - Y s * P s) t

/-- Definitional unfolding of `Matrix.riccatiMobiusKernel`. -/
theorem riccatiMobiusKernel_def (A : ℝ → Matrix n n 𝕜) (B : ℝ → Matrix m m 𝕜)
    (P : ℝ → Matrix m n 𝕜) (Y : ℝ → Matrix n m 𝕜) (t : ℝ) :
    riccatiMobiusKernel A B P Y t = TauCeti.dysonSeries (fun s ↦ -(B s + P s * Y s)) t * P t *
      TauCeti.dysonSeriesLeft (fun s ↦ A s - Y s * P s) t := rfl

/-- Explicit Möbius superposition solution formula around a particular solution `Y` with
`Y 0 = 0`. -/
@[expose] def riccatiMobiusSol (A : ℝ → Matrix n n 𝕜) (B : ℝ → Matrix m m 𝕜)
    (P : ℝ → Matrix m n 𝕜) (Y : ℝ → Matrix n m 𝕜) (W₀ : Matrix n m 𝕜) (x : ℝ) : Matrix n m 𝕜 :=
  Y x + TauCeti.dysonSeriesLeft (fun s ↦ A s - Y s * P s) x * W₀ *
    (1 + (∫ t in (0 : ℝ)..x, riccatiMobiusKernel A B P Y t) * W₀)⁻¹ *
    TauCeti.dysonSeries (fun s ↦ -(B s + P s * Y s)) x

/-- Definitional unfolding of `Matrix.riccatiMobiusSol`. -/
theorem riccatiMobiusSol_def (A : ℝ → Matrix n n 𝕜) (B : ℝ → Matrix m m 𝕜)
    (P : ℝ → Matrix m n 𝕜) (Y : ℝ → Matrix n m 𝕜) (W₀ : Matrix n m 𝕜) (x : ℝ) :
    riccatiMobiusSol A B P Y W₀ x = Y x + TauCeti.dysonSeriesLeft (fun s ↦ A s - Y s * P s) x *
      W₀ * (1 + (∫ t in (0 : ℝ)..x, riccatiMobiusKernel A B P Y t) * W₀)⁻¹ *
      TauCeti.dysonSeries (fun s ↦ -(B s + P s * Y s)) x := rfl

@[simp, grind =]
theorem riccatiMobiusSol_zero (A : ℝ → Matrix n n 𝕜) (B : ℝ → Matrix m m 𝕜)
    (P : ℝ → Matrix m n 𝕜) {Y : ℝ → Matrix n m 𝕜} (hY0 : Y 0 = 0) (W₀ : Matrix n m 𝕜) :
    riccatiMobiusSol A B P Y W₀ 0 = W₀ := by simp [riccatiMobiusSol_def, hY0]

private lemma mobius_kernel_bounded {A : ℝ → Matrix n n 𝕜} {B : ℝ → Matrix m m 𝕜}
    {P : ℝ → Matrix m n 𝕜} {Q Y : ℝ → Matrix n m 𝕜} {b x₀ : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : PeanoBaker.IsBoundedIntegrableOn P 0 b) (hx₀ : x₀ ∈ Icc 0 b)
    (hY : IsMatrixRiccatiSolOn A B P Q Y x₀) :
    PeanoBaker.IsBoundedIntegrableOn (fun s ↦ A s - Y s * P s) 0 x₀ ∧
      PeanoBaker.IsBoundedIntegrableOn (fun s ↦ B s + P s * Y s) 0 x₀ ∧
      PeanoBaker.IsBoundedIntegrableOn (riccatiMobiusKernel A B P Y) 0 x₀ := by
  have hsub : Icc 0 x₀ ⊆ Icc 0 b := Icc_subset_Icc_right hx₀.2
  have hY_cont : ContinuousOn Y (Icc 0 x₀) :=
    hY.2.1.continuousOn'.mono (uIcc_of_le hx₀.1).symm.subset
  have hYb := PeanoBaker.isBoundedIntegrableOn_of_continuousOn hx₀.1 hY_cont
  have hAY : PeanoBaker.IsBoundedIntegrableOn (fun s ↦ A s - Y s * P s) 0 x₀ := by
    simpa only [Pi.add_def, Pi.neg_def, sub_eq_add_neg] using (hA.mono_Icc hx₀.1 hsub).add
      (mobius_bounded_mul hYb (hP.mono_Icc hx₀.1 hsub)).neg
  have hBY : PeanoBaker.IsBoundedIntegrableOn (fun s ↦ B s + P s * Y s) 0 x₀ :=
    (hB.mono_Icc hx₀.1 hsub).add (mobius_bounded_mul (hP.mono_Icc hx₀.1 hsub) hYb)
  have hEA := PeanoBaker.isBoundedIntegrableOn_of_continuousOn hx₀.1
    (PeanoBaker.continuousOn_dysonSeriesLeft_of_isBoundedIntegrableOn hAY)
  have hFB := PeanoBaker.isBoundedIntegrableOn_of_continuousOn hx₀.1
    (PeanoBaker.continuousOn_dysonSeries_of_isBoundedIntegrableOn hBY.neg)
  exact ⟨hAY, hBY, mobius_bounded_mul (mobius_bounded_mul hFB (hP.mono_Icc hx₀.1 hsub)) hEA⟩

private lemma mobius_gauge_forward {A : ℝ → Matrix n n 𝕜} {B : ℝ → Matrix m m 𝕜}
    {P : ℝ → Matrix m n 𝕜} {Q Y W : ℝ → Matrix n m 𝕜} {b x₀ : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : PeanoBaker.IsBoundedIntegrableOn P 0 b) (hx₀ : x₀ ∈ Icc 0 b)
    (hY : IsMatrixRiccatiSolOn A B P Q Y x₀) (hW : IsMatrixRiccatiSolOn A B P Q W x₀) :
    IsMatrixRiccatiSolOn 0 0 (riccatiMobiusKernel A B P Y) 0
      (fun x ↦ TauCeti.dysonSeries (fun s ↦ -(A s - Y s * P s)) x * (W x - Y x) *
        TauCeti.dysonSeriesLeft (fun s ↦ B s + P s * Y s) x) x₀ := by
  obtain ⟨hAY, hBY, _⟩ := mobius_kernel_bounded hA hB hP hx₀ hY
  let AY : ℝ → Matrix n n 𝕜 := fun s ↦ A s - Y s * P s
  let BY : ℝ → Matrix m m 𝕜 := fun s ↦ B s + P s * Y s
  let EA_inv : ℝ → Matrix n n 𝕜 := TauCeti.dysonSeries (fun s ↦ -AY s)
  let FB_inv : ℝ → Matrix m m 𝕜 := TauCeti.dysonSeriesLeft BY
  let U : ℝ → Matrix n m 𝕜 := fun x ↦ EA_inv x * (W x - Y x) * FB_inv x
  refine ⟨hx₀.1, mobius_ac_mul (mobius_ac_mul
    (PeanoBaker.absolutelyContinuousOnInterval_dysonSeries hAY.neg) (hW.2.1.sub hY.2.1))
    (PeanoBaker.absolutelyContinuousOnInterval_dysonSeriesLeft hBY), ?_⟩
  filter_upwards [hW.2.2, hY.2.2,
    PeanoBaker.ae_hasDerivAt_dysonSeries_of_isBoundedIntegrableOn hAY.neg,
    PeanoBaker.ae_hasDerivAt_dysonSeriesLeft_of_isBoundedIntegrableOn hBY,
    ae_restrict_mem measurableSet_Icc] with x hxW hxY hxEAi hxFBi hx
  have hxEAi' : HasDerivAt EA_inv (EA_inv x * -AY x) x := hxEAi
  refine (mobius_hasDerivAt_mul (mobius_hasDerivAt_mul hxEAi' (hxW.sub hxY)) hxFBi).congr_deriv ?_
  have hrecA : TauCeti.dysonSeriesLeft AY x * EA_inv x = 1 :=
    PeanoBaker.dysonSeriesLeft_mul_dysonSeries_neg_of_isBoundedIntegrableOn hAY hx
  have hrecB : FB_inv x * TauCeti.dysonSeries (fun s ↦ -BY s) x = 1 :=
    PeanoBaker.dysonSeriesLeft_mul_dysonSeries_neg_of_isBoundedIntegrableOn hBY hx
  have hquad : EA_inv x * ((W x - Y x) * P x * (W x - Y x)) * FB_inv x =
      U x * riccatiMobiusKernel A B P Y x * U x := by
    calc EA_inv x * ((W x - Y x) * P x * (W x - Y x)) * FB_inv x
      _ = EA_inv x * (W x - Y x) * (1 : Matrix m m 𝕜) * P x * (1 : Matrix n n 𝕜) *
            (W x - Y x) * FB_inv x := by
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = EA_inv x * (W x - Y x) * (FB_inv x * TauCeti.dysonSeries (fun s ↦ -BY s) x) *
            P x * (TauCeti.dysonSeriesLeft AY x * EA_inv x) * (W x - Y x) * FB_inv x := by
          rw [hrecA, hrecB]
      _ = U x * riccatiMobiusKernel A B P Y x * U x := by
          simp only [U, EA_inv, FB_inv, riccatiMobiusKernel_def, AY, BY, Matrix.mul_assoc]
  have hderiv_eq : (EA_inv x * -AY x * (W x - Y x) +
        EA_inv x * ((A x * W x - W x * B x - W x * P x * W x + Q x) -
          (A x * Y x - Y x * B x - Y x * P x * Y x + Q x))) * FB_inv x +
      EA_inv x * (W x - Y x) * (BY x * FB_inv x) =
      -(U x * riccatiMobiusKernel A B P Y x * U x) := by
    calc (EA_inv x * -AY x * (W x - Y x) +
            EA_inv x * ((A x * W x - W x * B x - W x * P x * W x + Q x) -
              (A x * Y x - Y x * B x - Y x * P x * Y x + Q x))) * FB_inv x +
          EA_inv x * (W x - Y x) * (BY x * FB_inv x)
      _ = EA_inv x * (-AY x * (W x - Y x) +
            ((A x * W x - W x * B x - W x * P x * W x + Q x) -
              (A x * Y x - Y x * B x - Y x * P x * Y x + Q x)) +
            (W x - Y x) * BY x) * FB_inv x := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = -(EA_inv x * ((W x - Y x) * P x * (W x - Y x)) * FB_inv x) := by
          rw [riccati_diff_alg (A x) (B x) (P x) (Q x) (Y x) (W x), Matrix.mul_neg, Matrix.neg_mul]
      _ = -(U x * riccatiMobiusKernel A B P Y x * U x) := by rw [hquad]
  simpa only [U, EA_inv, FB_inv, AY, BY, Pi.zero_apply, Pi.sub_apply, Matrix.zero_mul,
    Matrix.mul_zero, zero_sub, sub_zero, add_zero] using hderiv_eq

private lemma mobius_gauge_backward {A : ℝ → Matrix n n 𝕜} {B : ℝ → Matrix m m 𝕜}
    {P : ℝ → Matrix m n 𝕜} {Q Y U : ℝ → Matrix n m 𝕜} {b x₀ : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : PeanoBaker.IsBoundedIntegrableOn P 0 b) (hx₀ : x₀ ∈ Icc 0 b)
    (hY : IsMatrixRiccatiSolOn A B P Q Y x₀)
    (hU : IsMatrixRiccatiSolOn 0 0 (riccatiMobiusKernel A B P Y) 0 U x₀) :
    IsMatrixRiccatiSolOn A B P Q
      (fun x ↦ Y x + TauCeti.dysonSeriesLeft (fun s ↦ A s - Y s * P s) x * U x *
        TauCeti.dysonSeries (fun s ↦ -(B s + P s * Y s)) x) x₀ := by
  obtain ⟨hAY, hBY, _⟩ := mobius_kernel_bounded hA hB hP hx₀ hY
  let AY : ℝ → Matrix n n 𝕜 := fun s ↦ A s - Y s * P s
  let BY : ℝ → Matrix m m 𝕜 := fun s ↦ B s + P s * Y s
  let EA : ℝ → Matrix n n 𝕜 := TauCeti.dysonSeriesLeft AY
  let FB : ℝ → Matrix m m 𝕜 := TauCeti.dysonSeries (fun s ↦ -BY s)
  let W : ℝ → Matrix n m 𝕜 := fun x ↦ Y x + EA x * U x * FB x
  refine ⟨hx₀.1, hY.2.1.add (mobius_ac_mul (mobius_ac_mul
    (PeanoBaker.absolutelyContinuousOnInterval_dysonSeriesLeft hAY) hU.2.1)
    (PeanoBaker.absolutelyContinuousOnInterval_dysonSeries hBY.neg)), ?_⟩
  filter_upwards [hY.2.2, hU.2.2,
    PeanoBaker.ae_hasDerivAt_dysonSeriesLeft_of_isBoundedIntegrableOn hAY,
    PeanoBaker.ae_hasDerivAt_dysonSeries_of_isBoundedIntegrableOn hBY.neg,
    ae_restrict_mem measurableSet_Icc] with x hxY hxU hxEA hxFB _
  have hxFB' : HasDerivAt FB (FB x * -BY x) x := hxFB
  refine (hxY.add (mobius_hasDerivAt_mul (mobius_hasDerivAt_mul hxEA hxU) hxFB')).congr_deriv ?_
  have hW_sub : W x - Y x = EA x * U x * FB x := by simp [W]
  have hURU : EA x * (U x * riccatiMobiusKernel A B P Y x * U x) * FB x =
      (W x - Y x) * P x * (W x - Y x) := by
    calc EA x * (U x * riccatiMobiusKernel A B P Y x * U x) * FB x
      _ = (EA x * U x * FB x) * P x * (EA x * U x * FB x) := by
          simp only [riccatiMobiusKernel_def, EA, FB, AY, BY, Matrix.mul_assoc]
      _ = (W x - Y x) * P x * (W x - Y x) := by rw [← hW_sub]
  have h1 : (AY x * EA x * U x + EA x * -(U x * riccatiMobiusKernel A B P Y x * U x)) * FB x +
      EA x * U x * (FB x * (-BY x)) =
      AY x * (W x - Y x) - (W x - Y x) * BY x - (W x - Y x) * P x * (W x - Y x) := by
    calc (AY x * EA x * U x + EA x * -(U x * riccatiMobiusKernel A B P Y x * U x)) * FB x +
          EA x * U x * (FB x * (-BY x))
      _ = AY x * (EA x * U x * FB x) - (EA x * U x * FB x) * BY x -
            EA x * (U x * riccatiMobiusKernel A B P Y x * U x) * FB x := by
          simp only [Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc,
            sub_eq_add_neg]
          abel
      _ = AY x * (W x - Y x) - (W x - Y x) * BY x - (W x - Y x) * P x * (W x - Y x) := by
          rw [← hW_sub, hURU]
  have hsub_id : (A x * W x - W x * B x - W x * P x * W x + Q x) -
      (A x * Y x - Y x * B x - Y x * P x * Y x + Q x) =
      AY x * (W x - Y x) - (W x - Y x) * BY x - (W x - Y x) * P x * (W x - Y x) := by
    dsimp only [AY, BY]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_assoc]
    abel
  have h2' : (A x * Y x - Y x * B x - Y x * P x * Y x + Q x) +
      (AY x * (W x - Y x) - (W x - Y x) * BY x - (W x - Y x) * P x * (W x - Y x)) =
      A x * W x - W x * B x - W x * P x * W x + Q x := by
    rw [← hsub_id]; abel
  simpa only [W, EA, FB, AY, BY, Pi.zero_apply, Matrix.zero_mul, Matrix.mul_zero, sub_zero,
    zero_sub, add_zero, h1] using h2'

private lemma mobius_radon_dysonLeft {A : ℝ → Matrix n n 𝕜} {B : ℝ → Matrix m m 𝕜}
    {P : ℝ → Matrix m n 𝕜} {Q Y : ℝ → Matrix n m 𝕜} (W₀ : Matrix n m 𝕜) {b x₀ x : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : PeanoBaker.IsBoundedIntegrableOn P 0 b) (hx₀ : x₀ ∈ Icc 0 b)
    (hY : IsMatrixRiccatiSolOn A B P Q Y x₀) (hx : x ∈ Icc 0 x₀) :
    let R := riccatiMobiusKernel A B P Y
    radonRightTop (0 : ℝ → Matrix n n 𝕜) (0 : ℝ → Matrix m m 𝕜) R (0 : ℝ → Matrix n m 𝕜) W₀ x =
        W₀ ∧
      radonRightBot (0 : ℝ → Matrix n n 𝕜) (0 : ℝ → Matrix m m 𝕜) R (0 : ℝ → Matrix n m 𝕜) W₀ x =
        1 + (∫ t in (0 : ℝ)..x, R t) * W₀ := by
  obtain ⟨_, _, hR⟩ := mobius_kernel_bounded hA hB hP hx₀ hY
  have hbr : radonBlockRight (0 : ℝ → Matrix n n 𝕜) (0 : ℝ → Matrix m m 𝕜)
      (riccatiMobiusKernel A B P Y) (0 : ℝ → Matrix n m 𝕜) =
      fun s ↦ Matrix.fromBlocks (0 : Matrix n n 𝕜) 0
        (riccatiMobiusKernel A B P Y s) (0 : Matrix m m 𝕜) := rfl
  have hE : TauCeti.dysonSeriesLeft
      (radonBlockRight (0 : ℝ → Matrix n n 𝕜) (0 : ℝ → Matrix m m 𝕜)
        (riccatiMobiusKernel A B P Y) (0 : ℝ → Matrix n m 𝕜)) x =
      Matrix.fromBlocks (1 : Matrix n n 𝕜) 0
        (∫ t in (0 : ℝ)..x, riccatiMobiusKernel A B P Y t) (1 : Matrix m m 𝕜) := by
    rw [hbr]
    exact dysonSeriesLeft_fromBlocks_zero_zero_zero (n := n) (m := m) (𝕜 := 𝕜) hR hx
  refine ⟨?_, ?_⟩
  · rw [radonRightTop_def, radonRightMat_def, hE, Matrix.fromBlocks_mul_fromRows,
      Matrix.toRows₁_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero]
  · rw [radonRightBot_def, radonRightMat_def, hE, Matrix.fromBlocks_mul_fromRows,
      Matrix.toRows₂_fromRows, Matrix.one_mul, add_comm]

/-- **Möbius superposition existence equivalence**: given `Y` solving the Riccati equation on
`[0, x₀]` with `Y 0 = 0`, a Carathéodory solution `W` with `W 0 = W₀` exists on `[0, x₀]` iff
`1 + (∫ t in 0..x, riccatiMobiusKernel A B P Y t) * W₀` is invertible for all `x ∈ [0, x₀]`. -/
theorem exists_isMatrixRiccatiSolOn_iff_forall_isUnit_mobius {A : ℝ → Matrix n n 𝕜}
    {B : ℝ → Matrix m m 𝕜} {P : ℝ → Matrix m n 𝕜} {Q : ℝ → Matrix n m 𝕜}
    {Y : ℝ → Matrix n m 𝕜} (W₀ : Matrix n m 𝕜) {b x₀ : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : PeanoBaker.IsBoundedIntegrableOn P 0 b)
    (hx₀ : x₀ ∈ Icc 0 b) (hY0 : Y 0 = 0) (hY : IsMatrixRiccatiSolOn A B P Q Y x₀) :
    (∃ W : ℝ → Matrix n m 𝕜, W 0 = W₀ ∧ IsMatrixRiccatiSolOn A B P Q W x₀) ↔
      ∀ x ∈ Icc 0 x₀, IsUnit (1 + (∫ t in (0 : ℝ)..x, riccatiMobiusKernel A B P Y t) * W₀) := by
  obtain ⟨_, _, hR⟩ := mobius_kernel_bounded hA hB hP hx₀ hY
  have heq_ex : (∃ W : ℝ → Matrix n m 𝕜, W 0 = W₀ ∧ IsMatrixRiccatiSolOn A B P Q W x₀) ↔
      ∃ U : ℝ → Matrix n m 𝕜, U 0 = W₀ ∧
        IsMatrixRiccatiSolOn 0 0 (riccatiMobiusKernel A B P Y) 0 U x₀ :=
    ⟨fun ⟨W, hW0, hW⟩ ↦ ⟨_, by simp [hW0, hY0], mobius_gauge_forward hA hB hP hx₀ hY hW⟩,
      fun ⟨U, hU0, hU⟩ ↦ ⟨_, by simp [hY0, hU0], mobius_gauge_backward hA hB hP hx₀ hY hU⟩⟩
  have h0n : PeanoBaker.IsBoundedIntegrableOn (0 : ℝ → Matrix n n 𝕜) 0 x₀ :=
    PeanoBaker.isBoundedIntegrableOn_of_continuousOn hx₀.1 continuousOn_const
  have h0m : PeanoBaker.IsBoundedIntegrableOn (0 : ℝ → Matrix m m 𝕜) 0 x₀ :=
    PeanoBaker.isBoundedIntegrableOn_of_continuousOn hx₀.1 continuousOn_const
  have h0nm : PeanoBaker.IsBoundedIntegrableOn (0 : ℝ → Matrix n m 𝕜) 0 x₀ :=
    PeanoBaker.isBoundedIntegrableOn_of_continuousOn hx₀.1 continuousOn_const
  rw [heq_ex, exists_isMatrixRiccatiSolOn_iff_forall_isUnit (b := x₀) (x₀ := x₀)
    W₀ h0n h0m hR h0nm ⟨hx₀.1, le_rfl⟩]
  exact forall₂_congr fun x hx ↦ by rw [(mobius_radon_dysonLeft W₀ hA hB hP hx₀ hY hx).2]

/-- **Uniqueness and Möbius formula**: any Carathéodory solution `W` on `[0, x₀]` (`x₀ ∈ [0, b]`)
with `W 0 = W₀` forces invertibility of the Möbius denominator and equals `riccatiMobiusSol`. -/
theorem eqOn_riccatiMobiusSol_of_isMatrixRiccatiSolOn {A : ℝ → Matrix n n 𝕜}
    {B : ℝ → Matrix m m 𝕜} {P : ℝ → Matrix m n 𝕜} {Q : ℝ → Matrix n m 𝕜}
    {Y W : ℝ → Matrix n m 𝕜} (W₀ : Matrix n m 𝕜) {b x₀ : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : PeanoBaker.IsBoundedIntegrableOn P 0 b)
    (hx₀ : x₀ ∈ Icc 0 b) (hY0 : Y 0 = 0) (hY : IsMatrixRiccatiSolOn A B P Q Y x₀)
    (hW0 : W 0 = W₀) (hW : IsMatrixRiccatiSolOn A B P Q W x₀) :
    (∀ x ∈ Icc 0 x₀, IsUnit (1 + (∫ t in (0 : ℝ)..x, riccatiMobiusKernel A B P Y t) * W₀)) ∧
      EqOn W (riccatiMobiusSol A B P Y W₀) (Icc 0 x₀) := by
  obtain ⟨hAY, hBY, hR⟩ := mobius_kernel_bounded hA hB hP hx₀ hY
  have h0n : PeanoBaker.IsBoundedIntegrableOn (0 : ℝ → Matrix n n 𝕜) 0 x₀ :=
    PeanoBaker.isBoundedIntegrableOn_of_continuousOn hx₀.1 continuousOn_const
  have h0m : PeanoBaker.IsBoundedIntegrableOn (0 : ℝ → Matrix m m 𝕜) 0 x₀ :=
    PeanoBaker.isBoundedIntegrableOn_of_continuousOn hx₀.1 continuousOn_const
  have h0nm : PeanoBaker.IsBoundedIntegrableOn (0 : ℝ → Matrix n m 𝕜) 0 x₀ :=
    PeanoBaker.isBoundedIntegrableOn_of_continuousOn hx₀.1 continuousOn_const
  have hrad := eqOn_radonQuotient_of_isMatrixRiccatiSolOn (b := x₀) (x₀ := x₀)
    W₀ h0n h0m hR h0nm ⟨hx₀.1, le_rfl⟩ (by simp [hW0, hY0])
    (mobius_gauge_forward hA hB hP hx₀ hY hW)
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hbot := hrad.1 x hx
    rwa [(mobius_radon_dysonLeft W₀ hA hB hP hx₀ hY hx).2] at hbot
  · have hU_x := hrad.2.1 x hx
    obtain ⟨htop, hbot⟩ := mobius_radon_dysonLeft W₀ hA hB hP hx₀ hY hx
    rw [htop, hbot] at hU_x
    have hrec1 : TauCeti.dysonSeriesLeft (fun s ↦ A s - Y s * P s) x *
        TauCeti.dysonSeries (fun s ↦ -(A s - Y s * P s)) x = 1 :=
      PeanoBaker.dysonSeriesLeft_mul_dysonSeries_neg_of_isBoundedIntegrableOn hAY hx
    have hrec2 : TauCeti.dysonSeriesLeft (fun s ↦ B s + P s * Y s) x *
        TauCeti.dysonSeries (fun s ↦ -(B s + P s * Y s)) x = 1 :=
      PeanoBaker.dysonSeriesLeft_mul_dysonSeries_neg_of_isBoundedIntegrableOn hBY hx
    calc W x
      _ = Y x + (TauCeti.dysonSeriesLeft (fun s ↦ A s - Y s * P s) x *
            TauCeti.dysonSeries (fun s ↦ -(A s - Y s * P s)) x) * (W x - Y x) *
            (TauCeti.dysonSeriesLeft (fun s ↦ B s + P s * Y s) x *
              TauCeti.dysonSeries (fun s ↦ -(B s + P s * Y s)) x) := by
          rw [hrec1, hrec2]; simp
      _ = Y x + TauCeti.dysonSeriesLeft (fun s ↦ A s - Y s * P s) x *
            (TauCeti.dysonSeries (fun s ↦ -(A s - Y s * P s)) x * (W x - Y x) *
              TauCeti.dysonSeriesLeft (fun s ↦ B s + P s * Y s) x) *
            TauCeti.dysonSeries (fun s ↦ -(B s + P s * Y s)) x := by
          simp only [Matrix.mul_assoc]
      _ = riccatiMobiusSol A B P Y W₀ x := by
          rw [hU_x, riccatiMobiusSol_def]; simp only [Matrix.mul_assoc]

/-- Classical `C¹` regularity of `riccatiMobiusSol` when `A, B, P, Q` are continuous on `[0, x₀]`
and the Möbius denominator is invertible throughout `[0, x₀]`. -/
theorem isClassicalMatrixRiccatiSolOn_riccatiMobiusSol {A : ℝ → Matrix n n 𝕜}
    {B : ℝ → Matrix m m 𝕜} {P : ℝ → Matrix m n 𝕜} {Q : ℝ → Matrix n m 𝕜}
    {Y : ℝ → Matrix n m 𝕜} (W₀ : Matrix n m 𝕜) {b x₀ : ℝ}
    (hA : PeanoBaker.IsBoundedIntegrableOn A 0 b) (hB : PeanoBaker.IsBoundedIntegrableOn B 0 b)
    (hP : PeanoBaker.IsBoundedIntegrableOn P 0 b)
    (hx₀ : x₀ ∈ Icc 0 b) (hY0 : Y 0 = 0) (hY : IsMatrixRiccatiSolOn A B P Q Y x₀)
    (hunit : ∀ x ∈ Icc 0 x₀,
      IsUnit (1 + (∫ t in (0 : ℝ)..x, riccatiMobiusKernel A B P Y t) * W₀))
    (hAc : ContinuousOn A (Icc 0 x₀)) (hBc : ContinuousOn B (Icc 0 x₀))
    (hPc : ContinuousOn P (Icc 0 x₀)) (hQc : ContinuousOn Q (Icc 0 x₀)) :
    IsClassicalMatrixRiccatiSolOn A B P Q (riccatiMobiusSol A B P Y W₀) x₀ := by
  obtain ⟨W, hW0, hW⟩ :=
    (exists_isMatrixRiccatiSolOn_iff_forall_isUnit_mobius W₀ hA hB hP hx₀ hY0 hY).mpr hunit
  have heq := (eqOn_riccatiMobiusSol_of_isMatrixRiccatiSolOn W₀ hA hB hP hx₀ hY0 hY hW0 hW).2
  have hcl := hW.isClassicalMatrixRiccatiSolOn_of_continuousOn hAc hBc hPc hQc
  refine ⟨hcl.1, fun t ht ↦ ?_⟩
  have hd := (hcl.2 t ht).congr heq.symm (heq ht).symm
  rwa [heq ht] at hd

end MobiusSuperposition

/-! ### Concrete finite-time blow-up and hypothesis-sharpness witnesses -/

section Witnesses

/-- **Scalar blow-up witness with `Y ≡ 0`**: for `n = m = Fin 1`, `A = B = Q = 0`, `P = 1`, and
`W₀ = -1`, `Y = 0` exists on `[0, 2]` while no Carathéodory solution exists on `[0, 1]`, and
`-(1 - x)⁻¹ • 1` solves the equation classically on `[0, x₀]` for every `0 ≤ x₀ < 1`. -/
theorem scalarBlowup_riccatiWitness :
    let P : ℝ → Matrix (Fin 1) (Fin 1) ℝ := 1
    let W₀ : Matrix (Fin 1) (Fin 1) ℝ := -1
    IsMatrixRiccatiSolOn (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0 P 0 0 2 ∧
      (¬ ∃ W : ℝ → Matrix (Fin 1) (Fin 1) ℝ,
        W 0 = W₀ ∧ IsMatrixRiccatiSolOn 0 0 P 0 W 1) ∧
      ∀ x₀ : ℝ, 0 ≤ x₀ → x₀ < 1 →
        IsClassicalMatrixRiccatiSolOn 0 0 P 0
          (fun x ↦ (-(1 - x)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) x₀ := by
  intro P W₀
  have hY0 : IsMatrixRiccatiSolOn (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0 P 0 0 2 :=
    (isMatrixRiccatiSolOn_zero_iff_ae_zero (by norm_num)).mpr EventuallyEq.rfl
  have h0b : PeanoBaker.IsBoundedIntegrableOn (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0 2 :=
    PeanoBaker.isBoundedIntegrableOn_of_continuousOn (by norm_num) continuousOn_const
  have h1b : PeanoBaker.IsBoundedIntegrableOn P 0 2 :=
    PeanoBaker.isBoundedIntegrableOn_of_continuousOn (by norm_num) continuousOn_const
  have hno : ¬ ∃ W : ℝ → Matrix (Fin 1) (Fin 1) ℝ,
      W 0 = W₀ ∧ IsMatrixRiccatiSolOn 0 0 P 0 W 1 := by
    intro ⟨W, hW0, hW⟩
    have hY0' : IsMatrixRiccatiSolOn (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0 P 0 0 1 :=
      (isMatrixRiccatiSolOn_zero_iff_ae_zero zero_le_one).mpr EventuallyEq.rfl
    have hiff := (exists_isMatrixRiccatiSolOn_iff_forall_isUnit_mobius
      (Y := (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ)) W₀ h0b h0b h1b
      (by norm_num : (1 : ℝ) ∈ Icc 0 2) rfl hY0').mp ⟨W, hW0, hW⟩
    have hunit1 := hiff 1 (by norm_num)
    have hint1 : (∫ t in (0 : ℝ)..1,
        riccatiMobiusKernel (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0 P 0 t) = 1 := by
      have hR_eq : ∀ t : ℝ, riccatiMobiusKernel (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0 P 0 t = 1 :=
        fun t ↦ by
          simp [riccatiMobiusKernel_def, P]
      simp [hR_eq]
    rw [hint1, one_mul] at hunit1
    simp [W₀] at hunit1
  refine ⟨hY0, hno, fun x₀ hx₀ hx₀1 ↦ ⟨hx₀, fun t ht ↦ ?_⟩⟩
  have hne : 1 - t ≠ 0 := sub_ne_zero.mpr (ht.2.trans_lt hx₀1).ne'
  have hdt : HasDerivAt (fun x : ℝ ↦ -(1 - x)⁻¹) (-((1 - t)⁻¹ ^ 2)) t := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    simpa [neg_div, neg_neg, sq] using (h1.fun_inv hne).fun_neg
  refine (hdt.smul_const (1 : Matrix (Fin 1) (Fin 1) ℝ)).hasDerivWithinAt.congr_deriv ?_
  simp only [Pi.zero_apply, Matrix.mul_zero, sub_zero, zero_sub, add_zero, P,
    Pi.one_apply, Matrix.mul_one, Matrix.mul_smul, smul_smul, smul_zero, ← neg_smul]
  congr 1; ring

/-- **Rectangular `1 × 2` blow-up vs global solution witness**: with `A = B = Q = 0`,
`P = [[1], [0]]`, `W₀ = [[-1, 1]]`, `Y = 0` exists on `[0, 2]` while no Carathéodory solution
exists on `[0, 1]`. Changing `A` to `1` and `W₀` to `[[2, 1]]` yields a global classical
solution on `[0, b]` for every `b ≥ 0`. -/
theorem rectBlowup_riccatiWitness :
    let P : ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let W₀ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then -1 else 1
    let W₀' : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 2 else 1
    (¬ ∃ W : ℝ → Matrix (Fin 1) (Fin 2) ℝ, W 0 = W₀ ∧ IsMatrixRiccatiSolOn 0 0 P 0 W 1) ∧
      ∀ b : ℝ, 0 ≤ b →
        ∃ W : ℝ → Matrix (Fin 1) (Fin 2) ℝ,
          W 0 = W₀' ∧ IsClassicalMatrixRiccatiSolOn 1 0 P 0 W b ∧
            ∀ x ∈ Icc 0 b,
              W x = Matrix.of fun _ j ↦
                if j = 0 then 2 * Real.exp x / (2 * Real.exp x - 1)
                else Real.exp x / (2 * Real.exp x - 1) := by
  intro P W₀ W₀'
  have h0_11 : PeanoBaker.IsBoundedIntegrableOn (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0 2 :=
    PeanoBaker.isBoundedIntegrableOn_of_continuousOn (by norm_num) continuousOn_const
  have h0_22 : PeanoBaker.IsBoundedIntegrableOn (0 : ℝ → Matrix (Fin 2) (Fin 2) ℝ) 0 2 :=
    PeanoBaker.isBoundedIntegrableOn_of_continuousOn (by norm_num) continuousOn_const
  have hP_b : PeanoBaker.IsBoundedIntegrableOn P 0 2 :=
    PeanoBaker.isBoundedIntegrableOn_of_continuousOn (by norm_num) continuousOn_const
  have hno : ¬ ∃ W : ℝ → Matrix (Fin 1) (Fin 2) ℝ,
      W 0 = W₀ ∧ IsMatrixRiccatiSolOn 0 0 P 0 W 1 := by
    intro ⟨W, hW0, hW⟩
    have hiff := (exists_isMatrixRiccatiSolOn_iff_forall_isUnit_mobius
      (Y := (0 : ℝ → Matrix (Fin 1) (Fin 2) ℝ)) W₀ h0_11 h0_22 hP_b
      (by norm_num : (1 : ℝ) ∈ Icc 0 2) rfl
      ((isMatrixRiccatiSolOn_zero_iff_ae_zero (by norm_num)).mpr EventuallyEq.rfl)).mp ⟨W, hW0, hW⟩
    have hunit1 := hiff 1 (by norm_num)
    have hint1 : (∫ t in (0 : ℝ)..1,
        riccatiMobiusKernel (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0 P 0 t) = P 0 := by
      have hR0 : ∀ t : ℝ, riccatiMobiusKernel (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0 P 0 t = P t :=
        fun t ↦ by simp [riccatiMobiusKernel_def]
      simp [hR0, P]
    rw [hint1] at hunit1
    have hdet0 : (1 + P 0 * W₀).det = 0 := by
      rw [Matrix.det_fin_two]; simp [P, W₀, Matrix.mul_apply]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hunit1).ne_zero hdet0
  let e₀ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let e₁ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 1 then 1 else 0
  refine ⟨hno, fun b hb ↦ ?_⟩
  let f₀ : ℝ → ℝ := fun x ↦ 2 * Real.exp x / (2 * Real.exp x - 1)
  let f₁ : ℝ → ℝ := fun x ↦ Real.exp x / (2 * Real.exp x - 1)
  let W : ℝ → Matrix (Fin 1) (Fin 2) ℝ := fun x ↦ f₀ x • e₀ + f₁ x • e₁
  refine ⟨W, ?_, ⟨hb, fun x hx ↦ ?_⟩, fun x _ ↦ ?_⟩
  · ext i j; fin_cases j <;> simp [W, f₀, f₁, e₀, e₁, W₀'] <;> norm_num
  · have hne_x : 2 * Real.exp x - 1 ≠ 0 := by linarith [Real.one_le_exp hx.1]
    have hd_den : HasDerivAt (fun t : ℝ ↦ 2 * Real.exp t - 1) (2 * Real.exp x) x := by
      simpa using ((Real.hasDerivAt_exp x).const_mul 2).fun_sub (hasDerivAt_const x 1)
    have hd0 := ((Real.hasDerivAt_exp x).const_mul 2).fun_div hd_den hne_x
    have hd1 := (Real.hasDerivAt_exp x).fun_div hd_den hne_x
    refine ((hd0.smul_const e₀).add (hd1.smul_const e₁)).hasDerivWithinAt.congr_deriv ?_
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0; subst hi
    fin_cases j <;>
      · simp [W, f₀, f₁, e₀, e₁, P, Matrix.mul_apply]
        field_simp [hne_x]
  · ext i j; fin_cases j <;> simp [W, f₀, f₁, e₀, e₁]

/-- **Trigonometric blow-up of `Y` while `W` remains global `C¹`**: for `n = m = Fin 1`,
`A = B = 0`, `P = 1`, `Q = -1` (solving `W' + W² + 1 = 0`), `Y` fails to exist on `[0, 2]` while
`(cos x + sin x) • 1 > 0` on `[0, 2]` and `((cos x - sin x)/(cos x + sin x)) • 1` is a global
classical solution on `[0, 2]`. -/
theorem tanBlowup_smoothGlobal_riccatiWitness :
    let P : ℝ → Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : ℝ → Matrix (Fin 1) (Fin 1) ℝ := -1
    (¬ ∃ Y : ℝ → Matrix (Fin 1) (Fin 1) ℝ,
      Y 0 = 0 ∧ IsMatrixRiccatiSolOn 0 0 P Q Y 2) ∧
      (∀ x ∈ Icc (0 : ℝ) 2, 0 < Real.cos x + Real.sin x) ∧
      IsClassicalMatrixRiccatiSolOn (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0 P Q
        (fun x ↦ ((Real.cos x - Real.sin x) / (Real.cos x + Real.sin x)) •
          (1 : Matrix (Fin 1) (Fin 1) ℝ)) 2 := by
  intro P Q
  have h0b : PeanoBaker.IsBoundedIntegrableOn (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0 2 :=
    PeanoBaker.isBoundedIntegrableOn_of_continuousOn (by norm_num) continuousOn_const
  have h1b : PeanoBaker.IsBoundedIntegrableOn P 0 2 :=
    PeanoBaker.isBoundedIntegrableOn_of_continuousOn (by norm_num) continuousOn_const
  have h1c : ContinuousOn (1 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) (Icc 0 2) := continuousOn_const
  have hQb : PeanoBaker.IsBoundedIntegrableOn Q 0 2 :=
    (PeanoBaker.isBoundedIntegrableOn_of_continuousOn (by norm_num) h1c).neg
  let J : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := Matrix.fromBlocks 0 (-1) 1 0
  let Φ : ℝ → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := fun x ↦
    Real.cos x • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) + Real.sin x • J
  have hΦ_eq : ∀ x : ℝ, TauCeti.dysonSeriesLeft (radonBlockRight 0 0 P Q) x = Φ x := by
    intro x
    have hbr : radonBlockRight (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0 P Q = fun _ ↦ J := by
      ext _ (i | i) (j | j) <;> simp [J, P, Q]
    have hm_cont : Continuous (radonBlockRight (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0 P Q) := by
      rw [hbr]; exact continuous_const
    have heq := (TauCeti.eq_dysonSeriesLeft_mul hm_cont (f := Φ) (fun t ↦ ?_) x).symm
    · simpa [Φ] using heq
    · refine (((Real.hasDerivAt_cos t).smul_const 1).add
        ((Real.hasDerivAt_sin t).smul_const J)).congr_deriv ?_
      have hJ2 : J * J = -1 := by
        simp [J, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_neg]
      rw [hbr]
      dsimp only [Φ]
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, hJ2, smul_neg, neg_smul,
        add_comm]
  have hno : ¬ ∃ Y : ℝ → Matrix (Fin 1) (Fin 1) ℝ,
      Y 0 = 0 ∧ IsMatrixRiccatiSolOn 0 0 P Q Y 2 := by
    intro ⟨Y, hY0, hY⟩
    have hiff := (exists_isMatrixRiccatiSolOn_iff_forall_isUnit (b := 2) (x₀ := 2) 0
      h0b h0b h1b hQb (by norm_num)).mp ⟨Y, hY0, hY⟩
    have hunit := hiff (Real.pi / 2) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_lt_four]⟩
    have hbot : radonRightBot (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ) 0 P Q 0 (Real.pi / 2) = 0 := by
      ext i j
      simp [radonRightBot_def, radonRightMat_def, hΦ_eq, Φ, J, Real.cos_pi_div_two,
        Matrix.fromBlocks_mul_fromRows]
    rw [hbot] at hunit
    exact not_isUnit_zero hunit
  have hpos : ∀ x ∈ Icc (0 : ℝ) 2, 0 < Real.cos x + Real.sin x := fun x hx ↦ by
    have hsq : √2 * (√2 / 2) = 1 := by ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
    have htrig : Real.cos x + Real.sin x = √2 * Real.sin (x + Real.pi / 4) := by
      rw [Real.sin_add, Real.cos_pi_div_four, Real.sin_pi_div_four]
      calc Real.cos x + Real.sin x
        _ = Real.sin x * (√2 * (√2 / 2)) + Real.cos x * (√2 * (√2 / 2)) := by rw [hsq]; ring
        _ = √2 * (Real.sin x * (√2 / 2) + Real.cos x * (√2 / 2)) := by ring
    rw [htrig]
    exact mul_pos (by positivity) (Real.sin_pos_of_pos_of_lt_pi
      (by linarith [hx.1, Real.pi_pos]) (by linarith [hx.2, Real.pi_gt_three]))
  refine ⟨hno, hpos, by norm_num, fun x hx ↦ ?_⟩
  have hne : Real.cos x + Real.sin x ≠ 0 := (hpos x hx).ne'
  have hd_quot := ((Real.hasDerivAt_cos x).fun_sub (Real.hasDerivAt_sin x)).fun_div
    ((Real.hasDerivAt_cos x).fun_add (Real.hasDerivAt_sin x)) hne
  refine (hd_quot.smul_const (1 : Matrix (Fin 1) (Fin 1) ℝ)).hasDerivWithinAt.congr_deriv ?_
  have hsc : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
  ext i j
  simp [P, Q]
  field_simp [hne]
  nlinarith [hsc]

end Witnesses

end Matrix

end
