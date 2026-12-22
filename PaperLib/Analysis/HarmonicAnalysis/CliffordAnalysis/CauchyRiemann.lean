/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.CliffordAnalysis.Dirac
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support
public import TauCeti.LinearAlgebra.CliffordAlgebra.ScalarTrace.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Regular.Metric

/-!
# Generalized Cauchy--Riemann Operators, Weyl Regularity, and Weighted Bochner--Kodaira Identity

Generalized Cauchy--Riemann operator calculus on `ℝⁿ⁺¹ = EuclideanSpace ℝ (Fin (n + 1))` with
values in `ℝₙ = CliffordAlgebra (TauCeti.realCliffordForm 0 n)`:

- right, conjugate left, and conjugate right Cauchy--Riemann operators (`rightCauchyRiemann`,
  `conjLeftCauchyRiemann`, `conjRightCauchyRiemann`), right and two-sided monogenicity
  (`IsRightMonogenicOn`, `IsMonogenicOn`), and their differential calculus;
- Laplacian factorizations `D̄ (D f) = D (D̄ f) = Δ f`, Weyl regularity showing that `C¹`
  left-monogenic functions on open sets are harmonic, real-analytic, and `C^∞`, and the converse
  construction `u ↦ D̄ u` from scalar harmonic functions;
- weighted formal adjoint `D^*_φ α = 2 (D̄ φ) α - D̄ α = -e^{2φ} D̄ (e^{-2φ} α)`, coordinate and
  weighted Clifford integration by parts on `ℝⁿ⁺¹`, and the scalar/componentwise Bochner--Kodaira
  identity.

## Main declarations

- `PaperLib.CliffordAlgebra.rightCauchyRiemann`,
  `PaperLib.CliffordAlgebra.conjLeftCauchyRiemann`,
  `PaperLib.CliffordAlgebra.conjRightCauchyRiemann`,
  `PaperLib.CliffordAlgebra.IsRightMonogenicOn`, `PaperLib.CliffordAlgebra.IsMonogenicOn`
- `PaperLib.CliffordAlgebra.leftCauchyRiemann_smul_fun`,
  `PaperLib.CliffordAlgebra.conjLeftCauchyRiemann_smul_fun`,
  `PaperLib.CliffordAlgebra.leftCauchyRiemann_algebraMap_eq_paravector`,
  `PaperLib.CliffordAlgebra.conjLeftCauchyRiemann_algebraMap_eq_star`,
  `PaperLib.CliffordAlgebra.star_leftCauchyRiemann`,
  `PaperLib.CliffordAlgebra.star_conjLeftCauchyRiemann`
- `PaperLib.CliffordAlgebra.conjLeftCauchyRiemann_leftCauchyRiemann_eq_laplacian`,
  `PaperLib.CliffordAlgebra.leftCauchyRiemann_conjLeftCauchyRiemann_eq_laplacian`,
  `PaperLib.CliffordAlgebra.linearMap_conjLeftCauchyRiemann_leftCauchyRiemann_eq_laplacian`,
  `PaperLib.CliffordAlgebra.linearMap_leftCauchyRiemann_conjLeftCauchyRiemann_eq_laplacian`
- `PaperLib.CliffordAlgebra.IsLeftMonogenicOn.harmonicOnNhd`,
  `PaperLib.CliffordAlgebra.IsLeftMonogenicOn.harmonicOnNhd_comp`,
  `PaperLib.CliffordAlgebra.IsLeftMonogenicOn.harmonicOnNhd_comp_of_contDiffOn`,
  `PaperLib.CliffordAlgebra.IsLeftMonogenicOn.analyticOnNhd`,
  `PaperLib.CliffordAlgebra.IsLeftMonogenicOn.contDiffOn_infty`,
  `PaperLib.CliffordAlgebra.isLeftMonogenicOn_conjLeftCauchyRiemann_of_harmonicOnNhd`
- `PaperLib.CliffordAlgebra.weightedCauchyRiemannAdj`,
  `PaperLib.CliffordAlgebra.weightedCauchyRiemannAdj_eq_neg_exp_mul`,
  `PaperLib.CliffordAlgebra.integral_fderiv_single_mul_eq_neg_mul_fderiv_single`,
  `PaperLib.CliffordAlgebra.integral_exp_smul_star_mul_leftCauchyRiemann`,
  `PaperLib.CliffordAlgebra.integral_exp_mul_scalarTrace_weightedCauchyRiemannAdj_mul_star`

## References

* Weixiong Mai, Guokuan Shao, *On the Bergman kernel in weighted monogenic Bargmann-Fock
  spaces*, arXiv:2109.15137 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ContDiff Distributions RealInnerProductSpace Topology
open Filter InnerProductSpace Laplacian _root_.MeasureTheory Set TauCeti _root_.CliffordAlgebra

namespace PaperLib.CliffordAlgebra

local notation "Eucl1" => fun (m : ℕ) ↦ EuclideanSpace ℝ (Fin (m + 1))
local notation "Cl" => fun (m : ℕ) ↦ CliffordAlgebra (realCliffordForm 0 m)

/-! ### Generalized Cauchy--Riemann operators and monogenicity -/

section CauchyRiemannOperators

/-- The right Cauchy--Riemann operator `(f ∂̄)(x) = ∂₀ f (x) + ∑ i, ∂_{i+1} f (x) · eᵢ`. -/
def rightCauchyRiemann (n : ℕ)
    (f : EuclideanSpace ℝ (Fin (n + 1)) → CliffordAlgebra (realCliffordForm 0 n))
    (x : EuclideanSpace ℝ (Fin (n + 1))) : CliffordAlgebra (realCliffordForm 0 n) :=
  fderiv ℝ f x (EuclideanSpace.single 0 1) + ∑ i : Fin n,
    fderiv ℝ f x (EuclideanSpace.single i.succ 1) * euclidVec n (EuclideanSpace.single i 1)

theorem rightCauchyRiemann_def (n : ℕ) (f : Eucl1 n → Cl n) (x : Eucl1 n) :
    rightCauchyRiemann n f x = fderiv ℝ f x (EuclideanSpace.single 0 1) + ∑ i : Fin n,
      fderiv ℝ f x (EuclideanSpace.single i.succ 1) * euclidVec n (EuclideanSpace.single i 1) := by
  rfl

/-- The conjugate left Cauchy--Riemann operator `(D̄ f)(x) = ∂₀ f (x) - ∑ i, eᵢ ∂_{i+1} f (x)`. -/
def conjLeftCauchyRiemann (n : ℕ)
    (f : EuclideanSpace ℝ (Fin (n + 1)) → CliffordAlgebra (realCliffordForm 0 n))
    (x : EuclideanSpace ℝ (Fin (n + 1))) : CliffordAlgebra (realCliffordForm 0 n) :=
  fderiv ℝ f x (EuclideanSpace.single 0 1) - ∑ i : Fin n,
    euclidVec n (EuclideanSpace.single i 1) * fderiv ℝ f x (EuclideanSpace.single i.succ 1)

theorem conjLeftCauchyRiemann_def (n : ℕ) (f : Eucl1 n → Cl n) (x : Eucl1 n) :
    conjLeftCauchyRiemann n f x = fderiv ℝ f x (EuclideanSpace.single 0 1) - ∑ i : Fin n,
      euclidVec n (EuclideanSpace.single i 1) * fderiv ℝ f x (EuclideanSpace.single i.succ 1) := by
  rfl

/-- The conjugate right Cauchy--Riemann operator `(f D̄)(x) = ∂₀ f (x) - ∑ i, ∂_{i+1} f (x) eᵢ`. -/
def conjRightCauchyRiemann (n : ℕ)
    (f : EuclideanSpace ℝ (Fin (n + 1)) → CliffordAlgebra (realCliffordForm 0 n))
    (x : EuclideanSpace ℝ (Fin (n + 1))) : CliffordAlgebra (realCliffordForm 0 n) :=
  fderiv ℝ f x (EuclideanSpace.single 0 1) - ∑ i : Fin n,
    fderiv ℝ f x (EuclideanSpace.single i.succ 1) * euclidVec n (EuclideanSpace.single i 1)

theorem conjRightCauchyRiemann_def (n : ℕ) (f : Eucl1 n → Cl n) (x : Eucl1 n) :
    conjRightCauchyRiemann n f x = fderiv ℝ f x (EuclideanSpace.single 0 1) - ∑ i : Fin n,
      fderiv ℝ f x (EuclideanSpace.single i.succ 1) * euclidVec n (EuclideanSpace.single i 1) := by
  rfl

/-- `f : ℝⁿ⁺¹ → ℝₙ` is right monogenic on `s` if it is `C¹` on `s` and `f ∂̄ = 0` on `s`. -/
def IsRightMonogenicOn (n : ℕ)
    (f : EuclideanSpace ℝ (Fin (n + 1)) → CliffordAlgebra (realCliffordForm 0 n))
    (s : Set (EuclideanSpace ℝ (Fin (n + 1)))) : Prop :=
  ContDiffOn ℝ 1 f s ∧ ∀ x ∈ s, rightCauchyRiemann n f x = 0

theorem isRightMonogenicOn_def (n : ℕ) (f : Eucl1 n → Cl n) (s : Set (Eucl1 n)) :
    IsRightMonogenicOn n f s ↔ ContDiffOn ℝ 1 f s ∧ ∀ x ∈ s, rightCauchyRiemann n f x = 0 :=
  Iff.rfl

@[grind =] theorem isRightMonogenicOn_iff (n : ℕ) (f : Eucl1 n → Cl n) (s : Set (Eucl1 n)) :
    IsRightMonogenicOn n f s ↔ ContDiffOn ℝ 1 f s ∧ ∀ x ∈ s, rightCauchyRiemann n f x = 0 :=
  Iff.rfl

/-- `f : ℝⁿ⁺¹ → ℝₙ` is two-sided monogenic on `s` if it is left and right monogenic on `s`. -/
def IsMonogenicOn (n : ℕ)
    (f : EuclideanSpace ℝ (Fin (n + 1)) → CliffordAlgebra (realCliffordForm 0 n))
    (s : Set (EuclideanSpace ℝ (Fin (n + 1)))) : Prop :=
  IsLeftMonogenicOn n f s ∧ IsRightMonogenicOn n f s

theorem isMonogenicOn_def (n : ℕ) (f : Eucl1 n → Cl n) (s : Set (Eucl1 n)) :
    IsMonogenicOn n f s ↔ IsLeftMonogenicOn n f s ∧ IsRightMonogenicOn n f s := Iff.rfl

@[simp, grind =] theorem isMonogenicOn_iff (n : ℕ) (f : Eucl1 n → Cl n) (s : Set (Eucl1 n)) :
    IsMonogenicOn n f s ↔ IsLeftMonogenicOn n f s ∧ IsRightMonogenicOn n f s := Iff.rfl

end CauchyRiemannOperators

/-! ### Differential calculus of Cauchy--Riemann operators -/

section CauchyRiemannCalculus

variable {n : ℕ} {f g : Eucl1 n → Cl n} {x : Eucl1 n} {s : Set (Eucl1 n)}

private def starCLE (n : ℕ) : Cl n ≃L[ℝ] Cl n :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := star, invFun := star, map_add' := star_add, map_smul' := star_smul,
      left_inv := star_star, right_inv := star_star }

private theorem fderiv_star_comp (f : Eucl1 n → Cl n) (x v : Eucl1 n) :
    fderiv ℝ (fun y ↦ star (f y)) x v = star (fderiv ℝ f x v) := by
  change fderiv ℝ ((starCLE n) ∘ f) x v = (starCLE n) (fderiv ℝ f x v)
  rw [(starCLE n).comp_fderiv]; rfl

/-- Clifford conjugation intertwines `leftCauchyRiemann` and `conjRightCauchyRiemann`. -/
theorem star_leftCauchyRiemann (f : Eucl1 n → Cl n) (x : Eucl1 n) :
    star (leftCauchyRiemann n f x) = conjRightCauchyRiemann n (fun y ↦ star (f y)) x := by
  rw [leftCauchyRiemann_def, conjRightCauchyRiemann_def, star_add, star_sum, fderiv_star_comp,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by
    rw [star_mul, euclidVec_single, star_ι, ← euclidVec_single, fderiv_star_comp, mul_neg])

/-- Clifford conjugation intertwines `conjLeftCauchyRiemann` and `rightCauchyRiemann`. -/
theorem star_conjLeftCauchyRiemann (f : Eucl1 n → Cl n) (x : Eucl1 n) :
    star (conjLeftCauchyRiemann n f x) = rightCauchyRiemann n (fun y ↦ star (f y)) x := by
  rw [conjLeftCauchyRiemann_def, rightCauchyRiemann_def, star_sub, star_sum, fderiv_star_comp,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by
    rw [star_mul, euclidVec_single, star_ι, ← euclidVec_single, fderiv_star_comp, mul_neg, neg_neg])

theorem star_rightCauchyRiemann (f : Eucl1 n → Cl n) (x : Eucl1 n) :
    star (rightCauchyRiemann n f x) = conjLeftCauchyRiemann n (fun y ↦ star (f y)) x := by
  simpa only [star_star] using
    (congrArg star (star_conjLeftCauchyRiemann (n := n) (fun y ↦ star (f y)) x)).symm

theorem star_conjRightCauchyRiemann (f : Eucl1 n → Cl n) (x : Eucl1 n) :
    star (conjRightCauchyRiemann n f x) = leftCauchyRiemann n (fun y ↦ star (f y)) x := by
  simpa only [star_star] using
    (congrArg star (star_leftCauchyRiemann (n := n) (fun y ↦ star (f y)) x)).symm

@[simp] theorem rightCauchyRiemann_const (c : Cl n) (x : Eucl1 n) :
    rightCauchyRiemann n (fun _ ↦ c) x = 0 := by simp [rightCauchyRiemann_def]

@[simp] theorem conjLeftCauchyRiemann_const (c : Cl n) (x : Eucl1 n) :
    conjLeftCauchyRiemann n (fun _ ↦ c) x = 0 := by simp [conjLeftCauchyRiemann_def]

@[simp] theorem conjRightCauchyRiemann_const (c : Cl n) (x : Eucl1 n) :
    conjRightCauchyRiemann n (fun _ ↦ c) x = 0 := by simp [conjRightCauchyRiemann_def]

@[simp, grind =] theorem leftCauchyRiemann_zero (x : Eucl1 n) :
    leftCauchyRiemann n (0 : Eucl1 n → Cl n) x = 0 := leftCauchyRiemann_const 0 x

@[simp, grind =] theorem rightCauchyRiemann_zero (x : Eucl1 n) :
    rightCauchyRiemann n (0 : Eucl1 n → Cl n) x = 0 := rightCauchyRiemann_const 0 x

@[simp, grind =] theorem conjLeftCauchyRiemann_zero (x : Eucl1 n) :
    conjLeftCauchyRiemann n (0 : Eucl1 n → Cl n) x = 0 := conjLeftCauchyRiemann_const 0 x

@[simp, grind =] theorem conjRightCauchyRiemann_zero (x : Eucl1 n) :
    conjRightCauchyRiemann n (0 : Eucl1 n → Cl n) x = 0 := conjRightCauchyRiemann_const 0 x

theorem leftCauchyRiemann_add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    leftCauchyRiemann n (fun y ↦ f y + g y) x =
      leftCauchyRiemann n f x + leftCauchyRiemann n g x := by
  simp only [leftCauchyRiemann_def, fderiv_fun_add hf hg, FunLike.coe_add, Pi.add_apply,
    mul_add, Finset.sum_add_distrib]; abel

theorem conjLeftCauchyRiemann_add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    conjLeftCauchyRiemann n (fun y ↦ f y + g y) x =
      conjLeftCauchyRiemann n f x + conjLeftCauchyRiemann n g x := by
  simp only [conjLeftCauchyRiemann_def, fderiv_fun_add hf hg, FunLike.coe_add, Pi.add_apply,
    mul_add, Finset.sum_add_distrib]; abel

theorem rightCauchyRiemann_add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    rightCauchyRiemann n (fun y ↦ f y + g y) x =
      rightCauchyRiemann n f x + rightCauchyRiemann n g x :=
  star_injective (by
    simp only [star_rightCauchyRiemann, star_add]
    exact conjLeftCauchyRiemann_add ((starCLE n).differentiableAt.comp x hf)
      ((starCLE n).differentiableAt.comp x hg))

theorem conjRightCauchyRiemann_add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    conjRightCauchyRiemann n (fun y ↦ f y + g y) x =
      conjRightCauchyRiemann n f x + conjRightCauchyRiemann n g x :=
  star_injective (by
    simp only [star_conjRightCauchyRiemann, star_add]
    exact leftCauchyRiemann_add ((starCLE n).differentiableAt.comp x hf)
      ((starCLE n).differentiableAt.comp x hg))

@[simp] theorem leftCauchyRiemann_neg (f : Eucl1 n → Cl n) (x : Eucl1 n) :
    leftCauchyRiemann n (fun y ↦ -f y) x = -leftCauchyRiemann n f x := by
  simp only [leftCauchyRiemann_def, fderiv_fun_neg, FunLike.coe_neg, Pi.neg_apply, mul_neg,
    Finset.sum_neg_distrib, neg_add_rev]; abel

@[simp] theorem conjLeftCauchyRiemann_neg (f : Eucl1 n → Cl n) (x : Eucl1 n) :
    conjLeftCauchyRiemann n (fun y ↦ -f y) x = -conjLeftCauchyRiemann n f x := by
  simp only [conjLeftCauchyRiemann_def, fderiv_fun_neg, FunLike.coe_neg, Pi.neg_apply, mul_neg,
    Finset.sum_neg_distrib]; abel

@[simp] theorem rightCauchyRiemann_neg (f : Eucl1 n → Cl n) (x : Eucl1 n) :
    rightCauchyRiemann n (fun y ↦ -f y) x = -rightCauchyRiemann n f x :=
  star_injective (by simp only [star_rightCauchyRiemann, star_neg, conjLeftCauchyRiemann_neg])

@[simp] theorem conjRightCauchyRiemann_neg (f : Eucl1 n → Cl n) (x : Eucl1 n) :
    conjRightCauchyRiemann n (fun y ↦ -f y) x = -conjRightCauchyRiemann n f x :=
  star_injective (by simp only [star_conjRightCauchyRiemann, star_neg, leftCauchyRiemann_neg])

theorem leftCauchyRiemann_sub (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    leftCauchyRiemann n (fun y ↦ f y - g y) x =
      leftCauchyRiemann n f x - leftCauchyRiemann n g x := by
  simp_rw [sub_eq_add_neg]; rw [leftCauchyRiemann_add hf hg.fun_neg, leftCauchyRiemann_neg]

theorem conjLeftCauchyRiemann_sub (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    conjLeftCauchyRiemann n (fun y ↦ f y - g y) x =
      conjLeftCauchyRiemann n f x - conjLeftCauchyRiemann n g x := by
  simp_rw [sub_eq_add_neg]; rw [conjLeftCauchyRiemann_add hf hg.fun_neg, conjLeftCauchyRiemann_neg]

theorem rightCauchyRiemann_sub (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    rightCauchyRiemann n (fun y ↦ f y - g y) x =
      rightCauchyRiemann n f x - rightCauchyRiemann n g x := by
  simp_rw [sub_eq_add_neg]; rw [rightCauchyRiemann_add hf hg.fun_neg, rightCauchyRiemann_neg]

theorem conjRightCauchyRiemann_sub (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    conjRightCauchyRiemann n (fun y ↦ f y - g y) x =
      conjRightCauchyRiemann n f x - conjRightCauchyRiemann n g x := by
  simp_rw [sub_eq_add_neg]
  rw [conjRightCauchyRiemann_add hf hg.fun_neg, conjRightCauchyRiemann_neg]

theorem leftCauchyRiemann_smul (c : ℝ) (hf : DifferentiableAt ℝ f x) :
    leftCauchyRiemann n (fun y ↦ c • f y) x = c • leftCauchyRiemann n f x := by
  simp only [leftCauchyRiemann_def, fderiv_fun_const_smul hf c, FunLike.coe_smul, Pi.smul_apply,
    mul_smul_comm, Finset.smul_sum, smul_add]

theorem conjLeftCauchyRiemann_smul (c : ℝ) (hf : DifferentiableAt ℝ f x) :
    conjLeftCauchyRiemann n (fun y ↦ c • f y) x = c • conjLeftCauchyRiemann n f x := by
  simp only [conjLeftCauchyRiemann_def, fderiv_fun_const_smul hf c, FunLike.coe_smul, Pi.smul_apply,
    mul_smul_comm, Finset.smul_sum, smul_sub]

theorem rightCauchyRiemann_smul (c : ℝ) (hf : DifferentiableAt ℝ f x) :
    rightCauchyRiemann n (fun y ↦ c • f y) x = c • rightCauchyRiemann n f x :=
  star_injective (by
    simp only [star_rightCauchyRiemann, _root_.CliffordAlgebra.star_smul]
    exact conjLeftCauchyRiemann_smul c ((starCLE n).differentiableAt.comp x hf))

theorem conjRightCauchyRiemann_smul (c : ℝ) (hf : DifferentiableAt ℝ f x) :
    conjRightCauchyRiemann n (fun y ↦ c • f y) x = c • conjRightCauchyRiemann n f x :=
  star_injective (by
    simp only [star_conjRightCauchyRiemann, _root_.CliffordAlgebra.star_smul]
    exact leftCauchyRiemann_smul c ((starCLE n).differentiableAt.comp x hf))

private theorem fderiv_mul_const (c : Cl n) (hf : DifferentiableAt ℝ f x) (v : Eucl1 n) :
    fderiv ℝ (fun y ↦ f y * c) x v = fderiv ℝ f x v * c := by
  let R := (ContinuousLinearMap.mul ℝ (Cl n)).flip c
  change fderiv ℝ (R ∘ f) x v = R (fderiv ℝ f x v)
  rw [(R.hasFDerivAt.comp x hf.hasFDerivAt).fderiv]; rfl

/-- Right Clifford-constant homogeneity: `D(f · c) = (D f) · c`. -/
theorem leftCauchyRiemann_mul_const (c : Cl n) (hf : DifferentiableAt ℝ f x) :
    leftCauchyRiemann n (fun y ↦ f y * c) x = leftCauchyRiemann n f x * c := by
  simp only [leftCauchyRiemann_def, fderiv_mul_const c hf, add_mul, Finset.sum_mul, mul_assoc]

/-- Right Clifford-constant homogeneity: `D̄(f · c) = (D̄ f) · c`. -/
theorem conjLeftCauchyRiemann_mul_const (c : Cl n) (hf : DifferentiableAt ℝ f x) :
    conjLeftCauchyRiemann n (fun y ↦ f y * c) x = conjLeftCauchyRiemann n f x * c := by
  simp only [conjLeftCauchyRiemann_def, fderiv_mul_const c hf, sub_mul, Finset.sum_mul, mul_assoc]

/-- Left Clifford-constant homogeneity: `((c · f) ∂̄) = c · (f ∂̄)`. -/
theorem rightCauchyRiemann_const_mul (c : Cl n) (hf : DifferentiableAt ℝ f x) :
    rightCauchyRiemann n (fun y ↦ c * f y) x = c * rightCauchyRiemann n f x :=
  star_injective (by
    simp only [star_rightCauchyRiemann, star_mul]
    exact conjLeftCauchyRiemann_mul_const (star c) ((starCLE n).differentiableAt.comp x hf))

/-- Left Clifford-constant homogeneity: `((c · f) D̄) = c · (f D̄)`. -/
theorem conjRightCauchyRiemann_const_mul (c : Cl n) (hf : DifferentiableAt ℝ f x) :
    conjRightCauchyRiemann n (fun y ↦ c * f y) x = c * conjRightCauchyRiemann n f x :=
  star_injective (by
    simp only [star_conjRightCauchyRiemann, star_mul]
    exact leftCauchyRiemann_mul_const (star c) ((starCLE n).differentiableAt.comp x hf))

/-- On centrally embedded scalar functions, `leftCauchyRiemann` is the paravector gradient. -/
theorem leftCauchyRiemann_algebraMap_eq_paravector {φ : Eucl1 n → ℝ}
    (hφ : DifferentiableAt ℝ φ x) :
    leftCauchyRiemann n (fun y ↦ algebraMap ℝ (Cl n) (φ y)) x =
      paravector n ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
        fun j ↦ fderiv ℝ φ x (EuclideanSpace.single j 1)) := by
  let algL := (Algebra.linearMap ℝ (Cl n)).toContinuousLinearMap
  have hfd := (algL.hasFDerivAt.comp x hφ.hasFDerivAt).fderiv
  change leftCauchyRiemann n (algL ∘ φ) x = _
  rw [leftCauchyRiemann_def, hfd, paravector_def]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by
    change euclidVec n (EuclideanSpace.single i 1) *
        algebraMap ℝ (Cl n) (fderiv ℝ φ x (EuclideanSpace.single i.succ 1)) = _
    rw [← Algebra.commutes, ← Algebra.smul_def]; rfl)

/-- On centrally embedded scalar functions, `conjLeftCauchyRiemann` is `star` of
`leftCauchyRiemann`. -/
theorem conjLeftCauchyRiemann_algebraMap_eq_star {φ : Eucl1 n → ℝ}
    (hφ : DifferentiableAt ℝ φ x) :
    conjLeftCauchyRiemann n (fun y ↦ algebraMap ℝ (Cl n) (φ y)) x =
      star (leftCauchyRiemann n (fun y ↦ algebraMap ℝ (Cl n) (φ y)) x) := by
  rw [leftCauchyRiemann_algebraMap_eq_paravector hφ, star_paravector]
  let algL := (Algebra.linearMap ℝ (Cl n)).toContinuousLinearMap
  have hfd := (algL.hasFDerivAt.comp x hφ.hasFDerivAt).fderiv
  change conjLeftCauchyRiemann n (algL ∘ φ) x = _
  rw [conjLeftCauchyRiemann_def, hfd]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by
    change euclidVec n (EuclideanSpace.single i 1) *
        algebraMap ℝ (Cl n) (fderiv ℝ φ x (EuclideanSpace.single i.succ 1)) = _
    rw [← Algebra.commutes, ← Algebra.smul_def]; rfl)

private theorem smul_partial_decomp (a b : ℝ) (u v : Cl n) (i : Fin n) :
    euclidVec n (EuclideanSpace.single i 1) * (a • u + b • v) =
      (euclidVec n (EuclideanSpace.single i 1) * algebraMap ℝ (Cl n) b) * v +
        a • (euclidVec n (EuclideanSpace.single i 1) * u) := by
  rw [mul_add, mul_smul_comm, mul_smul_comm, ← Algebra.commutes, ← Algebra.smul_def,
    smul_mul_assoc]; exact add_comm _ _

/-- Scalar-function product rule: `D(φ • f) = D(algebraMap ∘ φ) * f + φ • D f`. -/
theorem leftCauchyRiemann_smul_fun {φ : Eucl1 n → ℝ} (hφ : DifferentiableAt ℝ φ x)
    (hf : DifferentiableAt ℝ f x) :
    leftCauchyRiemann n (fun y ↦ φ y • f y) x =
      leftCauchyRiemann n (fun y ↦ algebraMap ℝ (Cl n) (φ y)) x * f x +
        φ x • leftCauchyRiemann n f x := by
  let algL := (Algebra.linearMap ℝ (Cl n)).toContinuousLinearMap
  have hfd := (hφ.hasFDerivAt.smul hf.hasFDerivAt).fderiv
  have hfd_alg := (algL.hasFDerivAt.comp x hφ.hasFDerivAt).fderiv
  change leftCauchyRiemann n (φ • f) x =
    leftCauchyRiemann n (algL ∘ φ) x * f x + φ x • leftCauchyRiemann n f x
  rw [leftCauchyRiemann_def, leftCauchyRiemann_def, leftCauchyRiemann_def, hfd, hfd_alg,
    add_mul, Finset.sum_mul, smul_add, Finset.smul_sum]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, algL,
    LinearMap.coe_toContinuousLinearMap', Algebra.linearMap_apply]
  rw [Algebra.smul_def (fderiv ℝ φ x _),
    Finset.sum_congr rfl fun i _ ↦ smul_partial_decomp _ _ _ _ i, Finset.sum_add_distrib]; abel

/-- Scalar-function product rule: `D̄(φ • f) = D̄(algebraMap ∘ φ) * f + φ • D̄ f`. -/
theorem conjLeftCauchyRiemann_smul_fun {φ : Eucl1 n → ℝ} (hφ : DifferentiableAt ℝ φ x)
    (hf : DifferentiableAt ℝ f x) :
    conjLeftCauchyRiemann n (fun y ↦ φ y • f y) x =
      conjLeftCauchyRiemann n (fun y ↦ algebraMap ℝ (Cl n) (φ y)) x * f x +
        φ x • conjLeftCauchyRiemann n f x := by
  let algL := (Algebra.linearMap ℝ (Cl n)).toContinuousLinearMap
  have hfd := (hφ.hasFDerivAt.smul hf.hasFDerivAt).fderiv
  have hfd_alg := (algL.hasFDerivAt.comp x hφ.hasFDerivAt).fderiv
  change conjLeftCauchyRiemann n (φ • f) x =
    conjLeftCauchyRiemann n (algL ∘ φ) x * f x + φ x • conjLeftCauchyRiemann n f x
  rw [conjLeftCauchyRiemann_def, conjLeftCauchyRiemann_def, conjLeftCauchyRiemann_def, hfd,
    hfd_alg, sub_mul, Finset.sum_mul, smul_sub, Finset.smul_sum]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, algL,
    LinearMap.coe_toContinuousLinearMap', Algebra.linearMap_apply]
  rw [Algebra.smul_def (fderiv ℝ φ x _),
    Finset.sum_congr rfl fun i _ ↦ smul_partial_decomp _ _ _ _ i, Finset.sum_add_distrib]; abel

theorem leftCauchyRiemann_comp_add_right (f : Eucl1 n → Cl n) (a x : Eucl1 n) :
    leftCauchyRiemann n (fun y ↦ f (y + a)) x = leftCauchyRiemann n f (x + a) := by
  simp only [leftCauchyRiemann_def, fderiv_comp_add_right]

theorem rightCauchyRiemann_comp_add_right (f : Eucl1 n → Cl n) (a x : Eucl1 n) :
    rightCauchyRiemann n (fun y ↦ f (y + a)) x = rightCauchyRiemann n f (x + a) := by
  simp only [rightCauchyRiemann_def, fderiv_comp_add_right]

theorem conjLeftCauchyRiemann_comp_add_right (f : Eucl1 n → Cl n) (a x : Eucl1 n) :
    conjLeftCauchyRiemann n (fun y ↦ f (y + a)) x = conjLeftCauchyRiemann n f (x + a) := by
  simp only [conjLeftCauchyRiemann_def, fderiv_comp_add_right]

theorem conjRightCauchyRiemann_comp_add_right (f : Eucl1 n → Cl n) (a x : Eucl1 n) :
    conjRightCauchyRiemann n (fun y ↦ f (y + a)) x = conjRightCauchyRiemann n f (x + a) := by
  simp only [conjRightCauchyRiemann_def, fderiv_comp_add_right]

theorem leftCauchyRiemann_comp_smul (r : ℝ) (f : Eucl1 n → Cl n) (x : Eucl1 n) :
    leftCauchyRiemann n (fun y ↦ f (r • y)) x = r • leftCauchyRiemann n f (r • x) := by
  simp only [leftCauchyRiemann_def, fderiv_comp_smul, FunLike.coe_smul, Pi.smul_apply,
    mul_smul_comm, Finset.smul_sum, smul_add]

theorem conjLeftCauchyRiemann_comp_smul (r : ℝ) (f : Eucl1 n → Cl n) (x : Eucl1 n) :
    conjLeftCauchyRiemann n (fun y ↦ f (r • y)) x = r • conjLeftCauchyRiemann n f (r • x) := by
  simp only [conjLeftCauchyRiemann_def, fderiv_comp_smul, FunLike.coe_smul, Pi.smul_apply,
    mul_smul_comm, Finset.smul_sum, smul_sub]

theorem rightCauchyRiemann_comp_smul (r : ℝ) (f : Eucl1 n → Cl n) (x : Eucl1 n) :
    rightCauchyRiemann n (fun y ↦ f (r • y)) x = r • rightCauchyRiemann n f (r • x) :=
  star_injective (by
    rw [star_rightCauchyRiemann, _root_.CliffordAlgebra.star_smul, star_rightCauchyRiemann]
    exact conjLeftCauchyRiemann_comp_smul r (fun y ↦ star (f y)) x)

theorem conjRightCauchyRiemann_comp_smul (r : ℝ) (f : Eucl1 n → Cl n) (x : Eucl1 n) :
    conjRightCauchyRiemann n (fun y ↦ f (r • y)) x = r • conjRightCauchyRiemann n f (r • x) :=
  star_injective (by
    rw [star_conjRightCauchyRiemann, _root_.CliffordAlgebra.star_smul, star_conjRightCauchyRiemann]
    exact leftCauchyRiemann_comp_smul r (fun y ↦ star (f y)) x)

theorem leftCauchyRiemann_congr_of_eventuallyEq (hfg : f =ᶠ[𝓝 x] g) :
    leftCauchyRiemann n f x = leftCauchyRiemann n g x := by
  simp only [leftCauchyRiemann_def, hfg.fderiv_eq]

theorem rightCauchyRiemann_congr_of_eventuallyEq (hfg : f =ᶠ[𝓝 x] g) :
    rightCauchyRiemann n f x = rightCauchyRiemann n g x := by
  simp only [rightCauchyRiemann_def, hfg.fderiv_eq]

theorem conjLeftCauchyRiemann_congr_of_eventuallyEq (hfg : f =ᶠ[𝓝 x] g) :
    conjLeftCauchyRiemann n f x = conjLeftCauchyRiemann n g x := by
  simp only [conjLeftCauchyRiemann_def, hfg.fderiv_eq]

theorem conjRightCauchyRiemann_congr_of_eventuallyEq (hfg : f =ᶠ[𝓝 x] g) :
    conjRightCauchyRiemann n f x = conjRightCauchyRiemann n g x := by
  simp only [conjRightCauchyRiemann_def, hfg.fderiv_eq]

theorem leftCauchyRiemann_eqOn_of_isOpen (hs : IsOpen s) (hfg : EqOn f g s) :
    EqOn (leftCauchyRiemann n f) (leftCauchyRiemann n g) s := fun _ hx ↦
  leftCauchyRiemann_congr_of_eventuallyEq (eventually_of_mem (hs.mem_nhds hx) hfg)

theorem rightCauchyRiemann_eqOn_of_isOpen (hs : IsOpen s) (hfg : EqOn f g s) :
    EqOn (rightCauchyRiemann n f) (rightCauchyRiemann n g) s := fun _ hx ↦
  rightCauchyRiemann_congr_of_eventuallyEq (eventually_of_mem (hs.mem_nhds hx) hfg)

theorem conjLeftCauchyRiemann_eqOn_of_isOpen (hs : IsOpen s) (hfg : EqOn f g s) :
    EqOn (conjLeftCauchyRiemann n f) (conjLeftCauchyRiemann n g) s := fun _ hx ↦
  conjLeftCauchyRiemann_congr_of_eventuallyEq (eventually_of_mem (hs.mem_nhds hx) hfg)

theorem conjRightCauchyRiemann_eqOn_of_isOpen (hs : IsOpen s) (hfg : EqOn f g s) :
    EqOn (conjRightCauchyRiemann n f) (conjRightCauchyRiemann n g) s := fun _ hx ↦
  conjRightCauchyRiemann_congr_of_eventuallyEq (eventually_of_mem (hs.mem_nhds hx) hfg)

private theorem contDiffOn_partial_single {k : WithTop ℕ∞} (hs : IsOpen s)
    (hf : ContDiffOn ℝ (k + 1) f s) (j : Fin (n + 1)) :
    ContDiffOn ℝ k (fun x ↦ fderiv ℝ f x (EuclideanSpace.single j 1)) s :=
  (hf.fderiv_of_isOpen hs le_rfl).clm_apply contDiffOn_const

/-- If `f` is `C^{k+1}` on open `s`, then `leftCauchyRiemann n f` is `C^k` on `s`. -/
theorem contDiffOn_leftCauchyRiemann {k : WithTop ℕ∞} (hs : IsOpen s)
    (hf : ContDiffOn ℝ (k + 1) f s) : ContDiffOn ℝ k (leftCauchyRiemann n f) s := by
  rw [show leftCauchyRiemann n f = fun x ↦ fderiv ℝ f x (EuclideanSpace.single 0 1) +
    ∑ i : Fin n, euclidVec n (EuclideanSpace.single i 1) *
      fderiv ℝ f x (EuclideanSpace.single i.succ 1) from funext (leftCauchyRiemann_def n f)]
  exact (contDiffOn_partial_single hs hf 0).add
    (ContDiffOn.sum fun i _ ↦ contDiffOn_const.mul (contDiffOn_partial_single hs hf i.succ))

/-- If `f` is `C^{k+1}` on open `s`, then `conjLeftCauchyRiemann n f` is `C^k` on `s`. -/
theorem contDiffOn_conjLeftCauchyRiemann {k : WithTop ℕ∞} (hs : IsOpen s)
    (hf : ContDiffOn ℝ (k + 1) f s) : ContDiffOn ℝ k (conjLeftCauchyRiemann n f) s :=
  (contDiffOn_partial_single hs hf 0).sub
    (ContDiffOn.sum fun i _ ↦ contDiffOn_const.mul (contDiffOn_partial_single hs hf i.succ))

/-- If `f` is `C^{k+1}` on open `s`, then `rightCauchyRiemann n f` is `C^k` on `s`. -/
theorem contDiffOn_rightCauchyRiemann {k : WithTop ℕ∞} (hs : IsOpen s)
    (hf : ContDiffOn ℝ (k + 1) f s) : ContDiffOn ℝ k (rightCauchyRiemann n f) s :=
  (contDiffOn_partial_single hs hf 0).add
    (ContDiffOn.sum fun i _ ↦ (contDiffOn_partial_single hs hf i.succ).mul contDiffOn_const)

/-- If `f` is `C^{k+1}` on open `s`, then `conjRightCauchyRiemann n f` is `C^k` on `s`. -/
theorem contDiffOn_conjRightCauchyRiemann {k : WithTop ℕ∞} (hs : IsOpen s)
    (hf : ContDiffOn ℝ (k + 1) f s) : ContDiffOn ℝ k (conjRightCauchyRiemann n f) s :=
  (contDiffOn_partial_single hs hf 0).sub
    (ContDiffOn.sum fun i _ ↦ (contDiffOn_partial_single hs hf i.succ).mul contDiffOn_const)

end CauchyRiemannCalculus

/-! ### Factorization of the Laplacian and Weyl regularity of monogenic functions -/

section LaplacianAndHarmonicity

variable {n : ℕ} {f : Eucl1 n → Cl n} {x : Eucl1 n} {s : Set (Eucl1 n)}

private theorem clifford_anticomm_double_sum_left {n : ℕ} (a : Fin n → Fin n → Cl n)
    (hsymm : ∀ i j : Fin n, a i j = a j i) :
    (∑ i : Fin n, ∑ j : Fin n, euclidVec n (EuclideanSpace.single i 1) *
        (euclidVec n (EuclideanSpace.single j 1) * a i j)) = -(∑ i : Fin n, a i i) := by
  let S : Fin n → Fin n → Cl n := fun i j ↦
    euclidVec n (EuclideanSpace.single i 1) * (euclidVec n (EuclideanSpace.single j 1) * a i j)
  have hS : ∀ i j, S i j + S j i = if i = j then (-2 : ℝ) • a i i else 0 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp only [S, ↓reduceIte, ← mul_assoc, euclidVec_single_mul_self, neg_one_mul,
        ← neg_add, ← two_smul ℝ (a i i), neg_smul]
    · simp only [S, hij, ↓reduceIte, ← mul_assoc, hsymm j i, ← add_mul,
        euclidVec_single_mul_swap (Ne.symm hij), add_neg_cancel, zero_mul]
  have htwo : (2 : ℝ) • (∑ i : Fin n, ∑ j : Fin n, S i j) = (-2 : ℝ) • (∑ i : Fin n, a i i) := by
    rw [two_smul]; conv_lhs => rhs; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    calc ∑ i : Fin n, (∑ j : Fin n, S i j + ∑ j : Fin n, S j i)
        = ∑ i : Fin n, ∑ j : Fin n, (S i j + S j i) :=
          Finset.sum_congr rfl fun i _ ↦ (Finset.sum_add_distrib).symm
      _ = ∑ i : Fin n, (-2 : ℝ) • a i i := Finset.sum_congr rfl fun i _ ↦ by simp_rw [hS i]; simp
      _ = (-2 : ℝ) • ∑ i : Fin n, a i i := (Finset.smul_sum).symm
  simpa [S, smul_smul, neg_one_smul] using congrArg ((2 : ℝ)⁻¹ • ·) htwo

private theorem hasFDerivAt_partial_single (hf : ContDiffAt ℝ 2 f x) (j : Fin (n + 1)) :
    HasFDerivAt (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1))
      ((ContinuousLinearMap.apply ℝ (Cl n) (EuclideanSpace.single j 1)).comp
        (fderiv ℝ (fderiv ℝ f) x)) x :=
  (((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hasFDerivAt_const (EuclideanSpace.single j 1) x)).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp)

private theorem partial_second_symm (hf : ContDiffAt ℝ 2 f x) (j k : Fin (n + 1)) :
    fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) x (EuclideanSpace.single k 1) =
      fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single k 1)) x
        (EuclideanSpace.single j 1) := by
  rw [(hasFDerivAt_partial_single hf j).fderiv, (hasFDerivAt_partial_single hf k).fderiv]
  simpa [ContinuousLinearMap.comp_apply] using
    (hf.isSymmSndFDerivAt (by simp)) (EuclideanSpace.single k 1) (EuclideanSpace.single j 1)

private theorem hasFDerivAt_spatial_sum (hf : ContDiffAt ℝ 2 f x) :
    HasFDerivAt (fun y ↦ ∑ j : Fin n, euclidVec n (EuclideanSpace.single j 1) *
        fderiv ℝ f y (EuclideanSpace.single j.succ 1))
      (∑ j : Fin n, (ContinuousLinearMap.mul ℝ (Cl n)
        (euclidVec n (EuclideanSpace.single j 1))).comp
        (fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j.succ 1)) x)) x :=
  HasFDerivAt.fun_sum fun j _ ↦
    (ContinuousLinearMap.mul ℝ (Cl n) (euclidVec n (EuclideanSpace.single j 1))).hasFDerivAt.comp x
      (hasFDerivAt_partial_single hf j.succ).differentiableAt.hasFDerivAt

private theorem cr_laplacian_core (hf : ContDiffAt ℝ 2 f x) :
    let d := fun j k : Fin (n + 1) ↦
      fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) x (EuclideanSpace.single k 1)
    (d 0 0 + ∑ j : Fin n, euclidVec n (EuclideanSpace.single j 1) * d j.succ 0) -
      ∑ i : Fin n, euclidVec n (EuclideanSpace.single i 1) *
        (d 0 i.succ + ∑ j : Fin n, euclidVec n (EuclideanSpace.single j 1) * d j.succ i.succ) =
      ∑ j : Fin (n + 1), d j j ∧
    (d 0 0 - ∑ j : Fin n, euclidVec n (EuclideanSpace.single j 1) * d j.succ 0) +
      ∑ i : Fin n, euclidVec n (EuclideanSpace.single i 1) *
        (d 0 i.succ - ∑ j : Fin n, euclidVec n (EuclideanSpace.single j 1) * d j.succ i.succ) =
      ∑ j : Fin (n + 1), d j j := by
  intro d
  have hcross : ∑ i : Fin n, euclidVec n (EuclideanSpace.single i 1) * d i.succ 0 =
      ∑ i : Fin n, euclidVec n (EuclideanSpace.single i 1) * d 0 i.succ :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [show d i.succ 0 = d 0 i.succ from partial_second_symm hf _ _]
  have hdiag := clifford_anticomm_double_sum_left (fun i j : Fin n ↦ d j.succ i.succ)
    (fun i j ↦ partial_second_symm hf j.succ i.succ)
  refine ⟨?_, ?_⟩ <;>
    · simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [hcross, hdiag, Fin.sum_univ_succ]; abel

/-- Factorization `(D̄ (D f))(x) = ∑ j, ∂ⱼ(∂ⱼ f)(x)` for `C²` functions `f`. -/
theorem conjLeftCauchyRiemann_leftCauchyRiemann_eq_laplacian (hf : ContDiffAt ℝ 2 f x) :
    conjLeftCauchyRiemann n (leftCauchyRiemann n f) x =
      ∑ j : Fin (n + 1), fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single j 1) := by
  have hfd : fderiv ℝ (leftCauchyRiemann n f) x =
      fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single 0 1)) x +
        ∑ j : Fin n, (ContinuousLinearMap.mul ℝ (Cl n)
          (euclidVec n (EuclideanSpace.single j 1))).comp
          (fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j.succ 1)) x) := by
    rw [show leftCauchyRiemann n f = fun y ↦ fderiv ℝ f y (EuclideanSpace.single 0 1) +
      ∑ j : Fin n, euclidVec n (EuclideanSpace.single j 1) *
        fderiv ℝ f y (EuclideanSpace.single j.succ 1) from funext (leftCauchyRiemann_def n f)]
    exact ((hasFDerivAt_partial_single hf 0).differentiableAt.hasFDerivAt.add
      (hasFDerivAt_spatial_sum hf)).fderiv
  rw [conjLeftCauchyRiemann_def, hfd]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply']
  exact (cr_laplacian_core hf).1

/-- Factorization `(D (D̄ f))(x) = ∑ j, ∂ⱼ(∂ⱼ f)(x)` for `C²` functions `f`. -/
theorem leftCauchyRiemann_conjLeftCauchyRiemann_eq_laplacian (hf : ContDiffAt ℝ 2 f x) :
    leftCauchyRiemann n (conjLeftCauchyRiemann n f) x =
      ∑ j : Fin (n + 1), fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single j 1) := by
  have hfd : fderiv ℝ (conjLeftCauchyRiemann n f) x =
      fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single 0 1)) x -
        ∑ j : Fin n, (ContinuousLinearMap.mul ℝ (Cl n)
          (euclidVec n (EuclideanSpace.single j 1))).comp
          (fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j.succ 1)) x) :=
    ((hasFDerivAt_partial_single hf 0).differentiableAt.hasFDerivAt.sub
      (hasFDerivAt_spatial_sum hf)).fderiv
  rw [leftCauchyRiemann_def, hfd]
  simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply']
  exact (cr_laplacian_core hf).2

/-- `conjLeftCauchyRiemann n (leftCauchyRiemann n f) x = Δ f x` for `C²` functions `f`. -/
theorem conjLeftCauchyRiemann_leftCauchyRiemann_eq_innerProductLaplacian
    (hf : ContDiffAt ℝ 2 f x) : conjLeftCauchyRiemann n (leftCauchyRiemann n f) x = Δ f x := by
  have hfd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [conjLeftCauchyRiemann_leftCauchyRiemann_eq_laplacian hf,
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin (n + 1)) ℝ) hfd]
  simp only [EuclideanSpace.basisFun_apply]

/-- `leftCauchyRiemann n (conjLeftCauchyRiemann n f) x = Δ f x` for `C²` functions `f`. -/
theorem leftCauchyRiemann_conjLeftCauchyRiemann_eq_innerProductLaplacian
    (hf : ContDiffAt ℝ 2 f x) : leftCauchyRiemann n (conjLeftCauchyRiemann n f) x = Δ f x := by
  have hfd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [leftCauchyRiemann_conjLeftCauchyRiemann_eq_laplacian hf,
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin (n + 1)) ℝ) hfd]
  simp only [EuclideanSpace.basisFun_apply]

/-- For every `L : ℝₙ →ₗ[ℝ] ℝ` and `C²` `f`, `L ((D̄ (D f))(x)) = Δ (L ∘ f) x`. -/
theorem linearMap_conjLeftCauchyRiemann_leftCauchyRiemann_eq_laplacian
    (L : Cl n →ₗ[ℝ] ℝ) (hf : ContDiffAt ℝ 2 f x) :
    L (conjLeftCauchyRiemann n (leftCauchyRiemann n f) x) = Δ (fun y ↦ L (f y)) x := by
  let Lc := L.toContinuousLinearMap
  change Lc (conjLeftCauchyRiemann n (leftCauchyRiemann n f) x) = Δ (Lc ∘ f) x
  rw [conjLeftCauchyRiemann_leftCauchyRiemann_eq_innerProductLaplacian hf,
    hf.laplacian_CLM_comp_left]; rfl

/-- For every `L : ℝₙ →ₗ[ℝ] ℝ` and `C²` `f`, `L ((D (D̄ f))(x)) = Δ (L ∘ f) x`. -/
theorem linearMap_leftCauchyRiemann_conjLeftCauchyRiemann_eq_laplacian
    (L : Cl n →ₗ[ℝ] ℝ) (hf : ContDiffAt ℝ 2 f x) :
    L (leftCauchyRiemann n (conjLeftCauchyRiemann n f) x) = Δ (fun y ↦ L (f y)) x := by
  let Lc := L.toContinuousLinearMap
  change Lc (leftCauchyRiemann n (conjLeftCauchyRiemann n f) x) = Δ (Lc ∘ f) x
  rw [leftCauchyRiemann_conjLeftCauchyRiemann_eq_innerProductLaplacian hf,
    hf.laplacian_CLM_comp_left]; rfl

/-- Every real-linear component `L ∘ f` of a `C²` left-monogenic function on open `s` is
harmonic on a neighborhood of `s`. -/
theorem IsLeftMonogenicOn.harmonicOnNhd_comp_of_contDiffOn (hs : IsOpen s)
    (hf2 : ContDiffOn ℝ 2 f s) (hm : IsLeftMonogenicOn n f s) (L : Cl n →ₗ[ℝ] ℝ) :
    HarmonicOnNhd (fun y ↦ L (f y)) s := by
  obtain ⟨_, hm0⟩ := (isLeftMonogenicOn_iff n f s).mp hm
  intro x hx
  have hfx := hf2.contDiffAt (hs.mem_nhds hx)
  refine ⟨L.toContinuousLinearMap.contDiff.contDiffAt.comp x hfx, ?_⟩
  filter_upwards [hs.mem_nhds hx, hfx.eventually (by simp)] with y hys hy2
  rw [Pi.zero_apply, ← linearMap_conjLeftCauchyRiemann_leftCauchyRiemann_eq_laplacian L hy2]
  have hev : leftCauchyRiemann n f =ᶠ[𝓝 y] 0 :=
    eventually_of_mem (hs.mem_nhds hys) fun z hz ↦ hm0 z hz
  rw [conjLeftCauchyRiemann_congr_of_eventuallyEq hev, conjLeftCauchyRiemann_zero, map_zero]

private theorem weak_partial_swap {Ω : TopologicalSpace.Opens (Eucl1 n)} {f : Eucl1 n → Cl n}
    (hw : ∀ j : Fin (n + 1), TauCeti.HasWeakLineDerivOn (volume : Measure (Eucl1 n)) Ω f
      (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) (EuclideanSpace.single j 1))
    (φ : 𝓓(Ω, ℝ)) (j k : Fin (n + 1)) :
    ∫ y : Eucl1 n, fderiv ℝ (φ : Eucl1 n → ℝ) y (EuclideanSpace.single j 1) •
        fderiv ℝ f y (EuclideanSpace.single k 1) =
      ∫ y : Eucl1 n, fderiv ℝ (φ : Eucl1 n → ℝ) y (EuclideanSpace.single k 1) •
        fderiv ℝ f y (EuclideanSpace.single j 1) := by
  have hline : ∀ v y, lineDeriv ℝ (φ : Eucl1 n → ℝ) y v = fderiv ℝ (φ : Eucl1 n → ℝ) y v :=
    fun _ y ↦ (φ.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv
  have e1 := (hw k).integral_lineDeriv_smul_eq_neg_integral_smul
    (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single j 1) φ)
  have e2 := (hw j).integral_lineDeriv_smul_eq_neg_integral_smul
    (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single k 1) φ)
  have hcomm : ∀ y, lineDeriv ℝ ((TestFunction.lineDerivCLM ℝ (EuclideanSpace.single j 1) φ :
        Eucl1 n → ℝ)) y (EuclideanSpace.single k 1) =
      lineDeriv ℝ ((TestFunction.lineDerivCLM ℝ (EuclideanSpace.single k 1) φ :
        Eucl1 n → ℝ)) y (EuclideanSpace.single j 1) := fun y ↦ by
    simpa only [TestFunction.lineDerivOp_eq_lineDerivCLM ℝ] using
      TestFunction.lineDeriv_lineDerivOp_comm φ (EuclideanSpace.single j 1)
        (EuclideanSpace.single k 1) y
  have heq := neg_inj.mp ((e1.symm.trans (integral_congr_ae (ae_of_all _ fun y ↦ by
    change _ • f y = _ • f y; rw [hcomm y]))).trans e2)
  simpa only [TestFunction.coe_lineDerivCLM φ le_top, hline] using heq

/-- **Weyl regularity for `C¹` left-monogenic functions (vector-valued form)**: a `C¹`
left-monogenic function `f` on an open set `s ⊆ ℝⁿ⁺¹` is harmonic on a neighborhood of `s`. -/
theorem IsLeftMonogenicOn.harmonicOnNhd (hs : IsOpen s) (hm : IsLeftMonogenicOn n f s) :
    HarmonicOnNhd f s := by
  obtain ⟨hm1, hm0⟩ := (isLeftMonogenicOn_iff n f s).mp hm
  let Ω : TopologicalSpace.Opens (Eucl1 n) := ⟨s, hs⟩
  have hf_loc : LocallyIntegrableOn f Ω (volume : Measure (Eucl1 n)) :=
    hm1.continuousOn.locallyIntegrableOn hs.measurableSet
  have hpart_loc : ∀ j : Fin (n + 1),
      LocallyIntegrableOn (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) Ω
        (volume : Measure (Eucl1 n)) := fun j ↦
    ((hm1.continuousOn_fderiv_of_isOpen hs le_rfl).clm_apply continuousOn_const).locallyIntegrableOn
      hs.measurableSet
  have hweak : ∀ j : Fin (n + 1),
      TauCeti.HasWeakLineDerivOn (volume : Measure (Eucl1 n)) Ω f
        (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) (EuclideanSpace.single j 1) :=
    fun j ↦ TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt hf_loc (hpart_loc j) fun y hy ↦
      ((hm1.differentiableOn one_ne_zero).differentiableAt
        (hs.mem_nhds hy)).hasFDerivAt.hasLineDerivAt _
  change HarmonicOnNhd f Ω
  rw [TauCeti.harmonicOnNhd_iff_weaklyHarmonicOn (μ := (volume : Measure (Eucl1 n)))
    hm1.continuousOn, TauCeti.weaklyHarmonicOn_iff]
  refine ⟨hf_loc, fun φ ↦ ?_⟩
  let dφ : Fin (n + 1) → Eucl1 n → ℝ :=
    fun j y ↦ fderiv ℝ (φ : Eucl1 n → ℝ) y (EuclideanSpace.single j 1)
  let df : Fin (n + 1) → Eucl1 n → Cl n := fun j y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)
  let I : Fin (n + 1) → Fin (n + 1) → Cl n := fun j k ↦ ∫ y : Eucl1 n, dφ j y • df k y
  have hline : ∀ v y, lineDeriv ℝ (φ : Eucl1 n → ℝ) y v = fderiv ℝ (φ : Eucl1 n → ℝ) y v :=
    fun _ y ↦ (φ.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv
  have hint_part : ∀ j k : Fin (n + 1), Integrable (fun y : Eucl1 n ↦ dφ j y • df k y) :=
    fun j k ↦ by
      let ψ : 𝓓(Ω, ℝ) := TestFunction.lineDerivCLM ℝ (EuclideanSpace.single j 1) φ
      have h := ψ.integrable_smul (hpart_loc k)
      simp only [ψ] at h; exact h
  have hmul_int : ∀ (c : Cl n) (j k : Fin (n + 1)),
      ∫ y : Eucl1 n, dφ j y • (c * df k y) = c * I j k := fun c j k ↦ by
    let L := ContinuousLinearMap.mul ℝ (Cl n) c
    simpa only [L, ContinuousLinearMap.mul_apply', map_smul, I] using
      L.integral_comp_comm (hint_part j k)
  have hdiag_ibp : ∀ j : Fin (n + 1),
      ∫ y : Eucl1 n, fderiv ℝ (dφ j) y (EuclideanSpace.single j 1) • f y = -I j j := fun j ↦ by
    have e := (hweak j).integral_lineDeriv_smul_eq_neg_integral_smul
      (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single j 1) φ)
    rw [TestFunction.coe_lineDerivCLM φ le_top] at e
    simp_rw [TestFunction.lineDeriv_lineDeriv_eq_fderiv_fderiv φ le_top] at e
    simp only [hline] at e; exact e
  have hvanish : ∀ j : Fin (n + 1), ∫ y : Eucl1 n, dφ j y • leftCauchyRiemann n f y = 0 :=
    fun j ↦ integral_eq_zero_of_ae (ae_of_all _ fun y ↦ by
      change dφ j y • leftCauchyRiemann n f y = 0
      by_cases hy : y ∈ (Ω : Set (Eucl1 n))
      · rw [hm0 y hy, smul_zero]
      · have h0 : dφ j y = 0 := by
          have h1 : dφ j y =
              (LineDeriv.lineDerivOp (EuclideanSpace.single (𝕜 := ℝ) j (1 : ℝ)) φ :
                Eucl1 n → ℝ) y := (TestFunction.lineDerivOp_apply_eq_fderiv φ _ y).symm
          rw [h1]
          exact image_eq_zero_of_notMem_tsupport fun ht ↦
            hy (φ.tsupport_subset (TestFunction.tsupport_lineDerivOp_subset φ _ ht))
        rw [h0, zero_smul])
  have hexp : ∀ j : Fin (n + 1),
      I j 0 + ∑ k : Fin n, euclidVec n (EuclideanSpace.single k 1) * I j k.succ = 0 := fun j ↦ by
    have h0 := hvanish j
    have hi2 : ∀ k : Fin n, Integrable (fun y : Eucl1 n ↦
        dφ j y • (euclidVec n (EuclideanSpace.single k 1) * df k.succ y)) := fun k ↦ by
      let L := ContinuousLinearMap.mul ℝ (Cl n) (euclidVec n (EuclideanSpace.single k 1))
      simpa only [L, ContinuousLinearMap.mul_apply', map_smul] using
        L.integrable_comp (hint_part j k.succ)
    simp_rw [leftCauchyRiemann_def, smul_add, Finset.smul_sum] at h0
    rw [integral_add (hint_part j 0) (integrable_finsetSum _ fun k _ ↦ hi2 k),
      integral_finsetSum _ fun k _ ↦ hi2 k] at h0
    simpa only [I, hmul_int] using h0
  have hI_symm : ∀ j k, I j k = I k j := fun j k ↦ weak_partial_swap hweak φ j k
  have hsum_zero : I 0 0 + ∑ i : Fin n, I i.succ i.succ = 0 := by
    have hcomb : (I 0 0 + ∑ i : Fin n, euclidVec n (EuclideanSpace.single i 1) * I 0 i.succ) -
        ∑ i : Fin n, euclidVec n (EuclideanSpace.single i 1) *
          (I i.succ 0 + ∑ k : Fin n, euclidVec n (EuclideanSpace.single k 1) *
            I i.succ k.succ) = 0 := by simp [hexp]
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum] at hcomb
    have hcross : ∑ i : Fin n, euclidVec n (EuclideanSpace.single i 1) * I i.succ 0 =
        ∑ i : Fin n, euclidVec n (EuclideanSpace.single i 1) * I 0 i.succ :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hI_symm i.succ 0]
    rw [hcross, clifford_anticomm_double_sum_left (fun i k : Fin n ↦ I i.succ k.succ)
      (fun i k ↦ hI_symm i.succ k.succ)] at hcomb
    simpa only [sub_neg_eq_add] using (by abel_nf at hcomb ⊢; exact hcomb : _)
  have hint_0 : ∀ j : Fin (n + 1),
      Integrable (fun y : Eucl1 n ↦ fderiv ℝ (dφ j) y (EuclideanSpace.single j 1) • f y) :=
    fun j ↦ by
      have h := TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hf_loc
        (TestFunction.lineDerivCLM ℝ (EuclideanSpace.single j 1) φ) (EuclideanSpace.single j 1)
      rw [TestFunction.coe_lineDerivCLM φ le_top] at h
      simpa only [dφ, TestFunction.lineDeriv_lineDeriv_eq_fderiv_fderiv φ le_top] using h
  have hΔφ : ∀ y, Δ (φ : Eucl1 n → ℝ) y =
      ∑ j : Fin (n + 1), fderiv ℝ (dφ j) y (EuclideanSpace.single j 1) := fun y ↦ by
    have hφ1 : ContDiff ℝ 1 (fderiv ℝ (φ : Eucl1 n → ℝ)) := φ.contDiff.fderiv_right (by simp)
    simpa only [dφ, EuclideanSpace.basisFun_apply] using
      TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)
        (hφ1.differentiable one_ne_zero y)
  simp_rw [hΔφ, Finset.sum_smul]
  rw [integral_finsetSum _ fun j _ ↦ hint_0 j, Fin.sum_univ_succ, hdiag_ibp 0,
    Finset.sum_congr rfl fun i _ ↦ hdiag_ibp i.succ, Finset.sum_neg_distrib, ← neg_add,
    hsum_zero, neg_zero]

/-- **Weyl regularity for `C¹` left-monogenic functions (componentwise form)**: for any `C¹`
left-monogenic `f` on open `s` and `L : ℝₙ →ₗ[ℝ] ℝ`, `L ∘ f` is harmonic on a neighborhood of
`s`. -/
theorem IsLeftMonogenicOn.harmonicOnNhd_comp (hs : IsOpen s) (hm : IsLeftMonogenicOn n f s)
    (L : Cl n →ₗ[ℝ] ℝ) : HarmonicOnNhd (fun y ↦ L (f y)) s :=
  (hm.harmonicOnNhd hs).comp_CLM L.toContinuousLinearMap

/-- Every `C¹` left-monogenic function on an open set `s ⊆ ℝⁿ⁺¹` is real-analytic on a
neighborhood of `s`. -/
theorem IsLeftMonogenicOn.analyticOnNhd (hs : IsOpen s) (hm : IsLeftMonogenicOn n f s) :
    AnalyticOnNhd ℝ f s := (hm.harmonicOnNhd hs).analyticOnNhd

/-- Every `C¹` left-monogenic function on an open set `s ⊆ ℝⁿ⁺¹` is `C^∞` on `s`. -/
theorem IsLeftMonogenicOn.contDiffOn_infty (hs : IsOpen s) (hm : IsLeftMonogenicOn n f s) :
    ContDiffOn ℝ ∞ f s := (hm.analyticOnNhd hs).contDiffOn hs.uniqueDiffOn

/-- Converse construction: if `u : ℝⁿ⁺¹ → ℝ` is harmonic on a neighborhood of an open set `s`,
then `D̄ (algebraMap ℝ _ ∘ u)` is left monogenic on `s`. -/
theorem isLeftMonogenicOn_conjLeftCauchyRiemann_of_harmonicOnNhd {u : Eucl1 n → ℝ}
    (hs : IsOpen s) (hu : HarmonicOnNhd u s) :
    IsLeftMonogenicOn n (conjLeftCauchyRiemann n (fun y ↦ algebraMap ℝ (Cl n) (u y))) s := by
  let algL := (Algebra.linearMap ℝ (Cl n)).toContinuousLinearMap
  have halg : ContDiffOn ℝ ∞ (fun y ↦ algebraMap ℝ (Cl n) (u y)) s :=
    algL.contDiff.comp_contDiffOn (hu.analyticOnNhd.contDiffOn hs.uniqueDiffOn)
  have hcr : ContDiffOn ℝ ∞ (conjLeftCauchyRiemann n (fun y ↦ algebraMap ℝ (Cl n) (u y))) s :=
    contDiffOn_conjLeftCauchyRiemann hs (by simpa using halg)
  rw [isLeftMonogenicOn_iff]
  refine ⟨hcr.of_le (by simp), fun x hx ↦ ?_⟩
  have hx2 : ContDiffAt ℝ 2 (fun y ↦ algebraMap ℝ (Cl n) (u y)) x :=
    (halg.of_le (by simp)).contDiffAt (hs.mem_nhds hx)
  rw [leftCauchyRiemann_conjLeftCauchyRiemann_eq_innerProductLaplacian hx2]
  change Δ (algL ∘ u) x = 0
  rw [(hu x hx).1.laplacian_CLM_comp_left (l := algL), Function.comp_apply,
    (hu x hx).2.eq_of_nhds, Pi.zero_apply, map_zero]

end LaplacianAndHarmonicity

/-! ### Weighted formal adjoint, integration by parts, and Bochner--Kodaira identity -/

section WeightedAdjointAndBochnerKodaira

variable {n : ℕ}

/-- The weighted formal adjoint of `leftCauchyRiemann` with respect to `e^{-2φ} dV` on `ℝⁿ⁺¹`:
`(D^*_φ α)(x) = 2 (D̄ φ)(x) · α(x) - (D̄ α)(x)`. -/
def weightedCauchyRiemannAdj (n : ℕ) (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (α : EuclideanSpace ℝ (Fin (n + 1)) → CliffordAlgebra (realCliffordForm 0 n))
    (x : EuclideanSpace ℝ (Fin (n + 1))) : CliffordAlgebra (realCliffordForm 0 n) :=
  (2 : ℝ) • (conjLeftCauchyRiemann n (fun y ↦ algebraMap ℝ _ (φ y)) x * α x) -
    conjLeftCauchyRiemann n α x

theorem weightedCauchyRiemannAdj_def (n : ℕ) (φ : Eucl1 n → ℝ) (α : Eucl1 n → Cl n) (x : Eucl1 n) :
    weightedCauchyRiemannAdj n φ α x =
      (2 : ℝ) • (conjLeftCauchyRiemann n (fun y ↦ algebraMap ℝ (Cl n) (φ y)) x * α x) -
        conjLeftCauchyRiemann n α x := by rfl

@[simp, grind =] theorem weightedCauchyRiemannAdj_zero (φ : Eucl1 n → ℝ) (x : Eucl1 n) :
    weightedCauchyRiemannAdj n φ (0 : Eucl1 n → Cl n) x = 0 := by
  simp [weightedCauchyRiemannAdj_def]

theorem weightedCauchyRiemannAdj_add {φ : Eucl1 n → ℝ} {α β : Eucl1 n → Cl n} {x : Eucl1 n}
    (hα : DifferentiableAt ℝ α x) (hβ : DifferentiableAt ℝ β x) :
    weightedCauchyRiemannAdj n φ (fun y ↦ α y + β y) x =
      weightedCauchyRiemannAdj n φ α x + weightedCauchyRiemannAdj n φ β x := by
  simp only [weightedCauchyRiemannAdj_def, conjLeftCauchyRiemann_add hα hβ, mul_add, smul_add]; abel

theorem weightedCauchyRiemannAdj_sub {φ : Eucl1 n → ℝ} {α β : Eucl1 n → Cl n} {x : Eucl1 n}
    (hα : DifferentiableAt ℝ α x) (hβ : DifferentiableAt ℝ β x) :
    weightedCauchyRiemannAdj n φ (fun y ↦ α y - β y) x =
      weightedCauchyRiemannAdj n φ α x - weightedCauchyRiemannAdj n φ β x := by
  simp only [weightedCauchyRiemannAdj_def, conjLeftCauchyRiemann_sub hα hβ, mul_sub, smul_sub]; abel

@[simp] theorem weightedCauchyRiemannAdj_neg (φ : Eucl1 n → ℝ) (α : Eucl1 n → Cl n) (x : Eucl1 n) :
    weightedCauchyRiemannAdj n φ (fun y ↦ -α y) x = -weightedCauchyRiemannAdj n φ α x := by
  simp only [weightedCauchyRiemannAdj_def, conjLeftCauchyRiemann_neg, mul_neg, smul_neg]; abel

theorem weightedCauchyRiemannAdj_smul {φ : Eucl1 n → ℝ} {α : Eucl1 n → Cl n} {x : Eucl1 n}
    (c : ℝ) (hα : DifferentiableAt ℝ α x) :
    weightedCauchyRiemannAdj n φ (fun y ↦ c • α y) x = c • weightedCauchyRiemannAdj n φ α x := by
  simp only [weightedCauchyRiemannAdj_def, conjLeftCauchyRiemann_smul c hα, mul_smul_comm,
    smul_comm (2 : ℝ) c, smul_sub]

/-- Right Clifford-constant homogeneity: `D^*_φ (α · c) = (D^*_φ α) · c`. -/
theorem weightedCauchyRiemannAdj_mul_const {φ : Eucl1 n → ℝ} {α : Eucl1 n → Cl n} {x : Eucl1 n}
    (c : Cl n) (hα : DifferentiableAt ℝ α x) :
    weightedCauchyRiemannAdj n φ (fun y ↦ α y * c) x = weightedCauchyRiemannAdj n φ α x * c := by
  simp only [weightedCauchyRiemannAdj_def, conjLeftCauchyRiemann_mul_const c hα, mul_assoc,
    smul_mul_assoc, sub_mul]

/-- Exponential conjugation formula:
`D^*_φ α (x) = -(e^{2φ(x)} • D̄ (y ↦ e^{-2φ(y)} • α(y))(x))`. -/
theorem weightedCauchyRiemannAdj_eq_neg_exp_mul {φ : Eucl1 n → ℝ} {α : Eucl1 n → Cl n} {x : Eucl1 n}
    (hφ : DifferentiableAt ℝ φ x) (hα : DifferentiableAt ℝ α x) :
    weightedCauchyRiemannAdj n φ α x =
      -(Real.exp (2 * φ x) •
        conjLeftCauchyRiemann n (fun y ↦ Real.exp (-2 * φ y) • α y) x) := by
  have hexp_diff : DifferentiableAt ℝ (fun y ↦ Real.exp (-2 * φ y)) x := (hφ.const_mul (-2)).exp
  have hfd_exp : ∀ v, fderiv ℝ (fun y ↦ Real.exp (-2 * φ y)) x v =
      (-2 * Real.exp (-2 * φ x)) * fderiv ℝ φ x v := fun v ↦ by
    rw [(hφ.hasFDerivAt.const_mul (-2)).exp.fderiv]; simp [smul_eq_mul]; ring
  have hcr_exp : conjLeftCauchyRiemann n (fun y ↦ algebraMap ℝ (Cl n) (Real.exp (-2 * φ y))) x =
      (-2 * Real.exp (-2 * φ x)) •
        conjLeftCauchyRiemann n (fun y ↦ algebraMap ℝ (Cl n) (φ y)) x := by
    rw [conjLeftCauchyRiemann_algebraMap_eq_star hexp_diff,
      conjLeftCauchyRiemann_algebraMap_eq_star hφ,
      leftCauchyRiemann_algebraMap_eq_paravector hexp_diff,
      leftCauchyRiemann_algebraMap_eq_paravector hφ, star_paravector, star_paravector,
      smul_sub, Finset.smul_sum]
    congr 1
    · change algebraMap ℝ (Cl n) (fderiv ℝ (fun y ↦ Real.exp (-2 * φ y)) x _) = _
      rw [hfd_exp, map_mul, ← Algebra.smul_def]; rfl
    · exact Finset.sum_congr rfl fun i _ ↦ by
        change fderiv ℝ (fun y ↦ Real.exp (-2 * φ y)) x _ • _ = _
        rw [hfd_exp, ← smul_smul]; rfl
  rw [conjLeftCauchyRiemann_smul_fun hexp_diff hα, hcr_exp, smul_add, smul_mul_assoc, smul_smul,
    smul_smul, weightedCauchyRiemannAdj_def]
  have hcancel : Real.exp (2 * φ x) * Real.exp (-2 * φ x) = 1 := by rw [← Real.exp_add]; simp
  have hcancel2 : Real.exp (2 * φ x) * (-2 * Real.exp (-2 * φ x)) = -2 := by
    calc Real.exp (2 * φ x) * (-2 * Real.exp (-2 * φ x))
        = -2 * (Real.exp (2 * φ x) * Real.exp (-2 * φ x)) := by ring
      _ = -2 := by rw [hcancel, mul_one]
  rw [hcancel, hcancel2, one_smul, neg_smul, neg_add, neg_neg, sub_eq_add_neg]

/-- Coordinate integration by parts on `ℝⁿ⁺¹` for `C¹` functions where at least one factor has
compact support: `∫ ∂ⱼ f · g = -∫ f · ∂ⱼ g`. -/
theorem integral_fderiv_single_mul_eq_neg_mul_fderiv_single {A : Type*}
    [NormedRing A] [NormedAlgebra ℝ A]
    {f g : Eucl1 n → A} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hsupp : HasCompactSupport f ∨ HasCompactSupport g) (j : Fin (n + 1)) :
    ∫ x : Eucl1 n, fderiv ℝ f x (EuclideanSpace.single j 1) * g x =
      -∫ x : Eucl1 n, f x * fderiv ℝ g x (EuclideanSpace.single j 1) := by
  let v := EuclideanSpace.single (𝕜 := ℝ) j (1 : ℝ)
  have hf'_cont := (hf.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := v))
  have hg'_cont := (hg.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := v))
  have h := integral_bilinear_fderiv_right_eq_neg_left_of_integrable (μ := volume)
    (B := ContinuousLinearMap.mul ℝ A) (v := v)
    ((hf'_cont.mul hg.continuous).integrable_of_hasCompactSupport
      (hsupp.elim (fun h ↦ (h.fderiv_apply ℝ v).mul_right) (fun h ↦ h.mul_left)))
    ((hf.continuous.mul hg'_cont).integrable_of_hasCompactSupport
      (hsupp.elim (fun h ↦ h.mul_right) (fun h ↦ (h.fderiv_apply ℝ v).mul_left)))
    ((hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport
      (hsupp.elim (fun h ↦ h.mul_right) (fun h ↦ h.mul_left)))
    (fun x _ ↦ hf.differentiable one_ne_zero x) (fun x _ ↦ hg.differentiable one_ne_zero x)
  simpa only [ContinuousLinearMap.mul_apply', neg_neg] using (congrArg Neg.neg h).symm

/-- Weighted Clifford integration by parts for `leftCauchyRiemann` and `weightedCauchyRiemannAdj`:
for `C¹` `φ, u, α` with `HasCompactSupport α`,
`∫ e^{-2φ} • (star α * D u) = ∫ e^{-2φ} • (star (D^*_φ α) * u)`. -/
theorem integral_exp_smul_star_mul_leftCauchyRiemann {φ : Eucl1 n → ℝ} {u α : Eucl1 n → Cl n}
    (hφ : ContDiff ℝ 1 φ) (hu : ContDiff ℝ 1 u) (hα : ContDiff ℝ 1 α)
    (hα_supp : HasCompactSupport α) :
    ∫ x : Eucl1 n, Real.exp (-2 * φ x) • (star (α x) * leftCauchyRiemann n u x) =
      ∫ x : Eucl1 n, Real.exp (-2 * φ x) •
        (star (weightedCauchyRiemannAdj n φ α x) * u x) := by
  let w : Eucl1 n → Cl n := fun x ↦ Real.exp (-2 * φ x) • α x
  let sw : Eucl1 n → Cl n := fun x ↦ star (w x)
  have hsw_cd : ContDiff ℝ 1 sw := (starCLE n).contDiff.comp (((contDiff_const.mul hφ).exp).smul hα)
  have hsw_supp : HasCompactSupport sw :=
    (HasCompactSupport.smul_left (f := fun x ↦ Real.exp (-2 * φ x)) hα_supp).comp_left
      (star_zero (Cl n))
  have hlhs_eq : ∀ x, Real.exp (-2 * φ x) • (star (α x) * leftCauchyRiemann n u x) =
      sw x * leftCauchyRiemann n u x := fun x ↦ by
    simp only [sw, w, _root_.CliffordAlgebra.star_smul, smul_mul_assoc]
  have hrhs_eq : ∀ x, Real.exp (-2 * φ x) • (star (weightedCauchyRiemannAdj n φ α x) * u x) =
      -(rightCauchyRiemann n sw x * u x) := fun x ↦ by
    have hadj := weightedCauchyRiemannAdj_eq_neg_exp_mul
      (hφ.differentiable one_ne_zero x) (hα.differentiable one_ne_zero x)
    have hcancel : Real.exp (-2 * φ x) * Real.exp (2 * φ x) = 1 := by rw [← Real.exp_add]; simp
    have hstar : Real.exp (-2 * φ x) • star (weightedCauchyRiemannAdj n φ α x) =
        -rightCauchyRiemann n sw x := by
      rw [hadj, star_neg, _root_.CliffordAlgebra.star_smul, smul_neg, smul_smul, hcancel, one_smul,
        star_conjLeftCauchyRiemann]
    rw [← smul_mul_assoc, hstar, neg_mul]
  simp_rw [hlhs_eq, hrhs_eq]
  have hdu_c : ∀ j, Continuous (fun x : Eucl1 n ↦ fderiv ℝ u x (EuclideanSpace.single j 1)) :=
    fun j ↦ (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdsw_c : ∀ j, Continuous (fun x : Eucl1 n ↦ fderiv ℝ sw x (EuclideanSpace.single j 1)) :=
    fun j ↦ (hsw_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hint_l0 : Integrable (fun x : Eucl1 n ↦ sw x * fderiv ℝ u x (EuclideanSpace.single 0 1)) :=
    (hsw_cd.continuous.mul (hdu_c 0)).integrable_of_hasCompactSupport hsw_supp.mul_right
  have hint_li : ∀ i : Fin n, Integrable (fun x : Eucl1 n ↦
      sw x * (euclidVec n (EuclideanSpace.single i 1) *
        fderiv ℝ u x (EuclideanSpace.single i.succ 1))) := fun i ↦
    (hsw_cd.continuous.mul (continuous_const.mul (hdu_c i.succ))).integrable_of_hasCompactSupport
      hsw_supp.mul_right
  have hint_r0 : Integrable (fun x : Eucl1 n ↦ fderiv ℝ sw x (EuclideanSpace.single 0 1) * u x) :=
    ((hdsw_c 0).mul hu.continuous).integrable_of_hasCompactSupport
      (hsw_supp.fderiv_apply ℝ _).mul_right
  have hint_ri : ∀ i : Fin n, Integrable (fun x : Eucl1 n ↦
      fderiv ℝ sw x (EuclideanSpace.single i.succ 1) *
        euclidVec n (EuclideanSpace.single i 1) * u x) := fun i ↦
    (((hdsw_c i.succ).mul continuous_const).mul hu.continuous).integrable_of_hasCompactSupport
      ((hsw_supp.fderiv_apply ℝ _).mul_right).mul_right
  have hibp0 : ∫ x : Eucl1 n, sw x * fderiv ℝ u x (EuclideanSpace.single 0 1) =
      -∫ x : Eucl1 n, fderiv ℝ sw x (EuclideanSpace.single 0 1) * u x := by
    simpa only [neg_neg] using (congrArg Neg.neg
      (integral_fderiv_single_mul_eq_neg_mul_fderiv_single hsw_cd hu (Or.inl hsw_supp) 0)).symm
  have hibpi : ∀ i : Fin n,
      ∫ x : Eucl1 n, sw x * (euclidVec n (EuclideanSpace.single i 1) *
          fderiv ℝ u x (EuclideanSpace.single i.succ 1)) =
        -∫ x : Eucl1 n, fderiv ℝ sw x (EuclideanSpace.single i.succ 1) *
          euclidVec n (EuclideanSpace.single i 1) * u x := fun i ↦ by
    have hfd_swe : ∀ x, fderiv ℝ (fun y ↦ sw y * euclidVec n (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single i.succ 1) =
        fderiv ℝ sw x (EuclideanSpace.single i.succ 1) * euclidVec n (EuclideanSpace.single i 1) :=
      fun x ↦ fderiv_mul_const _ (hsw_cd.differentiable one_ne_zero x) _
    have h := congrArg Neg.neg (integral_fderiv_single_mul_eq_neg_mul_fderiv_single
      (hsw_cd.mul contDiff_const) hu (Or.inl (hsw_supp.mul_right
        (f' := fun _ ↦ euclidVec n (EuclideanSpace.single i 1)))) i.succ)
    simp only [hfd_swe, neg_neg] at h
    exact (integral_congr_ae (ae_of_all _ fun x ↦ (mul_assoc _ _ _).symm)).trans h.symm
  simp_rw [leftCauchyRiemann_def, rightCauchyRiemann_def, mul_add, add_mul, Finset.mul_sum,
    Finset.sum_mul]
  rw [integral_add hint_l0 (integrable_finsetSum _ fun i _ ↦ hint_li i),
    integral_finsetSum _ fun i _ ↦ hint_li i, integral_neg,
    integral_add hint_r0 (integrable_finsetSum _ fun i _ ↦ hint_ri i),
    integral_finsetSum _ fun i _ ↦ hint_ri i, hibp0,
    Finset.sum_congr rfl fun i _ ↦ hibpi i, Finset.sum_neg_distrib, neg_add]

private theorem scalarTrace_star_paravector_mul_self (n : ℕ) (w : Eucl1 n) :
    scalarTrace (realCliffordForm 0 n) (star (paravector n w) * star (star (paravector n w))) =
      ∑ j : Fin (n + 1), (w j) ^ 2 := by
  rw [star_star, paravector_star_mul_self, scalarTrace_algebraMap, EuclideanSpace.real_norm_sq_eq]

private theorem hasCompactSupport_sq {f : Eucl1 n → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun x ↦ (f x) ^ 2) := hf.comp_left (g := fun r : ℝ ↦ r ^ 2) (by norm_num)

private theorem bochner_kodaira_coord {φ β : Eucl1 n → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hβ : ContDiff ℝ 2 β) (hβ_supp : HasCompactSupport β)
    (j : Fin (n + 1)) :
    let dφ : Eucl1 n → ℝ := fun x ↦ fderiv ℝ φ x (EuclideanSpace.single j 1)
    let dβ : Eucl1 n → ℝ := fun x ↦ fderiv ℝ β x (EuclideanSpace.single j 1)
    let ddφ : Eucl1 n → ℝ := fun x ↦ fderiv ℝ dφ x (EuclideanSpace.single j 1)
    (∫ x : Eucl1 n, Real.exp (-2 * φ x) * (2 * β x * dφ x - dβ x) ^ 2) =
      (∫ x : Eucl1 n, Real.exp (-2 * φ x) * (dβ x) ^ 2) +
        (∫ x : Eucl1 n, Real.exp (-2 * φ x) * ((β x) ^ 2 * (2 * ddφ x))) := by
  intro dφ dβ ddφ
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hβ1 : ContDiff ℝ 1 β := hβ.of_le (by norm_num)
  have hdφ_cd : ContDiff ℝ 1 dφ := (hφ.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hdβ_cd : ContDiff ℝ 1 dβ := (hβ.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hexp_cd : ContDiff ℝ 1 (fun x ↦ Real.exp (-2 * φ x)) := (contDiff_const.mul hφ1).exp
  have hβsq_supp : HasCompactSupport (fun x ↦ (β x) ^ 2) := hasCompactSupport_sq hβ_supp
  let u : Eucl1 n → ℝ := fun x ↦ Real.exp (-2 * φ x) * dφ x
  let v : Eucl1 n → ℝ := fun x ↦ (β x) ^ 2
  have hu_cd : ContDiff ℝ 1 u := hexp_cd.mul hdφ_cd
  have hv_cd : ContDiff ℝ 1 v := hβ1.pow 2
  have hibp :=
    integral_fderiv_single_mul_eq_neg_mul_fderiv_single hu_cd hv_cd (Or.inr hβsq_supp) j
  have hdu : ∀ x, fderiv ℝ u x (EuclideanSpace.single j 1) =
      Real.exp (-2 * φ x) * (-2 * (dφ x) ^ 2 + ddφ x) := fun x ↦ by
    have hf : HasFDerivAt u _ x :=
      ((hφ1.differentiable one_ne_zero x).hasFDerivAt.const_mul (-2)).exp.mul
        (hdφ_cd.differentiable one_ne_zero x).hasFDerivAt
    rw [hf.fderiv]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      dφ, ddφ]; ring
  have hdv : ∀ x, fderiv ℝ v x (EuclideanSpace.single j 1) = 2 * β x * dβ x := fun x ↦ by
    have hf : HasFDerivAt v _ x := (hβ1.differentiable one_ne_zero x).hasFDerivAt.pow 2
    rw [hf.fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Nat.add_one_sub_one, pow_one, dβ]; ring
  have hint1 : Integrable (fun x : Eucl1 n ↦ fderiv ℝ u x (EuclideanSpace.single j 1) * v x) :=
    (((hu_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      hv_cd.continuous).integrable_of_hasCompactSupport hβsq_supp.mul_left
  have hint2 : Integrable (fun x : Eucl1 n ↦ u x * fderiv ℝ v x (EuclideanSpace.single j 1)) :=
    (hu_cd.continuous.mul ((hv_cd.continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport (hβsq_supp.fderiv_apply ℝ _).mul_left
  have hint_r1 : Integrable (fun x : Eucl1 n ↦ Real.exp (-2 * φ x) * (dβ x) ^ 2) :=
    (hexp_cd.continuous.mul (hdβ_cd.continuous.pow 2)).integrable_of_hasCompactSupport
      (hasCompactSupport_sq (hβ_supp.fderiv_apply ℝ _)).mul_left
  have hint_r2 : Integrable (fun x : Eucl1 n ↦ Real.exp (-2 * φ x) * ((β x) ^ 2 * (2 * ddφ x))) :=
    (hexp_cd.continuous.mul ((hβ1.continuous.pow 2).mul (continuous_const.mul
      ((hdφ_cd.continuous_fderiv one_ne_zero).clm_apply
        continuous_const)))).integrable_of_hasCompactSupport (hβsq_supp.mul_right).mul_left
  have hint_r12 : Integrable (fun x : Eucl1 n ↦
      Real.exp (-2 * φ x) * (dβ x) ^ 2 + Real.exp (-2 * φ x) * ((β x) ^ 2 * (2 * ddφ x))) :=
    hint_r1.add hint_r2
  have hint_c : Integrable (fun x : Eucl1 n ↦ (-2 : ℝ) *
      (fderiv ℝ u x (EuclideanSpace.single j 1) * v x +
        u x * fderiv ℝ v x (EuclideanSpace.single j 1))) := (hint1.add hint2).const_mul (-2)
  have hpt : ∀ x, Real.exp (-2 * φ x) * (2 * β x * dφ x - dβ x) ^ 2 =
      (Real.exp (-2 * φ x) * (dβ x) ^ 2 + Real.exp (-2 * φ x) * ((β x) ^ 2 * (2 * ddφ x))) +
        (-2 : ℝ) * (fderiv ℝ u x (EuclideanSpace.single j 1) * v x +
          u x * fderiv ℝ v x (EuclideanSpace.single j 1)) := fun x ↦ by
    simp only [u, v, hdu, hdv]; ring
  simp_rw [hpt]
  rw [integral_add hint_r12 hint_c, integral_add hint_r1 hint_r2, integral_const_mul,
    integral_add hint1 hint2, hibp, neg_add_cancel, mul_zero, add_zero]

/-- **Scalar/componentwise Bochner--Kodaira identity** on `ℝⁿ⁺¹`: for `φ, β : ℝⁿ⁺¹ → ℝ` of class
`C²` with `HasCompactSupport β`, setting `βCl := algebraMap ℝ _ ∘ β`,
`∫ e^{-2φ} τ(D^*_φ βCl · star(D^*_φ βCl)) = ∫ e^{-2φ} τ(D̄ βCl · star(D̄ βCl)) + ∫ e^{-2φ} 2 β² Δφ`.
-/
theorem integral_exp_mul_scalarTrace_weightedCauchyRiemannAdj_mul_star {φ β : Eucl1 n → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hβ : ContDiff ℝ 2 β) (hβ_supp : HasCompactSupport β) :
    (∫ x : Eucl1 n, Real.exp (-2 * φ x) *
        scalarTrace (realCliffordForm 0 n)
          (weightedCauchyRiemannAdj n φ (fun y ↦ algebraMap ℝ (Cl n) (β y)) x *
            star (weightedCauchyRiemannAdj n φ (fun y ↦ algebraMap ℝ (Cl n) (β y)) x))) =
      (∫ x : Eucl1 n, Real.exp (-2 * φ x) *
          scalarTrace (realCliffordForm 0 n)
            (conjLeftCauchyRiemann n (fun y ↦ algebraMap ℝ (Cl n) (β y)) x *
              star (conjLeftCauchyRiemann n (fun y ↦ algebraMap ℝ (Cl n) (β y)) x))) +
        (∫ x : Eucl1 n, Real.exp (-2 * φ x) * ((β x) ^ 2 * (2 * Δ φ x))) := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hβ1 : ContDiff ℝ 1 β := hβ.of_le (by norm_num)
  have hφ_d : ∀ x, DifferentiableAt ℝ φ x := fun x ↦ hφ1.differentiable one_ne_zero x
  have hβ_d : ∀ x, DifferentiableAt ℝ β x := fun x ↦ hβ1.differentiable one_ne_zero x
  let dφ : Fin (n + 1) → Eucl1 n → ℝ := fun j x ↦ fderiv ℝ φ x (EuclideanSpace.single j 1)
  let dβ : Fin (n + 1) → Eucl1 n → ℝ := fun j x ↦ fderiv ℝ β x (EuclideanSpace.single j 1)
  let ddφ : Fin (n + 1) → Eucl1 n → ℝ := fun j x ↦ fderiv ℝ (dφ j) x (EuclideanSpace.single j 1)
  have htrace_conj : ∀ x, scalarTrace (realCliffordForm 0 n)
        (conjLeftCauchyRiemann n (fun y ↦ algebraMap ℝ (Cl n) (β y)) x *
          star (conjLeftCauchyRiemann n (fun y ↦ algebraMap ℝ (Cl n) (β y)) x)) =
      ∑ j : Fin (n + 1), (dβ j x) ^ 2 := fun x ↦ by
    rw [conjLeftCauchyRiemann_algebraMap_eq_star (hβ_d x),
      leftCauchyRiemann_algebraMap_eq_paravector (hβ_d x),
      scalarTrace_star_paravector_mul_self]; rfl
  have htrace_adj : ∀ x, scalarTrace (realCliffordForm 0 n)
        (weightedCauchyRiemannAdj n φ (fun y ↦ algebraMap ℝ (Cl n) (β y)) x *
          star (weightedCauchyRiemannAdj n φ (fun y ↦ algebraMap ℝ (Cl n) (β y)) x)) =
      ∑ j : Fin (n + 1), (2 * β x * dφ j x - dβ j x) ^ 2 := fun x ↦ by
    let w : Eucl1 n := (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
      fun j ↦ 2 * β x * dφ j x - dβ j x
    have hadj_eq : weightedCauchyRiemannAdj n φ (fun y ↦ algebraMap ℝ (Cl n) (β y)) x =
        star (paravector n w) := by
      rw [weightedCauchyRiemannAdj_def, conjLeftCauchyRiemann_algebraMap_eq_star (hφ_d x),
        conjLeftCauchyRiemann_algebraMap_eq_star (hβ_d x),
        leftCauchyRiemann_algebraMap_eq_paravector (hφ_d x),
        leftCauchyRiemann_algebraMap_eq_paravector (hβ_d x),
        ← Algebra.commutes, ← Algebra.smul_def, smul_smul,
        star_paravector, star_paravector, star_paravector, smul_sub, Finset.smul_sum]
      have h0 : (2 * β x) • algebraMap ℝ (Cl n) (dφ 0 x) - algebraMap ℝ (Cl n) (dβ 0 x) =
          algebraMap ℝ (Cl n) (w 0) := by
        rw [Algebra.smul_def, ← map_mul, ← map_sub]; rfl
      have hs : ∑ i : Fin n, (2 * β x) • (dφ i.succ x • euclidVec n (EuclideanSpace.single i 1)) -
          ∑ i : Fin n, dβ i.succ x • euclidVec n (EuclideanSpace.single i 1) =
          ∑ i : Fin n, w i.succ • euclidVec n (EuclideanSpace.single i 1) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, ← sub_smul]; rfl
      change ((2 * β x) • algebraMap ℝ (Cl n) (dφ 0 x) -
          ∑ i : Fin n, (2 * β x) • (dφ i.succ x • euclidVec n (EuclideanSpace.single i 1))) -
        (algebraMap ℝ (Cl n) (dβ 0 x) -
          ∑ i : Fin n, dβ i.succ x • euclidVec n (EuclideanSpace.single i 1)) = _
      rw [← h0, ← hs]; abel
    rw [hadj_eq, scalarTrace_star_paravector_mul_self]; rfl
  have hΔφ : ∀ x, Δ φ x = ∑ j : Fin (n + 1), ddφ j x := fun x ↦ by
    have hfd_diff := (hφ.fderiv_right (by norm_num)).differentiable one_ne_zero x
    simpa only [ddφ, dφ, EuclideanSpace.basisFun_apply] using
      TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)
        hfd_diff
  have hexp_c : Continuous (fun x ↦ Real.exp (-2 * φ x)) := (contDiff_const.mul hφ1).exp.continuous
  have hdφ_cd : ∀ j, ContDiff ℝ 1 (dφ j) := fun j ↦
    (hφ.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hdβ_cd : ∀ j, ContDiff ℝ 1 (dβ j) := fun j ↦
    (hβ.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hddφ_c : ∀ j, Continuous (ddφ j) := fun j ↦
    ((hdφ_cd j).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hint_l : ∀ j, Integrable (fun x : Eucl1 n ↦
      Real.exp (-2 * φ x) * (2 * β x * dφ j x - dβ j x) ^ 2) := fun j ↦
    (hexp_c.mul ((((continuous_const.mul hβ1.continuous).mul (hdφ_cd j).continuous).sub
      (hdβ_cd j).continuous).pow 2)).integrable_of_hasCompactSupport
      (hasCompactSupport_sq (((hβ_supp.mul_left (f := fun _ ↦ (2 : ℝ))).mul_right
        (f' := dφ j)).sub (hβ_supp.fderiv_apply ℝ _))).mul_left
  have hint_r1 : ∀ j, Integrable (fun x : Eucl1 n ↦ Real.exp (-2 * φ x) * (dβ j x) ^ 2) :=
    fun j ↦ (hexp_c.mul ((hdβ_cd j).continuous.pow 2)).integrable_of_hasCompactSupport
      (hasCompactSupport_sq (hβ_supp.fderiv_apply ℝ _)).mul_left
  have hint_r2 : ∀ j, Integrable (fun x : Eucl1 n ↦
      Real.exp (-2 * φ x) * ((β x) ^ 2 * (2 * ddφ j x))) := fun j ↦
    (hexp_c.mul ((hβ1.continuous.pow 2).mul
      (continuous_const.mul (hddφ_c j)))).integrable_of_hasCompactSupport
      ((hasCompactSupport_sq hβ_supp).mul_right).mul_left
  simp_rw [htrace_adj, htrace_conj, hΔφ, Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ ↦ hint_l j, integral_finsetSum _ fun j _ ↦ hint_r1 j,
    integral_finsetSum _ fun j _ ↦ hint_r2 j, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ bochner_kodaira_coord hφ hβ hβ_supp j

end WeightedAdjointAndBochnerKodaira

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Non-vacuity witness for `IsRightMonogenicOn` and `IsMonogenicOn`: constants are two-sided
monogenic on `ℝ³`. -/
theorem exists_isMonogenicOn_nontrivial :
    ∃ f : EuclideanSpace ℝ (Fin 3) → CliffordAlgebra (realCliffordForm 0 2),
      IsMonogenicOn 2 f Set.univ := by
  refine ⟨fun _ ↦ 1, ?_⟩
  rw [isMonogenicOn_iff, isLeftMonogenicOn_iff, isRightMonogenicOn_iff]
  exact ⟨⟨contDiffOn_const, fun x _ ↦ leftCauchyRiemann_const 1 x⟩,
    ⟨contDiffOn_const, fun x _ ↦ rightCauchyRiemann_const 1 x⟩⟩

/-- Non-tautology witness for `IsRightMonogenicOn` (and hence `IsMonogenicOn`): the coordinate
projection `x ↦ algebraMap ℝ _ (x 0)` is smooth on `ℝ³` with `rightCauchyRiemann = 1 ≠ 0`. -/
theorem exists_not_isRightMonogenicOn_nontrivial :
    ∃ f : EuclideanSpace ℝ (Fin 3) → CliffordAlgebra (realCliffordForm 0 2),
      ContDiffOn ℝ 1 f Set.univ ∧ ¬ IsRightMonogenicOn 2 f Set.univ := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] CliffordAlgebra (realCliffordForm 0 2) :=
    (Algebra.linearMap ℝ (CliffordAlgebra (realCliffordForm 0 2))).toContinuousLinearMap.comp
      ((ContinuousLinearMap.proj (0 : Fin 3)).comp
        (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap)
  refine ⟨L, L.contDiff.contDiffOn, fun h ↦ ?_⟩
  have h0 := ((isRightMonogenicOn_iff 2 L Set.univ).mp h).2 0 (Set.mem_univ 0)
  rw [rightCauchyRiemann_def, L.fderiv] at h0
  have hL0 : L (EuclideanSpace.single 0 1) = 1 := by simp [L]
  have hLs : ∀ i : Fin 2, L (EuclideanSpace.single i.succ 1) = 0 := fun i ↦ by
    simp [L, Fin.succ_ne_zero]
  simp only [hL0, hLs, zero_mul, Finset.sum_const_zero, add_zero] at h0
  exact one_ne_zero h0

end Witnesses

end PaperLib.CliffordAlgebra
