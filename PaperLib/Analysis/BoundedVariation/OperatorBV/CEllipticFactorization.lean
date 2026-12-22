/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FirstOrderElliptic.Basic
public import PaperLib.Analysis.OperatorBV.Symbol
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Algebra.Group.IsCommutative
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nullstellensatz
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Tuple Coordinate Derivatives and Homogeneous $\mathbb{C}$-Elliptic Factorization

This module develops tuple-indexed iterated coordinate partial derivatives on
`EuclideanSpace ℝ (Fin d)` and proves the homogeneous algebraic differential factorization for
$\mathbb{C}$-elliptic constant-coefficient homogeneous first-order differential operators.

## Main definitions

* `PaperLib.OperatorBV.coordDeriv`: single coordinate partial derivative along the standard
  orthonormal basis vector `EuclideanSpace.basisFun (Fin d) ℝ i`, with linearity, chain rule under
  continuous linear maps and affine maps, `ContDiff ℝ ∞` preservation, Schwarz symmetry
  (`coordDeriv_comm`), product rules, and compact-support preservation.
* `PaperLib.OperatorBV.tupleCoordDeriv`: iterated coordinate partial derivative indexed by a tuple
  `s : Fin k → Fin d`, with linearity, `ContDiff ℝ ∞` preservation, compact-support and
  `tsupport` containment, permutation and multiplicity invariance
  (`tupleCoordDeriv_eq_of_count_eq`, `tupleCoordDeriv_perm`), iterated integration by parts
  (`integral_smul_tupleCoordDeriv_eq`), Leibniz bound (`tupleCoordDeriv_mul_bound`), affine
  scaling (`tupleCoordDeriv_comp_affine`), and coordinate monomial bounds
  (`norm_tupleCoordDeriv_prod_sub_le`, `tupleCoordDeriv_prod_sub_eq_zero_of_gt`).

## Main results

* `PaperLib.OperatorBV.exists_cElliptic_tupleCoordDeriv_factorization`: for every
  $\mathbb{C}$-elliptic symbol `A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)`, there exist an
  order `m ≥ 1` and constant continuous linear maps `L s r : W →L[ℝ] V` expressing every `m`-th
  order tuple partial derivative of any smooth `u : EuclideanSpace ℝ (Fin d) → V` as a linear
  combination of `(m - 1)`-th order tuple partial derivatives of `firstOrderApply A u`.

## References

* K. T. Smith, *Formulas to represent functions by their derivatives*, *Math. Ann.* **188** (1970),
  53–77.
* D. Breit, L. Diening, and F. Gmeineder, *On the trace operator for functions of bounded
  $\mathbb{A}$-variation*, *Analysis & PDE* **13** (2020), no. 2, 559–594.
* Pascal Steinke, *Inequalities for $\mathrm{BV}^{\mathbb{A}} $-Functions*, arXiv:2112.06019
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace TauCeti OperatorBV
open scoped ContDiff InnerProductSpace IsMulCommutative Matrix

namespace PaperLib.OperatorBV

/-! ### Section 1: Single Coordinate Partial Derivatives -/

section CoordDeriv

variable {d : ℕ} {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The `i`-th coordinate partial derivative of `f : EuclideanSpace ℝ (Fin d) → F` at `x`,
defined as the Fréchet derivative applied to the standard basis vector
`EuclideanSpace.basisFun (Fin d) ℝ i`. -/
def coordDeriv (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) : F :=
  fderiv ℝ f x (EuclideanSpace.basisFun (Fin d) ℝ i)

/-- Definitional expansion of `coordDeriv`. -/
theorem coordDeriv_def (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → F) :
    coordDeriv i f = fun x ↦ fderiv ℝ f x (EuclideanSpace.basisFun (Fin d) ℝ i) := by rfl

/-- Pointwise evaluation of `coordDeriv`. -/
@[simp] theorem coordDeriv_apply (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → F)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordDeriv i f x = fderiv ℝ f x (EuclideanSpace.basisFun (Fin d) ℝ i) := by rfl

/-- The coordinate partial derivative of a constant function is zero. -/
theorem coordDeriv_const (i : Fin d) (c : F) (x : EuclideanSpace ℝ (Fin d)) :
    coordDeriv i (fun _ ↦ c) x = 0 := by
  simp [coordDeriv_apply]

/-- The coordinate partial derivative of the zero function is zero. -/
theorem coordDeriv_zero (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordDeriv i (0 : EuclideanSpace ℝ (Fin d) → F) x = 0 := by
  simp [coordDeriv_apply]

/-- Additivity of `coordDeriv` at a point of differentiability. -/
theorem coordDeriv_add {f g : EuclideanSpace ℝ (Fin d) → F} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin d) :
    coordDeriv i (f + g) x = coordDeriv i f x + coordDeriv i g x := by
  simp [coordDeriv_apply, fderiv_add hf hg]

/-- Homogeneity of `coordDeriv` under constant scalar multiplication. -/
theorem coordDeriv_smul_const (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → F)
    (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordDeriv i (fun y ↦ c • f y) x = c • coordDeriv i f x := by
  rw [coordDeriv_apply, show (fun y ↦ c • f y) = c • f by rfl, fderiv_const_smul_field]
  rfl

/-- Postcomposition with a continuous linear map commutes with `coordDeriv`. -/
theorem coordDeriv_comp_clm (L : F →L[ℝ] G) {f : EuclideanSpace ℝ (Fin d) → F}
    {x : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f x) (i : Fin d) :
    L (coordDeriv i f x) = coordDeriv i (L ∘ f) x := by
  rw [coordDeriv_apply, coordDeriv_apply, (L.hasFDerivAt.comp x hf.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply]

/-- A smooth function has smooth coordinate partial derivatives. -/
theorem contDiff_coordDeriv {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiff ℝ ∞ f) (i : Fin d) :
    ContDiff ℝ ∞ (coordDeriv i f) := by
  rw [coordDeriv_def]
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

/-- Schwarz symmetry: coordinate partial derivatives commute on `C^∞` functions. -/
theorem coordDeriv_comm {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiff ℝ ∞ f)
    (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordDeriv i (coordDeriv j f) x = coordDeriv j (coordDeriv i f) x := by
  let e : Fin d → EuclideanSpace ℝ (Fin d) := EuclideanSpace.basisFun (Fin d) ℝ
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := (1 : ℕ∞)) (by simp)).differentiable (by simp) x
  have h1 : coordDeriv i (coordDeriv j f) x = fderiv ℝ (fderiv ℝ f) x (e i) (e j) := by
    have hL := ((ContinuousLinearMap.apply ℝ F (e j)).hasFDerivAt.comp x hfd.hasFDerivAt).fderiv
    exact congrArg (fun T : EuclideanSpace ℝ (Fin d) →L[ℝ] F ↦ T (e i)) hL
  have h2 : coordDeriv j (coordDeriv i f) x = fderiv ℝ (fderiv ℝ f) x (e j) (e i) := by
    have hL := ((ContinuousLinearMap.apply ℝ F (e i)).hasFDerivAt.comp x hfd.hasFDerivAt).fderiv
    exact congrArg (fun T : EuclideanSpace ℝ (Fin d) →L[ℝ] F ↦ T (e j)) hL
  rw [h1, h2]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) (e i) (e j)

/-- Product rule for `coordDeriv` on a scalar-times-vector product. -/
theorem coordDeriv_mul_smul {φ : EuclideanSpace ℝ (Fin d) → ℝ} {u : EuclideanSpace ℝ (Fin d) → F}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : DifferentiableAt ℝ φ x) (hu : DifferentiableAt ℝ u x)
    (i : Fin d) :
    coordDeriv i (fun y ↦ φ y • u y) x =
      coordDeriv i φ x • u x + φ x • coordDeriv i u x := by
  simp only [coordDeriv_apply]
  change fderiv ℝ (φ • u) x _ = _
  rw [(hφ.hasFDerivAt.smul hu.hasFDerivAt).fderiv]
  simp [add_comm]

/-- Product rule for `coordDeriv` on a product of scalar functions. -/
theorem coordDeriv_mul {f g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin d) :
    coordDeriv i (fun y ↦ f y * g y) x =
      coordDeriv i f x * g x + f x * coordDeriv i g x := by
  simpa [smul_eq_mul] using coordDeriv_mul_smul hf hg i

/-- The closed support of `coordDeriv i f` is contained in the closed support of `f`. -/
theorem tsupport_coordDeriv_subset (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → F) :
    tsupport (coordDeriv i f) ⊆ tsupport f := by
  refine Subset.trans ?_ (tsupport_fderiv_subset (𝕜 := ℝ) (f := f))
  refine closure_mono fun x hx ↦ ?_
  simp only [Function.mem_support, coordDeriv_apply] at hx ⊢
  intro h0
  exact hx (by simp [h0])

/-- Taking a coordinate partial derivative preserves compact support. -/
theorem hasCompactSupport_coordDeriv {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : HasCompactSupport f) (i : Fin d) : HasCompactSupport (coordDeriv i f) := by
  rw [coordDeriv_def]
  exact hf.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.basisFun (Fin d) ℝ i)

/-- Chain rule for `coordDeriv` under an affine change of variables `z ↦ a + c • z`. -/
theorem coordDeriv_comp_affine {f : EuclideanSpace ℝ (Fin d) → F}
    (a : EuclideanSpace ℝ (Fin d)) (c : ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f (a + c • x)) (i : Fin d) :
    coordDeriv i (fun z ↦ f (a + c • z)) x = c • coordDeriv i f (a + c • x) := by
  have hg : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ a + c • z)
      (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul c).const_add a
  have hcomp : HasFDerivAt (fun z ↦ f (a + c • z))
      ((fderiv ℝ f (a + c • x)).comp (c • ContinuousLinearMap.id ℝ _)) x :=
    hf.hasFDerivAt.comp x hg
  simp [coordDeriv_apply, hcomp.fderiv]

end CoordDeriv

/-! ### Section 2: Tuple-Indexed Iterated Coordinate Derivatives -/

section TupleCoordDeriv

variable {d : ℕ} {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Iterated coordinate partial derivative indexed by a tuple `s : Fin k → Fin d`, applying
`coordDeriv (s 0)` outermost and `coordDeriv (s (k - 1))` innermost. -/
def tupleCoordDeriv :
    ∀ {k : ℕ}, (Fin k → Fin d) → (EuclideanSpace ℝ (Fin d) → F) → EuclideanSpace ℝ (Fin d) → F
  | 0, _, f => f
  | _ + 1, s, f => coordDeriv (s 0) (tupleCoordDeriv (fun j ↦ s j.succ) f)

/-- Order-zero tuple partial derivative is the identity. -/
@[simp] theorem tupleCoordDeriv_zero (s : Fin 0 → Fin d) (f : EuclideanSpace ℝ (Fin d) → F) :
    tupleCoordDeriv s f = f := by rfl

/-- Recursive unfolding of `tupleCoordDeriv` at order `k + 1`. -/
theorem tupleCoordDeriv_succ {k : ℕ} (s : Fin (k + 1) → Fin d)
    (f : EuclideanSpace ℝ (Fin d) → F) :
    tupleCoordDeriv s f = coordDeriv (s 0) (tupleCoordDeriv (s ∘ Fin.succ) f) := by rfl

/-- Pointwise recursive unfolding of `tupleCoordDeriv` at order `k + 1`. -/
@[simp] theorem tupleCoordDeriv_succ_apply {k : ℕ} (s : Fin (k + 1) → Fin d)
    (f : EuclideanSpace ℝ (Fin d) → F) (x : EuclideanSpace ℝ (Fin d)) :
    tupleCoordDeriv s f x = coordDeriv (s 0) (tupleCoordDeriv (s ∘ Fin.succ) f) x := by rfl

/-- Tuple partial derivatives preserve `C^∞` smoothness. -/
theorem contDiff_tupleCoordDeriv {k : ℕ} {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : ContDiff ℝ ∞ f) (s : Fin k → Fin d) : ContDiff ℝ ∞ (tupleCoordDeriv s f) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [tupleCoordDeriv_succ]
    exact contDiff_coordDeriv (ih (s ∘ Fin.succ)) (s 0)

/-- The closed support of `tupleCoordDeriv s f` is contained in `tsupport f`. -/
theorem tsupport_tupleCoordDeriv_subset {k : ℕ} (s : Fin k → Fin d)
    (f : EuclideanSpace ℝ (Fin d) → F) :
    tsupport (tupleCoordDeriv s f) ⊆ tsupport f := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [tupleCoordDeriv_succ]
    exact (tsupport_coordDeriv_subset _ _).trans (ih (s ∘ Fin.succ))

/-- Tuple partial derivatives preserve compact support. -/
theorem hasCompactSupport_tupleCoordDeriv {k : ℕ} {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : HasCompactSupport f) (s : Fin k → Fin d) :
    HasCompactSupport (tupleCoordDeriv s f) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [tupleCoordDeriv_succ]
    exact hasCompactSupport_coordDeriv (ih (s ∘ Fin.succ)) (s 0)

/-- Postcomposition with a continuous linear map commutes with `tupleCoordDeriv` on `C^∞` maps. -/
theorem tupleCoordDeriv_comp_clm {k : ℕ} (L : F →L[ℝ] G) {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : ContDiff ℝ ∞ f) (s : Fin k → Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    tupleCoordDeriv s (fun y ↦ L (f y)) x = L (tupleCoordDeriv s f x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have hfun : tupleCoordDeriv (s ∘ Fin.succ) (fun y ↦ L (f y)) =
        L ∘ tupleCoordDeriv (s ∘ Fin.succ) f :=
      funext fun y ↦ ih (s ∘ Fin.succ) y
    rw [tupleCoordDeriv_succ_apply, tupleCoordDeriv_succ_apply, hfun,
      ← coordDeriv_comp_clm L ((contDiff_tupleCoordDeriv hf _).differentiable (by simp) x)]

/-- Additivity of `tupleCoordDeriv` on `C^∞` functions. -/
theorem tupleCoordDeriv_add {k : ℕ} {f g : EuclideanSpace ℝ (Fin d) → F}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (s : Fin k → Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    tupleCoordDeriv s (f + g) x = tupleCoordDeriv s f x + tupleCoordDeriv s g x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have hfun : tupleCoordDeriv (s ∘ Fin.succ) (f + g) =
        tupleCoordDeriv (s ∘ Fin.succ) f + tupleCoordDeriv (s ∘ Fin.succ) g :=
      funext fun y ↦ ih (s ∘ Fin.succ) y
    rw [tupleCoordDeriv_succ_apply, hfun,
      coordDeriv_add ((contDiff_tupleCoordDeriv hf _).differentiable (by simp) x)
        ((contDiff_tupleCoordDeriv hg _).differentiable (by simp) x)]
    rfl

/-- Homogeneity of `tupleCoordDeriv` under constant scalar multiplication. -/
theorem tupleCoordDeriv_smul_const {k : ℕ} (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → F)
    (s : Fin k → Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    tupleCoordDeriv s (fun y ↦ c • f y) x = c • tupleCoordDeriv s f x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have hfun : tupleCoordDeriv (s ∘ Fin.succ) (fun y ↦ c • f y) =
        fun y ↦ c • tupleCoordDeriv (s ∘ Fin.succ) f y :=
      funext fun y ↦ ih (s ∘ Fin.succ) y
    rw [tupleCoordDeriv_succ_apply, hfun, coordDeriv_smul_const]
    rfl

/-- Tuple partial derivative of the zero function vanishes. -/
@[simp] theorem tupleCoordDeriv_zero_fun {k : ℕ} (s : Fin k → Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    tupleCoordDeriv s (0 : EuclideanSpace ℝ (Fin d) → F) x = 0 := by
  simpa [Pi.zero_def] using
    tupleCoordDeriv_smul_const (0 : ℝ) (0 : EuclideanSpace ℝ (Fin d) → F) s x

/-- Finite-sum linearity of `tupleCoordDeriv` on `C^∞` functions. -/
theorem tupleCoordDeriv_sum {ι : Type*} {k : ℕ} (I : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d) → F) (hf : ∀ a ∈ I, ContDiff ℝ ∞ (f a))
    (s : Fin k → Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    tupleCoordDeriv s (fun y ↦ ∑ a ∈ I, f a y) x = ∑ a ∈ I, tupleCoordDeriv s (f a) x := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact tupleCoordDeriv_zero_fun s x
  | @insert a I ha ih =>
    have hfI : ContDiff ℝ ∞ (fun y ↦ ∑ b ∈ I, f b y) :=
      ContDiff.sum fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have hfa : ContDiff ℝ ∞ (f a) := hf a (Finset.mem_insert_self a I)
    have hfun : (fun y ↦ ∑ b ∈ insert a I, f b y) = f a + (fun y ↦ ∑ b ∈ I, f b y) :=
      funext fun y ↦ Finset.sum_insert ha
    rw [hfun, tupleCoordDeriv_add hfa hfI s x, ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb),
      Finset.sum_insert ha]

/-- A single coordinate derivative commutes with any tuple partial derivative on `C^∞` maps. -/
theorem coordDeriv_tupleCoordDeriv_comm {k : ℕ} {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : ContDiff ℝ ∞ f) (i : Fin d) (s : Fin k → Fin d) :
    coordDeriv i (tupleCoordDeriv s f) = tupleCoordDeriv s (coordDeriv i f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext x
    rw [tupleCoordDeriv_succ, coordDeriv_comm (contDiff_tupleCoordDeriv hf _),
      ih (s ∘ Fin.succ), tupleCoordDeriv_succ_apply]

private theorem tupleCoordDeriv_eq_coordDeriv_succAbove {k : ℕ} {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : ContDiff ℝ ∞ f) (s : Fin (k + 1) → Fin d) (j : Fin (k + 1)) :
    tupleCoordDeriv s f = coordDeriv (s j) (tupleCoordDeriv (s ∘ j.succAbove) f) := by
  induction k with
  | zero =>
    fin_cases j
    rfl
  | succ k ih =>
    refine Fin.cases ?_ ?_ j
    · rfl
    · intro j'
      have hsucc : tupleCoordDeriv (s ∘ Fin.succ) f =
          coordDeriv (s j'.succ) (tupleCoordDeriv ((s ∘ Fin.succ) ∘ j'.succAbove) f) :=
        ih (s ∘ Fin.succ) j'
      have hcomp : (s ∘ j'.succ.succAbove) ∘ Fin.succ = (s ∘ Fin.succ) ∘ j'.succAbove :=
        funext fun l ↦ by simp [Function.comp_apply, Fin.succ_succAbove_succ]
      have h0 : (s ∘ j'.succ.succAbove) 0 = s 0 := by simp
      ext x
      rw [tupleCoordDeriv_succ_apply, hsucc, coordDeriv_comm (contDiff_tupleCoordDeriv hf _)]
      conv_rhs => rw [tupleCoordDeriv_succ]
      rw [h0, hcomp]

private theorem card_filter_succAbove {k d : ℕ} (t : Fin (k + 1) → Fin d)
    (j : Fin (k + 1)) (i : Fin d) :
    (Finset.univ.filter fun l : Fin k ↦ t (j.succAbove l) = i).card +
        (if t j = i then 1 else 0) =
      (Finset.univ.filter fun l : Fin (k + 1) ↦ t l = i).card := by
  classical
  have hdisj : Disjoint (Finset.univ.image j.succAbove) {j} := by
    simp [Finset.disjoint_singleton_right]
  have huniv : Finset.univ = Finset.univ.image j.succAbove ∪ {j} := by
    ext l
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, Finset.mem_singleton,
      true_iff]
    by_cases hl : l = j
    · exact Or.inr hl
    · obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hl
      exact Or.inl ⟨m, trivial, hm⟩
  conv_rhs => rw [huniv, Finset.filter_union, Finset.card_union_of_disjoint
    (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  congr 1
  · rw [Finset.filter_image]
    exact (Finset.card_image_of_injective _ j.succAbove_right_injective).symm
  · split_ifs with h <;> simp [Finset.filter_singleton, h]

/-- Multiplicity invariance: two tuples with the same coordinate counts give the same iterated
partial derivative on any `C^∞` function. -/
theorem tupleCoordDeriv_eq_of_count_eq {k : ℕ} {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : ContDiff ℝ ∞ f) {s t : Fin k → Fin d}
    (hcount : ∀ i : Fin d,
      (Finset.univ.filter fun a ↦ s a = i).card = (Finset.univ.filter fun a ↦ t a = i).card) :
    tupleCoordDeriv s f = tupleCoordDeriv t f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hpos : 0 < (Finset.univ.filter fun a ↦ t a = s 0).card := by
      rw [← hcount (s 0)]
      exact Finset.card_pos.mpr ⟨0, by simp⟩
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    have htj : t j = s 0 := (Finset.mem_filter.mp hj).2
    rw [tupleCoordDeriv_eq_coordDeriv_succAbove hf t j, htj, tupleCoordDeriv_succ]
    congr 1
    apply ih
    intro i
    have hs := card_filter_succAbove s 0 i
    have ht := card_filter_succAbove t j i
    rw [htj, ← hcount i] at ht
    have hsc : (Finset.univ.filter fun l : Fin k ↦ (s ∘ Fin.succ) l = i).card =
        (Finset.univ.filter fun l : Fin k ↦ s ((0 : Fin (k + 1)).succAbove l) = i).card := by
      congr 1
    have htc : (Finset.univ.filter fun l : Fin k ↦ (t ∘ j.succAbove) l = i).card =
        (Finset.univ.filter fun l : Fin k ↦ t (j.succAbove l) = i).card := rfl
    rw [hsc, htc]
    omega

/-- Permutation invariance of `tupleCoordDeriv` on `C^∞` functions. -/
theorem tupleCoordDeriv_perm {k : ℕ} {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : ContDiff ℝ ∞ f) (s : Fin k → Fin d) (e : Fin k ≃ Fin k) :
    tupleCoordDeriv (s ∘ e) f = tupleCoordDeriv s f := by
  refine tupleCoordDeriv_eq_of_count_eq hf fun i ↦ ?_
  refine Finset.card_bij (fun a _ ↦ e a) ?_ ?_ ?_
  · intro a ha
    simpa [Function.comp_apply] using ha
  · intro a₁ _ a₂ _ h
    exact e.injective h
  · intro b hb
    exact ⟨e.symm b, by simpa [Function.comp_apply] using hb, by simp⟩

/-- Iterated integration by parts on `EuclideanSpace ℝ (Fin d)` against a compactly supported
smooth scalar test function `Φ`. -/
theorem integral_smul_tupleCoordDeriv_eq {k : ℕ}
    {Φ : EuclideanSpace ℝ (Fin d) → ℝ} {w : EuclideanSpace ℝ (Fin d) → F}
    (hΦ : ContDiff ℝ ∞ Φ) (hΦc : HasCompactSupport Φ) (hw : ContDiff ℝ ∞ w)
    (s : Fin k → Fin d) :
    ∫ z, Φ z • tupleCoordDeriv s w z =
      (-1 : ℝ) ^ k • ∫ z, tupleCoordDeriv s Φ z • w z := by
  induction k generalizing Φ with
  | zero => simp
  | succ k ih =>
    let B : F →L[ℝ] ℝ →L[ℝ] F := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).flip
    have hstep :=
      TauCeti.integral_bilinear_fderiv_right_eq_neg_left_of_hasCompactSupport
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) B
        (f := tupleCoordDeriv (s ∘ Fin.succ) w) (g := Φ)
        (fun x _ ↦ ((contDiff_tupleCoordDeriv hw _).of_le (by simp)).contDiffAt)
        (hΦ.of_le (by simp)) hΦc (EuclideanSpace.basisFun (Fin d) ℝ (s 0))
    have h1 : ∫ z, Φ z • tupleCoordDeriv s w z =
        -∫ z, coordDeriv (s 0) Φ z • tupleCoordDeriv (s ∘ Fin.succ) w z := by
      have hstep' : ∫ z, coordDeriv (s 0) Φ z • tupleCoordDeriv (s ∘ Fin.succ) w z =
          -∫ z, Φ z • tupleCoordDeriv s w z := by
        simpa [B, coordDeriv_apply, tupleCoordDeriv_succ_apply] using hstep
      rw [hstep', neg_neg]
    rw [h1, ih (contDiff_coordDeriv hΦ (s 0)) (hasCompactSupport_coordDeriv hΦc (s 0))
      (s ∘ Fin.succ)]
    have hcomm : tupleCoordDeriv (s ∘ Fin.succ) (coordDeriv (s 0) Φ) = tupleCoordDeriv s Φ := by
      rw [← coordDeriv_tupleCoordDeriv_comm hΦ (s 0) (s ∘ Fin.succ), tupleCoordDeriv_succ]
    rw [hcomm, pow_succ', neg_one_mul, neg_smul]

/-- Binomial Leibniz bound for tuple partial derivatives of a scalar product. -/
theorem tupleCoordDeriv_mul_bound {k : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {Mf Mg : ℕ → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hMf : ∀ j ≤ k, ∀ r : Fin j → Fin d, |tupleCoordDeriv r f x| ≤ Mf j)
    (hMg : ∀ j ≤ k, ∀ r : Fin j → Fin d, |tupleCoordDeriv r g x| ≤ Mg j)
    (s : Fin k → Fin d) :
    |tupleCoordDeriv s (fun y ↦ f y * g y) x| ≤
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * Mf j * Mg (k - j) := by
  induction k generalizing f g Mf Mg with
  | zero =>
    have h0f := hMf 0 le_rfl Fin.elim0
    have h0g := hMg 0 le_rfl Fin.elim0
    rw [Finset.sum_range_one]
    simp only [tupleCoordDeriv_zero, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero,
      abs_mul] at h0f h0g ⊢
    exact mul_le_mul h0f h0g (abs_nonneg _) (le_trans (abs_nonneg _) h0f)
  | succ k ih =>
    have hsplit : tupleCoordDeriv s (fun y ↦ f y * g y) x =
        tupleCoordDeriv (s ∘ Fin.succ) (fun y ↦ coordDeriv (s 0) f y * g y) x +
          tupleCoordDeriv (s ∘ Fin.succ) (fun y ↦ f y * coordDeriv (s 0) g y) x := by
      have hcomm : tupleCoordDeriv s (fun y ↦ f y * g y) =
          tupleCoordDeriv (s ∘ Fin.succ) (coordDeriv (s 0) (fun y ↦ f y * g y)) := by
        rw [tupleCoordDeriv_succ, coordDeriv_tupleCoordDeriv_comm (hf.mul hg)]
      have hprod : coordDeriv (s 0) (fun y ↦ f y * g y) =
          (fun y ↦ coordDeriv (s 0) f y * g y) + (fun y ↦ f y * coordDeriv (s 0) g y) :=
        funext fun y ↦ coordDeriv_mul (hf.differentiable (by simp) y)
          (hg.differentiable (by simp) y) (s 0)
      rw [hcomm, hprod, tupleCoordDeriv_add ((contDiff_coordDeriv hf _).mul hg)
        (hf.mul (contDiff_coordDeriv hg _))]
    have hMf1 : ∀ j ≤ k, ∀ r : Fin j → Fin d,
        |tupleCoordDeriv r (coordDeriv (s 0) f) x| ≤ Mf (j + 1) := by
      intro j hj r
      have heq : tupleCoordDeriv r (coordDeriv (s 0) f) =
          tupleCoordDeriv (Fin.cons (s 0) r) f := by
        rw [← coordDeriv_tupleCoordDeriv_comm hf (s 0) r, tupleCoordDeriv_succ]
        rfl
      rw [heq]
      exact hMf (j + 1) (Nat.succ_le_succ hj) (Fin.cons (s 0) r)
    have hMg1 : ∀ j ≤ k, ∀ r : Fin j → Fin d,
        |tupleCoordDeriv r (coordDeriv (s 0) g) x| ≤ Mg (j + 1) := by
      intro j hj r
      have heq : tupleCoordDeriv r (coordDeriv (s 0) g) =
          tupleCoordDeriv (Fin.cons (s 0) r) g := by
        rw [← coordDeriv_tupleCoordDeriv_comm hg (s 0) r, tupleCoordDeriv_succ]
        rfl
      rw [heq]
      exact hMg (j + 1) (Nat.succ_le_succ hj) (Fin.cons (s 0) r)
    have h1 := ih (contDiff_coordDeriv hf (s 0)) hg hMf1
      (fun j hj ↦ hMg j (le_trans hj (Nat.le_succ k))) (s ∘ Fin.succ)
    have h2 := ih hf (contDiff_coordDeriv hg (s 0))
      (fun j hj ↦ hMf j (le_trans hj (Nat.le_succ k))) hMg1 (s ∘ Fin.succ)
    rw [hsplit]
    calc
      |tupleCoordDeriv (s ∘ Fin.succ) (fun y ↦ coordDeriv (s 0) f y * g y) x +
          tupleCoordDeriv (s ∘ Fin.succ) (fun y ↦ f y * coordDeriv (s 0) g y) x|
        ≤ |tupleCoordDeriv (s ∘ Fin.succ) (fun y ↦ coordDeriv (s 0) f y * g y) x| +
          |tupleCoordDeriv (s ∘ Fin.succ) (fun y ↦ f y * coordDeriv (s 0) g y) x| :=
            abs_add_le _ _
      _ ≤ (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * Mf (j + 1) * Mg (k - j)) +
          (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * Mf j * Mg (k - j + 1)) :=
            add_le_add h1 h2
      _ = ∑ j ∈ Finset.range (k + 2), ((k + 1).choose j : ℝ) * Mf j * Mg (k + 1 - j) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        have htail :
            ∑ j ∈ Finset.range k, (k.choose j : ℝ) * Mf (j + 1) * Mg (k - j) +
              ∑ j ∈ Finset.range k, (k.choose (j + 1) : ℝ) * Mf (j + 1) * Mg (k - (j + 1) + 1) =
            ∑ j ∈ Finset.range k, ((k + 1).choose (j + 1) : ℝ) * Mf (j + 1) *
              Mg (k + 1 - (j + 1)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjk : j < k := Finset.mem_range.mp hj
          have hsub : k - (j + 1) + 1 = k - j := by omega
          have hsub2 : k + 1 - (j + 1) = k - j := by omega
          rw [hsub, hsub2, Nat.choose_succ_succ, Nat.cast_add]
          ring
        have hrhs : ∑ j ∈ Finset.range (k + 2),
              ((k + 1).choose j : ℝ) * Mf j * Mg (k + 1 - j) =
            (∑ j ∈ Finset.range k, ((k + 1).choose (j + 1) : ℝ) * Mf (j + 1) *
              Mg (k + 1 - (j + 1))) +
              ((k + 1).choose 0 : ℝ) * Mf 0 * Mg (k + 1 - 0) +
              ((k + 1).choose (k + 1) : ℝ) * Mf (k + 1) * Mg (k + 1 - (k + 1)) := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ']
        rw [hrhs, ← htail]
        simp only [Nat.choose_self, Nat.choose_zero_right, Nat.sub_self, Nat.sub_zero,
          Nat.cast_one, one_mul]
        ring

/-- Affine scaling and translation law for `tupleCoordDeriv` on vector-valued `C^∞` maps. -/
theorem tupleCoordDeriv_comp_affine_smul {k : ℕ} {φ : EuclideanSpace ℝ (Fin d) → F}
    (hφ : ContDiff ℝ ∞ φ) (a : EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (s : Fin k → Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    tupleCoordDeriv s (fun z ↦ φ (a + c • z)) x =
      c ^ k • tupleCoordDeriv s φ (a + c • x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hfun : tupleCoordDeriv (s ∘ Fin.succ) (fun z ↦ φ (a + c • z)) =
        fun z ↦ c ^ k • tupleCoordDeriv (s ∘ Fin.succ) φ (a + c • z) :=
      funext fun z ↦ ih (s ∘ Fin.succ) z
    rw [tupleCoordDeriv_succ_apply, hfun, coordDeriv_smul_const,
      coordDeriv_comp_affine a c
        ((contDiff_tupleCoordDeriv hφ _).differentiable (by simp) (a + c • x)),
      smul_smul, ← pow_succ, tupleCoordDeriv_succ_apply]

/-- Affine scaling and translation law for `tupleCoordDeriv` on scalar `C^∞` maps. -/
theorem tupleCoordDeriv_comp_affine {k : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (a : EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (s : Fin k → Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    tupleCoordDeriv s (fun z ↦ φ (a + c • z)) x =
      c ^ k * tupleCoordDeriv s φ (a + c • x) := by
  simpa [smul_eq_mul] using tupleCoordDeriv_comp_affine_smul hφ a c s x

private theorem coordDeriv_sub_coord (i l : Fin d) (x z : EuclideanSpace ℝ (Fin d)) :
    coordDeriv i (fun y ↦ (y - x) l) z = if l = i then 1 else 0 := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj l
  have h : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (y - x) l) L z := by
    have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y - x)
        (ContinuousLinearMap.id ℝ _) z := (hasFDerivAt_id (𝕜 := ℝ) z).sub_const x
    simpa [L, Function.comp_def, PiLp.proj_apply] using L.hasFDerivAt.comp z hsub
  rw [coordDeriv_apply, h.fderiv]
  simp only [L, PiLp.proj_apply, EuclideanSpace.basisFun_apply]
  exact PiLp.single_apply 2 ℝ i (1 : ℝ) l

private theorem contDiff_prod_sub {ι : Type*} (S : Finset ι) (t : ι → Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin d) ↦ ∏ l ∈ S, (y - x) (t l)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)))
  | @insert a S ha ih =>
    have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ ∏ l ∈ insert a S, (y - x) (t l)) =
        fun y ↦ (y - x) (t a) * ∏ l ∈ S, (y - x) (t l) :=
      funext fun y ↦ Finset.prod_insert ha
    rw [hfun]
    exact ((EuclideanSpace.proj (t a)).contDiff.comp (contDiff_id.sub contDiff_const)).mul ih

private theorem coordDeriv_finset_prod_sub {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (t : ι → Fin d) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    coordDeriv i (fun y ↦ ∏ l ∈ S, (y - x) (t l)) =
      fun y ↦ ∑ l ∈ S, (if t l = i then (1 : ℝ) else 0) *
        ∏ l' ∈ S.erase l, (y - x) (t l') := by
  induction S using Finset.induction_on with
  | empty =>
    ext y
    simp
  | @insert a S ha ih =>
    ext y
    have hfun : (fun z ↦ ∏ l ∈ insert a S, (z - x) (t l)) =
        fun z ↦ (z - x) (t a) * ∏ l ∈ S, (z - x) (t l) :=
      funext fun z ↦ Finset.prod_insert ha
    have hda : DifferentiableAt ℝ (fun z ↦ (z - x) (t a)) y := by
      simpa [Function.comp_def, PiLp.proj_apply] using
        (EuclideanSpace.proj (t a) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).differentiableAt.comp y
          ((differentiableAt_id (𝕜 := ℝ)).sub_const x)
    have hdS : DifferentiableAt ℝ (fun z ↦ ∏ l ∈ S, (z - x) (t l)) y :=
      (contDiff_prod_sub S t x).differentiable (by simp) y
    rw [hfun, coordDeriv_mul hda hdS, coordDeriv_sub_coord, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hal : a ≠ l := fun h ↦ ha (h ▸ hl)
    rw [Finset.erase_insert_of_ne hal, Finset.prod_insert (by simp [ha])]
    ring

private theorem tupleCoordDeriv_finset_prod_sub_eq_zero {ι : Type*} {j : ℕ} (S : Finset ι)
    (t : ι → Fin d) (x z : EuclideanSpace ℝ (Fin d)) (s : Fin j → Fin d) (h : S.card < j) :
    tupleCoordDeriv s (fun y ↦ ∏ l ∈ S, (y - x) (t l)) z = 0 := by
  classical
  induction j generalizing S with
  | zero => omega
  | succ j ih =>
    have hcomm : tupleCoordDeriv s (fun y ↦ ∏ l ∈ S, (y - x) (t l)) =
        tupleCoordDeriv (s ∘ Fin.succ)
          (coordDeriv (s 0) (fun y ↦ ∏ l ∈ S, (y - x) (t l))) := by
      rw [tupleCoordDeriv_succ, coordDeriv_tupleCoordDeriv_comm (contDiff_prod_sub S t x)]
    rw [hcomm, coordDeriv_finset_prod_sub, tupleCoordDeriv_sum]
    · refine Finset.sum_eq_zero fun l hl ↦ ?_
      rw [show (fun y ↦ (if t l = s 0 then (1 : ℝ) else 0) * ∏ l' ∈ S.erase l, (y - x) (t l')) =
            fun y ↦ (if t l = s 0 then (1 : ℝ) else 0) • ∏ l' ∈ S.erase l, (y - x) (t l') by rfl,
        tupleCoordDeriv_smul_const, ih (S.erase l) (s ∘ Fin.succ)]
      · simp
      · have := Finset.card_erase_lt_of_mem hl; omega
    · intro l _
      exact contDiff_const.mul (contDiff_prod_sub (S.erase l) t x)

private theorem abs_tupleCoordDeriv_finset_prod_sub_le {ι : Type*} {j : ℕ} (S : Finset ι)
    (t : ι → Fin d) (x z : EuclideanSpace ℝ (Fin d)) (s : Fin j → Fin d) (h : j ≤ S.card) :
    |tupleCoordDeriv s (fun y ↦ ∏ l ∈ S, (y - x) (t l)) z| ≤
      (S.card.descFactorial j : ℝ) * ‖z - x‖ ^ (S.card - j) := by
  classical
  induction j generalizing S with
  | zero =>
    simp only [tupleCoordDeriv_zero, Nat.descFactorial_zero, Nat.cast_one, one_mul, Nat.sub_zero,
      Finset.abs_prod]
    calc
      ∏ l ∈ S, |(z - x) (t l)| ≤ ∏ _l ∈ S, ‖z - x‖ :=
        Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun l _ ↦ by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z - x) (t l)
      _ = ‖z - x‖ ^ S.card := by rw [Finset.prod_const]
  | succ j ih =>
    have hcomm : tupleCoordDeriv s (fun y ↦ ∏ l ∈ S, (y - x) (t l)) =
        tupleCoordDeriv (s ∘ Fin.succ)
          (coordDeriv (s 0) (fun y ↦ ∏ l ∈ S, (y - x) (t l))) := by
      rw [tupleCoordDeriv_succ, coordDeriv_tupleCoordDeriv_comm (contDiff_prod_sub S t x)]
    rw [hcomm, coordDeriv_finset_prod_sub, tupleCoordDeriv_sum]
    · calc
        |∑ l ∈ S, tupleCoordDeriv (s ∘ Fin.succ)
            (fun y ↦ (if t l = s 0 then (1 : ℝ) else 0) *
              ∏ l' ∈ S.erase l, (y - x) (t l')) z|
          ≤ ∑ l ∈ S, |tupleCoordDeriv (s ∘ Fin.succ)
              (fun y ↦ (if t l = s 0 then (1 : ℝ) else 0) *
                ∏ l' ∈ S.erase l, (y - x) (t l')) z| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _l ∈ S, ((S.card - 1).descFactorial j : ℝ) * ‖z - x‖ ^ (S.card - (j + 1)) := by
            refine Finset.sum_le_sum fun l hl ↦ ?_
            have hcard : (S.erase l).card = S.card - 1 := Finset.card_erase_of_mem hl
            have hj' : j ≤ (S.erase l).card := by omega
            have hsub : S.card - 1 - j = S.card - (j + 1) := by omega
            rw [show (fun y ↦ (if t l = s 0 then (1 : ℝ) else 0) *
                  ∏ l' ∈ S.erase l, (y - x) (t l')) =
                fun y ↦ (if t l = s 0 then (1 : ℝ) else 0) •
                  ∏ l' ∈ S.erase l, (y - x) (t l') by rfl,
              tupleCoordDeriv_smul_const, smul_eq_mul, abs_mul]
            have hite : |if t l = s 0 then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
            have hbound := ih (S.erase l) (s ∘ Fin.succ) hj'
            rw [hcard, hsub] at hbound
            calc
              |if t l = s 0 then (1 : ℝ) else 0| *
                  |tupleCoordDeriv (s ∘ Fin.succ)
                    (fun y ↦ ∏ l' ∈ S.erase l, (y - x) (t l')) z|
                ≤ 1 * (((S.card - 1).descFactorial j : ℝ) * ‖z - x‖ ^ (S.card - (j + 1))) :=
                  mul_le_mul hite hbound (abs_nonneg _) zero_le_one
              _ = ((S.card - 1).descFactorial j : ℝ) * ‖z - x‖ ^ (S.card - (j + 1)) := one_mul _
        _ = (S.card.descFactorial (j + 1) : ℝ) * ‖z - x‖ ^ (S.card - (j + 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
            congr 1
            cases hc : S.card with
            | zero => omega
            | succ n =>
              rw [Nat.add_sub_cancel, Nat.succ_descFactorial_succ, Nat.cast_mul]
    · intro l _
      exact contDiff_const.mul (contDiff_prod_sub (S.erase l) t x)

/-- Upper bound on tuple partial derivatives of a degree-`m` product of coordinate differences
`∏ l : Fin m, (z - x) (t l)` when `j ≤ m`. -/
theorem norm_tupleCoordDeriv_prod_sub_le {m j : ℕ} (t : Fin m → Fin d) (s : Fin j → Fin d)
    (x z : EuclideanSpace ℝ (Fin d)) (hj : j ≤ m) :
    |tupleCoordDeriv s (fun y ↦ ∏ l : Fin m, (y - x) (t l)) z| ≤
      (m.factorial : ℝ) * ‖z - x‖ ^ (m - j) := by
  have h := abs_tupleCoordDeriv_finset_prod_sub_le (Finset.univ : Finset (Fin m)) t x z s
    (by simpa using hj)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  refine h.trans ?_
  have hdesc_nat : m.descFactorial j ≤ m.factorial := by
    rw [← Nat.factorial_mul_descFactorial hj]
    exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdesc_nat) (pow_nonneg (norm_nonneg _) _)

/-- Tuple partial derivatives of order `j > m` vanish on any degree-`m` product of coordinate
differences `∏ l : Fin m, (z - x) (t l)`. -/
theorem tupleCoordDeriv_prod_sub_eq_zero_of_gt {m j : ℕ} (t : Fin m → Fin d) (s : Fin j → Fin d)
    (x z : EuclideanSpace ℝ (Fin d)) (hj : m < j) :
    tupleCoordDeriv s (fun y ↦ ∏ l : Fin m, (y - x) (t l)) z = 0 :=
  tupleCoordDeriv_finset_prod_sub_eq_zero (Finset.univ : Finset (Fin m)) t x z s
    (by simpa using hj)

end TupleCoordDeriv

/-! ### Section 3: Homogeneous Algebraic Factorization for $\mathbb{C}$-Elliptic Symbols -/

section CEllipticFactorization

private theorem isHomogeneous_det_of_degree_one {N d : ℕ}
    (M : Matrix (Fin N) (Fin N) (MvPolynomial (Fin d) ℝ))
    (hM : ∀ i j, (M i j).IsHomogeneous 1) : M.det.IsHomogeneous N := by
  rw [Matrix.det_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun π _ ↦ ?_
  have hprod : (∏ i : Fin N, M (π i) i).IsHomogeneous N := by
    simpa using MvPolynomial.IsHomogeneous.prod Finset.univ (fun i ↦ M (π i) i) (fun _ ↦ 1)
      fun i _ ↦ hM (π i) i
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h]
  · simpa using hprod
  · simpa using hprod.neg

private theorem isHomogeneous_adjugate_of_degree_one {N d : ℕ}
    (M : Matrix (Fin N) (Fin N) (MvPolynomial (Fin d) ℝ))
    (hM : ∀ i j, (M i j).IsHomogeneous 1) (i j : Fin N) :
    (M.adjugate i j).IsHomogeneous (N - 1) := by
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun π _ ↦ ?_
  have hdeg : ∑ l : Fin N, (if π l = j then (0 : ℕ) else 1) = N - 1 := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun l : Fin N ↦ if π l = j then (0 : ℕ) else 1)
      (Finset.mem_univ (π.symm j))
    simp only [Equiv.apply_symm_apply, ↓reduceIte, zero_add] at hsplit
    rw [← hsplit]
    have h1 : ∑ l ∈ Finset.univ.erase (π.symm j), (if π l = j then (0 : ℕ) else 1) =
        ∑ _l ∈ Finset.univ.erase (π.symm j), 1 :=
      Finset.sum_congr rfl fun l hl ↦ by
        have hne : π l ≠ j := fun h ↦
          (Finset.mem_erase.mp hl).1 (π.injective (by simpa using h))
        simp [hne]
    rw [h1, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  have hprod : (∏ l : Fin N, M.updateRow j (Pi.single i 1) (π l) l).IsHomogeneous (N - 1) := by
    rw [← hdeg]
    refine MvPolynomial.IsHomogeneous.prod Finset.univ _ _ fun l _ ↦ ?_
    by_cases hlj : π l = j
    · rw [hlj, Matrix.updateRow_self]
      simp only [↓reduceIte, Pi.single_apply]
      split_ifs
      · exact MvPolynomial.isHomogeneous_one (Fin d) ℝ
      · exact MvPolynomial.isHomogeneous_zero (Fin d) ℝ 0
    · rw [Matrix.updateRow_ne hlj]
      simpa [hlj] using hM (π l) l
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h]
  · simpa using hprod
  · simpa using hprod.neg

private theorem homogeneousComponent_mul_of_isHomogeneous_lt {d m N : ℕ}
    (p q : MvPolynomial (Fin d) ℝ) (hq : q.IsHomogeneous N) (hmN : m < N) :
    MvPolynomial.homogeneousComponent m (p * q) = 0 := by
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent (φ := p)]
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  have hhom : (MvPolynomial.homogeneousComponent r p * q).IsHomogeneous (r + N) :=
    (MvPolynomial.homogeneousComponent_isHomogeneous r p).mul hq
  rw [MvPolynomial.homogeneousComponent_of_mem
    ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr hhom)]
  simp [show m ≠ r + N by omega]

private theorem homogeneousComponent_mul_of_isHomogeneous {d m N : ℕ}
    (p q : MvPolynomial (Fin d) ℝ) (hq : q.IsHomogeneous N) (hNm : N ≤ m) :
    MvPolynomial.homogeneousComponent m (p * q) =
      MvPolynomial.homogeneousComponent (m - N) p * q := by
  let K := max (p.totalDegree + 1) (m - N + 1)
  have hp : p = ∑ r ∈ Finset.range K, MvPolynomial.homogeneousComponent r p := by
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent (φ := p)]
    refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun r _ hr ↦ ?_
    exact MvPolynomial.homogeneousComponent_eq_zero r p (by
      simp only [Finset.mem_range, not_lt] at hr; omega)
  conv_lhs => rw [hp]
  rw [Finset.sum_mul, map_sum]
  rw [Finset.sum_eq_single (m - N)]
  · have hhom : (MvPolynomial.homogeneousComponent (m - N) p * q).IsHomogeneous m := by
      simpa [Nat.sub_add_cancel hNm] using
        (MvPolynomial.homogeneousComponent_isHomogeneous (m - N) p).mul hq
    exact MvPolynomial.homogeneousComponent_eq_self hhom
  · intro r _ hr
    have hhom : (MvPolynomial.homogeneousComponent r p * q).IsHomogeneous (r + N) :=
      (MvPolynomial.homogeneousComponent_isHomogeneous r p).mul hq
    rw [MvPolynomial.homogeneousComponent_of_mem
      ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr hhom)]
    simp [show m ≠ r + N by omega]
  · intro hmem
    exact absurd (Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)))
      hmem

private def tupleToMultiIndex {n d : ℕ} (r : Fin n → Fin d) : Fin d →₀ ℕ :=
  ∑ a : Fin n, Finsupp.single (r a) 1

private theorem prod_X_eq_monomial_tupleToMultiIndex {n d : ℕ} (r : Fin n → Fin d) :
    (∏ a : Fin n, (MvPolynomial.X (r a) : MvPolynomial (Fin d) ℝ)) =
      MvPolynomial.monomial (tupleToMultiIndex r) 1 := by
  induction n with
  | zero =>
    simp [tupleToMultiIndex, MvPolynomial.monomial_zero']
  | succ n ih =>
    rw [Fin.prod_univ_succ, ih (fun i ↦ r i.succ), MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, mul_one]
    congr 1
    simp [tupleToMultiIndex, Fin.sum_univ_succ]

private theorem exists_tupleToMultiIndex_eq {n d : ℕ} (β : Fin d →₀ ℕ) (hβ : β.degree = n) :
    ∃ r : Fin n → Fin d, tupleToMultiIndex r = β := by
  induction n generalizing β with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    ext i
    have h0 : β i = 0 := by
      have hle : β i ≤ β.degree := by
        rw [Finsupp.degree]
        by_cases hi : i ∈ β.support
        · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
        · simp [Finsupp.notMem_support_iff.mp hi]
      omega
    simp [tupleToMultiIndex, h0]
  | succ n ih =>
    have hne : β ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hβ
      omega
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
    have hpos : 0 < β i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    let β' : Fin d →₀ ℕ := β - Finsupp.single i 1
    have hadd : Finsupp.single i 1 + β' = β := by
      ext j
      by_cases hj : j = i
      · subst hj; simp [β']; omega
      · simp [β', hj]
    have hdeg' : β'.degree = n := by
      have h := congrArg Finsupp.degree hadd
      rw [map_add] at h
      have h1 : (Finsupp.single i (1 : ℕ)).degree = 1 := by
        change ∑ j ∈ (Finsupp.single i (1 : ℕ)).support, Finsupp.single i 1 j = 1
        simp
      rw [h1] at h
      omega
    obtain ⟨r', hr'⟩ := ih β' hdeg'
    refine ⟨Fin.cons i r', ?_⟩
    rw [← hadd, ← hr']
    simp [tupleToMultiIndex, Fin.sum_univ_succ]

private def homPolyTupleCoeff {n d : ℕ} (p : MvPolynomial (Fin d) ℝ) (r : Fin n → Fin d) : ℝ :=
  p.coeff (tupleToMultiIndex r) /
    ((Finset.univ.filter fun r' : Fin n → Fin d ↦
      tupleToMultiIndex r' = tupleToMultiIndex r).card : ℝ)

private theorem homPoly_eq_sum_tupleCoeff {n d : ℕ} {p : MvPolynomial (Fin d) ℝ}
    (hp : p.IsHomogeneous n) :
    p = ∑ r : Fin n → Fin d,
      MvPolynomial.C (homPolyTupleCoeff p r) * ∏ a : Fin n, MvPolynomial.X (r a) := by
  classical
  let img : Finset (Fin d →₀ ℕ) := Finset.univ.image (tupleToMultiIndex (n := n) (d := d))
  have hfiber :
      ∑ r : Fin n → Fin d,
          MvPolynomial.C (homPolyTupleCoeff p r) * ∏ a : Fin n, MvPolynomial.X (r a) =
        ∑ β ∈ img, MvPolynomial.monomial β (p.coeff β) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := img)
      (g := tupleToMultiIndex (n := n) (d := d))
      (fun r _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ r))]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    obtain ⟨r₀, _, hr₀⟩ := Finset.mem_image.mp hβ
    have hcard_pos :
        0 < (Finset.univ.filter fun r' : Fin n → Fin d ↦ tupleToMultiIndex r' = β).card :=
      Finset.card_pos.mpr ⟨r₀, by simp [hr₀]⟩
    have hcard_ne :
        ((Finset.univ.filter fun r' : Fin n → Fin d ↦ tupleToMultiIndex r' = β).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcard_pos)
    have hconst : ∀ r ∈ Finset.univ.filter (fun r' : Fin n → Fin d ↦ tupleToMultiIndex r' = β),
        MvPolynomial.C (homPolyTupleCoeff p r) * ∏ a : Fin n, MvPolynomial.X (r a) =
          MvPolynomial.C (p.coeff β /
            ((Finset.univ.filter fun r' : Fin n → Fin d ↦ tupleToMultiIndex r' = β).card : ℝ)) *
            MvPolynomial.monomial β 1 := by
      intro r hr
      have hre : tupleToMultiIndex r = β := (Finset.mem_filter.mp hr).2
      rw [prod_X_eq_monomial_tupleToMultiIndex, homPolyTupleCoeff, hre]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
      ← map_natCast MvPolynomial.C, ← map_mul, mul_div_cancel₀ _ hcard_ne,
      MvPolynomial.C_mul_monomial, mul_one]
  rw [hfiber]
  conv_lhs => rw [p.as_sum]
  refine Finset.sum_subset ?_ fun β _ hβ ↦ ?_
  · intro β hβ
    have hdeg : β.degree = n := by
      have hsum := hp.degree_eq_sum_deg_support hβ
      rw [Finsupp.degree]
      exact hsum.symm
    obtain ⟨r, hr⟩ := exists_tupleToMultiIndex_eq β hdeg
    exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩
  · rw [MvPolynomial.notMem_support_iff.mp hβ, MvPolynomial.monomial_zero]

private def smoothSubmodule (d : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) where
  carrier := { f | ContDiff ℝ ∞ f }
  zero_mem' := by
    change ContDiff ℝ ∞ (fun _ ↦ (0 : ℝ))
    exact contDiff_const
  add_mem' {f g} hf hg := by
    change ContDiff ℝ ∞ (fun y ↦ f y + g y)
    exact hf.add hg
  smul_mem' c {f} hf := by
    change ContDiff ℝ ∞ (fun y ↦ c • f y)
    exact hf.const_smul c

private theorem mem_smoothSubmodule_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ smoothSubmodule d ↔ ContDiff ℝ ∞ f := Iff.rfl

private theorem smoothSubmodule_sum_apply {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → smoothSubmodule d) (y : EuclideanSpace ℝ (Fin d)) :
    (∑ i ∈ s, f i).val y = ∑ i ∈ s, (f i).val y := by
  have h : (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := map_sum (smoothSubmodule d).subtype f s
  rw [h, Finset.sum_apply]

private def coordDerivEnd (d : ℕ) (i : Fin d) : Module.End ℝ (smoothSubmodule d) where
  toFun f := ⟨coordDeriv i f.val,
    mem_smoothSubmodule_iff.mpr (contDiff_coordDeriv (mem_smoothSubmodule_iff.mp f.property) i)⟩
  map_add' f g := Subtype.ext <| funext fun x ↦
    coordDeriv_add ((mem_smoothSubmodule_iff.mp f.property).differentiable (by simp) x)
      ((mem_smoothSubmodule_iff.mp g.property).differentiable (by simp) x) i
  map_smul' c f := Subtype.ext <| funext fun x ↦ coordDeriv_smul_const c f.val i x

private theorem matrix_mul_actVec {N k : ℕ} {R M : Type*} [CommSemiring R] [AddCommGroup M]
    [Module R M] (S : Subalgebra R (Module.End R M)) (P : Matrix (Fin N) (Fin k) S)
    (Q : Matrix (Fin k) (Fin N) S) (u : Fin N → M) (i : Fin N) :
    ∑ l : Fin N, S.val ((P * Q) i l) (u l) =
      ∑ j : Fin k, S.val (P i j) (∑ l : Fin N, S.val (Q j l) (u l)) := by
  simp only [Matrix.mul_apply, map_sum, map_mul, LinearMap.sum_apply, mul_apply_eq_comp]
  rw [Finset.sum_comm]

private theorem eval_prod_X_smooth {d : ℕ}
    (S : Subalgebra ℝ (Module.End ℝ (smoothSubmodule d)))
    (evS : MvPolynomial (Fin d) ℝ →+* S)
    (hX : ∀ i : Fin d, S.val (evS (MvPolynomial.X i)) = coordDerivEnd d i) :
    ∀ {n : ℕ} (t : Fin n → Fin d) (f : smoothSubmodule d),
      (S.val (evS (∏ a : Fin n, MvPolynomial.X (t a))) f).val = tupleCoordDeriv t f.val
  | 0, t, f => by simp
  | n + 1, t, f => by
    rw [Fin.prod_univ_succ, RingHom.map_mul, map_mul S.val, mul_apply_eq_comp, hX (t 0)]
    change coordDeriv (t 0) (S.val (evS (∏ a : Fin n, MvPolynomial.X (t a.succ))) f).val = _
    rw [eval_prod_X_smooth S evS hX (fun i ↦ t i.succ) f, tupleCoordDeriv_succ]
    rfl

/-- Homogeneous algebraic differential factorization for $\mathbb{C}$-elliptic operators: for any
$\mathbb{C}$-elliptic constant-coefficient homogeneous first-order symbol
`A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)`, there exist an order `m ≥ 1` and constant
continuous linear maps `L s r : W →L[ℝ] V` expressing every `m`-th order tuple coordinate
derivative of every `C^∞` map `u : EuclideanSpace ℝ (Fin d) → V` as a linear combination of
`(m - 1)`-th order tuple coordinate derivatives of `firstOrderApply A u`. -/
theorem exists_cElliptic_tupleCoordDeriv_factorization {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A) :
    ∃ (m : ℕ) (L : (Fin m → Fin d) → (Fin (m - 1) → Fin d) → (W →L[ℝ] V)),
      1 ≤ m ∧
      ∀ (u : EuclideanSpace ℝ (Fin d) → V), ContDiff ℝ ∞ u →
        ∀ (s : Fin m → Fin d) (z : EuclideanSpace ℝ (Fin d)),
          tupleCoordDeriv s u z =
            ∑ r : Fin (m - 1) → Fin d, L s r (tupleCoordDeriv r (firstOrderApply A u) z) := by
  classical
  let N := Module.finrank ℝ V
  let k := Module.finrank ℝ W
  by_cases hN : N = 0
  · have hsub : Subsingleton V := Module.finrank_zero_iff.mp hN
    exact ⟨1, 0, le_rfl, fun _ _ _ _ ↦ Subsingleton.elim _ _⟩
  by_cases hd : d = 0
  · subst hd
    exact ⟨1, 0, le_rfl, fun _ _ s _ ↦ Fin.elim0 (s 0)⟩
  let bE := EuclideanSpace.basisFun (Fin d) ℝ
  let bV := stdOrthonormalBasis ℝ V
  let bW := stdOrthonormalBasis ℝ W
  let aCoeff : Fin d → Fin k → Fin N → ℝ := fun i j l ↦ ⟪bW j, A (bE i) (bV l)⟫_ℝ
  let M_mv : Matrix (Fin k) (Fin N) (MvPolynomial (Fin d) ℝ) :=
    Matrix.of fun j l ↦ ∑ i : Fin d, MvPolynomial.C (aCoeff i j l) * MvPolynomial.X i
  have hM_hom : ∀ j l, (M_mv j l).IsHomogeneous 1 := fun j l ↦ by
    dsimp only [M_mv]
    exact MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun i _ ↦
      MvPolynomial.isHomogeneous_C_mul_X (aCoeff i j l) i
  let I : Ideal (MvPolynomial (Fin d) ℝ) :=
    Ideal.span (Set.range fun σ : Fin N ↪ Fin k ↦ (M_mv.submatrix σ id).det)
  have hzeroLocus : MvPolynomial.zeroLocus ℂ I ⊆ {(0 : Fin d → ℂ)} := by
    intro z hz
    rw [Set.mem_singleton_iff]
    by_contra hz0
    obtain ⟨σ, hσ⟩ := (isCEllipticSymbol_iff_exists_det_submatrix_ne_zero bE bV bW A).mp hA z hz0
    have hdet0 : (MvPolynomial.aeval z).toRingHom ((M_mv.submatrix σ id).det) = 0 :=
      (MvPolynomial.mem_zeroLocus_iff.mp hz) _ (Ideal.subset_span (Set.mem_range_self σ))
    rw [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map] at hdet0
    have hmap : M_mv.map (MvPolynomial.aeval z).toRingHom =
        Matrix.of fun j l ↦ ∑ i : Fin d, z i * (aCoeff i j l : ℂ) := by
      ext j l
      simp only [M_mv, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        Complex.coe_algebraMap]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hmap] at hdet0
    exact hσ hdet0
  have hm_ex : ∀ i : Fin d, ∃ n : ℕ, (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) ^ n ∈ I := by
    intro i
    change (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) ∈ I.radical
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (k := ℝ) (K := ℂ),
      MvPolynomial.mem_vanishingIdeal_iff]
    intro z hz
    obtain rfl := Set.mem_singleton_iff.mp (hzeroLocus hz)
    simp
  choose mVec hmVec using hm_ex
  let m : ℕ := ∑ i : Fin d, mVec i + 1
  have hm1 : 1 ≤ m := Nat.le_add_left 1 _
  have hmono_mem (s : Fin m → Fin d) :
      (∏ a : Fin m, (MvPolynomial.X (s a) : MvPolynomial (Fin d) ℝ)) ∈ I := by
    let cnt : Fin d → ℕ := fun i ↦ (Finset.univ.filter fun a : Fin m ↦ s a = i).card
    have hsum_cnt : ∑ i : Fin d, cnt i = m := by
      have h := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin m))
        (Finset.univ : Finset (Fin d)) s
      simpa [cnt] using h
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin d, mVec i ≤ cnt i := by
      by_contra! hall
      have hsum : ∑ i : Fin d, (cnt i + 1) ≤ ∑ i : Fin d, mVec i :=
        Finset.sum_le_sum fun i _ ↦ hall i
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one,
        hsum_cnt] at hsum
      omega
    have hprod_eq : (∏ a : Fin m, (MvPolynomial.X (s a) : MvPolynomial (Fin d) ℝ)) =
        ∏ i : Fin d, (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) ^ (cnt i) := by
      rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := s)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Finset.prod_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2], Finset.prod_const]
    have hfact : (∏ i : Fin d, (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) ^ (cnt i)) =
        ((MvPolynomial.X i₀ : MvPolynomial (Fin d) ℝ) ^ (cnt i₀ - mVec i₀) *
          ∏ i ∈ Finset.univ.erase i₀, (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) ^ (cnt i)) *
          (MvPolynomial.X i₀ : MvPolynomial (Fin d) ℝ) ^ (mVec i₀) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
        show (MvPolynomial.X i₀ : MvPolynomial (Fin d) ℝ) ^ (cnt i₀) =
          (MvPolynomial.X i₀) ^ (cnt i₀ - mVec i₀) * (MvPolynomial.X i₀) ^ (mVec i₀) from by
            rw [← pow_add, Nat.sub_add_cancel hi₀]]
      ring
    rw [hprod_eq, hfact]
    exact I.mul_mem_left _ (hmVec i₀)
  have hNm : N ≤ m := by
    by_contra hlt
    push Not at hlt
    let s0 : Fin m → Fin d := fun _ ↦ ⟨0, Nat.pos_of_ne_zero hd⟩
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hmono_mem s0)
    have hhom_s0 :
        (∏ a : Fin m, (MvPolynomial.X (s0 a) : MvPolynomial (Fin d) ℝ)).IsHomogeneous m := by
      simpa using MvPolynomial.IsHomogeneous.prod Finset.univ
        (fun a : Fin m ↦ (MvPolynomial.X (s0 a) : MvPolynomial (Fin d) ℝ)) (fun _ ↦ 1)
        fun a _ ↦ MvPolynomial.isHomogeneous_X ℝ (s0 a)
    have hcomp := congrArg (MvPolynomial.homogeneousComponent m) hc
    rw [map_sum, MvPolynomial.homogeneousComponent_eq_self hhom_s0] at hcomp
    have hzero : ∑ σ : Fin N ↪ Fin k,
        MvPolynomial.homogeneousComponent m (c σ * (M_mv.submatrix σ id).det) = 0 :=
      Finset.sum_eq_zero fun σ _ ↦
        homogeneousComponent_mul_of_isHomogeneous_lt (c σ) _
          (isHomogeneous_det_of_degree_one (M_mv.submatrix σ id) fun i j ↦ hM_hom (σ i) j) hlt
    rw [hzero] at hcomp
    have hne : (∏ a : Fin m, (MvPolynomial.X (s0 a) : MvPolynomial (Fin d) ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun a _ ↦ MvPolynomial.X_ne_zero (s0 a)
    exact hne hcomp.symm
  have hQ_ex (s : Fin m → Fin d) :
      ∃ Q : Matrix (Fin N) (Fin k) (MvPolynomial (Fin d) ℝ),
        (∀ i j, (Q i j).IsHomogeneous (m - 1)) ∧
        Q * M_mv = (∏ a : Fin m, (MvPolynomial.X (s a) : MvPolynomial (Fin d) ℝ)) •
          (1 : Matrix (Fin N) (Fin N) (MvPolynomial (Fin d) ℝ)) := by
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hmono_mem s)
    let q : (Fin N ↪ Fin k) → MvPolynomial (Fin d) ℝ :=
      fun σ ↦ MvPolynomial.homogeneousComponent (m - N) (c σ)
    have hq_sum : ∑ σ : Fin N ↪ Fin k, q σ * (M_mv.submatrix σ id).det =
        ∏ a : Fin m, (MvPolynomial.X (s a) : MvPolynomial (Fin d) ℝ) := by
      have hhom_s :
          (∏ a : Fin m, (MvPolynomial.X (s a) : MvPolynomial (Fin d) ℝ)).IsHomogeneous m := by
        simpa using MvPolynomial.IsHomogeneous.prod Finset.univ
          (fun a : Fin m ↦ (MvPolynomial.X (s a) : MvPolynomial (Fin d) ℝ)) (fun _ ↦ 1)
          fun a _ ↦ MvPolynomial.isHomogeneous_X ℝ (s a)
      have hcomp := congrArg (MvPolynomial.homogeneousComponent m) hc
      rw [map_sum, MvPolynomial.homogeneousComponent_eq_self hhom_s] at hcomp
      rw [← hcomp]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      exact (homogeneousComponent_mul_of_isHomogeneous (c σ) _
        (isHomogeneous_det_of_degree_one (M_mv.submatrix σ id) fun i j ↦ hM_hom (σ i) j) hNm).symm
    let Emat : (Fin N ↪ Fin k) → Matrix (Fin N) (Fin k) (MvPolynomial (Fin d) ℝ) :=
      fun σ ↦ Matrix.of fun i j ↦ ∑ l : Fin N,
        if σ l = j then (M_mv.submatrix σ id).adjugate i l else 0
    have hE_hom (σ : Fin N ↪ Fin k) (i : Fin N) (j : Fin k) :
        (Emat σ i j).IsHomogeneous (N - 1) := by
      dsimp only [Emat, Matrix.of_apply]
      refine MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun l _ ↦ ?_
      split_ifs
      · exact isHomogeneous_adjugate_of_degree_one (M_mv.submatrix σ id)
          (fun r c ↦ hM_hom (σ r) c) i l
      · exact MvPolynomial.isHomogeneous_zero (Fin d) ℝ (N - 1)
    have hE_mul (σ : Fin N ↪ Fin k) :
        Emat σ * M_mv = (M_mv.submatrix σ id).det •
          (1 : Matrix (Fin N) (Fin N) (MvPolynomial (Fin d) ℝ)) := by
      apply Matrix.ext; intro i i'
      simp only [Matrix.mul_apply, Emat, Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hinner : ∀ l : Fin N,
          ∑ j : Fin k, (if σ l = j then (M_mv.submatrix σ id).adjugate i l else 0) * M_mv j i' =
            (M_mv.submatrix σ id).adjugate i l * M_mv (σ l) i' := fun l ↦ by
        simp [ite_mul, zero_mul]
      simp_rw [hinner]
      change ((M_mv.submatrix σ id).adjugate * (M_mv.submatrix σ id)) i i' = _
      rw [Matrix.adjugate_mul]
    refine ⟨∑ σ : Fin N ↪ Fin k, q σ • Emat σ, ?_, ?_⟩
    · intro i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ ↦ ?_
      have hdeg : (m - N) + (N - 1) = m - 1 := by omega
      rw [← hdeg]
      exact (MvPolynomial.homogeneousComponent_isHomogeneous (m - N) (c σ)).mul (hE_hom σ i j)
    · rw [Matrix.sum_mul]
      simp_rw [Matrix.smul_mul, hE_mul, smul_smul]
      rw [← Finset.sum_smul, hq_sum]
  choose Q hQ_hom hQ_mul using hQ_ex
  let Ccoeff : (Fin m → Fin d) → (Fin (m - 1) → Fin d) → Fin N → Fin k → ℝ :=
    fun s r i j ↦ homPolyTupleCoeff (Q s i j) r
  let L : (Fin m → Fin d) → (Fin (m - 1) → Fin d) → (W →L[ℝ] V) :=
    fun s r ↦ ∑ i : Fin N, ∑ j : Fin k,
      Ccoeff s r i j • ContinuousLinearMap.smulRight (innerSL ℝ (bW j)) (bV i)
  refine ⟨m, L, hm1, fun u hu s z ↦ ?_⟩
  let D : Fin d → Module.End ℝ (smoothSubmodule d) := coordDerivEnd d
  have hcomm : (Set.range D).Pairwise Commute := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    ext f x
    exact coordDeriv_comm (mem_smoothSubmodule_iff.mp f.property) i j x
  let S := Algebra.adjoin ℝ (Set.range D)
  let _ : IsMulCommutative S := Algebra.isMulCommutative_adjoin ℝ hcomm
  let _ : CommRing S := { mul_comm := mul_comm }
  let evS : MvPolynomial (Fin d) ℝ →+* S :=
    (MvPolynomial.aeval (R := ℝ) (S₁ := S)
      fun i ↦ ⟨D i, Algebra.subset_adjoin (Set.mem_range_self i)⟩).toRingHom
  have hX : ∀ i : Fin d, S.val (evS (MvPolynomial.X i)) = coordDerivEnd d i := fun i ↦ by
    simp [evS, D]
  let u_coord : Fin N → smoothSubmodule d :=
    fun l ↦ ⟨fun y ↦ ⟪bV l, u y⟫_ℝ,
      mem_smoothSubmodule_iff.mpr ((innerSL ℝ (bV l)).contDiff.comp hu)⟩
  let Au_coord : Fin k → smoothSubmodule d :=
    fun j ↦ ⟨fun y ↦ ⟪bW j, firstOrderApply A u y⟫_ℝ,
      mem_smoothSubmodule_iff.mpr
        ((innerSL ℝ (bW j)).contDiff.comp (contDiff_firstOrderApply A hu))⟩
  have hM_act (j : Fin k) :
      ∑ l : Fin N, S.val (evS (M_mv j l)) (u_coord l) = Au_coord j := by
    ext y
    have hterm (l : Fin N) :
        (S.val (evS (M_mv j l)) (u_coord l)).val y =
          ∑ i : Fin d, aCoeff i j l * ⟪bV l, coordDeriv i u y⟫_ℝ := by
      have hevM : evS (M_mv j l) = ∑ i : Fin d,
          algebraMap ℝ S (aCoeff i j l) *
            ⟨D i, Algebra.subset_adjoin (Set.mem_range_self i)⟩ := by
        simp [evS, M_mv, map_sum, map_mul]
      rw [hevM, map_sum, LinearMap.sum_apply, smoothSubmodule_sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul S.val, mul_apply_eq_comp]
      change aCoeff i j l * coordDeriv i (fun x ↦ ⟪bV l, u x⟫_ℝ) y = _
      rw [show (fun x ↦ ⟪bV l, u x⟫_ℝ) = (innerSL ℝ (bV l)) ∘ u by rfl,
        ← coordDeriv_comp_clm (innerSL ℝ (bV l)) (hu.differentiable (by simp) y) i]
      rfl
    rw [smoothSubmodule_sum_apply]
    simp_rw [hterm]
    change (∑ l : Fin N, ∑ i : Fin d, aCoeff i j l * ⟪bV l, coordDeriv i u y⟫_ℝ) =
      ⟪bW j, firstOrderApply A u y⟫_ℝ
    rw [Finset.sum_comm, firstOrderApply_eq_sum bE A u y, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_rhs => rw [← bV.sum_repr' (fderiv ℝ u y (bE i))]
    simp only [map_sum, map_smul, inner_sum, real_inner_smul_right, aCoeff, coordDeriv_apply]
    exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  have hcoord (i : Fin N) :
      ⟪bV i, tupleCoordDeriv s u z⟫_ℝ =
        ∑ r : Fin (m - 1) → Fin d, ∑ j : Fin k,
          Ccoeff s r i j * ⟪bW j, tupleCoordDeriv r (firstOrderApply A u) z⟫_ℝ := by
    have hmat := matrix_mul_actVec S ((Q s).map evS) (M_mv.map evS) u_coord i
    have hprod : (Q s).map evS * M_mv.map evS = ((Q s) * M_mv).map evS :=
      (Matrix.map_mul (f := evS)).symm
    rw [hprod, hQ_mul s] at hmat
    have hlhs : (∑ l : Fin N, S.val ((((∏ a : Fin m,
        (MvPolynomial.X (s a) : MvPolynomial (Fin d) ℝ)) •
          (1 : Matrix (Fin N) (Fin N) (MvPolynomial (Fin d) ℝ))).map evS) i l) (u_coord l)).val z =
        ⟪bV i, tupleCoordDeriv s u z⟫_ℝ := by
      rw [Finset.sum_eq_single i]
      · simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
        rw [eval_prod_X_smooth S evS hX s (u_coord i)]
        exact tupleCoordDeriv_comp_clm (innerSL ℝ (bV i)) hu s z
      · intro l _ hli
        simp [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_ne (Ne.symm hli)]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hrhs : (∑ j : Fin k, S.val (((Q s).map evS) i j)
          (∑ l : Fin N, S.val ((M_mv.map evS) j l) (u_coord l))).val z =
        ∑ r : Fin (m - 1) → Fin d, ∑ j : Fin k,
          Ccoeff s r i j * ⟪bW j, tupleCoordDeriv r (firstOrderApply A u) z⟫_ℝ := by
      simp_rw [Matrix.map_apply, hM_act]
      rw [smoothSubmodule_sum_apply]
      have hQj (j : Fin k) :
          (S.val (evS (Q s i j)) (Au_coord j)).val z =
            ∑ r : Fin (m - 1) → Fin d,
              Ccoeff s r i j * ⟪bW j, tupleCoordDeriv r (firstOrderApply A u) z⟫_ℝ := by
        conv_lhs => rw [homPoly_eq_sum_tupleCoeff (hQ_hom s i j)]
        rw [map_sum, map_sum S.val, LinearMap.sum_apply, smoothSubmodule_sum_apply]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [RingHom.map_mul, map_mul S.val, mul_apply_eq_comp]
        have hC : S.val (evS (MvPolynomial.C (Ccoeff s r i j))) =
            algebraMap ℝ (Module.End ℝ (smoothSubmodule d)) (Ccoeff s r i j) := by
          simp [evS]
        rw [hC, Module.algebraMap_end_apply]
        change Ccoeff s r i j *
          (S.val (evS (∏ a : Fin (m - 1), MvPolynomial.X (r a))) (Au_coord j)).val z = _
        rw [eval_prod_X_smooth S evS hX r (Au_coord j)]
        congr 1
        exact tupleCoordDeriv_comp_clm (innerSL ℝ (bW j)) (contDiff_firstOrderApply A hu) r z
      simp_rw [hQj]
      rw [Finset.sum_comm]
    rw [← hlhs, ← hrhs]
    exact congrArg (fun f : smoothSubmodule d ↦ f.val z) hmat
  conv_lhs => rw [← bV.sum_repr' (tupleCoordDeriv s u z)]
  simp_rw [hcoord, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [L, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]

end CEllipticFactorization

end PaperLib.OperatorBV

end
