/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Riemannian Geodesic Distance and Bounded Distortion on Euclidean Space

This module defines the quadratic form `Geometry.matrixQuadForm` induced by a real `m × m`
matrix on `EuclideanSpace ℝ (Fin m)`, the pointwise Riemannian speed `Geometry.riemannianSpeed`,
the curve length functional `Geometry.riemannianPathLength` over `[0, 1]`, and the geodesic
distance `Geometry.riemannianDist` defined as the infimum of curve lengths over `C^1` paths
joining two endpoints. Under uniform positive-definite matrix bounds `μ • 1 ≤ M z ≤ L • 1`
(`0 < μ ≤ L`) for a continuous metric field `M`, we prove the pseudometric axioms, bilipschitz
equivalence with the Euclidean metric with constants `√μ` and `√L`, and two-sided bounded
distortion between any two uniformly elliptic metric fields `M₁` and `M₂`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Geometry.matrixQuadForm`, `Geometry.matrixQuadForm_def`, `Geometry.matrixQuadForm_apply`,
  `Geometry.matrixQuadForm_zero`, `Geometry.matrixQuadForm_one`, `Geometry.matrixQuadForm_smul`,
  `Geometry.matrixQuadForm_smul_left`, `Geometry.matrixQuadForm_neg`,
  `Geometry.matrixQuadForm_nonneg_of_posSemidef`: quadratic form `vᵀ A v` on `ℝ^m`.
* `Geometry.riemannianSpeed`, `Geometry.riemannianSpeed_def`, `Geometry.riemannianSpeed_apply`,
  `Geometry.riemannianSpeed_nonneg`, `Geometry.riemannianSpeed_zero`,
  `Geometry.riemannianSpeed_smul`, `Geometry.riemannianSpeed_neg`,
  `Geometry.sqrt_mul_norm_le_riemannianSpeed`, `Geometry.riemannianSpeed_le_sqrt_mul_norm`:
  pointwise Riemannian speed `√(vᵀ M(x) v)`.
* `Geometry.riemannianPathLength`, `Geometry.riemannianPathLength_def`,
  `Geometry.riemannianPathLength_apply`, `Geometry.riemannianPathLength_nonneg`,
  `Geometry.riemannianPathLength_const`, `Geometry.riemannianPathLength_rev`:
  path length functional `∫ s in 0..1, √(γ'(s)ᵀ M(γ(s)) γ'(s))`.
* `Geometry.riemannianDist`, `Geometry.riemannianDist_def`, `Geometry.riemannianDist_nonneg`,
  `Geometry.riemannianDist_self`, `Geometry.riemannianDist_comm`,
  `Geometry.riemannianDist_triangle`: geodesic distance on `(ℝ^m, M)`.
* `Geometry.sqrt_mul_norm_le_riemannianDist`, `Geometry.riemannianDist_le_sqrt_mul_norm`:
  bilipschitz equivalence with the Euclidean distance.
* `Geometry.riemannianDist_bounded_distortion`, `Geometry.riemannianDist_div_bounded_distortion`:
  two-sided metric distortion bounds between uniformly elliptic metric fields.

## References

* Leo Kozachkov, Patrick M. Wensing, Jean-Jacques Slotine, *Generalization in Supervised
  Learning Through Riemannian Contraction*, arXiv:2201.06656 (2022) (source licensed under CC BY
  4.0).
-/

public section

namespace Geometry

/-! ### Quadratic forms on `EuclideanSpace ℝ (Fin m)` -/

/-- Quadratic form `vᵀ A v` induced by a real `m × m` matrix `A` on
`EuclideanSpace ℝ (Fin m)`. -/
@[expose] def matrixQuadForm {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) : ℝ := dotProduct v.ofLp (Matrix.mulVec A v.ofLp)

theorem matrixQuadForm_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    matrixQuadForm A = fun v ↦ dotProduct v.ofLp (Matrix.mulVec A v.ofLp) := rfl

@[simp] theorem matrixQuadForm_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    matrixQuadForm A v = dotProduct v.ofLp (Matrix.mulVec A v.ofLp) := rfl

theorem matrixQuadForm_zero {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    matrixQuadForm (0 : Matrix (Fin m) (Fin m) ℝ) v = 0 := by simp [matrixQuadForm_apply]

theorem matrixQuadForm_one {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    matrixQuadForm (1 : Matrix (Fin m) (Fin m) ℝ) v = ‖v‖ ^ 2 := by
  rw [matrixQuadForm_apply, Matrix.one_mulVec, PiLp.norm_sq_eq_of_L2]; simp [dotProduct, sq]

theorem matrixQuadForm_smul {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin m)) : matrixQuadForm A (c • v) = c ^ 2 * matrixQuadForm A v := by
  simp only [matrixQuadForm_apply, WithLp.ofLp_smul, Matrix.mulVec_smul,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring

theorem matrixQuadForm_smul_left {m : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) : matrixQuadForm (c • A) v = c * matrixQuadForm A v := by
  simp [matrixQuadForm_apply, Matrix.smul_mulVec]

theorem matrixQuadForm_neg {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) : matrixQuadForm A (-v) = matrixQuadForm A v := by
  simpa using matrixQuadForm_smul A (-1) v

theorem matrixQuadForm_nonneg_of_posSemidef {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosSemidef) (v : EuclideanSpace ℝ (Fin m)) : 0 ≤ matrixQuadForm A v := by
  simpa [matrixQuadForm_apply] using hA.dotProduct_mulVec_nonneg v.ofLp

private theorem continuous_matrixQuadForm {m : ℕ} {α : Type*} [TopologicalSpace α]
    {M : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} (hM : Continuous M)
    {γ w : α → EuclideanSpace ℝ (Fin m)} (hγ : Continuous γ) (hw : Continuous w) :
    Continuous fun s ↦ matrixQuadForm (M (γ s)) (w s) := by
  have hofLp : ∀ i : Fin m, Continuous fun s ↦ (w s).ofLp i := fun i ↦
    (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp hw)
  have hentry : ∀ i j : Fin m, Continuous fun s ↦ M (γ s) i j := fun i j ↦
    (continuous_apply j).comp ((continuous_apply i).comp (hM.comp hγ))
  have hsum : ∀ (S : Finset (Fin m)) (f : Fin m → α → ℝ),
      (∀ i, Continuous (f i)) → Continuous fun s ↦ ∑ i ∈ S, f i s := by
    intro S f hf
    induction S using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih => simp only [Finset.sum_insert ha]; exact (hf a).add ih
  simp only [matrixQuadForm_apply, dotProduct, Matrix.mulVec]
  exact hsum Finset.univ (fun i s ↦ (w s).ofLp i * ∑ j : Fin m, M (γ s) i j * (w s).ofLp j)
    fun i ↦ (hofLp i).mul (hsum Finset.univ (fun j s ↦ M (γ s) i j * (w s).ofLp j)
      fun j ↦ (hentry i j).mul (hofLp j))

/-! ### Pointwise Riemannian speed -/

/-- Pointwise Riemannian speed `√(vᵀ M(x) v)` of a tangent vector `v` at `x` with respect to
the matrix-valued metric field `M`. -/
@[expose] noncomputable def riemannianSpeed {m : ℕ}
    (M : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (x v : EuclideanSpace ℝ (Fin m)) : ℝ := Real.sqrt (matrixQuadForm (M x) v)

theorem riemannianSpeed_def {m : ℕ}
    (M : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ) :
    riemannianSpeed M = fun x v ↦ Real.sqrt (matrixQuadForm (M x) v) := rfl

@[simp] theorem riemannianSpeed_apply {m : ℕ}
    (M : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (x v : EuclideanSpace ℝ (Fin m)) :
    riemannianSpeed M x v = Real.sqrt (matrixQuadForm (M x) v) := rfl

theorem riemannianSpeed_nonneg {m : ℕ}
    (M : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (x v : EuclideanSpace ℝ (Fin m)) : 0 ≤ riemannianSpeed M x v := Real.sqrt_nonneg _

theorem riemannianSpeed_zero {m : ℕ}
    (M : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    riemannianSpeed M x 0 = 0 := by simp [riemannianSpeed_apply]

theorem riemannianSpeed_smul {m : ℕ}
    (M : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (c : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    riemannianSpeed M x (c • v) = |c| * riemannianSpeed M x v := by
  rw [riemannianSpeed_apply, matrixQuadForm_smul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, riemannianSpeed_apply]

theorem riemannianSpeed_neg {m : ℕ}
    (M : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (x v : EuclideanSpace ℝ (Fin m)) : riemannianSpeed M x (-v) = riemannianSpeed M x v := by
  rw [riemannianSpeed_apply, matrixQuadForm_neg, riemannianSpeed_apply]

theorem sqrt_mul_norm_le_riemannianSpeed {m : ℕ}
    {M : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} {μ : ℝ} (hμ : 0 ≤ μ)
    (hlower : ∀ z v, μ * ‖v‖ ^ 2 ≤ matrixQuadForm (M z) v)
    (x v : EuclideanSpace ℝ (Fin m)) : Real.sqrt μ * ‖v‖ ≤ riemannianSpeed M x v := by
  calc Real.sqrt μ * ‖v‖
    _ = Real.sqrt μ * Real.sqrt (‖v‖ ^ 2) := by rw [Real.sqrt_sq (norm_nonneg v)]
    _ = Real.sqrt (μ * ‖v‖ ^ 2) := (Real.sqrt_mul hμ _).symm
    _ ≤ Real.sqrt (matrixQuadForm (M x) v) := Real.sqrt_le_sqrt (hlower x v)

theorem riemannianSpeed_le_sqrt_mul_norm {m : ℕ}
    {M : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hupper : ∀ z v, matrixQuadForm (M z) v ≤ L * ‖v‖ ^ 2)
    (x v : EuclideanSpace ℝ (Fin m)) : riemannianSpeed M x v ≤ Real.sqrt L * ‖v‖ := by
  calc riemannianSpeed M x v
    _ ≤ Real.sqrt (L * ‖v‖ ^ 2) := Real.sqrt_le_sqrt (hupper x v)
    _ = Real.sqrt L * Real.sqrt (‖v‖ ^ 2) := Real.sqrt_mul hL _
    _ = Real.sqrt L * ‖v‖ := by rw [Real.sqrt_sq (norm_nonneg v)]

private theorem continuous_riemannianSpeed {m : ℕ} {α : Type*} [TopologicalSpace α]
    {M : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} (hM : Continuous M)
    {γ w : α → EuclideanSpace ℝ (Fin m)} (hγ : Continuous γ) (hw : Continuous w) :
    Continuous fun s ↦ riemannianSpeed M (γ s) (w s) :=
  (continuous_matrixQuadForm hM hγ hw).sqrt

/-! ### Riemannian path length and geodesic distance -/

/-- Path length `∫ s in 0..1, √(γ'(s)ᵀ M(γ(s)) γ'(s))` of a curve
`γ : ℝ → EuclideanSpace ℝ (Fin m)` over `[0, 1]`. -/
@[expose] noncomputable def riemannianPathLength {m : ℕ}
    (M : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ s in (0 : ℝ)..1, riemannianSpeed M (γ s) (deriv γ s)

theorem riemannianPathLength_def {m : ℕ}
    (M : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ) :
    riemannianPathLength M =
      fun γ ↦ ∫ s in (0 : ℝ)..1, riemannianSpeed M (γ s) (deriv γ s) := rfl

theorem riemannianPathLength_apply {m : ℕ}
    (M : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin m)) :
    riemannianPathLength M γ =
      ∫ s in (0 : ℝ)..1, riemannianSpeed M (γ s) (deriv γ s) := rfl

theorem riemannianPathLength_nonneg {m : ℕ}
    (M : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin m)) : 0 ≤ riemannianPathLength M γ :=
  intervalIntegral.integral_nonneg zero_le_one fun s _ ↦
    riemannianSpeed_nonneg M (γ s) (deriv γ s)

@[simp] theorem riemannianPathLength_const {m : ℕ}
    (M : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    riemannianPathLength M (fun _ ↦ x) = 0 := by simp [riemannianPathLength_apply]

theorem riemannianPathLength_rev {m : ℕ}
    (M : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    {γ : ℝ → EuclideanSpace ℝ (Fin m)} (hγ : Differentiable ℝ γ) :
    riemannianPathLength M (fun s ↦ γ (1 - s)) = riemannianPathLength M γ := by
  have hderiv : ∀ s : ℝ, deriv (fun t ↦ γ (1 - t)) s = -deriv γ (1 - s) := fun s ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun t ↦ γ (1 - t)) ((-1 : ℝ) • deriv γ (1 - s)) s :=
      hγ.differentiableAt.hasDerivAt.scomp s h1
    simpa using h2.deriv
  simp only [riemannianPathLength_apply, hderiv, riemannianSpeed_neg]
  simpa using intervalIntegral.integral_comp_sub_left
    (fun u ↦ riemannianSpeed M (γ u) (deriv γ u)) (1 : ℝ) (a := (0 : ℝ)) (b := (1 : ℝ))

/-- Geodesic distance on `(ℝ^m, M)`, defined as the infimum of `riemannianPathLength M γ`
over `C^1` curves `γ : ℝ → EuclideanSpace ℝ (Fin m)` with `γ 0 = x` and `γ 1 = y`. -/
@[expose] noncomputable def riemannianDist {m : ℕ}
    (M : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (x y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  sInf { L : ℝ | ∃ γ : ℝ → EuclideanSpace ℝ (Fin m),
    ContDiff ℝ 1 γ ∧ γ 0 = x ∧ γ 1 = y ∧ L = riemannianPathLength M γ }

theorem riemannianDist_def {m : ℕ}
    (M : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (x y : EuclideanSpace ℝ (Fin m)) :
    riemannianDist M x y = sInf { L : ℝ | ∃ γ : ℝ → EuclideanSpace ℝ (Fin m),
      ContDiff ℝ 1 γ ∧ γ 0 = x ∧ γ 1 = y ∧ L = riemannianPathLength M γ } := rfl

private abbrev PathLengthSet {m : ℕ}
    (M : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (x y : EuclideanSpace ℝ (Fin m)) : Set ℝ :=
  { L : ℝ | ∃ γ : ℝ → EuclideanSpace ℝ (Fin m),
    ContDiff ℝ 1 γ ∧ γ 0 = x ∧ γ 1 = y ∧ L = riemannianPathLength M γ }

private def lineCurve {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) (s : ℝ) :
    EuclideanSpace ℝ (Fin m) := (1 - s) • x + s • y

private theorem contDiff_lineCurve {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) :
    ContDiff ℝ 1 (lineCurve x y) :=
  ((contDiff_const.sub contDiff_id).smul contDiff_const).add (contDiff_id.smul contDiff_const)

private theorem deriv_lineCurve {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) (s : ℝ) :
    deriv (lineCurve x y) s = y - x :=
  ((((hasDerivAt_id s).const_sub (1 : ℝ)).smul_const x).add
    ((hasDerivAt_id s).smul_const y)).congr_deriv (by simp [sub_eq_add_neg, add_comm]) |>.deriv

private theorem pathLengthSet_nonempty {m : ℕ}
    (M : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (x y : EuclideanSpace ℝ (Fin m)) : (PathLengthSet M x y).Nonempty :=
  ⟨riemannianPathLength M (lineCurve x y), lineCurve x y,
    contDiff_lineCurve x y, by simp [lineCurve], by simp [lineCurve], rfl⟩

private theorem pathLengthSet_bddBelow {m : ℕ}
    (M : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (x y : EuclideanSpace ℝ (Fin m)) : BddBelow (PathLengthSet M x y) :=
  ⟨0, by rintro _ ⟨γ, _, _, _, rfl⟩; exact riemannianPathLength_nonneg M γ⟩

private theorem riemannianDist_le_pathLength {m : ℕ}
    (M : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    {x y : EuclideanSpace ℝ (Fin m)} {γ : ℝ → EuclideanSpace ℝ (Fin m)}
    (hγ : ContDiff ℝ 1 γ) (h0 : γ 0 = x) (h1 : γ 1 = y) :
    riemannianDist M x y ≤ riemannianPathLength M γ :=
  csInf_le (pathLengthSet_bddBelow M x y) ⟨γ, hγ, h0, h1, rfl⟩

theorem riemannianDist_nonneg {m : ℕ}
    (M : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (x y : EuclideanSpace ℝ (Fin m)) : 0 ≤ riemannianDist M x y := by
  refine le_csInf (pathLengthSet_nonempty M x y) ?_
  rintro _ ⟨γ, _, _, _, rfl⟩; exact riemannianPathLength_nonneg M γ

@[simp] theorem riemannianDist_self {m : ℕ}
    (M : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    riemannianDist M x x = 0 :=
  le_antisymm
    ((riemannianDist_le_pathLength M contDiff_const rfl rfl).trans_eq
      (riemannianPathLength_const M x))
    (riemannianDist_nonneg M x x)

private theorem riemannianDist_comm_le {m : ℕ}
    (M : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (x y : EuclideanSpace ℝ (Fin m)) : riemannianDist M x y ≤ riemannianDist M y x := by
  refine le_csInf (pathLengthSet_nonempty M y x) ?_
  rintro _ ⟨γ, hγ, h0, h1, rfl⟩
  exact (riemannianDist_le_pathLength M (hγ.comp (contDiff_const.sub contDiff_id))
    (by simp [h1]) (by simp [h0])).trans_eq
    (riemannianPathLength_rev M (hγ.differentiable one_ne_zero))

theorem riemannianDist_comm {m : ℕ}
    (M : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (x y : EuclideanSpace ℝ (Fin m)) : riemannianDist M x y = riemannianDist M y x :=
  le_antisymm (riemannianDist_comm_le M x y) (riemannianDist_comm_le M y x)

/-! ### Smooth cubic reparameterization and triangle inequality -/

private def smoothStep (s : ℝ) : ℝ := 3 * s ^ 2 - 2 * s ^ 3

private theorem contDiff_smoothStep : ContDiff ℝ 1 smoothStep :=
  (contDiff_const.mul (contDiff_id.pow 2)).sub (contDiff_const.mul (contDiff_id.pow 3))

private theorem hasDerivAt_smoothStep (s : ℝ) : HasDerivAt smoothStep (6 * s * (1 - s)) s :=
  (((hasDerivAt_pow 2 s).const_mul (3 : ℝ)).sub
    ((hasDerivAt_pow 3 s).const_mul (2 : ℝ))).congr_deriv (by norm_num; ring)

private theorem deriv_smoothStep (s : ℝ) : deriv smoothStep s = 6 * s * (1 - s) :=
  (hasDerivAt_smoothStep s).deriv

private theorem riemannianPathLength_comp_smoothStep {m : ℕ}
    {M : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} (hM : Continuous M)
    {γ : ℝ → EuclideanSpace ℝ (Fin m)} (hγ : ContDiff ℝ 1 γ) :
    riemannianPathLength M (γ ∘ smoothStep) = riemannianPathLength M γ := by
  have hderiv_comp : ∀ s : ℝ,
      deriv (γ ∘ smoothStep) s = deriv smoothStep s • deriv γ (smoothStep s) := fun s ↦ by
    rw [deriv_smoothStep]
    exact ((hγ.differentiable one_ne_zero).differentiableAt.hasDerivAt.scomp
      s (hasDerivAt_smoothStep s)).deriv
  rw [riemannianPathLength_apply, riemannianPathLength_apply]
  have hcongr : Set.EqOn
      (fun s ↦ riemannianSpeed M ((γ ∘ smoothStep) s) (deriv (γ ∘ smoothStep) s))
      (fun s ↦ riemannianSpeed M (γ (smoothStep s)) (deriv γ (smoothStep s)) *
        deriv smoothStep s) (Set.uIcc (0 : ℝ) 1) := by
    intro s hs; rw [Set.uIcc_of_le zero_le_one] at hs
    have hnn : 0 ≤ deriv smoothStep s := by
      rw [deriv_smoothStep]; have hs0 := hs.1; have hs1 := sub_nonneg.mpr hs.2; positivity
    simp only [Function.comp_apply, hderiv_comp, riemannianSpeed_smul, abs_of_nonneg hnn]
    exact mul_comm _ _
  rw [intervalIntegral.integral_congr hcongr]
  have hchange := intervalIntegral.integral_comp_mul_deriv' (a := (0 : ℝ)) (b := (1 : ℝ))
    (f := smoothStep) (f' := deriv smoothStep)
    (g := fun u ↦ riemannianSpeed M (γ u) (deriv γ u))
    (fun s _ ↦ (hasDerivAt_smoothStep s).differentiableAt.hasDerivAt)
    (contDiff_smoothStep.continuous_deriv le_rfl).continuousOn
    (continuous_riemannianSpeed hM hγ.continuous (hγ.continuous_deriv le_rfl)).continuousOn
  have h0 : smoothStep 0 = 0 := by simp [smoothStep]
  have h1 : smoothStep 1 = 1 := by norm_num [smoothStep]
  simpa [h0, h1] using hchange

private noncomputable def concatCurves {m : ℕ}
    (ψ₁ ψ₂ : ℝ → EuclideanSpace ℝ (Fin m)) (s : ℝ) : EuclideanSpace ℝ (Fin m) :=
  if s ≤ 1 / 2 then ψ₁ (2 * s) else ψ₂ (2 * s - 1)

private noncomputable def concatCurvesDeriv {m : ℕ}
    (ψ₁ ψ₂ : ℝ → EuclideanSpace ℝ (Fin m)) (s : ℝ) : EuclideanSpace ℝ (Fin m) :=
  if s ≤ 1 / 2 then (2 : ℝ) • deriv ψ₁ (2 * s) else (2 : ℝ) • deriv ψ₂ (2 * s - 1)

private theorem hasDerivAt_concatCurves {m : ℕ} {ψ₁ ψ₂ : ℝ → EuclideanSpace ℝ (Fin m)}
    (hψ₁ : ContDiff ℝ 1 ψ₁) (hψ₂ : ContDiff ℝ 1 ψ₂)
    (hjoin : ψ₁ 1 = ψ₂ 0) (hd₁ : deriv ψ₁ 1 = 0) (hd₂ : deriv ψ₂ 0 = 0) (s : ℝ) :
    HasDerivAt (concatCurves ψ₁ ψ₂) (concatCurvesDeriv ψ₁ ψ₂ s) s := by
  have hl : ∀ t, HasDerivAt (fun u ↦ ψ₁ (2 * u)) ((2 : ℝ) • deriv ψ₁ (2 * t)) t := fun t ↦
    (hψ₁.differentiable one_ne_zero).differentiableAt.hasDerivAt.scomp t
      (by simpa using (hasDerivAt_id t).const_mul (2 : ℝ))
  have hr : ∀ t, HasDerivAt (fun u ↦ ψ₂ (2 * u - 1)) ((2 : ℝ) • deriv ψ₂ (2 * t - 1)) t :=
    fun t ↦ (hψ₂.differentiable one_ne_zero).differentiableAt.hasDerivAt.scomp t
      (by simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const (1 : ℝ))
  rcases lt_trichotomy s (1 / 2) with hs | rfl | hs
  · have hev : concatCurves ψ₁ ψ₂ =ᶠ[nhds s] fun t ↦ ψ₁ (2 * t) := by
      filter_upwards [Iio_mem_nhds hs] with t ht
      dsimp only [concatCurves]; exact ite_eq_left_iff.mpr fun h ↦ absurd (le_of_lt ht) h
    dsimp only [concatCurvesDeriv]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (le_of_lt hs) h]
    exact (hl s).congr_of_eventuallyEq hev
  · have h0l : HasDerivWithinAt (fun t ↦ ψ₁ (2 * t)) 0 (Set.Iic (1 / 2)) (1 / 2) := by
      simpa [hd₁] using (hl (1 / 2)).hasDerivWithinAt
    have h0r : HasDerivWithinAt (fun t ↦ ψ₂ (2 * t - 1)) 0 (Set.Ici (1 / 2)) (1 / 2) := by
      simpa [hd₂] using (hr (1 / 2)).hasDerivWithinAt
    have hleft : HasDerivWithinAt (concatCurves ψ₁ ψ₂) 0 (Set.Iic (1 / 2)) (1 / 2) := by
      refine h0l.congr (fun t ht ↦ ?_) (by simp [concatCurves])
      dsimp only [concatCurves]; exact ite_eq_left_iff.mpr fun h ↦ absurd ht h
    have hright : HasDerivWithinAt (concatCurves ψ₁ ψ₂) 0 (Set.Ici (1 / 2)) (1 / 2) := by
      refine h0r.congr (fun t ht ↦ ?_) (by simp [concatCurves, hjoin])
      rcases eq_or_lt_of_le ht with rfl | hlt
      · simp [concatCurves, hjoin]
      · dsimp only [concatCurves]; exact ite_eq_right_iff.mpr fun h ↦ absurd hlt (not_lt.mpr h)
    have hunion := hleft.union hright
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    simpa [concatCurvesDeriv, hd₁] using hunion
  · have hev : concatCurves ψ₁ ψ₂ =ᶠ[nhds s] fun t ↦ ψ₂ (2 * t - 1) := by
      filter_upwards [Ioi_mem_nhds hs] with t ht
      dsimp only [concatCurves]; exact ite_eq_right_iff.mpr fun h ↦ absurd ht (not_lt.mpr h)
    dsimp only [concatCurvesDeriv]; rw [ite_eq_right_iff.mpr fun h ↦ absurd hs (not_lt.mpr h)]
    exact (hr s).congr_of_eventuallyEq hev

private theorem contDiff_concatCurves {m : ℕ} {ψ₁ ψ₂ : ℝ → EuclideanSpace ℝ (Fin m)}
    (hψ₁ : ContDiff ℝ 1 ψ₁) (hψ₂ : ContDiff ℝ 1 ψ₂)
    (hjoin : ψ₁ 1 = ψ₂ 0) (hd₁ : deriv ψ₁ 1 = 0) (hd₂ : deriv ψ₂ 0 = 0) :
    ContDiff ℝ 1 (concatCurves ψ₁ ψ₂) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_concatCurves hψ₁ hψ₂ hjoin hd₁ hd₂ s).differentiableAt, ?_⟩
  rw [funext fun s ↦ (hasDerivAt_concatCurves hψ₁ hψ₂ hjoin hd₁ hd₂ s).deriv]
  refine Continuous.if_le ?_ ?_ continuous_id continuous_const ?_
  · exact (continuous_const : Continuous fun _ : ℝ ↦ (2 : ℝ)).smul
      ((hψ₁.continuous_deriv le_rfl).comp
        ((continuous_const : Continuous fun _ : ℝ ↦ (2 : ℝ)).mul continuous_id))
  · exact (continuous_const : Continuous fun _ : ℝ ↦ (2 : ℝ)).smul
      ((hψ₂.continuous_deriv le_rfl).comp
        (((continuous_const : Continuous fun _ : ℝ ↦ (2 : ℝ)).mul continuous_id).sub
          (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ))))
  · intro s hs; simp [hs, hd₁, hd₂]

private theorem two_mul_integral_comp_two_mul (g : ℝ → ℝ) (a b : ℝ) :
    ∫ s in a..b, 2 * g (2 * s) = ∫ u in (2 * a)..(2 * b), g u := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left g (by norm_num : (2 : ℝ) ≠ 0), smul_eq_mul]
  exact mul_inv_cancel_left₀ (by norm_num : (2 : ℝ) ≠ 0) _

private theorem riemannianPathLength_concatCurves {m : ℕ}
    {M : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} (hM : Continuous M)
    {ψ₁ ψ₂ : ℝ → EuclideanSpace ℝ (Fin m)}
    (hψ₁ : ContDiff ℝ 1 ψ₁) (hψ₂ : ContDiff ℝ 1 ψ₂)
    (hjoin : ψ₁ 1 = ψ₂ 0) (hd₁ : deriv ψ₁ 1 = 0) (hd₂ : deriv ψ₂ 0 = 0) :
    riemannianPathLength M (concatCurves ψ₁ ψ₂) =
      riemannianPathLength M ψ₁ + riemannianPathLength M ψ₂ := by
  have hcd := contDiff_concatCurves hψ₁ hψ₂ hjoin hd₁ hd₂
  have hderiv_eq : deriv (concatCurves ψ₁ ψ₂) = concatCurvesDeriv ψ₁ ψ₂ :=
    funext fun s ↦ (hasDerivAt_concatCurves hψ₁ hψ₂ hjoin hd₁ hd₂ s).deriv
  have hcont : Continuous fun s ↦
      riemannianSpeed M (concatCurves ψ₁ ψ₂ s) (deriv (concatCurves ψ₁ ψ₂) s) :=
    continuous_riemannianSpeed hM hcd.continuous (hcd.continuous_deriv le_rfl)
  rw [riemannianPathLength_apply,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1)]
  have hleft_congr : Set.EqOn
      (fun s ↦ riemannianSpeed M (concatCurves ψ₁ ψ₂ s) (deriv (concatCurves ψ₁ ψ₂) s))
      (fun s ↦ 2 * riemannianSpeed M (ψ₁ (2 * s)) (deriv ψ₁ (2 * s)))
      (Set.uIcc (0 : ℝ) (1 / 2)) := by
    intro s hs; rw [Set.uIcc_of_le (by norm_num)] at hs; rw [hderiv_eq]
    dsimp only [concatCurves, concatCurvesDeriv]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h, ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h,
      riemannianSpeed_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hright_congr : Set.EqOn
      (fun s ↦ riemannianSpeed M (concatCurves ψ₁ ψ₂ s) (deriv (concatCurves ψ₁ ψ₂) s))
      (fun s ↦ 2 * riemannianSpeed M (ψ₂ (2 * s - 1)) (deriv ψ₂ (2 * s - 1)))
      (Set.uIcc (1 / 2 : ℝ) 1) := by
    intro s hs; rw [Set.uIcc_of_le (by norm_num)] at hs
    rcases eq_or_lt_of_le hs.1 with rfl | hlt
    · simp [hderiv_eq, concatCurves, concatCurvesDeriv, hjoin, hd₁, hd₂]
    · rw [hderiv_eq]; dsimp only [concatCurves, concatCurvesDeriv]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd hlt (not_lt.mpr h),
        ite_eq_right_iff.mpr fun h ↦ absurd hlt (not_lt.mpr h),
        riemannianSpeed_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [intervalIntegral.integral_congr hleft_congr, intervalIntegral.integral_congr hright_congr,
    two_mul_integral_comp_two_mul (fun u ↦ riemannianSpeed M (ψ₁ u) (deriv ψ₁ u)),
    two_mul_integral_comp_two_mul (fun u ↦ riemannianSpeed M (ψ₂ (u - 1)) (deriv ψ₂ (u - 1))),
    intervalIntegral.integral_comp_sub_right
      (fun u ↦ riemannianSpeed M (ψ₂ u) (deriv ψ₂ u)) (1 : ℝ)]
  norm_num [riemannianPathLength_apply]

theorem riemannianDist_triangle {m : ℕ}
    {M : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} (hM : Continuous M)
    (x y z : EuclideanSpace ℝ (Fin m)) :
    riemannianDist M x z ≤ riemannianDist M x y + riemannianDist M y z := by
  rw [← sub_le_iff_le_add]
  refine le_csInf (pathLengthSet_nonempty M x y) ?_
  rintro _ ⟨γ₁, hγ₁, hγ₁0, hγ₁1, rfl⟩
  rw [sub_le_iff_le_add, add_comm, ← sub_le_iff_le_add]
  refine le_csInf (pathLengthSet_nonempty M y z) ?_
  rintro _ ⟨γ₂, hγ₂, hγ₂0, hγ₂1, rfl⟩
  rw [sub_le_iff_le_add, add_comm]
  set ψ₁ := γ₁ ∘ smoothStep; set ψ₂ := γ₂ ∘ smoothStep
  have hψ₁ : ContDiff ℝ 1 ψ₁ := hγ₁.comp contDiff_smoothStep
  have hψ₂ : ContDiff ℝ 1 ψ₂ := hγ₂.comp contDiff_smoothStep
  have hd₁ : deriv ψ₁ 1 = 0 := by
    simpa [ψ₁] using ((hγ₁.differentiable one_ne_zero).differentiableAt.hasDerivAt.scomp
      (1 : ℝ) (hasDerivAt_smoothStep 1)).deriv
  have hd₂ : deriv ψ₂ 0 = 0 := by
    simpa [ψ₂] using ((hγ₂.differentiable one_ne_zero).differentiableAt.hasDerivAt.scomp
      (0 : ℝ) (hasDerivAt_smoothStep 0)).deriv
  have h0 : smoothStep 0 = 0 := by simp [smoothStep]
  have h1 : smoothStep 1 = 1 := by norm_num [smoothStep]
  have hjoin : ψ₁ 1 = ψ₂ 0 := by simp [ψ₁, ψ₂, h0, h1, hγ₁1, hγ₂0]
  have hc0 : concatCurves ψ₁ ψ₂ 0 = x := by simp [concatCurves, ψ₁, h0, hγ₁0]
  have hc1 : concatCurves ψ₁ ψ₂ 1 = z := by
    dsimp only [concatCurves, ψ₂, Function.comp_apply]
    rw [ite_eq_right_iff.mpr (by norm_num)]; norm_num [h1, hγ₂1]
  calc
    riemannianDist M x z ≤ riemannianPathLength M (concatCurves ψ₁ ψ₂) :=
      riemannianDist_le_pathLength M (contDiff_concatCurves hψ₁ hψ₂ hjoin hd₁ hd₂) hc0 hc1
    _ = riemannianPathLength M ψ₁ + riemannianPathLength M ψ₂ :=
      riemannianPathLength_concatCurves hM hψ₁ hψ₂ hjoin hd₁ hd₂
    _ = riemannianPathLength M γ₁ + riemannianPathLength M γ₂ := by
      rw [riemannianPathLength_comp_smoothStep hM hγ₁,
        riemannianPathLength_comp_smoothStep hM hγ₂]

/-! ### Bilipschitz Euclidean equivalence and bounded distortion -/

theorem sqrt_mul_norm_le_riemannianDist {m : ℕ}
    {M : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} (hM : Continuous M)
    {μ : ℝ} (hμ : 0 ≤ μ) (hlower : ∀ z v, μ * ‖v‖ ^ 2 ≤ matrixQuadForm (M z) v)
    (x y : EuclideanSpace ℝ (Fin m)) :
    Real.sqrt μ * ‖x - y‖ ≤ riemannianDist M x y := by
  refine le_csInf (pathLengthSet_nonempty M x y) ?_
  rintro _ ⟨γ, hγ, h0, h1, rfl⟩
  have hderiv_cont : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  have hftc : ∫ s in (0 : ℝ)..1, deriv γ s = γ 1 - γ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ (hγ.differentiable one_ne_zero).differentiableAt.hasDerivAt)
      (hderiv_cont.intervalIntegrable 0 1)
  have hnorm_le : ‖x - y‖ ≤ ∫ s in (0 : ℝ)..1, ‖deriv γ s‖ := by
    rw [norm_sub_rev, ← h0, ← h1, ← hftc]
    exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
  calc
    Real.sqrt μ * ‖x - y‖ ≤ Real.sqrt μ * ∫ s in (0 : ℝ)..1, ‖deriv γ s‖ :=
      mul_le_mul_of_nonneg_left hnorm_le (Real.sqrt_nonneg μ)
    _ = ∫ s in (0 : ℝ)..1, Real.sqrt μ * ‖deriv γ s‖ :=
      (intervalIntegral.integral_const_mul _ _).symm
    _ ≤ ∫ s in (0 : ℝ)..1, riemannianSpeed M (γ s) (deriv γ s) :=
      intervalIntegral.integral_mono_on zero_le_one
        ((continuous_const.mul hderiv_cont.norm).intervalIntegrable 0 1)
        ((continuous_riemannianSpeed hM hγ.continuous hderiv_cont).intervalIntegrable 0 1)
        fun s _ ↦ sqrt_mul_norm_le_riemannianSpeed hμ hlower (γ s) (deriv γ s)

theorem riemannianDist_le_sqrt_mul_norm {m : ℕ}
    {M : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} (hM : Continuous M)
    {L : ℝ} (hL : 0 ≤ L) (hupper : ∀ z v, matrixQuadForm (M z) v ≤ L * ‖v‖ ^ 2)
    (x y : EuclideanSpace ℝ (Fin m)) :
    riemannianDist M x y ≤ Real.sqrt L * ‖x - y‖ := by
  have hcd := contDiff_lineCurve x y
  calc
    riemannianDist M x y ≤ riemannianPathLength M (lineCurve x y) :=
      riemannianDist_le_pathLength M hcd (by simp [lineCurve]) (by simp [lineCurve])
    _ ≤ ∫ _s in (0 : ℝ)..1, Real.sqrt L * ‖y - x‖ := by
      refine intervalIntegral.integral_mono_on zero_le_one
        ((continuous_riemannianSpeed hM hcd.continuous
          (hcd.continuous_deriv le_rfl)).intervalIntegrable 0 1)
        (continuous_const.intervalIntegrable 0 1) ?_
      intro s _; rw [deriv_lineCurve]
      exact riemannianSpeed_le_sqrt_mul_norm hL hupper (lineCurve x y s) (y - x)
    _ = Real.sqrt L * ‖x - y‖ := by simp [norm_sub_rev]

theorem riemannianDist_bounded_distortion {m : ℕ}
    {M₁ M₂ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    (hM₁ : Continuous M₁) (hM₂ : Continuous M₂) {μ₁ L₁ μ₂ L₂ : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₁L₁ : μ₁ ≤ L₁)
    (hbound₁ : ∀ z v, μ₁ * ‖v‖ ^ 2 ≤ matrixQuadForm (M₁ z) v ∧
      matrixQuadForm (M₁ z) v ≤ L₁ * ‖v‖ ^ 2)
    (hμ₂ : 0 < μ₂) (hμ₂L₂ : μ₂ ≤ L₂)
    (hbound₂ : ∀ z v, μ₂ * ‖v‖ ^ 2 ≤ matrixQuadForm (M₂ z) v ∧
      matrixQuadForm (M₂ z) v ≤ L₂ * ‖v‖ ^ 2)
    (x y : EuclideanSpace ℝ (Fin m)) :
    Real.sqrt (μ₁ / L₂) * riemannianDist M₂ x y ≤ riemannianDist M₁ x y ∧
      riemannianDist M₁ x y ≤ Real.sqrt (L₁ / μ₂) * riemannianDist M₂ x y := by
  have hL₁ : 0 < L₁ := lt_of_lt_of_le hμ₁ hμ₁L₁
  have hL₂ : 0 < L₂ := lt_of_lt_of_le hμ₂ hμ₂L₂
  have hlow₁ := sqrt_mul_norm_le_riemannianDist hM₁ hμ₁.le (fun z v ↦ (hbound₁ z v).1) x y
  have hup₁ := riemannianDist_le_sqrt_mul_norm hM₁ hL₁.le (fun z v ↦ (hbound₁ z v).2) x y
  have hlow₂ := sqrt_mul_norm_le_riemannianDist hM₂ hμ₂.le (fun z v ↦ (hbound₂ z v).1) x y
  have hup₂ := riemannianDist_le_sqrt_mul_norm hM₂ hL₂.le (fun z v ↦ (hbound₂ z v).2) x y
  refine ⟨?_, ?_⟩
  · rw [Real.sqrt_div hμ₁.le, div_mul_eq_mul_div, div_le_iff₀ (Real.sqrt_pos.mpr hL₂)]
    calc Real.sqrt μ₁ * riemannianDist M₂ x y
      _ ≤ Real.sqrt μ₁ * (Real.sqrt L₂ * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left hup₂ (Real.sqrt_nonneg μ₁)
      _ = (Real.sqrt μ₁ * ‖x - y‖) * Real.sqrt L₂ := by ring
      _ ≤ riemannianDist M₁ x y * Real.sqrt L₂ :=
          mul_le_mul_of_nonneg_right hlow₁ (Real.sqrt_nonneg L₂)
  · rw [Real.sqrt_div hL₁.le, div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr hμ₂)]
    calc riemannianDist M₁ x y * Real.sqrt μ₂
      _ ≤ (Real.sqrt L₁ * ‖x - y‖) * Real.sqrt μ₂ :=
          mul_le_mul_of_nonneg_right hup₁ (Real.sqrt_nonneg μ₂)
      _ = Real.sqrt L₁ * (Real.sqrt μ₂ * ‖x - y‖) := by ring
      _ ≤ Real.sqrt L₁ * riemannianDist M₂ x y :=
          mul_le_mul_of_nonneg_left hlow₂ (Real.sqrt_nonneg L₁)

theorem riemannianDist_div_bounded_distortion {m : ℕ}
    {M₁ M₂ : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    (hM₁ : Continuous M₁) (hM₂ : Continuous M₂) {μ₁ L₁ μ₂ L₂ : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₁L₁ : μ₁ ≤ L₁)
    (hbound₁ : ∀ z v, μ₁ * ‖v‖ ^ 2 ≤ matrixQuadForm (M₁ z) v ∧
      matrixQuadForm (M₁ z) v ≤ L₁ * ‖v‖ ^ 2)
    (hμ₂ : 0 < μ₂) (hμ₂L₂ : μ₂ ≤ L₂)
    (hbound₂ : ∀ z v, μ₂ * ‖v‖ ^ 2 ≤ matrixQuadForm (M₂ z) v ∧
      matrixQuadForm (M₂ z) v ≤ L₂ * ‖v‖ ^ 2)
    {x y : EuclideanSpace ℝ (Fin m)} (hxy : x ≠ y) :
    Real.sqrt (μ₁ / L₂) ≤ riemannianDist M₁ x y / riemannianDist M₂ x y ∧
      riemannianDist M₁ x y / riemannianDist M₂ x y ≤ Real.sqrt (L₁ / μ₂) := by
  have hd₂ : 0 < riemannianDist M₂ x y := lt_of_lt_of_le
    (mul_pos (Real.sqrt_pos.mpr hμ₂) (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)))
    (sqrt_mul_norm_le_riemannianDist hM₂ hμ₂.le (fun z v ↦ (hbound₂ z v).1) x y)
  have hbd := riemannianDist_bounded_distortion hM₁ hM₂ hμ₁ hμ₁L₁ hbound₁ hμ₂ hμ₂L₂ hbound₂ x y
  exact ⟨(le_div_iff₀ hd₂).mpr hbd.1, (div_le_iff₀ hd₂).mpr hbd.2⟩

end Geometry
