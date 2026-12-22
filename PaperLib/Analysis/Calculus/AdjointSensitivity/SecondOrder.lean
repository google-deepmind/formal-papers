/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.AdjointSensitivity.FirstOrder

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Second-Order Coordinate Adjoint Sensitivity Calculus

This module develops coordinate Hessians and partial Hessian blocks, Schwarz mixed-partial
symmetry, smoothness and Jacobian of the first-order adjoint branch, the second-order adjoint
system, the second-order adjoint-adjoint Hessian-vector product theorem, the full reduced Hessian
congruence formula, forward-over-reverse scalarized auxiliary Lagrangian identities, and a
coordinate sharpness counterexample to the transposed mixed-Hessian formula.

## Main declarations

* `AdjointSensitivity.coordHessian`, `AdjointSensitivity.hessXX`, `AdjointSensitivity.hessXU`,
  `AdjointSensitivity.hessUX`, `AdjointSensitivity.hessUU`: coordinate Hessian and block partial
  Hessian matrices on `(XIdx → ℝ)` and `(UIdx → ℝ)`.
* `AdjointSensitivity.isSymm_coordHessian`, `AdjointSensitivity.isSymm_hessXX`,
  `AdjointSensitivity.isSymm_hessUU`, `AdjointSensitivity.transpose_hessXU`: Schwarz symmetry for
  $C^2$ scalar functions.
* `AdjointSensitivity.contDiffOn_firstOrderAdjoint`,
  `AdjointSensitivity.partialJacX_transpose_mul_coordJacobian_adjoint`,
  `AdjointSensitivity.coordJacobian_firstOrderAdjoint`: $C^k$ smoothness and explicit Jacobian of
  the first-order adjoint map `u ↦ firstOrderAdjoint c g (xMap u) u`.
* `AdjointSensitivity.IsSecondOrderAdjoint`, `AdjointSensitivity.secondOrderAdjoint`,
  `AdjointSensitivity.existsUnique_isSecondOrderAdjoint`: second-order adjoint linear system and
  unique solvability.
* `AdjointSensitivity.coordHessian_reduced_mulVec`,
  `AdjointSensitivity.coordHessian_reduced_mulVec_transpose`,
  `AdjointSensitivity.coordHessian_reduced_eq_congruence`: second-order adjoint-adjoint
  Hessian-vector product theorem and full reduced Hessian congruence decomposition.
* `AdjointSensitivity.auxSecondOrderLagrangian`,
  `AdjointSensitivity.partialGradU_auxSecondOrderLagrangian`,
  `AdjointSensitivity.hessXU_mulVec_eq_partialGradX`,
  `AdjointSensitivity.hessXX_mulVec_eq_partialGradX`: auxiliary scalarized Lagrangian and
  forward-over-reverse directional gradient identities avoiding explicit state-state tensors.
* `AdjointSensitivity.coordHessian_reduced_mulVec_transpose_discrepancy`,
  `AdjointSensitivity.exists_hessUX_asymmetric_fin2`: exact transpose discrepancy identity and
  explicit $C^\infty$ `Fin 2 → ℝ` counterexample showing `hessUX ℓ x u` need not be symmetric.

## References

* Joseph Hart, Bart van Bloemen Waanders, *Enabling hyper-differential sensitivity analysis for
  ill-posed inverse problems*, arXiv:2106.11813 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace AdjointSensitivity

open Filter Set Topology
open scoped ContDiff Matrix

/-! ### 1. Coordinate Hessians, Block Partial Hessians, and Schwarz Symmetry -/

section CoordinateHessian

variable {ι XIdx UIdx : Type*}

/-- Coordinate Hessian matrix of `φ : (ι → ℝ) → ℝ` at `z`, defined as the Jacobian of its
coordinate gradient `coordGrad φ`. -/
noncomputable def coordHessian [DecidableEq ι] (φ : (ι → ℝ) → ℝ) (z : ι → ℝ) : Matrix ι ι ℝ :=
  coordJacobian (coordGrad φ) z

lemma coordHessian_def [DecidableEq ι] (φ : (ι → ℝ) → ℝ) (z : ι → ℝ) :
    coordHessian φ z = coordJacobian (coordGrad φ) z := rfl

@[simp, grind =] lemma coordHessian_apply [DecidableEq ι] (φ : (ι → ℝ) → ℝ) (z : ι → ℝ)
    (i j : ι) :
    coordHessian φ z i j = fderiv ℝ (fun z' ↦ coordGrad φ z' i) z (Pi.single j 1) := rfl

/-- State-state block partial Hessian `∇²_{xx} φ(x, u)`. -/
noncomputable def hessXX [DecidableEq XIdx] (φ : (XIdx → ℝ) → (UIdx → ℝ) → ℝ)
    (x : XIdx → ℝ) (u : UIdx → ℝ) : Matrix XIdx XIdx ℝ :=
  coordJacobian (fun x' ↦ partialGradX φ x' u) x

lemma hessXX_def [DecidableEq XIdx] (φ : (XIdx → ℝ) → (UIdx → ℝ) → ℝ)
    (x : XIdx → ℝ) (u : UIdx → ℝ) :
    hessXX φ x u = coordJacobian (fun x' ↦ partialGradX φ x' u) x := rfl

@[simp, grind =] lemma hessXX_apply [DecidableEq XIdx] (φ : (XIdx → ℝ) → (UIdx → ℝ) → ℝ)
    (x : XIdx → ℝ) (u : UIdx → ℝ) (i j : XIdx) :
    hessXX φ x u i j = fderiv ℝ (fun x' ↦ partialGradX φ x' u i) x (Pi.single j 1) := rfl

/-- State-control mixed partial Hessian `∇²_{xu} φ(x, u)`. -/
noncomputable def hessXU [DecidableEq XIdx] [DecidableEq UIdx]
    (φ : (XIdx → ℝ) → (UIdx → ℝ) → ℝ) (x : XIdx → ℝ) (u : UIdx → ℝ) : Matrix XIdx UIdx ℝ :=
  coordJacobian (fun u' ↦ partialGradX φ x u') u

lemma hessXU_def [DecidableEq XIdx] [DecidableEq UIdx]
    (φ : (XIdx → ℝ) → (UIdx → ℝ) → ℝ) (x : XIdx → ℝ) (u : UIdx → ℝ) :
    hessXU φ x u = coordJacobian (fun u' ↦ partialGradX φ x u') u := rfl

@[simp, grind =] lemma hessXU_apply [DecidableEq XIdx] [DecidableEq UIdx]
    (φ : (XIdx → ℝ) → (UIdx → ℝ) → ℝ) (x : XIdx → ℝ) (u : UIdx → ℝ) (i : XIdx) (j : UIdx) :
    hessXU φ x u i j = fderiv ℝ (fun u' ↦ partialGradX φ x u' i) u (Pi.single j 1) := rfl

/-- Control-state mixed partial Hessian `∇²_{ux} φ(x, u)`. -/
noncomputable def hessUX [DecidableEq XIdx] [DecidableEq UIdx]
    (φ : (XIdx → ℝ) → (UIdx → ℝ) → ℝ) (x : XIdx → ℝ) (u : UIdx → ℝ) : Matrix UIdx XIdx ℝ :=
  coordJacobian (fun x' ↦ partialGradU φ x' u) x

lemma hessUX_def [DecidableEq XIdx] [DecidableEq UIdx]
    (φ : (XIdx → ℝ) → (UIdx → ℝ) → ℝ) (x : XIdx → ℝ) (u : UIdx → ℝ) :
    hessUX φ x u = coordJacobian (fun x' ↦ partialGradU φ x' u) x := rfl

@[simp, grind =] lemma hessUX_apply [DecidableEq XIdx] [DecidableEq UIdx]
    (φ : (XIdx → ℝ) → (UIdx → ℝ) → ℝ) (x : XIdx → ℝ) (u : UIdx → ℝ) (i : UIdx) (j : XIdx) :
    hessUX φ x u i j = fderiv ℝ (fun x' ↦ partialGradU φ x' u i) x (Pi.single j 1) := rfl

/-- Control-control block partial Hessian `∇²_{uu} φ(x, u)`. -/
noncomputable def hessUU [DecidableEq UIdx] (φ : (XIdx → ℝ) → (UIdx → ℝ) → ℝ)
    (x : XIdx → ℝ) (u : UIdx → ℝ) : Matrix UIdx UIdx ℝ :=
  coordJacobian (fun u' ↦ partialGradU φ x u') u

lemma hessUU_def [DecidableEq UIdx] (φ : (XIdx → ℝ) → (UIdx → ℝ) → ℝ)
    (x : XIdx → ℝ) (u : UIdx → ℝ) :
    hessUU φ x u = coordJacobian (fun u' ↦ partialGradU φ x u') u := rfl

@[simp, grind =] lemma hessUU_apply [DecidableEq UIdx] (φ : (XIdx → ℝ) → (UIdx → ℝ) → ℝ)
    (x : XIdx → ℝ) (u : UIdx → ℝ) (i j : UIdx) :
    hessUU φ x u i j = fderiv ℝ (fun u' ↦ partialGradU φ x u' i) u (Pi.single j 1) := rfl

theorem coordHessian_congr [DecidableEq ι] {φ ψ : (ι → ℝ) → ℝ} {z : ι → ℝ} (h : φ =ᶠ[𝓝 z] ψ) :
    coordHessian φ z = coordHessian ψ z := by
  rw [coordHessian_def, coordHessian_def]
  exact coordJacobian_congr (h.eventuallyEq_nhds.mono fun z' hz' ↦ coordGrad_congr hz')

private lemma coordHessian_eq_sndFDeriv [Fintype ι] [DecidableEq ι] {ψ : (ι → ℝ) → ℝ} {z : ι → ℝ}
    (hψ : ContDiffAt ℝ 2 ψ z) (i j : ι) :
    coordHessian ψ z i j = fderiv ℝ (fderiv ℝ ψ) z (Pi.single j 1) (Pi.single i 1) := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ ψ) z :=
    (hψ.fderiv_right (le_rfl : (1 + 1 : ℕ∞ω) ≤ 2)).differentiableAt one_ne_zero
  let ev : ((ι → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)
  have hcomp : HasFDerivAt (fun z' ↦ coordGrad ψ z' i)
      (ev.comp (fderiv ℝ (fderiv ℝ ψ) z)) z :=
    ev.hasFDerivAt.comp z hdf.hasFDerivAt
  rw [coordHessian_apply, hcomp.fderiv]
  rfl

/-- **Schwarz Symmetry of Coordinate Hessian**: for any $C^2$ scalar function `ψ` at `z`,
`coordHessian ψ z` is a symmetric matrix. -/
theorem isSymm_coordHessian [Fintype ι] [DecidableEq ι] {ψ : (ι → ℝ) → ℝ} {z : ι → ℝ}
    (hψ : ContDiffAt ℝ 2 ψ z) :
    (coordHessian ψ z).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, coordHessian_eq_sndFDeriv hψ j i, coordHessian_eq_sndFDeriv hψ i j]
  exact (hψ.isSymmSndFDerivAt (by simp)).eq (Pi.single i 1) (Pi.single j 1)

private lemma partialGradX_eventually_eq_fderiv [Fintype XIdx] [Fintype UIdx] [DecidableEq XIdx]
    {φ : (XIdx → ℝ) → (UIdx → ℝ) → ℝ} {x : XIdx → ℝ} {u : UIdx → ℝ}
    (hφ : ContDiffAt ℝ 2 (Function.uncurry φ) (x, u)) (i : XIdx) :
    ∀ᶠ p : (XIdx → ℝ) × (UIdx → ℝ) in 𝓝 (x, u),
      partialGradX φ p.1 p.2 i = fderiv ℝ (Function.uncurry φ) p (Pi.single i 1, 0) := by
  have hev : ∀ᶠ p : (XIdx → ℝ) × (UIdx → ℝ) in 𝓝 (x, u),
      DifferentiableAt ℝ (Function.uncurry φ) p :=
    (hφ.of_le (by simp : (1 : ℕ∞ω) ≤ 2)).eventually (by simp) |>.mono fun p hp ↦
      hp.differentiableAt one_ne_zero
  filter_upwards [hev] with p hp
  have hx : HasFDerivAt (fun x' ↦ φ x' p.2)
      ((fderiv ℝ (Function.uncurry φ) p).comp (.inl ℝ _ _)) p.1 :=
    HasFDerivAt.comp (g := Function.uncurry φ) (f := fun x' ↦ (x', p.2)) p.1 hp.hasFDerivAt
      ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1))
  rw [partialGradX_apply, hx.fderiv]
  rfl

private lemma partialGradU_eventually_eq_fderiv [Fintype XIdx] [Fintype UIdx] [DecidableEq UIdx]
    {φ : (XIdx → ℝ) → (UIdx → ℝ) → ℝ} {x : XIdx → ℝ} {u : UIdx → ℝ}
    (hφ : ContDiffAt ℝ 2 (Function.uncurry φ) (x, u)) (j : UIdx) :
    ∀ᶠ p : (XIdx → ℝ) × (UIdx → ℝ) in 𝓝 (x, u),
      partialGradU φ p.1 p.2 j = fderiv ℝ (Function.uncurry φ) p (0, Pi.single j 1) := by
  have hev : ∀ᶠ p : (XIdx → ℝ) × (UIdx → ℝ) in 𝓝 (x, u),
      DifferentiableAt ℝ (Function.uncurry φ) p :=
    (hφ.of_le (by simp : (1 : ℕ∞ω) ≤ 2)).eventually (by simp) |>.mono fun p hp ↦
      hp.differentiableAt one_ne_zero
  filter_upwards [hev] with p hp
  have hu : HasFDerivAt (fun u' ↦ φ p.1 u')
      ((fderiv ℝ (Function.uncurry φ) p).comp (.inr ℝ _ _)) p.2 :=
    HasFDerivAt.comp (g := Function.uncurry φ) (f := fun u' ↦ (p.1, u')) p.2 hp.hasFDerivAt
      ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))
  rw [partialGradU_apply, hu.fderiv]
  rfl

private lemma hasFDerivAt_partialGradX [Fintype XIdx] [Fintype UIdx] [DecidableEq XIdx]
    {φ : (XIdx → ℝ) → (UIdx → ℝ) → ℝ} {x : XIdx → ℝ} {u : UIdx → ℝ}
    (hφ : ContDiffAt ℝ 2 (Function.uncurry φ) (x, u)) (i : XIdx) :
    DifferentiableAt ℝ (fun q : (XIdx → ℝ) × (UIdx → ℝ) ↦ partialGradX φ q.1 q.2 i) (x, u) ∧
      fderiv ℝ (fun q : (XIdx → ℝ) × (UIdx → ℝ) ↦ partialGradX φ q.1 q.2 i) (x, u) =
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1, 0)).comp
          (fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (x, u)) := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry φ)) (x, u) :=
    (hφ.fderiv_right (le_rfl : (1 + 1 : ℕ∞ω) ≤ 2)).differentiableAt one_ne_zero
  let ev : (((XIdx → ℝ) × (UIdx → ℝ)) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1, 0)
  have hfd : HasFDerivAt (fun q : (XIdx → ℝ) × (UIdx → ℝ) ↦ fderiv ℝ (Function.uncurry φ) q
      (Pi.single i 1, 0)) (ev.comp (fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (x, u))) (x, u) :=
    ev.hasFDerivAt.comp (x, u) hdf.hasFDerivAt
  have hcongr := hfd.congr_of_eventuallyEq (partialGradX_eventually_eq_fderiv hφ i)
  exact ⟨hcongr.differentiableAt, hcongr.fderiv⟩

private lemma hasFDerivAt_partialGradU [Fintype XIdx] [Fintype UIdx] [DecidableEq UIdx]
    {φ : (XIdx → ℝ) → (UIdx → ℝ) → ℝ} {x : XIdx → ℝ} {u : UIdx → ℝ}
    (hφ : ContDiffAt ℝ 2 (Function.uncurry φ) (x, u)) (j : UIdx) :
    DifferentiableAt ℝ (fun q : (XIdx → ℝ) × (UIdx → ℝ) ↦ partialGradU φ q.1 q.2 j) (x, u) ∧
      fderiv ℝ (fun q : (XIdx → ℝ) × (UIdx → ℝ) ↦ partialGradU φ q.1 q.2 j) (x, u) =
        (ContinuousLinearMap.apply ℝ ℝ (0, Pi.single j 1)).comp
          (fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (x, u)) := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry φ)) (x, u) :=
    (hφ.fderiv_right (le_rfl : (1 + 1 : ℕ∞ω) ≤ 2)).differentiableAt one_ne_zero
  let ev : (((XIdx → ℝ) × (UIdx → ℝ)) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (0, Pi.single j 1)
  have hfd : HasFDerivAt (fun q : (XIdx → ℝ) × (UIdx → ℝ) ↦ fderiv ℝ (Function.uncurry φ) q
      (0, Pi.single j 1)) (ev.comp (fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (x, u))) (x, u) :=
    ev.hasFDerivAt.comp (x, u) hdf.hasFDerivAt
  have hcongr := hfd.congr_of_eventuallyEq (partialGradU_eventually_eq_fderiv hφ j)
  exact ⟨hcongr.differentiableAt, hcongr.fderiv⟩

private lemma hessXX_eq_sndFDeriv [Fintype XIdx] [Fintype UIdx] [DecidableEq XIdx]
    {φ : (XIdx → ℝ) → (UIdx → ℝ) → ℝ} {x : XIdx → ℝ} {u : UIdx → ℝ}
    (hφ : ContDiffAt ℝ 2 (Function.uncurry φ) (x, u)) (i j : XIdx) :
    hessXX φ x u i j =
      fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (x, u) (Pi.single j 1, 0) (Pi.single i 1, 0) := by
  obtain ⟨hd, hfd⟩ := hasFDerivAt_partialGradX hφ i
  have hcomp : HasFDerivAt (fun x' ↦ partialGradX φ x' u i) _ x :=
    HasFDerivAt.comp (g := fun q : (XIdx → ℝ) × (UIdx → ℝ) ↦ partialGradX φ q.1 q.2 i)
      (f := fun x' ↦ (x', u)) x hd.hasFDerivAt ((hasFDerivAt_id x).prodMk (hasFDerivAt_const u x))
  rw [hessXX_apply, hcomp.fderiv, hfd]
  simp

private lemma hessUU_eq_sndFDeriv [Fintype XIdx] [Fintype UIdx] [DecidableEq UIdx]
    {φ : (XIdx → ℝ) → (UIdx → ℝ) → ℝ} {x : XIdx → ℝ} {u : UIdx → ℝ}
    (hφ : ContDiffAt ℝ 2 (Function.uncurry φ) (x, u)) (i j : UIdx) :
    hessUU φ x u i j =
      fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (x, u) (0, Pi.single j 1) (0, Pi.single i 1) := by
  obtain ⟨hd, hfd⟩ := hasFDerivAt_partialGradU hφ i
  have hcomp : HasFDerivAt (fun u' ↦ partialGradU φ x u' i) _ u :=
    HasFDerivAt.comp (g := fun q : (XIdx → ℝ) × (UIdx → ℝ) ↦ partialGradU φ q.1 q.2 i)
      (f := fun u' ↦ (x, u')) u hd.hasFDerivAt ((hasFDerivAt_const x u).prodMk (hasFDerivAt_id u))
  rw [hessUU_apply, hcomp.fderiv, hfd]
  simp

private lemma hessXU_eq_sndFDeriv [Fintype XIdx] [Fintype UIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    {φ : (XIdx → ℝ) → (UIdx → ℝ) → ℝ} {x : XIdx → ℝ} {u : UIdx → ℝ}
    (hφ : ContDiffAt ℝ 2 (Function.uncurry φ) (x, u)) (i : XIdx) (j : UIdx) :
    hessXU φ x u i j =
      fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (x, u) (0, Pi.single j 1) (Pi.single i 1, 0) := by
  obtain ⟨hd, hfd⟩ := hasFDerivAt_partialGradX hφ i
  have hcomp : HasFDerivAt (fun u' ↦ partialGradX φ x u' i) _ u :=
    HasFDerivAt.comp (g := fun q : (XIdx → ℝ) × (UIdx → ℝ) ↦ partialGradX φ q.1 q.2 i)
      (f := fun u' ↦ (x, u')) u hd.hasFDerivAt ((hasFDerivAt_const x u).prodMk (hasFDerivAt_id u))
  rw [hessXU_apply, hcomp.fderiv, hfd]
  simp

private lemma hessUX_eq_sndFDeriv [Fintype XIdx] [Fintype UIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    {φ : (XIdx → ℝ) → (UIdx → ℝ) → ℝ} {x : XIdx → ℝ} {u : UIdx → ℝ}
    (hφ : ContDiffAt ℝ 2 (Function.uncurry φ) (x, u)) (i : UIdx) (j : XIdx) :
    hessUX φ x u i j =
      fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (x, u) (Pi.single j 1, 0) (0, Pi.single i 1) := by
  obtain ⟨hd, hfd⟩ := hasFDerivAt_partialGradU hφ i
  have hcomp : HasFDerivAt (fun x' ↦ partialGradU φ x' u i) _ x :=
    HasFDerivAt.comp (g := fun q : (XIdx → ℝ) × (UIdx → ℝ) ↦ partialGradU φ q.1 q.2 i)
      (f := fun x' ↦ (x', u)) x hd.hasFDerivAt ((hasFDerivAt_id x).prodMk (hasFDerivAt_const u x))
  rw [hessUX_apply, hcomp.fderiv, hfd]
  simp

/-- Symmetry of the state-state partial Hessian `hessXX φ x u` for $C^2$ functions. -/
theorem isSymm_hessXX [Fintype XIdx] [Fintype UIdx] [DecidableEq XIdx]
    {φ : (XIdx → ℝ) → (UIdx → ℝ) → ℝ} {x : XIdx → ℝ} {u : UIdx → ℝ}
    (hφ : ContDiffAt ℝ 2 (Function.uncurry φ) (x, u)) :
    (hessXX φ x u).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, hessXX_eq_sndFDeriv hφ j i, hessXX_eq_sndFDeriv hφ i j]
  exact (hφ.isSymmSndFDerivAt (by simp)).eq (Pi.single i 1, 0) (Pi.single j 1, 0)

/-- Symmetry of the control-control partial Hessian `hessUU φ x u` for $C^2$ functions. -/
theorem isSymm_hessUU [Fintype XIdx] [Fintype UIdx] [DecidableEq UIdx]
    {φ : (XIdx → ℝ) → (UIdx → ℝ) → ℝ} {x : XIdx → ℝ} {u : UIdx → ℝ}
    (hφ : ContDiffAt ℝ 2 (Function.uncurry φ) (x, u)) :
    (hessUU φ x u).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, hessUU_eq_sndFDeriv hφ j i, hessUU_eq_sndFDeriv hφ i j]
  exact (hφ.isSymmSndFDerivAt (by simp)).eq (0, Pi.single i 1) (0, Pi.single j 1)

/-- **Schwarz Mixed-Partial Symmetry**: `(hessXU φ x u)ᵀ = hessUX φ x u` for $C^2$ functions. -/
theorem transpose_hessXU [Fintype XIdx] [Fintype UIdx] [DecidableEq XIdx] [DecidableEq UIdx]
    {φ : (XIdx → ℝ) → (UIdx → ℝ) → ℝ} {x : XIdx → ℝ} {u : UIdx → ℝ}
    (hφ : ContDiffAt ℝ 2 (Function.uncurry φ) (x, u)) :
    (hessXU φ x u)ᵀ = hessUX φ x u := by
  ext i j
  rw [Matrix.transpose_apply, hessXU_eq_sndFDeriv hφ j i, hessUX_eq_sndFDeriv hφ i j]
  exact (hφ.isSymmSndFDerivAt (by simp)).eq (0, Pi.single i 1) (Pi.single j 1, 0)

end CoordinateHessian

/-! ### 2. Smoothness and Jacobian of the First-Order Adjoint Branch -/

section AdjointSmoothness

variable {XIdx UIdx : Type*}

private lemma contDiffAt_matrix_inv_of_isUnit [Fintype XIdx] [DecidableEq XIdx]
    {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {M : α → Matrix XIdx XIdx ℝ} {z : α} {k : ℕ∞ω}
    (hM : ∀ i j : XIdx, ContDiffAt ℝ k (fun a ↦ M a i j) z) (hU : IsUnit (M z)) :
    ∀ i j : XIdx, ContDiffAt ℝ k (fun a ↦ (M a)⁻¹ i j) z := by
  classical
  have hdet : ContDiffAt ℝ k (fun a ↦ (M a).det) z := by
    have heq : (fun a ↦ (M a).det) = fun a ↦ ∑ σ : Equiv.Perm XIdx,
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ r : XIdx, M a (σ r) r := by
      ext a; simp [Matrix.det_apply']
    rw [heq]
    exact ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul <|
      contDiffAt_prod fun r _ ↦ hM (σ r) r
  have hadj : ∀ i j : XIdx, ContDiffAt ℝ k (fun a ↦ (M a).adjugate i j) z := by
    intro i j
    have heq : (fun a ↦ (M a).adjugate i j) = fun a ↦
        (Matrix.updateRow (M a) j (Pi.single i 1)).det := by
      ext a; rw [Matrix.adjugate_apply]
    rw [heq]
    have hdet' : (fun a ↦ (Matrix.updateRow (M a) j (Pi.single i 1)).det) =
        fun a ↦ ∑ σ : Equiv.Perm XIdx, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ r : XIdx, (Matrix.updateRow (M a) j (Pi.single i 1)) (σ r) r := by
      ext a; simp [Matrix.det_apply']
    rw [hdet']
    refine ContDiffAt.sum fun σ _ ↦ contDiffAt_const.mul <| contDiffAt_prod fun r _ ↦ ?_
    by_cases h : σ r = j
    · simp only [Matrix.updateRow_apply, h, ↓reduceIte]; exact contDiffAt_const
    · simp only [Matrix.updateRow_apply, h, ↓reduceIte]; exact hM (σ r) r
  have hdet_ne : (M z).det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hU)
  intro i j
  have heq : (fun a ↦ (M a)⁻¹ i j) = fun a ↦ (M a).det⁻¹ * (M a).adjugate i j := by
    ext a; simp [Matrix.inv_def]
  rw [heq]
  exact (hdet.inv hdet_ne).mul (hadj i j)

private lemma contDiffAt_partialJacX_entry [Fintype XIdx] [Fintype UIdx] [DecidableEq XIdx]
    {g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)} {Ω : Set ((XIdx → ℝ) × (UIdx → ℝ))} {k : ℕ∞ω}
    (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ (k + 1) (Function.uncurry g) Ω)
    {p : (XIdx → ℝ) × (UIdx → ℝ)} (hp : p ∈ Ω) (i j : XIdx) :
    ContDiffAt ℝ k (fun q : (XIdx → ℝ) × (UIdx → ℝ) ↦ partialJacX g q.1 q.2 i j) p := by
  classical
  have hg_at : ContDiffAt ℝ (k + 1) (Function.uncurry g) p := hg.contDiffAt (hΩ.mem_nhds hp)
  have hf_at : ContDiffAt ℝ k (fderiv ℝ (Function.uncurry g)) p := hg_at.fderiv_right le_rfl
  let ev : (((XIdx → ℝ) × (UIdx → ℝ)) →L[ℝ] (XIdx → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) i).comp
      (ContinuousLinearMap.apply ℝ (XIdx → ℝ) (Pi.single j (1 : ℝ), (0 : UIdx → ℝ)))
  have hev : (fun q : (XIdx → ℝ) × (UIdx → ℝ) ↦ partialJacX g q.1 q.2 i j) =ᶠ[𝓝 p]
      fun q ↦ ev (fderiv ℝ (Function.uncurry g) q) := by
    have hdiff_ev : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ (Function.uncurry g) q :=
      (hg_at.of_le (by simp : (1 : ℕ∞ω) ≤ k + 1)).eventually (by simp) |>.mono fun q hq ↦
        hq.differentiableAt one_ne_zero
    filter_upwards [hdiff_ev] with q hq
    have hvec := congr_fun (fderiv_uncurry_vec hq (Pi.single j 1) 0) i
    have hmul : (partialJacX g q.1 q.2 *ᵥ Pi.single j 1) i = partialJacX g q.1 q.2 i j := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    exact (by simpa [ev, hmul] using hvec.symm)
  exact (ev.contDiff.contDiffAt.comp p hf_at).congr_of_eventuallyEq hev

private lemma contDiffAt_partialGradX_entry [Fintype XIdx] [Fintype UIdx] [DecidableEq XIdx]
    {c : (XIdx → ℝ) → (UIdx → ℝ) → ℝ} {Ω : Set ((XIdx → ℝ) × (UIdx → ℝ))} {k : ℕ∞ω}
    (hΩ : IsOpen Ω) (hc : ContDiffOn ℝ (k + 1) (Function.uncurry c) Ω)
    {p : (XIdx → ℝ) × (UIdx → ℝ)} (hp : p ∈ Ω) (i : XIdx) :
    ContDiffAt ℝ k (fun q : (XIdx → ℝ) × (UIdx → ℝ) ↦ partialGradX c q.1 q.2 i) p := by
  have hc_at : ContDiffAt ℝ (k + 1) (Function.uncurry c) p := hc.contDiffAt (hΩ.mem_nhds hp)
  have hf_at : ContDiffAt ℝ k (fderiv ℝ (Function.uncurry c)) p := hc_at.fderiv_right le_rfl
  let ev : (((XIdx → ℝ) × (UIdx → ℝ)) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ), (0 : UIdx → ℝ))
  have hev : (fun q : (XIdx → ℝ) × (UIdx → ℝ) ↦ partialGradX c q.1 q.2 i) =ᶠ[𝓝 p]
      fun q ↦ ev (fderiv ℝ (Function.uncurry c) q) := by
    have hdiff_ev : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ (Function.uncurry c) q :=
      (hc_at.of_le (by simp : (1 : ℕ∞ω) ≤ k + 1)).eventually (by simp) |>.mono fun q hq ↦
        hq.differentiableAt one_ne_zero
    filter_upwards [hdiff_ev] with q hq
    have hx : HasFDerivAt (fun x' ↦ c x' q.2)
        ((fderiv ℝ (Function.uncurry c) q).comp (.inl ℝ _ _)) q.1 :=
      HasFDerivAt.comp (g := Function.uncurry c) (f := fun x' ↦ (x', q.2)) q.1 hq.hasFDerivAt
        ((hasFDerivAt_id q.1).prodMk (hasFDerivAt_const q.2 q.1))
    rw [partialGradX_apply, hx.fderiv]
    rfl
  exact (ev.contDiff.contDiffAt.comp p hf_at).congr_of_eventuallyEq hev

/-- **$C^k$ Regularity of the First-Order Adjoint Map**: if `c` and `g` are $C^{k+1}$ on an open
set `Ω`, `xMap` is $C^{k+1}$ on an open set `W` mapping into `Ω`, and `partialJacX g (xMap u) u`
is invertible on `W`, then `u ↦ firstOrderAdjoint c g (xMap u) u` is $C^k$ on `W`. -/
theorem contDiffOn_firstOrderAdjoint [Fintype XIdx] [Fintype UIdx] [DecidableEq XIdx]
    {c : (XIdx → ℝ) → (UIdx → ℝ) → ℝ} {g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)}
    {Ω : Set ((XIdx → ℝ) × (UIdx → ℝ))} {W : Set (UIdx → ℝ)} {xMap : (UIdx → ℝ) → (XIdx → ℝ)}
    {k : ℕ∞ω}
    (hΩ : IsOpen Ω) (hW : IsOpen W)
    (hc : ContDiffOn ℝ (k + 1) (Function.uncurry c) Ω)
    (hg : ContDiffOn ℝ (k + 1) (Function.uncurry g) Ω)
    (hx : ContDiffOn ℝ (k + 1) xMap W)
    (hmap : ∀ u ∈ W, (xMap u, u) ∈ Ω)
    (hJ : ∀ u ∈ W, IsUnit (partialJacX g (xMap u) u)) :
    ContDiffOn ℝ k (fun u ↦ firstOrderAdjoint c g (xMap u) u) W := by
  classical
  rw [contDiffOn_pi]
  intro i u hu
  have hpair : ContDiffAt ℝ k (fun u' ↦ (xMap u', u')) u :=
    ((hx.contDiffAt (hW.mem_nhds hu)).of_le (by simp)).prodMk contDiffAt_id
  have hjacT : ∀ r t : XIdx, ContDiffAt ℝ k
      (fun u' ↦ (partialJacX g (xMap u') u')ᵀ r t) u := fun r t ↦
    ContDiffAt.comp (g := fun q : (XIdx → ℝ) × (UIdx → ℝ) ↦ partialJacX g q.1 q.2 t r)
      (f := fun u' ↦ (xMap u', u')) u
      (contDiffAt_partialJacX_entry hΩ hg (hmap u hu) t r) hpair
  have hU : IsUnit ((partialJacX g (xMap u) u)ᵀ) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr <| by
      rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp (hJ u hu)
  have hinv := contDiffAt_matrix_inv_of_isUnit hjacT hU
  have hgrad : ∀ t : XIdx, ContDiffAt ℝ k (fun u' ↦ partialGradX c (xMap u') u' t) u := fun t ↦
    ContDiffAt.comp (g := fun q : (XIdx → ℝ) × (UIdx → ℝ) ↦ partialGradX c q.1 q.2 t)
      (f := fun u' ↦ (xMap u', u')) u
      (contDiffAt_partialGradX_entry hΩ hc (hmap u hu) t) hpair
  have heq : (fun u' ↦ firstOrderAdjoint c g (xMap u') u' i) =
      fun u' ↦ -(∑ t : XIdx, ((partialJacX g (xMap u') u')ᵀ)⁻¹ i t *
        partialGradX c (xMap u') u' t) := by
    ext u'; simp [firstOrderAdjoint_def, Matrix.mulVec, dotProduct]
  rw [heq]
  exact (ContDiffAt.sum fun t _ ↦ (hinv i t).mul (hgrad t)).neg.contDiffWithinAt

private lemma hasFDerivAt_transpose_mulVec_sub [Fintype XIdx]
    {α RIdx : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {M : α → Matrix XIdx RIdx ℝ} {lamMap : α → XIdx → ℝ} {u : α}
    (hM : ∀ i k, DifferentiableAt ℝ (fun u' ↦ (M u')ᵀ i k) u)
    (hlam : DifferentiableAt ℝ lamMap u) :
    HasFDerivAt (fun u' ↦ (M u')ᵀ *ᵥ (lamMap u' - lamMap u))
      ((Matrix.mulVecLin (M u)ᵀ).toContinuousLinearMap.comp (fderiv ℝ lamMap u)) u := by
  have hpi : ∀ i, HasFDerivAt (fun u' ↦ ((M u')ᵀ *ᵥ (lamMap u' - lamMap u)) i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : RIdx ↦ ℝ) i).comp
        ((Matrix.mulVecLin (M u)ᵀ).toContinuousLinearMap.comp (fderiv ℝ lamMap u))) u := by
    intro i
    have hsum : (fun u' ↦ ((M u')ᵀ *ᵥ (lamMap u' - lamMap u)) i) =
        fun u' ↦ ∑ k : XIdx, (M u')ᵀ i k * (lamMap u' k - lamMap u k) := by
      ext u'; simp [Matrix.mulVec, dotProduct]
    rw [hsum]
    have hsum_fd : HasFDerivAt
        (fun u' ↦ ∑ k : XIdx, (M u')ᵀ i k * (lamMap u' k - lamMap u k))
        (∑ k : XIdx, ((M u)ᵀ i k • fderiv ℝ (fun u' ↦ lamMap u' k - lamMap u k) u)) u := by
      refine HasFDerivAt.fun_sum fun k _ ↦ ?_
      have hk := (hM i k).hasFDerivAt.fun_mul
        (((differentiableAt_pi.mp hlam) k).sub_const (lamMap u k)).hasFDerivAt
      simpa [sub_self, zero_smul, add_zero] using hk
    refine hsum_fd.congr_fderiv ?_
    ext w
    have hpi_lam : ∀ k, DifferentiableAt ℝ (fun u' ↦ lamMap u' k) u :=
      fun k ↦ (differentiableAt_pi.mp hlam) k
    simp [Matrix.vecMul, dotProduct, fderiv_pi hpi_lam, fderiv_sub_const, mul_comm]
  exact hasFDerivAt_pi.mpr hpi

/-- Differentiating the first-order adjoint stationarity equation
`∇_x c(x(u'), u') + (∇_x g(x(u'), u'))ᵀ λ(u') = 0` yields
`(∇_x g)ᵀ (∇_u λ) = -(∇²_{xu} ℓ + ∇²_{xx} ℓ · ∇_u x)`. -/
theorem partialJacX_transpose_mul_coordJacobian_adjoint [Fintype XIdx] [Fintype UIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    {c : (XIdx → ℝ) → (UIdx → ℝ) → ℝ} {g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)}
    {xMap lamMap : (UIdx → ℝ) → (XIdx → ℝ)} {u : UIdx → ℝ}
    (hc : ContDiffAt ℝ 2 (Function.uncurry c) (xMap u, u))
    (hg : ContDiffAt ℝ 2 (Function.uncurry g) (xMap u, u))
    (hx : DifferentiableAt ℝ xMap u)
    (hlam_diff : DifferentiableAt ℝ lamMap u)
    (hlam_ev : ∀ᶠ u' in 𝓝 u, IsFirstOrderAdjoint c g (xMap u') u' (lamMap u')) :
    (partialJacX g (xMap u) u)ᵀ * coordJacobian lamMap u =
      -(hessXU (fun x' u' ↦ reducedLagrangian c g x' u' (lamMap u)) (xMap u) u +
        hessXX (fun x' u' ↦ reducedLagrangian c g x' u' (lamMap u)) (xMap u) u *
          coordJacobian xMap u) := by
  let lam := lamMap u
  let ℓ : (XIdx → ℝ) → (UIdx → ℝ) → ℝ := fun x' u' ↦ reducedLagrangian c g x' u' lam
  have hℓ : ContDiffAt ℝ 2 (Function.uncurry ℓ) (xMap u, u) := by
    have hsum : Function.uncurry ℓ =
        fun p ↦ Function.uncurry c p + ∑ k : XIdx, lam k * Function.uncurry g p k := by
      ext p; simp [ℓ, Function.uncurry, reducedLagrangian_def, dotProduct, mul_comm]
    rw [hsum]
    exact hc.add (ContDiffAt.sum fun k _ ↦ contDiffAt_const.mul (contDiffAt_pi.mp hg k))
  have hc_ev : ∀ᶠ p in 𝓝 (xMap u, u), DifferentiableAt ℝ (Function.uncurry c) p :=
    (hc.of_le (by simp : (1 : ℕ∞ω) ≤ 2)).eventually (by simp) |>.mono fun p hp ↦
      hp.differentiableAt one_ne_zero
  have hg_ev : ∀ᶠ p in 𝓝 (xMap u, u), DifferentiableAt ℝ (Function.uncurry g) p :=
    (hg.of_le (by simp : (1 : ℕ∞ω) ≤ 2)).eventually (by simp) |>.mono fun p hp ↦
      hp.differentiableAt one_ne_zero
  have hcont : ContinuousAt (fun u' ↦ (xMap u', u')) u := hx.continuousAt.prodMk continuousAt_id
  let F : (UIdx → ℝ) → (XIdx → ℝ) := fun u' ↦
    partialGradX ℓ (xMap u') u' + (partialJacX g (xMap u') u')ᵀ *ᵥ (lamMap u' - lam)
  have hF_zero : F =ᶠ[𝓝 u] 0 := by
    filter_upwards [hlam_ev, hcont.eventually hc_ev, hcont.eventually hg_ev] with u' hlam' hc' hg'
    have hslice : DifferentiableAt ℝ (fun x' ↦ (x', u')) (xMap u') :=
      ((hasFDerivAt_id (xMap u')).prodMk (hasFDerivAt_const u' (xMap u'))).differentiableAt
    have hx_c : DifferentiableAt ℝ (fun x' ↦ c x' u') (xMap u') :=
      DifferentiableAt.comp (g := Function.uncurry c) (f := fun x' ↦ (x', u')) (xMap u') hc' hslice
    have hx_g : DifferentiableAt ℝ (fun x' ↦ g x' u') (xMap u') :=
      DifferentiableAt.comp (g := Function.uncurry g) (f := fun x' ↦ (x', u')) (xMap u') hg' hslice
    have hL' : partialGradX ℓ (xMap u') u' =
        partialGradX c (xMap u') u' + (partialJacX g (xMap u') u')ᵀ *ᵥ lam :=
      partialGradX_reducedLagrangian lam hx_c hx_g
    ext i
    simp only [F, hL', Pi.add_apply, Pi.zero_apply]
    have hsplit : (partialJacX g (xMap u') u')ᵀ *ᵥ lam +
        (partialJacX g (xMap u') u')ᵀ *ᵥ (lamMap u' - lam) =
        (partialJacX g (xMap u') u')ᵀ *ᵥ lamMap u' := by
      rw [← Matrix.mulVec_add, add_sub_cancel]
    have h1 := congr_fun ((isFirstOrderAdjoint_iff c g (xMap u') u' (lamMap u')).mp hlam') i
    have h2 := congr_fun hsplit i
    simp only [Pi.add_apply, Pi.neg_apply] at h1 h2
    linarith
  have hgradL_diff : DifferentiableAt ℝ (fun q : (XIdx → ℝ) × (UIdx → ℝ) ↦
      partialGradX ℓ q.1 q.2) (xMap u, u) := by
    rw [differentiableAt_pi]
    exact fun i ↦ (hasFDerivAt_partialGradX hℓ i).1
  have hjacG_diff : ∀ i k : XIdx, DifferentiableAt ℝ
      (fun u' ↦ (partialJacX g (xMap u') u')ᵀ i k) u := by
    intro i k
    have hg_k : ContDiffAt ℝ 2 (Function.uncurry fun x' u' ↦ g x' u' k) (xMap u, u) :=
      contDiffAt_pi.mp hg k
    exact DifferentiableAt.comp (g := fun q : (XIdx → ℝ) × (UIdx → ℝ) ↦
        partialGradX (fun x' u' ↦ g x' u' k) q.1 q.2 i) (f := fun u' ↦ (xMap u', u')) u
      (hasFDerivAt_partialGradX hg_k i).1 (hx.prodMk differentiableAt_id)
  have hterm_deriv : HasFDerivAt
      (fun u' ↦ (partialJacX g (xMap u') u')ᵀ *ᵥ (lamMap u' - lam))
      ((Matrix.mulVecLin (partialJacX g (xMap u) u)ᵀ).toContinuousLinearMap.comp
        (fderiv ℝ lamMap u)) u :=
    hasFDerivAt_transpose_mulVec_sub hjacG_diff hlam_diff
  have hgradL_comp : DifferentiableAt ℝ (fun u' ↦ partialGradX ℓ (xMap u') u') u :=
    DifferentiableAt.comp (g := fun q : (XIdx → ℝ) × (UIdx → ℝ) ↦ partialGradX ℓ q.1 q.2)
      (f := fun u' ↦ (xMap u', u')) u hgradL_diff (hx.prodMk differentiableAt_id)
  have hF_fderiv : fderiv ℝ F u = 0 :=
    ((hasFDerivAt_const (0 : XIdx → ℝ) u).congr_of_eventuallyEq hF_zero).fderiv
  have hF_sum : fderiv ℝ F u = fderiv ℝ (fun u' ↦ partialGradX ℓ (xMap u') u') u +
      (Matrix.mulVecLin (partialJacX g (xMap u) u)ᵀ).toContinuousLinearMap.comp
        (fderiv ℝ lamMap u) :=
    (hgradL_comp.hasFDerivAt.add hterm_deriv).fderiv
  have hjacF : coordJacobian (fun u' ↦ partialGradX ℓ (xMap u') u') u +
      (partialJacX g (xMap u) u)ᵀ * coordJacobian lamMap u = 0 := by
    ext i j
    have h0 := congr_fun (DFunLike.congr_fun (hF_sum.symm.trans hF_fderiv) (Pi.single j 1)) i
    rw [zero_apply, Pi.zero_apply, add_apply, Pi.add_apply,
      ← coordJacobian_apply_eq_fderiv hgradL_comp i j] at h0
    have hmul : ((Matrix.mulVecLin (partialJacX g (xMap u) u)ᵀ).toContinuousLinearMap.comp
        (fderiv ℝ lamMap u)) (Pi.single j 1) i =
        ((partialJacX g (xMap u) u)ᵀ * coordJacobian lamMap u) i j := by
      simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
        Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        coordJacobian_apply_eq_fderiv hlam_diff]
    rw [hmul] at h0
    exact h0
  have hchain : coordJacobian (fun u' ↦ partialGradX ℓ (xMap u') u') u =
      hessXU ℓ (xMap u) u + hessXX ℓ (xMap u) u * coordJacobian xMap u := by
    rw [hessXU_def, hessXX_def]
    exact coordJacobian_comp_stateMap (r := fun x' u' ↦ partialGradX ℓ x' u') hgradL_diff hx
  rw [hchain] at hjacF
  exact eq_neg_of_add_eq_zero_right hjacF

/-- Explicit Jacobian formula for the first-order adjoint map `lamMap`:
`∇_u λ = -((∇_x g)ᵀ)⁻¹ (∇²_{xu} ℓ + ∇²_{xx} ℓ · ∇_u x)`. -/
theorem coordJacobian_firstOrderAdjoint [Fintype XIdx] [Fintype UIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    {c : (XIdx → ℝ) → (UIdx → ℝ) → ℝ} {g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)}
    {xMap lamMap : (UIdx → ℝ) → (XIdx → ℝ)} {u : UIdx → ℝ}
    (hc : ContDiffAt ℝ 2 (Function.uncurry c) (xMap u, u))
    (hg : ContDiffAt ℝ 2 (Function.uncurry g) (xMap u, u))
    (hx : DifferentiableAt ℝ xMap u)
    (hlam_diff : DifferentiableAt ℝ lamMap u)
    (hlam_ev : ∀ᶠ u' in 𝓝 u, IsFirstOrderAdjoint c g (xMap u') u' (lamMap u'))
    (hJ : IsUnit (partialJacX g (xMap u) u)) :
    coordJacobian lamMap u =
      -((partialJacX g (xMap u) u)ᵀ)⁻¹ *
        (hessXU (fun x' u' ↦ reducedLagrangian c g x' u' (lamMap u)) (xMap u) u +
          hessXX (fun x' u' ↦ reducedLagrangian c g x' u' (lamMap u)) (xMap u) u *
            coordJacobian xMap u) := by
  have hdet : IsUnit ((partialJacX g (xMap u) u)ᵀ).det := by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hJ
  have hmul := partialJacX_transpose_mul_coordJacobian_adjoint hc hg hx hlam_diff hlam_ev
  calc
    coordJacobian lamMap u = (1 : Matrix XIdx XIdx ℝ) * coordJacobian lamMap u :=
      (Matrix.one_mul _).symm
    _ = (((partialJacX g (xMap u) u)ᵀ)⁻¹ * (partialJacX g (xMap u) u)ᵀ) *
        coordJacobian lamMap u := by rw [Matrix.nonsing_inv_mul _ hdet]
    _ = ((partialJacX g (xMap u) u)ᵀ)⁻¹ *
        ((partialJacX g (xMap u) u)ᵀ * coordJacobian lamMap u) := Matrix.mul_assoc _ _ _
    _ = -((partialJacX g (xMap u) u)ᵀ)⁻¹ * _ := by rw [hmul, Matrix.mul_neg, Matrix.neg_mul]

end AdjointSmoothness

/-! ### 3. Second-Order Adjoint System and Reduced Hessian-Vector Products -/

section SecondOrderAdjoint

variable {XIdx UIdx : Type*}

/-- Second-order adjoint equation
`(∇_x g(x, u))ᵀ ψ = -(∇²_{xu} ℓ(x, u, λ) · w + ∇²_{xx} ℓ(x, u, λ) · z)`. -/
def IsSecondOrderAdjoint [Fintype XIdx] [Fintype UIdx] [DecidableEq XIdx] [DecidableEq UIdx]
    (c : (XIdx → ℝ) → (UIdx → ℝ) → ℝ) (g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ))
    (x : XIdx → ℝ) (u : UIdx → ℝ) (lam : XIdx → ℝ) (w : UIdx → ℝ) (z psi : XIdx → ℝ) : Prop :=
  (partialJacX g x u)ᵀ *ᵥ psi =
    -(hessXU (fun x' u' ↦ reducedLagrangian c g x' u' lam) x u *ᵥ w +
      hessXX (fun x' u' ↦ reducedLagrangian c g x' u' lam) x u *ᵥ z)

@[simp, grind =] lemma isSecondOrderAdjoint_iff [Fintype XIdx] [Fintype UIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    (c : (XIdx → ℝ) → (UIdx → ℝ) → ℝ) (g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ))
    (x : XIdx → ℝ) (u : UIdx → ℝ) (lam : XIdx → ℝ) (w : UIdx → ℝ) (z psi : XIdx → ℝ) :
    IsSecondOrderAdjoint c g x u lam w z psi ↔
      (partialJacX g x u)ᵀ *ᵥ psi =
        -(hessXU (fun x' u' ↦ reducedLagrangian c g x' u' lam) x u *ᵥ w +
          hessXX (fun x' u' ↦ reducedLagrangian c g x' u' lam) x u *ᵥ z) :=
  Iff.rfl

/-- Closed-form second-order adjoint multiplier
`ψ = -((∇_x g(x, u))ᵀ)⁻¹ (∇²_{xu} ℓ · w + ∇²_{xx} ℓ · z)`. -/
noncomputable def secondOrderAdjoint [Fintype XIdx] [Fintype UIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    (c : (XIdx → ℝ) → (UIdx → ℝ) → ℝ) (g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ))
    (x : XIdx → ℝ) (u : UIdx → ℝ) (lam : XIdx → ℝ) (w : UIdx → ℝ) (z : XIdx → ℝ) : XIdx → ℝ :=
  -((partialJacX g x u)ᵀ)⁻¹ *ᵥ
    (hessXU (fun x' u' ↦ reducedLagrangian c g x' u' lam) x u *ᵥ w +
      hessXX (fun x' u' ↦ reducedLagrangian c g x' u' lam) x u *ᵥ z)

lemma secondOrderAdjoint_def [Fintype XIdx] [Fintype UIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    (c : (XIdx → ℝ) → (UIdx → ℝ) → ℝ) (g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ))
    (x : XIdx → ℝ) (u : UIdx → ℝ) (lam : XIdx → ℝ) (w : UIdx → ℝ) (z : XIdx → ℝ) :
    secondOrderAdjoint c g x u lam w z =
      -((partialJacX g x u)ᵀ)⁻¹ *ᵥ
        (hessXU (fun x' u' ↦ reducedLagrangian c g x' u' lam) x u *ᵥ w +
          hessXX (fun x' u' ↦ reducedLagrangian c g x' u' lam) x u *ᵥ z) := rfl

theorem isSecondOrderAdjoint_secondOrderAdjoint [Fintype XIdx] [Fintype UIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    {c : (XIdx → ℝ) → (UIdx → ℝ) → ℝ} {g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)}
    {x : XIdx → ℝ} {u : UIdx → ℝ} (hJ : IsUnit (partialJacX g x u))
    (lam : XIdx → ℝ) (w : UIdx → ℝ) (z : XIdx → ℝ) :
    IsSecondOrderAdjoint c g x u lam w z (secondOrderAdjoint c g x u lam w z) := by
  have hdet : IsUnit ((partialJacX g x u)ᵀ).det := by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hJ
  rw [isSecondOrderAdjoint_iff, secondOrderAdjoint_def, Matrix.neg_mulVec, Matrix.mulVec_neg,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

theorem eq_secondOrderAdjoint_iff_isSecondOrderAdjoint [Fintype XIdx] [Fintype UIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    {c : (XIdx → ℝ) → (UIdx → ℝ) → ℝ} {g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)}
    {x : XIdx → ℝ} {u : UIdx → ℝ} {lam : XIdx → ℝ} {w : UIdx → ℝ} {z psi : XIdx → ℝ}
    (hJ : IsUnit (partialJacX g x u)) :
    psi = secondOrderAdjoint c g x u lam w z ↔ IsSecondOrderAdjoint c g x u lam w z psi := by
  refine ⟨fun h ↦ h ▸ isSecondOrderAdjoint_secondOrderAdjoint hJ lam w z, fun hpsi ↦ ?_⟩
  have hdet : IsUnit ((partialJacX g x u)ᵀ).det := by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hJ
  calc
    psi = (1 : Matrix XIdx XIdx ℝ) *ᵥ psi := (Matrix.one_mulVec _).symm
    _ = (((partialJacX g x u)ᵀ)⁻¹ * (partialJacX g x u)ᵀ) *ᵥ psi := by
      rw [Matrix.nonsing_inv_mul _ hdet]
    _ = ((partialJacX g x u)ᵀ)⁻¹ *ᵥ ((partialJacX g x u)ᵀ *ᵥ psi) :=
      (Matrix.mulVec_mulVec _ _ _).symm
    _ = secondOrderAdjoint c g x u lam w z := by
      rw [hpsi, secondOrderAdjoint_def, Matrix.neg_mulVec, Matrix.mulVec_neg]

/-- Unique solvability of the second-order adjoint system when `partialJacX g x u` is
invertible. -/
theorem existsUnique_isSecondOrderAdjoint [Fintype XIdx] [Fintype UIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    (c : (XIdx → ℝ) → (UIdx → ℝ) → ℝ) {g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)}
    {x : XIdx → ℝ} {u : UIdx → ℝ} (hJ : IsUnit (partialJacX g x u))
    (lam : XIdx → ℝ) (w : UIdx → ℝ) (z : XIdx → ℝ) :
    ∃! psi : XIdx → ℝ, IsSecondOrderAdjoint c g x u lam w z psi :=
  ⟨secondOrderAdjoint c g x u lam w z, isSecondOrderAdjoint_secondOrderAdjoint hJ lam w z,
    fun _ hpsi ↦ (eq_secondOrderAdjoint_iff_isSecondOrderAdjoint hJ).mpr hpsi⟩

private lemma contDiffAt_reducedLagrangian [Fintype XIdx] [Fintype UIdx]
    {c : (XIdx → ℝ) → (UIdx → ℝ) → ℝ} {g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)}
    {p : (XIdx → ℝ) × (UIdx → ℝ)} {k : ℕ∞ω}
    (hc : ContDiffAt ℝ k (Function.uncurry c) p)
    (hg : ContDiffAt ℝ k (Function.uncurry g) p) (lam : XIdx → ℝ) :
    ContDiffAt ℝ k (Function.uncurry fun x' u' ↦ reducedLagrangian c g x' u' lam) p := by
  have hsum : (Function.uncurry fun x' u' ↦ reducedLagrangian c g x' u' lam) =
      fun q ↦ Function.uncurry c q + ∑ i : XIdx, lam i * Function.uncurry g q i := by
    ext q; simp [Function.uncurry, reducedLagrangian_def, dotProduct, mul_comm]
  rw [hsum]
  exact hc.add (ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul (contDiffAt_pi.mp hg i))

/-- **Second-Order Adjoint-Adjoint Hessian-Vector Product Theorem**:
for $C^2$ `c, g` near `(xMap u, u)` and $C^2$ `xMap` on an open neighborhood `W` of `u` solving
`g (xMap u') u' = 0` with invertible `partialJacX g (xMap u) u`, letting `x = xMap u`,
`lam = firstOrderAdjoint c g x u`, `z` satisfy `IsForwardTangent g x u w z`, and `psi` satisfy
`IsSecondOrderAdjoint c g x u lam w z psi`:
`(∇²_u (c(x(u), u))) w = (∇²_{uu} ℓ) w + (∇²_{ux} ℓ) z + (∇_u g)ᵀ ψ`. -/
theorem coordHessian_reduced_mulVec [Fintype XIdx] [Fintype UIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    {c : (XIdx → ℝ) → (UIdx → ℝ) → ℝ} {g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)}
    {W : Set (UIdx → ℝ)} {xMap : (UIdx → ℝ) → (XIdx → ℝ)} {u w : UIdx → ℝ} {z psi : XIdx → ℝ}
    (hW : IsOpen W) (hu : u ∈ W)
    (hc : ContDiffAt ℝ 2 (Function.uncurry c) (xMap u, u))
    (hg : ContDiffAt ℝ 2 (Function.uncurry g) (xMap u, u))
    (hx : ContDiffOn ℝ 2 xMap W)
    (hg_zero : ∀ u' ∈ W, g (xMap u') u' = 0)
    (hJ : IsUnit (partialJacX g (xMap u) u))
    (hz : IsForwardTangent g (xMap u) u w z)
    (hpsi : IsSecondOrderAdjoint c g (xMap u) u (firstOrderAdjoint c g (xMap u) u) w z psi) :
    coordHessian (fun u' ↦ c (xMap u') u') u *ᵥ w =
      hessUU (fun x' u' ↦ reducedLagrangian c g x' u' (firstOrderAdjoint c g (xMap u) u))
          (xMap u) u *ᵥ w +
        hessUX (fun x' u' ↦ reducedLagrangian c g x' u' (firstOrderAdjoint c g (xMap u) u))
          (xMap u) u *ᵥ z +
        (partialJacU g (xMap u) u)ᵀ *ᵥ psi := by
  classical
  let lam := firstOrderAdjoint c g (xMap u) u
  let ℓ : (XIdx → ℝ) → (UIdx → ℝ) → ℝ := fun x' u' ↦ reducedLagrangian c g x' u' lam
  have hx_at : ContDiffAt ℝ 2 xMap u := hx.contDiffAt (hW.mem_nhds hu)
  have hx_diff : DifferentiableAt ℝ xMap u := hx_at.differentiableAt two_ne_zero
  have hℓ : ContDiffAt ℝ 2 (Function.uncurry ℓ) (xMap u, u) :=
    contDiffAt_reducedLagrangian hc hg lam
  have hc_on : ∃ Ωc, IsOpen Ωc ∧ (xMap u, u) ∈ Ωc ∧ ContDiffOn ℝ 2 (Function.uncurry c) Ωc := by
    obtain ⟨s, hs, hcs⟩ := hc.contDiffOn le_rfl (by simp)
    obtain ⟨Ωc, hΩc_sub, hΩc_open, hpΩc⟩ := mem_nhds_iff.mp hs
    exact ⟨Ωc, hΩc_open, hpΩc, hcs.mono hΩc_sub⟩
  have hg_on : ∃ Ωg, IsOpen Ωg ∧ (xMap u, u) ∈ Ωg ∧ ContDiffOn ℝ 2 (Function.uncurry g) Ωg := by
    obtain ⟨s, hs, hgs⟩ := hg.contDiffOn le_rfl (by simp)
    obtain ⟨Ωg, hΩg_sub, hΩg_open, hpΩg⟩ := mem_nhds_iff.mp hs
    exact ⟨Ωg, hΩg_open, hpΩg, hgs.mono hΩg_sub⟩
  obtain ⟨Ωc, hΩc, hpΩc, hcΩc⟩ := hc_on
  obtain ⟨Ωg, hΩg, hpΩg, hgΩg⟩ := hg_on
  let Ω := Ωc ∩ Ωg
  have hΩ : IsOpen Ω := hΩc.inter hΩg
  have hpΩ : (xMap u, u) ∈ Ω := ⟨hpΩc, hpΩg⟩
  have hcΩ : ContDiffOn ℝ 2 (Function.uncurry c) Ω := hcΩc.mono Set.inter_subset_left
  have hgΩ : ContDiffOn ℝ 2 (Function.uncurry g) Ω := hgΩg.mono Set.inter_subset_right
  have hReg : IsOpen {p ∈ Ω | IsUnit (partialJacX g p.1 p.2)} :=
    isOpen_isUnit_partialJacX_inter hΩ hgΩ two_ne_zero
  let W₁ : Set (UIdx → ℝ) :=
    W ∩ (fun u' ↦ (xMap u', u')) ⁻¹' {p ∈ Ω | IsUnit (partialJacX g p.1 p.2)}
  have hW₁ : IsOpen W₁ :=
    (hx.continuousOn.prodMk continuousOn_id).isOpen_inter_preimage hW hReg
  have huW₁ : u ∈ W₁ := ⟨hu, hpΩ, hJ⟩
  let lamMap : (UIdx → ℝ) → (XIdx → ℝ) := fun u' ↦ firstOrderAdjoint c g (xMap u') u'
  have h12 : ((1 : ℕ∞ω) + 1) ≤ 2 := by norm_num
  have hlam_c1 : ContDiffOn ℝ 1 lamMap W₁ :=
    contDiffOn_firstOrderAdjoint hΩ hW₁ (hcΩ.of_le h12) (hgΩ.of_le h12)
      ((hx.mono Set.inter_subset_left).of_le h12)
      (fun u' hu' ↦ hu'.2.1) (fun u' hu' ↦ hu'.2.2)
  have hlam_diff : DifferentiableAt ℝ lamMap u :=
    (hlam_c1.contDiffAt (hW₁.mem_nhds huW₁)).differentiableAt one_ne_zero
  have hlam_ev : ∀ᶠ u' in 𝓝 u, IsFirstOrderAdjoint c g (xMap u') u' (lamMap u') :=
    eventually_nhds_iff.mpr ⟨W₁, fun u' hu' ↦ isFirstOrderAdjoint_firstOrderAdjoint hu'.2.2,
      hW₁, huW₁⟩
  have hgrad_ev : ∀ᶠ u' in 𝓝 u, coordGrad (fun u'' ↦ c (xMap u'') u'') u' =
      partialGradU ℓ (xMap u') u' + (partialJacU g (xMap u') u')ᵀ *ᵥ (lamMap u' - lam) := by
    filter_upwards [hW₁.mem_nhds huW₁] with u' hu'
    have hg_u' : ∀ᶠ u'' in 𝓝 u', g (xMap u'') u'' = 0 :=
      eventually_nhds_iff.mpr ⟨W, fun u'' hu'' ↦ hg_zero u'' hu'', hW, hu'.1⟩
    have hc_u' : DifferentiableAt ℝ (Function.uncurry c) (xMap u', u') :=
      (hcΩ.contDiffAt (hΩ.mem_nhds hu'.2.1)).differentiableAt two_ne_zero
    have hg_u'' : DifferentiableAt ℝ (Function.uncurry g) (xMap u', u') :=
      (hgΩ.contDiffAt (hΩ.mem_nhds hu'.2.1)).differentiableAt two_ne_zero
    have hx_u' : DifferentiableAt ℝ xMap u' :=
      (hx.contDiffAt (hW.mem_nhds hu'.1)).differentiableAt two_ne_zero
    have h1 := coordGrad_reduced_eq_firstOrderAdjoint hg_u' hc_u' hg_u'' hx_u' hu'.2.2
    have hslice : DifferentiableAt ℝ (fun u'' ↦ (xMap u', u'')) u' :=
      ((hasFDerivAt_const (xMap u') u').prodMk (hasFDerivAt_id u')).differentiableAt
    have hL' := partialGradU_reducedLagrangian lam
      (DifferentiableAt.comp (g := Function.uncurry c) (f := fun u'' ↦ (xMap u', u'')) u'
        hc_u' hslice)
      (DifferentiableAt.comp (g := Function.uncurry g) (f := fun u'' ↦ (xMap u', u'')) u'
        hg_u'' hslice)
    ext j
    have hsplit : (partialJacU g (xMap u') u')ᵀ *ᵥ lam +
        (partialJacU g (xMap u') u')ᵀ *ᵥ (lamMap u' - lam) =
        (partialJacU g (xMap u') u')ᵀ *ᵥ lamMap u' := by
      rw [← Matrix.mulVec_add, add_sub_cancel]
    have h1j := congr_fun h1 j
    have h2j := congr_fun hsplit j
    have hL'j := congr_fun hL' j
    simp only [ℓ, Pi.add_apply] at h1j h2j hL'j ⊢
    linarith
  have hgradU_diff : DifferentiableAt ℝ (fun q : (XIdx → ℝ) × (UIdx → ℝ) ↦
      partialGradU ℓ q.1 q.2) (xMap u, u) := by
    rw [differentiableAt_pi]
    exact fun j ↦ (hasFDerivAt_partialGradU hℓ j).1
  have hgradU_comp : DifferentiableAt ℝ (fun u' ↦ partialGradU ℓ (xMap u') u') u :=
    DifferentiableAt.comp (g := fun q : (XIdx → ℝ) × (UIdx → ℝ) ↦ partialGradU ℓ q.1 q.2)
      (f := fun u' ↦ (xMap u', u')) u hgradU_diff (hx_diff.prodMk differentiableAt_id)
  have hjacU_diff : ∀ j k, DifferentiableAt ℝ (fun u' ↦ (partialJacU g (xMap u') u')ᵀ j k) u := by
    intro j k
    have hg_k : ContDiffAt ℝ 2 (Function.uncurry fun x' u' ↦ g x' u' k) (xMap u, u) :=
      contDiffAt_pi.mp hg k
    exact DifferentiableAt.comp (g := fun q : (XIdx → ℝ) × (UIdx → ℝ) ↦
        partialGradU (fun x' u' ↦ g x' u' k) q.1 q.2 j) (f := fun u' ↦ (xMap u', u')) u
      (hasFDerivAt_partialGradU hg_k j).1 (hx_diff.prodMk differentiableAt_id)
  have hterm_deriv : HasFDerivAt
      (fun u' ↦ (partialJacU g (xMap u') u')ᵀ *ᵥ (lamMap u' - lam))
      ((Matrix.mulVecLin (partialJacU g (xMap u) u)ᵀ).toContinuousLinearMap.comp
        (fderiv ℝ lamMap u)) u :=
    hasFDerivAt_transpose_mulVec_sub hjacU_diff hlam_diff
  have hhess_eq : coordHessian (fun u' ↦ c (xMap u') u') u =
      hessUU ℓ (xMap u) u + hessUX ℓ (xMap u) u * coordJacobian xMap u +
        (partialJacU g (xMap u) u)ᵀ * coordJacobian lamMap u := by
    rw [coordHessian_def, coordJacobian_congr hgrad_ev]
    have hjac_sum : coordJacobian (fun u' ↦ partialGradU ℓ (xMap u') u' +
        (partialJacU g (xMap u') u')ᵀ *ᵥ (lamMap u' - lam)) u =
        coordJacobian (fun u' ↦ partialGradU ℓ (xMap u') u') u +
          (partialJacU g (xMap u) u)ᵀ * coordJacobian lamMap u := by
      have htot := hgradU_comp.hasFDerivAt.fun_add hterm_deriv
      ext j l
      rw [coordJacobian_apply_eq_fderiv htot.differentiableAt j l, htot.fderiv,
        add_apply, Pi.add_apply, Matrix.add_apply,
        ← coordJacobian_apply_eq_fderiv hgradU_comp j l]
      congr 1
      simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
        Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        coordJacobian_apply_eq_fderiv hlam_diff]
    have hchainU : coordJacobian (fun u' ↦ partialGradU ℓ (xMap u') u') u =
        hessUU ℓ (xMap u) u + hessUX ℓ (xMap u) u * coordJacobian xMap u := by
      rw [hessUU_def, hessUX_def]
      exact coordJacobian_comp_stateMap (r := fun x' u' ↦ partialGradU ℓ x' u') hgradU_diff hx_diff
    rw [hjac_sum, hchainU]
  have hg_ev : ∀ᶠ u' in 𝓝 u, g (xMap u') u' = 0 :=
    eventually_nhds_iff.mpr ⟨W, fun u' hu' ↦ hg_zero u' hu', hW, hu⟩
  have hx_S : coordJacobian xMap u = sensitivityMatrix g (xMap u) u :=
    coordJacobian_eq_sensitivityMatrix hg_ev (hg.differentiableAt two_ne_zero) hx_diff hJ
  have hz_eq : coordJacobian xMap u *ᵥ w = z := by
    rw [hx_S]
    exact ((eq_sensitivityMatrix_mulVec_iff_isForwardTangent hJ).mpr hz).symm
  have hlam_jac := partialJacX_transpose_mul_coordJacobian_adjoint hc hg hx_diff hlam_diff hlam_ev
  have hdetT : IsUnit ((partialJacX g (xMap u) u)ᵀ).det := by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hJ
  have hpsi_lam : coordJacobian lamMap u *ᵥ w = psi := by
    have hmul : (partialJacX g (xMap u) u)ᵀ *ᵥ (coordJacobian lamMap u *ᵥ w) =
        (partialJacX g (xMap u) u)ᵀ *ᵥ psi := by
      rw [Matrix.mulVec_mulVec, hlam_jac, Matrix.neg_mulVec, Matrix.add_mulVec,
        ← Matrix.mulVec_mulVec, hz_eq, (isSecondOrderAdjoint_iff _ _ _ _ _ _ _ _).mp hpsi]
    calc
      coordJacobian lamMap u *ᵥ w =
          (1 : Matrix XIdx XIdx ℝ) *ᵥ (coordJacobian lamMap u *ᵥ w) := (Matrix.one_mulVec _).symm
      _ = (((partialJacX g (xMap u) u)ᵀ)⁻¹ * (partialJacX g (xMap u) u)ᵀ) *ᵥ
            (coordJacobian lamMap u *ᵥ w) := by rw [Matrix.nonsing_inv_mul _ hdetT]
      _ = ((partialJacX g (xMap u) u)ᵀ)⁻¹ *ᵥ
            ((partialJacX g (xMap u) u)ᵀ *ᵥ (coordJacobian lamMap u *ᵥ w)) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = ((partialJacX g (xMap u) u)ᵀ)⁻¹ *ᵥ ((partialJacX g (xMap u) u)ᵀ *ᵥ psi) := by rw [hmul]
      _ = (((partialJacX g (xMap u) u)ᵀ)⁻¹ * (partialJacX g (xMap u) u)ᵀ) *ᵥ psi :=
          Matrix.mulVec_mulVec _ _ _
      _ = psi := by rw [Matrix.nonsing_inv_mul _ hdetT, Matrix.one_mulVec]
  rw [hhess_eq, Matrix.add_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, hz_eq, hpsi_lam]

/-- Schwarz-transpose variant of `coordHessian_reduced_mulVec`, writing the mixed term as
`(hessXU ℓ x u)ᵀ *ᵥ z`. -/
theorem coordHessian_reduced_mulVec_transpose [Fintype XIdx] [Fintype UIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    {c : (XIdx → ℝ) → (UIdx → ℝ) → ℝ} {g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)}
    {W : Set (UIdx → ℝ)} {xMap : (UIdx → ℝ) → (XIdx → ℝ)} {u w : UIdx → ℝ} {z psi : XIdx → ℝ}
    (hW : IsOpen W) (hu : u ∈ W)
    (hc : ContDiffAt ℝ 2 (Function.uncurry c) (xMap u, u))
    (hg : ContDiffAt ℝ 2 (Function.uncurry g) (xMap u, u))
    (hx : ContDiffOn ℝ 2 xMap W)
    (hg_zero : ∀ u' ∈ W, g (xMap u') u' = 0)
    (hJ : IsUnit (partialJacX g (xMap u) u))
    (hz : IsForwardTangent g (xMap u) u w z)
    (hpsi : IsSecondOrderAdjoint c g (xMap u) u (firstOrderAdjoint c g (xMap u) u) w z psi) :
    coordHessian (fun u' ↦ c (xMap u') u') u *ᵥ w =
      hessUU (fun x' u' ↦ reducedLagrangian c g x' u' (firstOrderAdjoint c g (xMap u) u))
          (xMap u) u *ᵥ w +
        (hessXU (fun x' u' ↦ reducedLagrangian c g x' u' (firstOrderAdjoint c g (xMap u) u))
          (xMap u) u)ᵀ *ᵥ z +
        (partialJacU g (xMap u) u)ᵀ *ᵥ psi := by
  have hℓ : ContDiffAt ℝ 2 (Function.uncurry fun x' u' ↦
      reducedLagrangian c g x' u' (firstOrderAdjoint c g (xMap u) u)) (xMap u, u) :=
    contDiffAt_reducedLagrangian hc hg _
  rw [transpose_hessXU hℓ]
  exact coordHessian_reduced_mulVec hW hu hc hg hx hg_zero hJ hz hpsi

/-- **Full Reduced Hessian Congruence Formula**:
`coordHessian (fun u' ↦ c (xMap u') u') u = H_uu + H_ux * S + Sᵀ * H_xu + Sᵀ * H_xx * S`,
where `S = sensitivityMatrix g (xMap u) u`. -/
theorem coordHessian_reduced_eq_congruence [Fintype XIdx] [Fintype UIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    {c : (XIdx → ℝ) → (UIdx → ℝ) → ℝ} {g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)}
    {W : Set (UIdx → ℝ)} {xMap : (UIdx → ℝ) → (XIdx → ℝ)} {u : UIdx → ℝ}
    (hW : IsOpen W) (hu : u ∈ W)
    (hc : ContDiffAt ℝ 2 (Function.uncurry c) (xMap u, u))
    (hg : ContDiffAt ℝ 2 (Function.uncurry g) (xMap u, u))
    (hx : ContDiffOn ℝ 2 xMap W)
    (hg_zero : ∀ u' ∈ W, g (xMap u') u' = 0)
    (hJ : IsUnit (partialJacX g (xMap u) u)) :
    let lam := firstOrderAdjoint c g (xMap u) u
    let ℓ : (XIdx → ℝ) → (UIdx → ℝ) → ℝ := fun x' u' ↦ reducedLagrangian c g x' u' lam
    let S := sensitivityMatrix g (xMap u) u
    coordHessian (fun u' ↦ c (xMap u') u') u =
      hessUU ℓ (xMap u) u + hessUX ℓ (xMap u) u * S +
        Sᵀ * hessXU ℓ (xMap u) u + Sᵀ * hessXX ℓ (xMap u) u * S := by
  intro lam ℓ S
  ext i j
  have hcol : ∀ w : UIdx → ℝ,
      coordHessian (fun u' ↦ c (xMap u') u') u *ᵥ w =
        (hessUU ℓ (xMap u) u + hessUX ℓ (xMap u) u * S +
          Sᵀ * hessXU ℓ (xMap u) u + Sᵀ * hessXX ℓ (xMap u) u * S) *ᵥ w := by
    intro w
    let z := forwardTangent g (xMap u) u w
    let psi := secondOrderAdjoint c g (xMap u) u lam w z
    have hmain := coordHessian_reduced_mulVec hW hu hc hg hx hg_zero hJ
      (isForwardTangent_forwardTangent hJ w) (isSecondOrderAdjoint_secondOrderAdjoint hJ lam w z)
    have hST : (partialJacU g (xMap u) u)ᵀ *ᵥ psi =
        Sᵀ *ᵥ (hessXU ℓ (xMap u) u *ᵥ w + hessXX ℓ (xMap u) u *ᵥ (S *ᵥ w)) := by
      have hS : Sᵀ = -(partialJacU g (xMap u) u)ᵀ * ((partialJacX g (xMap u) u)ᵀ)⁻¹ := by
        simp [S, sensitivityMatrix_def, Matrix.transpose_mul, Matrix.transpose_neg,
          Matrix.transpose_nonsing_inv]
      have hz_eq : z = S *ᵥ w := rfl
      dsimp only [psi]
      rw [secondOrderAdjoint_def, hz_eq, hS, Matrix.neg_mul, Matrix.neg_mulVec,
        Matrix.mulVec_neg, Matrix.neg_mulVec, Matrix.mulVec_mulVec]
    rw [hmain, hST]
    simp only [forwardTangent_def, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.mul_assoc]
    abel
  have h1 := congr_fun (hcol (Pi.single j 1)) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h1

end SecondOrderAdjoint

/-! ### 4. Auxiliary Scalarized Lagrangian, Forward-Over-Reverse, and Discrepancy -/

section AuxLagrangianAndCounterexample

variable {XIdx UIdx : Type*}

/-- Auxiliary scalarized Lagrangian `ℓ̂(x, u, λ, ψ) = ℓ(x, u, λ) + g(x, u) · ψ`. -/
def auxSecondOrderLagrangian [Fintype XIdx]
    (c : (XIdx → ℝ) → (UIdx → ℝ) → ℝ) (g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ))
    (x : XIdx → ℝ) (u : UIdx → ℝ) (lam psi : XIdx → ℝ) : ℝ :=
  reducedLagrangian c g x u lam + g x u ⬝ᵥ psi

lemma auxSecondOrderLagrangian_def [Fintype XIdx]
    (c : (XIdx → ℝ) → (UIdx → ℝ) → ℝ) (g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ))
    (x : XIdx → ℝ) (u : UIdx → ℝ) (lam psi : XIdx → ℝ) :
    auxSecondOrderLagrangian c g x u lam psi =
      reducedLagrangian c g x u lam + g x u ⬝ᵥ psi := rfl

/-- Control partial gradient of `auxSecondOrderLagrangian` decomposes as
`∇_u ℓ̂ = ∇_u ℓ + (∇_u g)ᵀ ψ`. -/
theorem partialGradU_auxSecondOrderLagrangian [Fintype XIdx] [Finite UIdx] [DecidableEq UIdx]
    {c : (XIdx → ℝ) → (UIdx → ℝ) → ℝ} {g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)}
    {x : XIdx → ℝ} {u : UIdx → ℝ} (lam psi : XIdx → ℝ)
    (hc : DifferentiableAt ℝ (fun u' ↦ c x u') u)
    (hg : DifferentiableAt ℝ (fun u' ↦ g x u') u) :
    partialGradU (fun x' u' ↦ auxSecondOrderLagrangian c g x' u' lam psi) x u =
      partialGradU (fun x' u' ↦ reducedLagrangian c g x' u' lam) x u +
        (partialJacU g x u)ᵀ *ᵥ psi := by
  cases nonempty_fintype UIdx
  have hℓ : DifferentiableAt ℝ (fun u' ↦ reducedLagrangian c g x u' lam) u := by
    have hsum : (fun u' ↦ reducedLagrangian c g x u' lam) =
        fun u' ↦ c x u' + ∑ k : XIdx, lam k * g x u' k := by
      ext u'; simp [reducedLagrangian_def, dotProduct, mul_comm]
    rw [hsum]
    exact hc.add (DifferentiableAt.fun_sum fun k _ ↦ ((differentiableAt_pi.mp hg) k).const_mul _)
  have hdot : DifferentiableAt ℝ (fun u' ↦ g x u' ⬝ᵥ psi) u := by
    have hsum : (fun u' ↦ g x u' ⬝ᵥ psi) = fun u' ↦ ∑ k : XIdx, psi k * g x u' k := by
      ext u'; simp [dotProduct, mul_comm]
    rw [hsum]
    exact DifferentiableAt.fun_sum fun k _ ↦ ((differentiableAt_pi.mp hg) k).const_mul _
  rw [partialGradU_def]
  change coordGrad (fun u' ↦ reducedLagrangian c g x u' lam + g x u' ⬝ᵥ psi) u = _
  rw [coordGrad_add hℓ hdot, coordGrad_dotProduct_const hg psi]
  rfl

/-- **Forward-Over-Reverse Mixed Directional Identity**:
`(∇²_{xu} φ(x, u)) w = ∇_x (∇_u φ(·, u) · w)(x)` avoiding explicit second-order tensors. -/
theorem hessXU_mulVec_eq_partialGradX [Fintype XIdx] [Fintype UIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    {φ : (XIdx → ℝ) → (UIdx → ℝ) → ℝ} {x : XIdx → ℝ} {u : UIdx → ℝ}
    (hφ : ContDiffAt ℝ 2 (Function.uncurry φ) (x, u)) (w : UIdx → ℝ) :
    hessXU φ x u *ᵥ w = partialGradX (fun x' u' ↦ partialGradU φ x' u' ⬝ᵥ w) x u := by
  have hsymm : hessXU φ x u = (hessUX φ x u)ᵀ := by
    rw [← transpose_hessXU hφ, Matrix.transpose_transpose]
  have hdiffU : DifferentiableAt ℝ (fun x' ↦ partialGradU φ x' u) x :=
    DifferentiableAt.comp (g := fun q : (XIdx → ℝ) × (UIdx → ℝ) ↦ partialGradU φ q.1 q.2)
      (f := fun x' ↦ (x', u)) x
      (differentiableAt_pi.mpr fun j ↦ (hasFDerivAt_partialGradU hφ j).1)
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const u x)).differentiableAt
  rw [hsymm, hessUX_def, partialGradX_def]
  exact (coordGrad_dotProduct_const hdiffU w).symm

/-- **Forward-Over-Reverse State-State Directional Identity**:
`(∇²_{xx} φ(x, u)) z = ∇_x (∇_x φ(·, u) · z)(x)` avoiding explicit state-state Hessians. -/
theorem hessXX_mulVec_eq_partialGradX [Fintype XIdx] [Fintype UIdx] [DecidableEq XIdx]
    {φ : (XIdx → ℝ) → (UIdx → ℝ) → ℝ} {x : XIdx → ℝ} {u : UIdx → ℝ}
    (hφ : ContDiffAt ℝ 2 (Function.uncurry φ) (x, u)) (z : XIdx → ℝ) :
    hessXX φ x u *ᵥ z = partialGradX (fun x' u' ↦ partialGradX φ x' u' ⬝ᵥ z) x u := by
  have hsymm : (hessXX φ x u)ᵀ = hessXX φ x u := isSymm_hessXX hφ
  have hdiffX : DifferentiableAt ℝ (fun x' ↦ partialGradX φ x' u) x :=
    DifferentiableAt.comp (g := fun q : (XIdx → ℝ) × (UIdx → ℝ) ↦ partialGradX φ q.1 q.2)
      (f := fun x' ↦ (x', u)) x
      (differentiableAt_pi.mpr fun i ↦ (hasFDerivAt_partialGradX hφ i).1)
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const u x)).differentiableAt
  rw [← hsymm, hessXX_def, partialGradX_def]
  exact (coordGrad_dotProduct_const hdiffX z).symm

/-- **Exact Transpose Discrepancy Identity**: when `XIdx = UIdx`, replacing `hessUX ℓ x u *ᵥ z`
by `(hessUX ℓ x u)ᵀ *ᵥ z` in the second-order adjoint formula differs from
`coordHessian (fun u' ↦ c (xMap u') u') u *ᵥ w` by `(hessUX ℓ x u - (hessUX ℓ x u)ᵀ) *ᵥ z`. -/
theorem coordHessian_reduced_mulVec_transpose_discrepancy [Fintype UIdx] [DecidableEq UIdx]
    {c : (UIdx → ℝ) → (UIdx → ℝ) → ℝ} {g : (UIdx → ℝ) → (UIdx → ℝ) → (UIdx → ℝ)}
    {W : Set (UIdx → ℝ)} {xMap : (UIdx → ℝ) → (UIdx → ℝ)} {u w : UIdx → ℝ} {z psi : UIdx → ℝ}
    (hW : IsOpen W) (hu : u ∈ W)
    (hc : ContDiffAt ℝ 2 (Function.uncurry c) (xMap u, u))
    (hg : ContDiffAt ℝ 2 (Function.uncurry g) (xMap u, u))
    (hx : ContDiffOn ℝ 2 xMap W)
    (hg_zero : ∀ u' ∈ W, g (xMap u') u' = 0)
    (hJ : IsUnit (partialJacX g (xMap u) u))
    (hz : IsForwardTangent g (xMap u) u w z)
    (hpsi : IsSecondOrderAdjoint c g (xMap u) u (firstOrderAdjoint c g (xMap u) u) w z psi) :
    let ℓ : (UIdx → ℝ) → (UIdx → ℝ) → ℝ :=
      fun x' u' ↦ reducedLagrangian c g x' u' (firstOrderAdjoint c g (xMap u) u)
    coordHessian (fun u' ↦ c (xMap u') u') u *ᵥ w -
      (hessUU ℓ (xMap u) u *ᵥ w + (hessUX ℓ (xMap u) u)ᵀ *ᵥ z +
        (partialJacU g (xMap u) u)ᵀ *ᵥ psi) =
      (hessUX ℓ (xMap u) u - (hessUX ℓ (xMap u) u)ᵀ) *ᵥ z := by
  intro ℓ
  rw [coordHessian_reduced_mulVec hW hu hc hg hx hg_zero hJ hz hpsi, Matrix.sub_mulVec]
  abel

/-- **Explicit $C^\infty$ `Fin 2` Counterexample to Transposed Mixed-Hessian Formula**:
on `XIdx = UIdx = Fin 2` with `g(x, u) = x - u` and `c(x, u) = x 0 * u 1`, `hessUX ℓ 0 0` is
strictly asymmetric (`hessUX ℓ 0 0 ≠ (hessUX ℓ 0 0)ᵀ`) and the double-transposed Hessian-vector
formula fails at `u = 0`, `w = Pi.single 0 1`. -/
theorem exists_hessUX_asymmetric_fin2 :
    ∃ (c : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) (g : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (w z psi : Fin 2 → ℝ),
      ContDiff ℝ ∞ (Function.uncurry c) ∧ ContDiff ℝ ∞ (Function.uncurry g) ∧
      (∀ u : Fin 2 → ℝ, g u u = 0) ∧
      IsUnit (partialJacX g 0 0) ∧
      IsForwardTangent g 0 0 w z ∧
      IsSecondOrderAdjoint c g 0 0 (firstOrderAdjoint c g 0 0) w z psi ∧
      let ℓ := fun x' u' ↦ reducedLagrangian c g x' u' (firstOrderAdjoint c g 0 0)
      hessUX ℓ 0 0 ≠ (hessUX ℓ 0 0)ᵀ ∧
      coordHessian (fun u' ↦ c u' u') 0 *ᵥ w ≠
        hessUU ℓ 0 0 *ᵥ w + (hessUX ℓ 0 0)ᵀ *ᵥ z + (partialJacU g 0 0)ᵀ *ᵥ psi := by
  let c : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun x u ↦ x 0 * u 1
  let g : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x u ↦ x - u
  let w : Fin 2 → ℝ := Pi.single 0 1
  let z : Fin 2 → ℝ := w
  have hc_cd : ContDiff ℝ ∞ (Function.uncurry c) := by
    change ContDiff ℝ ∞ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.1 0 * p.2 1)
    have h0 : ContDiff ℝ ∞ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.1 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).contDiff.comp
        contDiff_fst
    have h1 : ContDiff ℝ ∞ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.2 1) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).contDiff.comp
        contDiff_snd
    exact h0.mul h1
  have hg_cd : ContDiff ℝ ∞ (Function.uncurry g) := by
    change ContDiff ℝ ∞ (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ p.1 - p.2)
    exact contDiff_fst.sub contDiff_snd
  have hg_zero : ∀ u : Fin 2 → ℝ, g u u = 0 := fun u ↦ sub_self u
  have hJX : ∀ x u : Fin 2 → ℝ, partialJacX g x u = 1 := by
    intro x u
    have hf : HasFDerivAt (fun x' : Fin 2 → ℝ ↦ x' - u)
        (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) x := (hasFDerivAt_id x).sub_const u
    ext i j
    rw [partialJacX_def, coordJacobian_apply_eq_fderiv hf.differentiableAt, hf.fderiv]
    simp [Matrix.one_apply, Pi.single_apply]
  have hJU : ∀ x u : Fin 2 → ℝ, partialJacU g x u = -1 := by
    intro x u
    have hf : HasFDerivAt (fun u' : Fin 2 → ℝ ↦ x - u')
        (-ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) u := by
      have h : HasFDerivAt (fun u' : Fin 2 → ℝ ↦ x - u')
          ((0 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) - ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) u :=
        (hasFDerivAt_const x u).fun_sub (hasFDerivAt_id u)
      simpa only [zero_sub] using h
    ext i j
    rw [partialJacU_def, coordJacobian_apply_eq_fderiv hf.differentiableAt, hf.fderiv]
    simp [Matrix.one_apply, Pi.single_apply]
  have hJ0 : IsUnit (partialJacX g 0 0) := by rw [hJX]; exact isUnit_one
  have hz : IsForwardTangent g 0 0 w z := by
    rw [isForwardTangent_iff, hJX, hJU, Matrix.one_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec,
      add_neg_cancel]
  let lam := firstOrderAdjoint c g 0 0
  let psi := secondOrderAdjoint c g 0 0 lam w z
  have hpsi : IsSecondOrderAdjoint c g 0 0 lam w z psi :=
    isSecondOrderAdjoint_secondOrderAdjoint hJ0 lam w z
  have hlam0 : lam = 0 := by
    have hgrad0 : partialGradX c 0 0 = 0 := by
      ext i
      have hconst : (fun x' : Fin 2 → ℝ ↦ c x' 0) = fun _ ↦ 0 := by ext x'; simp [c]
      rw [partialGradX_apply, hconst]
      simp
    simp [lam, firstOrderAdjoint_def, hgrad0]
  let ℓ := fun x' u' ↦ reducedLagrangian c g x' u' lam
  have hℓ_eq : ℓ = c := by
    ext x' u'; simp [ℓ, reducedLagrangian_def, hlam0]
  have hgradU : ∀ x' : Fin 2 → ℝ, partialGradU c x' 0 = fun j ↦ if j = 1 then x' 0 else 0 := by
    intro x'; ext j
    have hf : HasFDerivAt (fun u' : Fin 2 → ℝ ↦ x' 0 * u' 1)
        (x' 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)) 0 :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ)
        (1 : Fin 2)).hasFDerivAt).const_smul (x' 0)
    rw [partialGradU_apply]
    change fderiv ℝ (fun u' : Fin 2 → ℝ ↦ x' 0 * u' 1) 0 (Pi.single j 1) = _
    rw [hf.fderiv]
    fin_cases j <;> simp
  have hUX_10 : hessUX ℓ 0 0 1 0 = 1 := by
    rw [hℓ_eq]
    have hf1 : HasFDerivAt (fun x' : Fin 2 → ℝ ↦ partialGradU c x' 0 1)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)) 0 := by
      have heq : (fun x' : Fin 2 → ℝ ↦ partialGradU c x' 0 1) = fun x' ↦ x' 0 := by
        ext x'; rw [hgradU]; simp
      rw [heq]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).hasFDerivAt
    rw [hessUX_apply, hf1.fderiv]
    simp
  have hUX_01 : hessUX ℓ 0 0 0 1 = 0 := by
    rw [hℓ_eq]
    have heq : (fun x' : Fin 2 → ℝ ↦ partialGradU c x' 0 0) = fun _ ↦ 0 := by
      ext x'; rw [hgradU]; simp
    rw [hessUX_apply, heq]
    simp
  refine ⟨c, g, w, z, psi, hc_cd, hg_cd, hg_zero, hJ0, hz, hpsi, ?_, ?_⟩
  · intro hsym
    have h10 := congr_fun (congr_fun hsym 1) 0
    rw [Matrix.transpose_apply, hUX_10, hUX_01] at h10
    norm_num at h10
  · intro heq
    have hdisc := coordHessian_reduced_mulVec_transpose_discrepancy
      (c := c) (g := g) (xMap := id) isOpen_univ (mem_univ 0)
      (hc_cd.of_le (by simp)).contDiffAt (hg_cd.of_le (by simp)).contDiffAt
      contDiffOn_id (fun u _ ↦ hg_zero u) hJ0 hz hpsi
    have heq' : coordHessian (fun u' ↦ c u' u') 0 *ᵥ w =
        hessUU ℓ 0 0 *ᵥ w + (hessUX ℓ 0 0)ᵀ *ᵥ z + (partialJacU g 0 0)ᵀ *ᵥ psi := heq
    dsimp only [id] at hdisc
    rw [heq', sub_self] at hdisc
    have h1 := congr_fun hdisc.symm 1
    change ((hessUX ℓ 0 0 - (hessUX ℓ 0 0)ᵀ) *ᵥ z) 1 = 0 at h1
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
    have hz0 : z 0 = 1 := by simp [z, w]
    have hz1 : z 1 = 0 := by simp [z, w]
    rw [hz0, hz1, mul_one, mul_zero, add_zero, Matrix.sub_apply, Matrix.transpose_apply,
      hUX_10, hUX_01] at h1
    norm_num at h1

/-- Positive non-vacuity witness for `IsSecondOrderAdjoint` on `Fin 2 → ℝ`. -/
theorem exists_isSecondOrderAdjoint_fin2 :
    ∃ (c : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) (g : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (w z psi : Fin 2 → ℝ),
      IsSecondOrderAdjoint c g 0 0 (firstOrderAdjoint c g 0 0) w z psi := by
  obtain ⟨c, g, w, z, psi, _, _, _, _, _, hpsi, _, _⟩ := exists_hessUX_asymmetric_fin2
  exact ⟨c, g, w, z, psi, hpsi⟩

/-- Negative non-tautology witness for `IsSecondOrderAdjoint` on `Fin 2 → ℝ`. -/
theorem exists_not_isSecondOrderAdjoint_fin2 :
    ∃ (c : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) (g : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (w z psi : Fin 2 → ℝ),
      ¬ IsSecondOrderAdjoint c g 0 0 (firstOrderAdjoint c g 0 0) w z psi := by
  obtain ⟨c, g, w, z, psi, _, _, _, hJ0, _, hpsi, _, _⟩ := exists_hessUX_asymmetric_fin2
  refine ⟨c, g, w, z, psi + Pi.single 0 1, fun hbad ↦ ?_⟩
  have heq1 := (eq_secondOrderAdjoint_iff_isSecondOrderAdjoint hJ0).mpr hpsi
  have heq2 := (eq_secondOrderAdjoint_iff_isSecondOrderAdjoint hJ0).mpr hbad
  have h0 := congr_fun (heq2.trans heq1.symm) 0
  simp at h0

end AuxLagrangianAndCounterexample

end AdjointSensitivity
