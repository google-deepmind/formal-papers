/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianIntegral
public import TauCeti.Analysis.Holder.Two

import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KrylovHarnack
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Hölder Space Constructors, Nonlinear Composition, and $C^2_{\mathrm{loc}}$ Compactness

This module provides reusable analytic infrastructure for global nonlinear elliptic PDEs on
$\mathbb{R}^N$:

1. **Constructors & coordinate bounds for `HolderSpace` and `C2HolderSpace`**: building global
   `HolderSpace` and `C2HolderSpace` elements from Lipschitz/entrywise bounds with explicit norm
   estimates, and extracting entrywise Hessian Hölder bounds back out.
2. **Smooth composition and Taylor remainder in Hölder seminorms**: Lipschitzness of $X \mapsto
   G \circ X$ and the quadratic-smallness estimate for $F(A) - F(B) - DF(A_0)(A - B)$ in global
   `α`-Hölder seminorm on convex sets $K$.
3. **$C^2_{\mathrm{loc}}$ Arzelà–Ascoli diagonal extraction and $C^3$ criterion**: extracting a
   locally $C^2$-convergent subsequence from a sequence of $C^2$ functions on $\mathbb{R}^N$ with
   uniform $C^{2,\alpha}$ entrywise bounds, and upgrading $C^2$ partial derivatives to $C^3$.

## Main declarations

* `TauCeti.PDE.holderWith_of_norm_le_of_lipschitzWith`, `TauCeti.PDE.holderSpaceOfBounds`,
  `TauCeti.PDE.holderSpaceOfContDiffOne`, `TauCeti.PDE.c2HolderSpaceOfEntryBounds`: constructors
  and norm bounds for `HolderSpace` and `C2HolderSpace`.
* `TauCeti.PDE.holderWith_comp_sub_le`, `TauCeti.PDE.holderWith_taylor_remainder_le`: global
  Hölder seminorm bounds for smooth nonlinear compositions and Taylor remainders.
* `TauCeti.PDE.exists_subseq_tendsto_c2_on_compact`,
  `TauCeti.PDE.contDiff_three_of_contDiff_two_partial`: $C^2_{\mathrm{loc}}$ Arzelà–Ascoli
  diagonal extraction and $C^3$ upgrade from partial derivatives.

## Source correspondence

Standard functional-analytic preliminaries for the continuity method in D. Gilbarg & N. S.
Trudinger, *Elliptic Partial Differential Equations of Second Order*, Chapters 4 and 17.
-/

public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped BoundedContinuousFunction NNReal RealInnerProductSpace

namespace TauCeti.PDE

/-! ### 1. Constructors and Coordinate Bounds for `HolderSpace` and `C2HolderSpace` -/

section HolderConstructors

variable {X E F : Type*} [MetricSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0}

omit [NormedSpace ℝ F] in
/-- A bounded `L`-Lipschitz map is globally `α`-Hölder with constant `max (2 * M) L` for any
exponent `α ≤ 1`. -/
theorem holderWith_of_norm_le_of_lipschitzWith (hα : α ≤ 1) {g : X → F} {M L : ℝ≥0}
    (hg0 : ∀ x, ‖g x‖ ≤ M) (hgL : LipschitzWith L g) :
    HolderWith (max (2 * M) L) α g := by
  refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
  rcases le_or_gt (dist x y) 1 with hxy | hxy
  · rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hd0 | hdpos
    · have hgx : dist (g x) (g y) ≤ (L : ℝ) * dist x y := hgL.dist_le_mul x y
      rw [← hd0, mul_zero] at hgx
      exact hgx.trans (by positivity)
    · calc dist (g x) (g y) ≤ (L : ℝ) * dist x y := hgL.dist_le_mul x y
        _ ≤ (L : ℝ) * dist x y ^ (α : ℝ) := by
          gcongr
          simpa using Real.rpow_le_rpow_of_exponent_ge hdpos hxy (NNReal.coe_le_coe.mpr hα)
        _ ≤ ((max (2 * M) L : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
          gcongr; exact_mod_cast le_max_right (2 * M) L
  · calc dist (g x) (g y) ≤ ‖g x‖ + ‖g y‖ := dist_le_norm_add_norm (g x) (g y)
      _ ≤ (M : ℝ) + M := add_le_add (hg0 x) (hg0 y)
      _ = ((2 * M : ℝ≥0) : ℝ) * 1 := by push_cast; ring
      _ ≤ ((max (2 * M) L : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
        refine mul_le_mul ?_ (Real.one_le_rpow hxy.le α.coe_nonneg) zero_le_one (by positivity)
        exact_mod_cast le_max_left (2 * M) L

/-- Construct a `HolderSpace α X F` element from continuity, a pointwise norm bound `M`, and a
global `HolderWith K α` bound. -/
def holderSpaceOfBounds {g : X → F} {M K : ℝ≥0} (hg_cont : Continuous g)
    (hg0 : ∀ x, ‖g x‖ ≤ M) (hgH : HolderWith K α g) : HolderSpace α X F :=
  HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.mkOfBound ⟨g, hg_cont⟩ (2 * (M : ℝ)) fun x y ↦ by
      calc dist (g x) (g y) ≤ ‖g x‖ + ‖g y‖ := dist_le_norm_add_norm (g x) (g y)
        _ ≤ (M : ℝ) + M := add_le_add (hg0 x) (hg0 y)
        _ = 2 * M := by ring)
    hgH.memHolder

@[simp]
theorem holderSpaceOfBounds_apply {g : X → F} {M K : ℝ≥0} (hg_cont : Continuous g)
    (hg0 : ∀ x, ‖g x‖ ≤ M) (hgH : HolderWith K α g) (x : X) :
    holderSpaceOfBounds hg_cont hg0 hgH x = g x :=
  HolderSpace.ofBoundedContinuousFunction_apply _ _ x

/-- Explicit `HolderSpace` norm bound for `holderSpaceOfBounds`: `‖g‖ ≤ M + K`. -/
theorem norm_holderSpaceOfBounds_le {g : X → F} {M K : ℝ≥0} (hg_cont : Continuous g)
    (hg0 : ∀ x, ‖g x‖ ≤ M) (hgH : HolderWith K α g) :
    ‖holderSpaceOfBounds hg_cont hg0 hgH‖ ≤ (M : ℝ) + K := by
  have heq : (holderSpaceOfBounds hg_cont hg0 hgH : X → F) = g :=
    funext (holderSpaceOfBounds_apply hg_cont hg0 hgH)
  exact HolderSpace.norm_le_of_norm_le_of_holderWith M.coe_nonneg
    (fun x ↦ by simpa [holderSpaceOfBounds_apply] using hg0 x)
    (by simpa only [heq] using hgH)

/-- Construct a `HolderSpace α E F` element (`α ≤ 1`) from a differentiable map with globally
bounded value (`≤ M`) and derivative (`≤ L`). -/
def holderSpaceOfContDiffOne (hα : α ≤ 1) {g : E → F} {M L : ℝ≥0}
    (hg : Differentiable ℝ g) (hg0 : ∀ x, ‖g x‖ ≤ M) (hg1 : ∀ x, ‖fderiv ℝ g x‖ ≤ L) :
    HolderSpace α E F :=
  holderSpaceOfBounds hg.continuous hg0
    (holderWith_of_norm_le_of_lipschitzWith hα hg0
      (lipschitzWith_of_nnNorm_fderiv_le hg fun x ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm]; exact hg1 x))

@[simp]
theorem holderSpaceOfContDiffOne_apply (hα : α ≤ 1) {g : E → F} {M L : ℝ≥0}
    (hg : Differentiable ℝ g) (hg0 : ∀ x, ‖g x‖ ≤ M) (hg1 : ∀ x, ‖fderiv ℝ g x‖ ≤ L) (x : E) :
    holderSpaceOfContDiffOne hα hg hg0 hg1 x = g x :=
  holderSpaceOfBounds_apply _ _ _ x

/-- Explicit `HolderSpace` norm bound for `holderSpaceOfContDiffOne`. -/
theorem norm_holderSpaceOfContDiffOne_le (hα : α ≤ 1) {g : E → F} {M L : ℝ≥0}
    (hg : Differentiable ℝ g) (hg0 : ∀ x, ‖g x‖ ≤ M) (hg1 : ∀ x, ‖fderiv ℝ g x‖ ≤ L) :
    ‖holderSpaceOfContDiffOne hα hg hg0 hg1‖ ≤ (M : ℝ) + max (2 * (M : ℝ)) L := by
  simpa [holderSpaceOfContDiffOne, NNReal.coe_max] using
    norm_holderSpaceOfBounds_le hg.continuous hg0
      (holderWith_of_norm_le_of_lipschitzWith hα hg0
        (lipschitzWith_of_nnNorm_fderiv_le hg fun x ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm]; exact hg1 x))

/-- When `fderiv ℝ u` is differentiable at `x`, the second Fréchet derivative evaluated on standard
basis vectors equals the corresponding entry of `euclidHessian u x`. -/
theorem fderiv_fderiv_single_eq_hessianMatrix {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} (hd : DifferentiableAt ℝ (fderiv ℝ u) x) (i j : Fin N) :
    fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      euclidHessian u x i j := by
  rw [euclidHessian_apply]
  have hcomp := (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.comp
    x hd.hasFDerivAt
  have hfn : (⇑(ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))) ∘ fderiv ℝ u) =
      fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1) := rfl
  rw [hfn] at hcomp
  simpa using congrArg (fun L ↦ L (EuclideanSpace.single i 1)) hcomp.fderiv.symm

/-- Pointwise operator norm bound on the first derivative from coordinate partial derivatives. -/
theorem norm_fderiv_le_of_partial_le {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin N)} {M₁ : ℝ} (hM₁ : 0 ≤ M₁)
    (hpart : ∀ i : Fin N, |fderiv ℝ u x (EuclideanSpace.single i 1)| ≤ M₁) :
    ‖fderiv ℝ u x‖ ≤ (N : ℝ) * M₁ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hv : v = ∑ i : Fin N, v.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
    ext i; simp [Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum, Real.norm_eq_abs]
  calc |∑ i : Fin N, fderiv ℝ u x (v.ofLp i • EuclideanSpace.single i (1 : ℝ))|
      ≤ ∑ i : Fin N, |fderiv ℝ u x (v.ofLp i • EuclideanSpace.single i (1 : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin N, |v.ofLp i| * |fderiv ℝ u x (EuclideanSpace.single i 1)| := by
        refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, abs_mul]
    _ ≤ ∑ _i : Fin N, ‖v‖ * M₁ := Finset.sum_le_sum fun i _ ↦
        mul_le_mul (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i)
          (hpart i) (abs_nonneg _) (norm_nonneg v)
    _ = (N : ℝ) * M₁ * ‖v‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Operator norm bound on a bilinear map on `ℝ^N` from its matrix entries on the standard basis. -/
theorem norm_clm_two_le_of_basis_le {N : ℕ}
    (B : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) {M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hB : ∀ i j : Fin N, |B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ M₂) :
    ‖B‖ ≤ (N : ℝ) ^ 2 * M₂ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  have hv : v = ∑ i : Fin N, v.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
    ext i; simp [Pi.single_apply]
  have hw : w = ∑ j : Fin N, w.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  have heval : B v w = ∑ i : Fin N, ∑ j : Fin N,
      v.ofLp i * w.ofLp j * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    conv_lhs => rw [hv]
    simp only [map_sum, FunLike.coe_sum, Finset.sum_apply, map_smul, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [hw]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heval, Real.norm_eq_abs]
  calc |∑ i : Fin N, ∑ j : Fin N,
        v.ofLp i * w.ofLp j * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)|
      ≤ ∑ i : Fin N, ∑ j : Fin N,
          |v.ofLp i * w.ofLp j * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
          Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin N, ∑ _j : Fin N, ‖v‖ * ‖w‖ * M₂ := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_mul]
        have hvi : |v.ofLp i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
        have hwj : |w.ofLp j| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w j
        gcongr
        exact hB i j
    _ = (N : ℝ) ^ 2 * M₂ * ‖v‖ * ‖w‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Construct a `C2HolderSpace α (ℝ^N) ℝ` element from a `C²` function satisfying global entrywise
`C^{2,α}` bounds, with an explicit norm bound. -/
theorem exists_c2HolderSpace_of_entry_bounds {N : ℕ} {α : ℝ≥0}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiff ℝ 2 u)
    {M₀ M₁ M₂ C_H : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hCH : 0 ≤ C_H)
    (hu0 : ∀ x, |u x| ≤ M₀)
    (hu1 : ∀ x (i : Fin N), |fderiv ℝ u x (EuclideanSpace.single i 1)| ≤ M₁)
    (hu2 : ∀ x (i j : Fin N), |euclidHessian u x i j| ≤ M₂)
    (huH : ∀ x y (i j : Fin N),
      |euclidHessian u x i j - euclidHessian u y i j| ≤ C_H * dist x y ^ (α : ℝ)) :
    ∃ uH : C2HolderSpace α (EuclideanSpace ℝ (Fin N)) ℝ,
      (∀ x, uH x = u x) ∧
      ‖uH‖ ≤ max M₀ (max ((N : ℝ) * M₁) ((N : ℝ) ^ 2 * M₂ + (N : ℝ) ^ 2 * C_H)) := by
  let E := EuclideanSpace ℝ (Fin N)
  have hu_cd1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hdf_cd1 : ContDiff ℝ 1 (fderiv ℝ u) := by
    have h := (contDiff_succ_iff_fderiv (n := 1)).mp hu
    exact h.2.2
  have hdf2_cont : Continuous (fderiv ℝ (fderiv ℝ u)) := hdf_cd1.continuous_fderiv one_ne_zero
  let fB : E →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨u, hu.continuous⟩ (2 * M₀) fun x y ↦ by
    calc dist (u x) (u y) ≤ |u x| + |u y| := by
          simpa [Real.dist_eq, Real.norm_eq_abs] using dist_le_norm_add_norm (u x) (u y)
      _ ≤ M₀ + M₀ := add_le_add (hu0 x) (hu0 y)
      _ = 2 * M₀ := by ring
  let f'B : E →ᵇ (E →L[ℝ] ℝ) :=
    BoundedContinuousFunction.mkOfBound ⟨fderiv ℝ u, hu_cd1.continuous_fderiv one_ne_zero⟩
      (2 * ((N : ℝ) * M₁)) fun x y ↦ by
        have h1 : ‖fderiv ℝ u x‖ ≤ (N : ℝ) * M₁ := norm_fderiv_le_of_partial_le hM₁ (hu1 x)
        have h2 : ‖fderiv ℝ u y‖ ≤ (N : ℝ) * M₁ := norm_fderiv_le_of_partial_le hM₁ (hu1 y)
        calc dist (fderiv ℝ u x) (fderiv ℝ u y) ≤ ‖fderiv ℝ u x‖ + ‖fderiv ℝ u y‖ :=
              dist_le_norm_add_norm _ _
          _ ≤ (N : ℝ) * M₁ + (N : ℝ) * M₁ := add_le_add h1 h2
          _ = 2 * ((N : ℝ) * M₁) := by ring
  let M₂nn : ℝ≥0 := ⟨(N : ℝ) ^ 2 * M₂, by positivity⟩
  let CHnn : ℝ≥0 := ⟨(N : ℝ) ^ 2 * C_H, by positivity⟩
  have hf2_norm : ∀ x, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ M₂nn := fun x ↦
    norm_clm_two_le_of_basis_le (fderiv ℝ (fderiv ℝ u) x) hM₂ fun i j ↦ by
      rw [fderiv_fderiv_single_eq_hessianMatrix (hdf_cd1.differentiable one_ne_zero x)]
      exact hu2 x i j
  have hf2_hol : HolderWith CHnn α (fderiv ℝ (fderiv ℝ u)) := by
    refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
    rw [dist_eq_norm]
    have hbd := norm_clm_two_le_of_basis_le (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y)
      (mul_nonneg hCH (Real.rpow_nonneg dist_nonneg _)) fun i j ↦ by
        simp only [sub_apply,
          fderiv_fderiv_single_eq_hessianMatrix (hdf_cd1.differentiable one_ne_zero x),
          fderiv_fderiv_single_eq_hessianMatrix (hdf_cd1.differentiable one_ne_zero y)]
        exact huH x y i j
    change ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
      (N : ℝ) ^ 2 * C_H * dist x y ^ (α : ℝ)
    simpa only [mul_assoc] using hbd
  let f''H : HolderSpace α E (E →L[ℝ] E →L[ℝ] ℝ) :=
    holderSpaceOfBounds hdf2_cont hf2_norm hf2_hol
  have hf''_eq : ∀ x, f''H x = fderiv ℝ (fderiv ℝ u) x :=
    holderSpaceOfBounds_apply hdf2_cont hf2_norm hf2_hol
  let uH : C2HolderSpace α E ℝ := C2HolderSpace.mk fB f'B f''H
    (fun x ↦ (hu_cd1.differentiable one_ne_zero x).hasFDerivAt)
    (fun x ↦ by
      change HasFDerivAt (fderiv ℝ u) (f''H x) x
      rw [hf''_eq x]
      exact (hdf_cd1.differentiable one_ne_zero x).hasFDerivAt)
  have huH_fB : uH.toBoundedContinuousFunction = fB :=
    C2HolderSpace.toBoundedContinuousFunction_mk _ _ _ _ _
  have huH_f'B : uH.fderiv = f'B := C2HolderSpace.fderiv_mk _ _ _ _ _
  have huH_f''H : uH.secondFDeriv = f''H := C2HolderSpace.secondFDeriv_mk _ _ _ _ _
  refine ⟨uH, fun x ↦ by rw [← uH.toBoundedContinuousFunction_apply x, huH_fB]; rfl, ?_⟩
  rw [uH.norm_eq_max]
  refine max_le_max ?_ (max_le_max ?_ ?_)
  · rw [huH_fB]
    exact (BoundedContinuousFunction.norm_le hM₀).mpr fun x ↦ by
      simpa [fB, Real.norm_eq_abs] using hu0 x
  · rw [huH_f'B]
    exact (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x ↦
      norm_fderiv_le_of_partial_le hM₁ (hu1 x)
  · rw [huH_f''H]
    exact norm_holderSpaceOfBounds_le hdf2_cont hf2_norm hf2_hol

/-- Extract entrywise Hessian bounds and Hölder continuity from a `C2HolderSpace` element. -/
theorem hessianMatrix_bounds_of_c2HolderSpace {N : ℕ} {α : ℝ≥0}
    (u : C2HolderSpace α (EuclideanSpace ℝ (Fin N)) ℝ) :
    (∀ x, |u x| ≤ ‖u‖) ∧
    (∀ x (i : Fin N), |fderiv ℝ (u : EuclideanSpace ℝ (Fin N) → ℝ) x (EuclideanSpace.single i 1)| ≤
      ‖u‖) ∧
    (∀ x (i j : Fin N), |euclidHessian (u : EuclideanSpace ℝ (Fin N) → ℝ) x i j| ≤ ‖u‖) ∧
    (∀ x y (i j : Fin N),
      |euclidHessian (u : EuclideanSpace ℝ (Fin N) → ℝ) x i j -
        euclidHessian (u : EuclideanSpace ℝ (Fin N) → ℝ) y i j| ≤ ‖u‖ * dist x y ^ (α : ℝ)) := by
  have he : ∀ i : Fin N, ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1
  have hdiff_fd : ∀ x, DifferentiableAt ℝ (fderiv ℝ (u : EuclideanSpace ℝ (Fin N) → ℝ)) x :=
    fun x ↦ by
      rw [u.fderiv_eq_fderiv]
      exact (u.hasFDerivAt_fderiv x).differentiableAt
  have hhess_eq : ∀ x i j, euclidHessian (u : EuclideanSpace ℝ (Fin N) → ℝ) x i j =
      u.secondFDeriv x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := fun x i j ↦ by
    rw [← fderiv_fderiv_single_eq_hessianMatrix (hdiff_fd x), u.fderiv_eq_fderiv,
      u.fderiv_fderiv_eq]
  refine ⟨fun x ↦ ?_, fun x i ↦ ?_, fun x i j ↦ ?_, fun x y i j ↦ ?_⟩
  · rw [← u.toBoundedContinuousFunction_apply x, ← Real.norm_eq_abs]
    exact (u.toBoundedContinuousFunction.norm_coe_le_norm x).trans
      u.norm_toBoundedContinuousFunction_le
  · rw [u.fderiv_eq x, ← Real.norm_eq_abs]
    calc ‖u.fderiv x (EuclideanSpace.single i 1)‖
        ≤ ‖u.fderiv x‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ := (u.fderiv x).le_opNorm _
      _ = ‖u.fderiv x‖ := by rw [he i, mul_one]
      _ ≤ ‖u.fderiv‖ := u.fderiv.norm_coe_le_norm x
      _ ≤ ‖u‖ := u.norm_fderiv_le
  · rw [hhess_eq x i j, ← Real.norm_eq_abs]
    calc ‖u.secondFDeriv x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖
        ≤ ‖u.secondFDeriv x‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ *
            ‖EuclideanSpace.single j (1 : ℝ)‖ := (u.secondFDeriv x).le_opNorm₂ _ _
      _ = ‖u.secondFDeriv x‖ := by rw [he i, he j, mul_one, mul_one]
      _ ≤ ‖u.secondFDeriv‖ := u.secondFDeriv.norm_apply_le x
      _ ≤ ‖u‖ := u.norm_secondFDeriv_le
  · rw [hhess_eq x i j, hhess_eq y i j, ← Real.norm_eq_abs]
    have hdiff : u.secondFDeriv x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
        u.secondFDeriv y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        (u.secondFDeriv x - u.secondFDeriv y) (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) := by simp
    rw [hdiff]
    calc ‖(u.secondFDeriv x - u.secondFDeriv y) (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)‖
        ≤ ‖u.secondFDeriv x - u.secondFDeriv y‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ *
            ‖EuclideanSpace.single j (1 : ℝ)‖ :=
          (u.secondFDeriv x - u.secondFDeriv y).le_opNorm₂ _ _
      _ = dist (u.secondFDeriv x) (u.secondFDeriv y) := by
          rw [he i, he j, mul_one, mul_one, dist_eq_norm]
      _ ≤ ‖u.secondFDeriv‖ * dist x y ^ (α : ℝ) := by
          simpa using u.secondFDeriv.holderWith_nnnorm.dist_le x y
      _ ≤ ‖u‖ * dist x y ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_right u.norm_secondFDeriv_le (Real.rpow_nonneg dist_nonneg _)

end HolderConstructors

/-! ### 2. Smooth Nonlinear Composition and Taylor Remainder in Hölder Seminorm -/

section HolderComposition

variable {X V W : Type*} [MetricSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {α : ℝ≥0}

/-- Fundamental Theorem of Calculus along a line segment inside a convex set `K`. -/
theorem eq_integral_fderiv_segment {K : Set V} (hK : Convex ℝ K) {G : V → W}
    {DG : V → V →L[ℝ] W} (hG : ∀ v ∈ K, HasFDerivAt G (DG v) v) (hDG_cont : ContinuousOn DG K)
    {a b : V} (ha : a ∈ K) (hb : b ∈ K) :
    G b - G a = ∫ t in (0 : ℝ)..1, DG (a + t • (b - a)) (b - a) := by
  let γ : ℝ → V := fun t ↦ a + t • (b - a)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ K := fun t ht ↦ by
    have hcomb : γ t = (1 - t) • a + t • b := by
      simp only [γ, sub_smul, one_smul, smul_sub]; abel
    rw [hcomb]
    exact hK ha hb (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (b - a) t := fun t ↦ by
    simpa [γ] using (hasDerivAt_id t |>.smul_const (b - a)).const_add a
  have hcomp_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (G ∘ γ) (DG (γ t) (b - a)) t := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact (hG (γ t) (hγ_mem t ht)).comp_hasDerivAt t (hγ_deriv t)
  have hint : IntervalIntegrable (fun t : ℝ ↦ DG (γ t) (b - a)) MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    have hγ_cont : ContinuousOn γ (Set.Icc 0 1) :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    exact ((hDG_cont.comp hγ_cont hγ_mem).clm_apply continuousOn_const)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp_deriv hint
  have h0 : (G ∘ γ) 0 = G a := by simp [γ]
  have h1 : (G ∘ γ) 1 = G b := by simp [γ]
  rw [h0, h1] at hftc
  exact hftc.symm

/-- Global `α`-Hölder difference bound for composing a `C^{1,1}` map `G : V → W` on a convex set
`K` with two `α`-Hölder fields `P, Q : X → K`. -/
theorem norm_and_holderWith_comp_sub_le {K : Set V} (hK : Convex ℝ K)
    {G : V → W} {DG : V → V →L[ℝ] W} {L₁ L₂ : ℝ≥0}
    (hG : ∀ v ∈ K, HasFDerivAt G (DG v) v) (hDG_cont : ContinuousOn DG K)
    (hL₁ : ∀ v ∈ K, ‖DG v‖ ≤ L₁) (hL₂ : ∀ v₁ ∈ K, ∀ v₂ ∈ K, ‖DG v₁ - DG v₂‖ ≤ L₂ * ‖v₁ - v₂‖)
    {P Q : X → V} (hPK : ∀ x, P x ∈ K) (hQK : ∀ x, Q x ∈ K)
    {HP HQ Md Hd : ℝ≥0} (hHP : HolderWith HP α P) (hHQ : HolderWith HQ α Q)
    (hMd : ∀ x, ‖P x - Q x‖ ≤ Md) (hHd : HolderWith Hd α (fun x ↦ P x - Q x)) :
    (∀ x, ‖G (P x) - G (Q x)‖ ≤ (L₁ : ℝ) * ‖P x - Q x‖) ∧
    HolderWith (L₁ * Hd + L₂ * (HP + HQ) * Md) α (fun x ↦ G (P x) - G (Q x)) := by
  have hpt : ∀ x, ‖G (P x) - G (Q x)‖ ≤ (L₁ : ℝ) * ‖P x - Q x‖ := fun x ↦ by
    rw [eq_integral_fderiv_segment hK hG hDG_cont (hQK x) (hPK x)]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := (L₁ : ℝ) * ‖P x - Q x‖)
      fun t ht ↦ by
        rw [Set.uIoc_of_le zero_le_one] at ht
        have hmem : Q x + t • (P x - Q x) ∈ K := by
          have hcomb : Q x + t • (P x - Q x) = (1 - t) • Q x + t • P x := by
            rw [sub_smul, one_smul, smul_sub]; abel
          rw [hcomb]
          exact hK (hQK x) (hPK x) (sub_nonneg.mpr ht.2) ht.1.le (by ring)
        exact ((DG _).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hL₁ _ hmem) (norm_nonneg _))
    simpa using hbd
  refine ⟨hpt, holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)⟩
  rw [dist_eq_norm, eq_integral_fderiv_segment hK hG hDG_cont (hQK x) (hPK x),
    eq_integral_fderiv_segment hK hG hDG_cont (hQK y) (hPK y)]
  have hint : ∀ z : X, IntervalIntegrable
      (fun t : ℝ ↦ DG (Q z + t • (P z - Q z)) (P z - Q z)) MeasureTheory.volume 0 1 := fun z ↦ by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    have hγ_cont : ContinuousOn (fun t : ℝ ↦ Q z + t • (P z - Q z)) (Set.Icc 0 1) :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, Q z + t • (P z - Q z) ∈ K := fun t ht ↦ by
      have hcomb : Q z + t • (P z - Q z) = (1 - t) • Q z + t • P z := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [hcomb]; exact hK (hQK z) (hPK z) (sub_nonneg.mpr ht.2) ht.1 (by ring)
    exact (hDG_cont.comp hγ_cont hγ_mem).clm_apply continuousOn_const
  rw [← intervalIntegral.integral_sub (hint x) (hint y)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := ((L₁ * Hd + L₂ * (HP + HQ) * Md : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ)) fun t ht ↦ ?_).trans
    (by simp)
  rw [Set.uIoc_of_le zero_le_one] at ht
  set Rx := Q x + t • (P x - Q x)
  set Ry := Q y + t • (P y - Q y)
  have hRx_eq : Rx = (1 - t) • Q x + t • P x := by
    simp only [Rx]; module
  have hRy_eq : Ry = (1 - t) • Q y + t • P y := by
    simp only [Ry]; module
  have hRxK : Rx ∈ K := hRx_eq ▸ hK (hQK x) (hPK x) (sub_nonneg.mpr ht.2) ht.1.le (by ring)
  have hRyK : Ry ∈ K := hRy_eq ▸ hK (hQK y) (hPK y) (sub_nonneg.mpr ht.2) ht.1.le (by ring)
  have hsplit : DG Rx (P x - Q x) - DG Ry (P y - Q y) =
      DG Rx ((P x - Q x) - (P y - Q y)) + (DG Rx - DG Ry) (P y - Q y) := by
    simp only [map_sub, sub_apply]; abel
  change ‖DG Rx (P x - Q x) - DG Ry (P y - Q y)‖ ≤ _
  rw [hsplit]
  have hRdist : ‖Rx - Ry‖ ≤ ((HP : ℝ) + HQ) * dist x y ^ (α : ℝ) := by
    have hsub : Rx - Ry = (1 - t) • (Q x - Q y) + t • (P x - P y) := by
      rw [hRx_eq, hRy_eq]; module
    rw [hsub]
    have hPxy : ‖P x - P y‖ ≤ (HP : ℝ) * dist x y ^ (α : ℝ) := by
      simpa [dist_eq_norm] using hHP.dist_le x y
    have hQxy : ‖Q x - Q y‖ ≤ (HQ : ℝ) * dist x y ^ (α : ℝ) := by
      simpa [dist_eq_norm] using hHQ.dist_le x y
    calc ‖(1 - t) • (Q x - Q y) + t • (P x - P y)‖
        ≤ ‖(1 - t) • (Q x - Q y)‖ + ‖t • (P x - P y)‖ := norm_add_le _ _
      _ = (1 - t) * ‖Q x - Q y‖ + t * ‖P x - P y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
            Real.norm_of_nonneg ht.1.le]
      _ ≤ 1 * ((HQ : ℝ) * dist x y ^ (α : ℝ)) + 1 * ((HP : ℝ) * dist x y ^ (α : ℝ)) :=
          add_le_add (mul_le_mul (by linarith [ht.1]) hQxy (norm_nonneg _) zero_le_one)
            (mul_le_mul ht.2 hPxy (norm_nonneg _) zero_le_one)
      _ = ((HP : ℝ) + HQ) * dist x y ^ (α : ℝ) := by ring
  have h1 : ‖DG Rx ((P x - Q x) - (P y - Q y))‖ ≤ (L₁ : ℝ) * Hd * dist x y ^ (α : ℝ) := by
    have hDxy : ‖(P x - Q x) - (P y - Q y)‖ ≤ (Hd : ℝ) * dist x y ^ (α : ℝ) := by
      simpa [dist_eq_norm] using hHd.dist_le x y
    calc ‖DG Rx ((P x - Q x) - (P y - Q y))‖
        ≤ ‖DG Rx‖ * ‖(P x - Q x) - (P y - Q y)‖ := (DG Rx).le_opNorm _
      _ ≤ (L₁ : ℝ) * ((Hd : ℝ) * dist x y ^ (α : ℝ)) :=
          mul_le_mul (hL₁ Rx hRxK) hDxy (norm_nonneg _) L₁.coe_nonneg
      _ = (L₁ : ℝ) * Hd * dist x y ^ (α : ℝ) := by ring
  have h2 : ‖(DG Rx - DG Ry) (P y - Q y)‖ ≤
      (L₂ : ℝ) * ((HP : ℝ) + HQ) * Md * dist x y ^ (α : ℝ) := by
    calc ‖(DG Rx - DG Ry) (P y - Q y)‖
        ≤ ‖DG Rx - DG Ry‖ * ‖P y - Q y‖ := (DG Rx - DG Ry).le_opNorm _
      _ ≤ ((L₂ : ℝ) * ‖Rx - Ry‖) * (Md : ℝ) :=
          mul_le_mul (hL₂ Rx hRxK Ry hRyK) (hMd y) (norm_nonneg _) (by positivity)
      _ ≤ ((L₂ : ℝ) * (((HP : ℝ) + HQ) * dist x y ^ (α : ℝ))) * (Md : ℝ) := by gcongr
      _ = (L₂ : ℝ) * ((HP : ℝ) + HQ) * Md * dist x y ^ (α : ℝ) := by ring
  calc ‖DG Rx ((P x - Q x) - (P y - Q y)) + (DG Rx - DG Ry) (P y - Q y)‖
      ≤ ‖DG Rx ((P x - Q x) - (P y - Q y))‖ + ‖(DG Rx - DG Ry) (P y - Q y)‖ := norm_add_le _ _
    _ ≤ (L₁ : ℝ) * Hd * dist x y ^ (α : ℝ) +
          (L₂ : ℝ) * ((HP : ℝ) + HQ) * Md * dist x y ^ (α : ℝ) := add_le_add h1 h2
    _ = ((L₁ * Hd + L₂ * (HP + HQ) * Md : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
        push_cast; ring

/-- Quadratic-smallness bound in both sup-norm and `α`-Hölder seminorm for the first-order Taylor
remainder `x ↦ F (A x) - F (B x) - DF (A₀ x) (A x - B x)` of a `C^{2,1}` map `F : V → ℝ` on a
convex set `K`. -/
theorem norm_and_holderWith_taylor_remainder_le {K : Set V} (hK : Convex ℝ K)
    {F : V → ℝ} {DF : V → V →L[ℝ] ℝ} {D2F : V → V →L[ℝ] V →L[ℝ] ℝ} {L₂ L₃ : ℝ≥0}
    (hF : ∀ v ∈ K, HasFDerivAt F (DF v) v)
    (hDF : ∀ v ∈ K, HasFDerivAt DF (D2F v) v)
    (hDF_cont : ContinuousOn DF K) (hD2F_cont : ContinuousOn D2F K)
    (hL₂ : ∀ v ∈ K, ‖D2F v‖ ≤ L₂)
    (hL₃ : ∀ v₁ ∈ K, ∀ v₂ ∈ K, ‖D2F v₁ - D2F v₂‖ ≤ L₃ * ‖v₁ - v₂‖)
    {A B A₀ : X → V} (hAK : ∀ x, A x ∈ K) (hBK : ∀ x, B x ∈ K) (hA₀K : ∀ x, A₀ x ∈ K)
    {HA HB HA₀ r Hr MΔ HΔ : ℝ≥0}
    (hHA : HolderWith HA α A) (hHB : HolderWith HB α B) (hHA₀ : HolderWith HA₀ α A₀)
    (hrA : ∀ x, ‖A x - A₀ x‖ ≤ r) (hrB : ∀ x, ‖B x - A₀ x‖ ≤ r)
    (hHrA : HolderWith Hr α (fun x ↦ A x - A₀ x))
    (hHrB : HolderWith Hr α (fun x ↦ B x - A₀ x))
    (hMΔ : ∀ x, ‖A x - B x‖ ≤ MΔ) (hHΔ : HolderWith HΔ α (fun x ↦ A x - B x)) :
    (∀ x, |F (A x) - F (B x) - DF (A₀ x) (A x - B x)| ≤ (L₂ : ℝ) * r * MΔ) ∧
    HolderWith (L₂ * r * HΔ + (L₂ * Hr + L₃ * (HA + HB + HA₀) * r) * MΔ) α
      (fun x ↦ F (A x) - F (B x) - DF (A₀ x) (A x - B x)) := by
  let R : X → ℝ := fun x ↦ F (A x) - F (B x) - DF (A₀ x) (A x - B x)
  have hDF_lip : ∀ v₁ ∈ K, ∀ v₂ ∈ K, ‖DF v₁ - DF v₂‖ ≤ (L₂ : ℝ) * ‖v₁ - v₂‖ :=
      fun v₁ hv₁ v₂ hv₂ ↦ by
    rw [eq_integral_fderiv_segment hK hDF hD2F_cont hv₂ hv₁]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := (L₂ : ℝ) * ‖v₁ - v₂‖)
      fun t ht ↦ by
        rw [Set.uIoc_of_le zero_le_one] at ht
        have hmem : v₂ + t • (v₁ - v₂) ∈ K := by
          have hcomb : v₂ + t • (v₁ - v₂) = (1 - t) • v₂ + t • v₁ := by module
          rw [hcomb]; exact hK hv₂ hv₁ (sub_nonneg.mpr ht.2) ht.1.le (by ring)
        exact ((D2F _).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hL₂ _ hmem) (norm_nonneg _))
    simpa using hbd
  have hR_int : ∀ x, R x =
      ∫ s in (0 : ℝ)..1, (DF (B x + s • (A x - B x)) - DF (A₀ x)) (A x - B x) := fun x ↦ by
    have hftc := eq_integral_fderiv_segment hK hF hDF_cont (hBK x) (hAK x)
    have hconst : DF (A₀ x) (A x - B x) = ∫ _s in (0 : ℝ)..1, DF (A₀ x) (A x - B x) := by
      simp
    have hint1 : IntervalIntegrable (fun s : ℝ ↦ DF (B x + s • (A x - B x)) (A x - B x))
        MeasureTheory.volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      have hγ_cont : ContinuousOn (fun s : ℝ ↦ B x + s • (A x - B x)) (Set.Icc 0 1) :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      have hγ_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, B x + s • (A x - B x) ∈ K := fun s hs ↦ by
        have hcomb : B x + s • (A x - B x) = (1 - s) • B x + s • A x := by module
        rw [hcomb]; exact hK (hBK x) (hAK x) (sub_nonneg.mpr hs.2) hs.1 (by ring)
      exact (hDF_cont.comp hγ_cont hγ_mem).clm_apply continuousOn_const
    dsimp only [R]
    rw [hftc, hconst, ← intervalIntegral.integral_sub hint1 intervalIntegrable_const]
    simp only [sub_apply]
  have hM_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x, B x + s • (A x - B x) ∈ K := fun s hs x ↦ by
    have hcomb : B x + s • (A x - B x) = (1 - s) • B x + s • A x := by module
    rw [hcomb]; exact hK (hBK x) (hAK x) (sub_nonneg.mpr hs.2) hs.1 (by ring)
  have hM_dist : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x, ‖B x + s • (A x - B x) - A₀ x‖ ≤ r :=
      fun s hs x ↦ by
    have hcomb : B x + s • (A x - B x) - A₀ x = (1 - s) • (B x - A₀ x) + s • (A x - A₀ x) := by
      module
    rw [hcomb]
    calc ‖(1 - s) • (B x - A₀ x) + s • (A x - A₀ x)‖
        ≤ ‖(1 - s) • (B x - A₀ x)‖ + ‖s • (A x - A₀ x)‖ := norm_add_le _ _
      _ = (1 - s) * ‖B x - A₀ x‖ + s * ‖A x - A₀ x‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs.2),
            Real.norm_of_nonneg hs.1]
      _ ≤ (1 - s) * r + s * r :=
          add_le_add (mul_le_mul_of_nonneg_left (hrB x) (sub_nonneg.mpr hs.2))
            (mul_le_mul_of_nonneg_left (hrA x) hs.1)
      _ = r := by ring
  have hpt : ∀ x, |R x| ≤ (L₂ : ℝ) * r * MΔ := fun x ↦ by
    rw [hR_int x, ← Real.norm_eq_abs]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (L₂ : ℝ) * r * MΔ) fun s hs ↦ by
        rw [Set.uIoc_of_le zero_le_one] at hs
        have hs' : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
        calc ‖(DF (B x + s • (A x - B x)) - DF (A₀ x)) (A x - B x)‖
            ≤ ‖DF (B x + s • (A x - B x)) - DF (A₀ x)‖ * ‖A x - B x‖ :=
              (DF _ - DF _).le_opNorm _
          _ ≤ ((L₂ : ℝ) * ‖B x + s • (A x - B x) - A₀ x‖) * MΔ :=
              mul_le_mul (hDF_lip _ (hM_mem s hs' x) _ (hA₀K x)) (hMΔ x) (norm_nonneg _)
                (by positivity)
          _ ≤ ((L₂ : ℝ) * r) * MΔ := by gcongr; exact hM_dist s hs' x
          _ = (L₂ : ℝ) * r * MΔ := rfl
    simpa using hbd
  refine ⟨hpt, holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)⟩
  rw [dist_eq_norm]
  change ‖R x - R y‖ ≤ _
  rw [hR_int x, hR_int y]
  have hint : ∀ z : X, IntervalIntegrable
      (fun s : ℝ ↦ (DF (B z + s • (A z - B z)) - DF (A₀ z)) (A z - B z))
      MeasureTheory.volume 0 1 := fun z ↦ by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    have hγ_cont : ContinuousOn (fun s : ℝ ↦ B z + s • (A z - B z)) (Set.Icc 0 1) :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    exact ((hDF_cont.comp hγ_cont fun s hs ↦ hM_mem s hs z).sub
      continuousOn_const).clm_apply continuousOn_const
  rw [← intervalIntegral.integral_sub (hint x) (hint y)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := ((L₂ * r * HΔ + (L₂ * Hr + L₃ * (HA + HB + HA₀) * r) * MΔ : ℝ≥0) : ℝ) *
      dist x y ^ (α : ℝ)) fun s hs ↦ ?_).trans (by simp)
  rw [Set.uIoc_of_le zero_le_one] at hs
  have hs' : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
  let Ms : X → V := fun z ↦ B z + s • (A z - B z)
  have hMs_hol : HolderWith (HA + HB) α Ms := by
    refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun z₁ _ z₂ _ ↦ ?_)
    rw [dist_eq_norm]
    have hsub : Ms z₁ - Ms z₂ = (1 - s) • (B z₁ - B z₂) + s • (A z₁ - A z₂) := by
      simp only [Ms, sub_smul, one_smul, smul_sub]; abel
    rw [hsub]
    have hA12 : ‖A z₁ - A z₂‖ ≤ (HA : ℝ) * dist z₁ z₂ ^ (α : ℝ) := by
      simpa [dist_eq_norm] using hHA.dist_le z₁ z₂
    have hB12 : ‖B z₁ - B z₂‖ ≤ (HB : ℝ) * dist z₁ z₂ ^ (α : ℝ) := by
      simpa [dist_eq_norm] using hHB.dist_le z₁ z₂
    calc ‖(1 - s) • (B z₁ - B z₂) + s • (A z₁ - A z₂)‖
        ≤ ‖(1 - s) • (B z₁ - B z₂)‖ + ‖s • (A z₁ - A z₂)‖ := norm_add_le _ _
      _ = (1 - s) * ‖B z₁ - B z₂‖ + s * ‖A z₁ - A z₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs'.2),
            Real.norm_of_nonneg hs'.1]
      _ ≤ 1 * ((HB : ℝ) * dist z₁ z₂ ^ (α : ℝ)) + 1 * ((HA : ℝ) * dist z₁ z₂ ^ (α : ℝ)) :=
          add_le_add (mul_le_mul (by linarith [hs'.1]) hB12 (norm_nonneg _) zero_le_one)
            (mul_le_mul hs'.2 hA12 (norm_nonneg _) zero_le_one)
      _ = ((HA + HB : ℝ≥0) : ℝ) * dist z₁ z₂ ^ (α : ℝ) := by push_cast; ring
  have hMs_diff_hol : HolderWith Hr α (fun z ↦ Ms z - A₀ z) := by
    refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun z₁ _ z₂ _ ↦ ?_)
    rw [dist_eq_norm]
    have hsub : (Ms z₁ - A₀ z₁) - (Ms z₂ - A₀ z₂) =
        (1 - s) • ((B z₁ - A₀ z₁) - (B z₂ - A₀ z₂)) +
          s • ((A z₁ - A₀ z₁) - (A z₂ - A₀ z₂)) := by
      simp only [Ms, sub_smul, one_smul, smul_sub]; abel
    rw [hsub]
    have h1 : ‖(A z₁ - A₀ z₁) - (A z₂ - A₀ z₂)‖ ≤ (Hr : ℝ) * dist z₁ z₂ ^ (α : ℝ) := by
      simpa [dist_eq_norm] using hHrA.dist_le z₁ z₂
    have h2 : ‖(B z₁ - A₀ z₁) - (B z₂ - A₀ z₂)‖ ≤ (Hr : ℝ) * dist z₁ z₂ ^ (α : ℝ) := by
      simpa [dist_eq_norm] using hHrB.dist_le z₁ z₂
    calc ‖(1 - s) • ((B z₁ - A₀ z₁) - (B z₂ - A₀ z₂)) +
            s • ((A z₁ - A₀ z₁) - (A z₂ - A₀ z₂))‖
        ≤ ‖(1 - s) • ((B z₁ - A₀ z₁) - (B z₂ - A₀ z₂))‖ +
            ‖s • ((A z₁ - A₀ z₁) - (A z₂ - A₀ z₂))‖ := norm_add_le _ _
      _ = (1 - s) * ‖(B z₁ - A₀ z₁) - (B z₂ - A₀ z₂)‖ +
            s * ‖(A z₁ - A₀ z₁) - (A z₂ - A₀ z₂)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs'.2),
            Real.norm_of_nonneg hs'.1]
      _ ≤ (1 - s) * ((Hr : ℝ) * dist z₁ z₂ ^ (α : ℝ)) +
            s * ((Hr : ℝ) * dist z₁ z₂ ^ (α : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hs'.2))
            (mul_le_mul_of_nonneg_left h1 hs'.1)
      _ = (Hr : ℝ) * dist z₁ z₂ ^ (α : ℝ) := by ring
  have hDF_hol := (norm_and_holderWith_comp_sub_le hK hDF hD2F_cont hL₂ hL₃
    (fun z ↦ hM_mem s hs' z) hA₀K hMs_hol hHA₀ (fun z ↦ hM_dist s hs' z) hMs_diff_hol).2
  have hsplit : (DF (Ms x) - DF (A₀ x)) (A x - B x) - (DF (Ms y) - DF (A₀ y)) (A y - B y) =
      (DF (Ms x) - DF (A₀ x)) ((A x - B x) - (A y - B y)) +
      ((DF (Ms x) - DF (A₀ x)) - (DF (Ms y) - DF (A₀ y))) (A y - B y) := by
    simp only [map_sub, sub_apply]; abel
  change ‖(DF (Ms x) - DF (A₀ x)) (A x - B x) - (DF (Ms y) - DF (A₀ y)) (A y - B y)‖ ≤ _
  rw [hsplit]
  have hterm1 : ‖(DF (Ms x) - DF (A₀ x)) ((A x - B x) - (A y - B y))‖ ≤
      (L₂ : ℝ) * r * HΔ * dist x y ^ (α : ℝ) := by
    have hΔxy : ‖(A x - B x) - (A y - B y)‖ ≤ (HΔ : ℝ) * dist x y ^ (α : ℝ) := by
      simpa [dist_eq_norm] using hHΔ.dist_le x y
    calc ‖(DF (Ms x) - DF (A₀ x)) ((A x - B x) - (A y - B y))‖
        ≤ ‖DF (Ms x) - DF (A₀ x)‖ * ‖(A x - B x) - (A y - B y)‖ :=
          (DF (Ms x) - DF (A₀ x)).le_opNorm _
      _ ≤ ((L₂ : ℝ) * ‖Ms x - A₀ x‖) * ((HΔ : ℝ) * dist x y ^ (α : ℝ)) :=
          mul_le_mul (hDF_lip _ (hM_mem s hs' x) _ (hA₀K x)) hΔxy (norm_nonneg _)
            (by positivity)
      _ ≤ ((L₂ : ℝ) * r) * ((HΔ : ℝ) * dist x y ^ (α : ℝ)) := by
          gcongr; exact hM_dist s hs' x
      _ = (L₂ : ℝ) * r * HΔ * dist x y ^ (α : ℝ) := by ring
  have hterm2 : ‖((DF (Ms x) - DF (A₀ x)) - (DF (Ms y) - DF (A₀ y))) (A y - B y)‖ ≤
      ((L₂ : ℝ) * Hr + L₃ * ((HA : ℝ) + HB + HA₀) * r) * MΔ * dist x y ^ (α : ℝ) := by
    have hDFxy : ‖(DF (Ms x) - DF (A₀ x)) - (DF (Ms y) - DF (A₀ y))‖ ≤
        ((L₂ * Hr + L₃ * (HA + HB + HA₀) * r : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
      simpa [dist_eq_norm] using hDF_hol.dist_le x y
    calc ‖((DF (Ms x) - DF (A₀ x)) - (DF (Ms y) - DF (A₀ y))) (A y - B y)‖
        ≤ ‖(DF (Ms x) - DF (A₀ x)) - (DF (Ms y) - DF (A₀ y))‖ * ‖A y - B y‖ :=
          ((DF (Ms x) - DF (A₀ x)) - (DF (Ms y) - DF (A₀ y))).le_opNorm _
      _ ≤ (((L₂ * Hr + L₃ * (HA + HB + HA₀) * r : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ)) * MΔ :=
          mul_le_mul hDFxy (hMΔ y) (norm_nonneg _) (by positivity)
      _ = ((L₂ : ℝ) * Hr + L₃ * ((HA : ℝ) + HB + HA₀) * r) * MΔ * dist x y ^ (α : ℝ) := by
          push_cast; ring
  calc ‖(DF (Ms x) - DF (A₀ x)) ((A x - B x) - (A y - B y)) +
          ((DF (Ms x) - DF (A₀ x)) - (DF (Ms y) - DF (A₀ y))) (A y - B y)‖
      ≤ ‖(DF (Ms x) - DF (A₀ x)) ((A x - B x) - (A y - B y))‖ +
          ‖((DF (Ms x) - DF (A₀ x)) - (DF (Ms y) - DF (A₀ y))) (A y - B y)‖ := norm_add_le _ _
    _ ≤ (L₂ : ℝ) * r * HΔ * dist x y ^ (α : ℝ) +
          ((L₂ : ℝ) * Hr + L₃ * ((HA : ℝ) + HB + HA₀) * r) * MΔ * dist x y ^ (α : ℝ) :=
        add_le_add hterm1 hterm2
    _ = ((L₂ * r * HΔ + (L₂ * Hr + L₃ * (HA + HB + HA₀) * r) * MΔ : ℝ≥0) : ℝ) *
          dist x y ^ (α : ℝ) := by push_cast; ring

end HolderComposition

/-! ### 3. $C^2_{\mathrm{loc}}$ Arzelà–Ascoli Diagonal Extraction and $C^3$ Upgrade -/

section C2Compactness

/-- Helper for Arzelà–Ascoli on an abstract compact metric space (avoids local `haveI`). -/
private theorem arzela_ascoli_compact {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup Y] [ProperSpace Y]
    {α : ℝ≥0} (hα : 0 < α) {M C_H : ℝ}
    (F : ℕ → X → Y) (hF_cont : ∀ m, Continuous (F m))
    (hF_bd : ∀ m x, ‖F m x‖ ≤ M)
    (hF_hol : ∀ m x y, ‖F m x - F m y‖ ≤ C_H * dist x y ^ (α : ℝ)) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧
      ∃ g : X → Y, TendstoUniformly (fun m ↦ F (φ m)) g atTop := by
  let bF : ℕ → (X →ᵇ Y) := fun m ↦
    BoundedContinuousFunction.mkOfBound ⟨F m, hF_cont m⟩ (2 * M) fun x y ↦ by
      calc dist (F m x) (F m y) ≤ ‖F m x‖ + ‖F m y‖ := dist_le_norm_add_norm _ _
        _ ≤ M + M := add_le_add (hF_bd m x) (hF_bd m y)
        _ = 2 * M := by ring
  have hcomp : IsCompact (closure (range bF)) := by
    refine BoundedContinuousFunction.arzela_ascoli (closedBall (0 : Y) M)
      (isCompact_closedBall _ _) (range bF) ?_ ?_
    · rintro _ x ⟨m, rfl⟩
      exact mem_closedBall_zero_iff.mpr (hF_bd m x)
    · refine Metric.equicontinuous_of_continuity_modulus (fun t ↦ C_H * t ^ (α : ℝ)) ?_ _ ?_
      · convert (continuousAt_const.mul
            (Real.continuousAt_rpow_const 0 (α : ℝ) (Or.inr α.coe_nonneg))).tendsto
        simp [Real.zero_rpow (NNReal.coe_ne_zero.mpr hα.ne')]
      · rintro x y ⟨_, m, rfl⟩
        simpa [bF, dist_eq_norm] using hF_hol m x y
  obtain ⟨g, _, φ, hφ_mono, hφ_tend⟩ := hcomp.isSeqCompact fun m ↦ subset_closure ⟨m, rfl⟩
  refine ⟨φ, hφ_mono, g, ?_⟩
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hφ_tend ε hε
  filter_upwards [eventually_ge_atTop N₀] with m hm x
  have hd : dist (bF (φ m)) g < ε := hN₀ m hm
  have hpt : dist (bF (φ m) x) (g x) ≤ dist (bF (φ m)) g :=
    BoundedContinuousFunction.dist_coe_le_dist x
  rw [dist_comm]
  simpa [bF] using lt_of_le_of_lt hpt hd

/-- **Arzelà–Ascoli extraction on a closed ball**: a uniformly bounded sequence of uniformly
`α`-Hölder functions (`α > 0`) on `closedBall (0 : E) R` into a finite-dimensional normed space `Y`
admits a uniformly convergent subsequence. -/
private theorem exists_subseq_tendstoUniformlyOn_closedBall {N : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [ProperSpace Y]
    {α : ℝ≥0} (hα : 0 < α) (R : ℝ) {M C_H : ℝ}
    (F : ℕ → EuclideanSpace ℝ (Fin N) → Y)
    (hF_cont : ∀ m, Continuous (F m))
    (hF_bd : ∀ m, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) R, ‖F m x‖ ≤ M)
    (hF_hol : ∀ m, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) R,
      ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) R,
      ‖F m x - F m y‖ ≤ C_H * dist x y ^ (α : ℝ)) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧
      ∃ G : EuclideanSpace ℝ (Fin N) → Y,
        TendstoUniformlyOn (fun m ↦ F (φ m)) G atTop (closedBall 0 R) := by
  let X := closedBall (0 : EuclideanSpace ℝ (Fin N)) R
  have hXc : CompactSpace X := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 R)
  obtain ⟨φ, hφ_mono, g, hg_tend⟩ := @arzela_ascoli_compact X Y _ hXc _ _ α hα M C_H
    (fun m x ↦ F m x.val) (fun m ↦ (hF_cont m).comp continuous_subtypeVal)
    (fun m x ↦ hF_bd m x.val x.property) (fun m x y ↦ hF_hol m x.val x.property y.val y.property)
  classical
  let G : EuclideanSpace ℝ (Fin N) → Y := fun x ↦ if hx : x ∈ X then g ⟨x, hx⟩ else 0
  refine ⟨φ, hφ_mono, G, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  rw [Metric.tendstoUniformly_iff] at hg_tend
  intro ε hε
  filter_upwards [hg_tend ε hε] with m hm x hx
  have hx' : x ∈ X := hx
  dsimp only [G]
  split_ifs
  exact hm ⟨x, hx'⟩

/-- **$C^2_{\mathrm{loc}}$ Arzelà–Ascoli diagonal extraction**: any sequence of `C²` functions on
`ℝ^N` with uniform `C^{2,α}` entrywise bounds (`α > 0`) has a subsequence converging together with
its first and second derivatives uniformly on every closed ball `closedBall 0 R` to a `C²` function
satisfying the same bounds. -/
theorem exists_subseq_tendsto_c2_on_compact {N : ℕ} {α : ℝ≥0} (hα : 0 < α)
    {M₀ M₁ M₂ C_H : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hCH : 0 ≤ C_H)
    (u : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
    (hu_cd : ∀ m, ContDiff ℝ 2 (u m))
    (hu0 : ∀ m x, |u m x| ≤ M₀)
    (hu1 : ∀ m x (i : Fin N), |fderiv ℝ (u m) x (EuclideanSpace.single i 1)| ≤ M₁)
    (hu2 : ∀ m x (i j : Fin N), |euclidHessian (u m) x i j| ≤ M₂)
    (huH : ∀ m x y (i j : Fin N),
      |euclidHessian (u m) x i j - euclidHessian (u m) y i j| ≤ C_H * dist x y ^ (α : ℝ)) :
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧
      ∃ uLim : EuclideanSpace ℝ (Fin N) → ℝ,
        ContDiff ℝ 2 uLim ∧
        (∀ x, |uLim x| ≤ M₀) ∧
        (∀ x (i : Fin N), |fderiv ℝ uLim x (EuclideanSpace.single i 1)| ≤ M₁) ∧
        (∀ x (i j : Fin N), |euclidHessian uLim x i j| ≤ M₂) ∧
        (∀ x y (i j : Fin N),
          |euclidHessian uLim x i j - euclidHessian uLim y i j| ≤ C_H * dist x y ^ (α : ℝ)) ∧
        (∀ R : ℝ, TendstoUniformlyOn (fun m ↦ u (φ m)) uLim atTop (closedBall 0 R) ∧
          TendstoUniformlyOn (fun m ↦ fderiv ℝ (u (φ m))) (fderiv ℝ uLim) atTop (closedBall 0 R) ∧
          TendstoUniformlyOn (fun m ↦ fderiv ℝ (fderiv ℝ (u (φ m))))
            (fderiv ℝ (fderiv ℝ uLim)) atTop (closedBall 0 R) ∧
          ∀ i j : Fin N, TendstoUniformlyOn (fun m x ↦ euclidHessian (u (φ m)) x i j)
            (fun x ↦ euclidHessian uLim x i j) atTop (closedBall 0 R)) := by
  let E := EuclideanSpace ℝ (Fin N)
  let Jet := ℝ × (E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ)
  let J : ℕ → E → Jet := fun m x ↦ (u m x, fderiv ℝ (u m) x, fderiv ℝ (fderiv ℝ (u m)) x)
  have hJ_cont : ∀ m, Continuous (J m) := fun m ↦ by
    have h1 : ContDiff ℝ 1 (u m) := (hu_cd m).of_le (by norm_num)
    have h2 : ContDiff ℝ 1 (fderiv ℝ (u m)) :=
      ((contDiff_succ_iff_fderiv (n := 1)).mp (hu_cd m)).2.2
    exact (hu_cd m).continuous.prodMk ((h1.continuous_fderiv one_ne_zero).prodMk
      (h2.continuous_fderiv one_ne_zero))
  set M_jet : ℝ := max M₀ (max ((N : ℝ) * M₁) ((N : ℝ) ^ 2 * M₂))
  have hJ_bd : ∀ m x, ‖J m x‖ ≤ M_jet := fun m x ↦ by
    rw [Prod.norm_def, Prod.norm_def]
    refine max_le ?_ (max_le ?_ ?_)
    · rw [Real.norm_eq_abs]; exact (hu0 m x).trans (le_max_left _ _)
    · exact (norm_fderiv_le_of_partial_le hM₁ (hu1 m x)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · refine (norm_clm_two_le_of_basis_le (fderiv ℝ (fderiv ℝ (u m)) x) hM₂ fun i j ↦ ?_).trans
        ((le_max_right _ _).trans (le_max_right _ _))
      rw [fderiv_fderiv_single_eq_hessianMatrix
        (((contDiff_succ_iff_fderiv (n := 1)).mp (hu_cd m)).2.2.differentiable one_ne_zero x)]
      exact hu2 m x i j
  -- Equicontinuity on any ball `closedBall 0 R` with exponent `β = min α 1 > 0`.
  set β : ℝ≥0 := min α 1
  have hβ_pos : 0 < β := lt_min hα zero_lt_one
  have hβ_le1 : β ≤ 1 := min_le_right _ _
  have hβ_leα : β ≤ α := min_le_left _ _
  have hJ_hol : ∀ R : ℝ, 0 ≤ R →
      ∃ C_J : ℝ, 0 ≤ C_J ∧
        ∀ m, ∀ x ∈ closedBall (0 : E) R, ∀ y ∈ closedBall (0 : E) R,
          ‖J m x - J m y‖ ≤ C_J * dist x y ^ (β : ℝ) := fun R hR ↦ by
    set C0 : ℝ := max (2 * M₀) ((N : ℝ) * M₁)
    set C1 : ℝ := max (2 * ((N : ℝ) * M₁)) ((N : ℝ) ^ 2 * M₂)
    set C2 : ℝ := (N : ℝ) ^ 2 * C_H * max 1 ((2 * R) ^ ((α : ℝ) - (β : ℝ)))
    set C_J : ℝ := max C0 (max C1 C2)
    have hC0_nn : 0 ≤ C0 := (mul_nonneg two_pos.le hM₀).trans (le_max_left _ _)
    refine ⟨C_J, hC0_nn.trans (le_max_left _ _), fun m x hx y hy ↦ ?_⟩
    have h1 : ContDiff ℝ 1 (u m) := (hu_cd m).of_le (by norm_num)
    have h2 : ContDiff ℝ 1 (fderiv ℝ (u m)) :=
      ((contDiff_succ_iff_fderiv (n := 1)).mp (hu_cd m)).2.2
    let M0nn : ℝ≥0 := ⟨M₀, hM₀⟩
    let L0nn : ℝ≥0 := ⟨(N : ℝ) * M₁, by positivity⟩
    let L1nn : ℝ≥0 := ⟨(N : ℝ) ^ 2 * M₂, by positivity⟩
    have hlip0 : LipschitzWith L0nn (u m) :=
      lipschitzWith_of_nnNorm_fderiv_le (h1.differentiable one_ne_zero) fun z ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact norm_fderiv_le_of_partial_le hM₁ (hu1 m z)
    have hlip1 : LipschitzWith L1nn (fderiv ℝ (u m)) :=
      lipschitzWith_of_nnNorm_fderiv_le (h2.differentiable one_ne_zero) fun z ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact norm_clm_two_le_of_basis_le _ hM₂ fun i j ↦ by
          rw [fderiv_fderiv_single_eq_hessianMatrix (h2.differentiable one_ne_zero z)]
          exact hu2 m z i j
    have hhol0 := holderWith_of_norm_le_of_lipschitzWith hβ_le1 (M := M0nn)
      (fun z ↦ by rw [Real.norm_eq_abs]; exact hu0 m z) hlip0
    have hhol1 := holderWith_of_norm_le_of_lipschitzWith hβ_le1 (M := L0nn)
      (fun z ↦ norm_fderiv_le_of_partial_le hM₁ (hu1 m z)) hlip1
    have hdist_le : dist x y ≤ 2 * R := by
      have hx' : dist x 0 ≤ R := by simpa [mem_closedBall] using hx
      have hy' : dist y 0 ≤ R := by simpa [mem_closedBall] using hy
      linarith [dist_triangle_right x y 0]
    have h2xy : ‖fderiv ℝ (fderiv ℝ (u m)) x - fderiv ℝ (fderiv ℝ (u m)) y‖ ≤
        C2 * dist x y ^ (β : ℝ) := by
      have hraw : ‖fderiv ℝ (fderiv ℝ (u m)) x - fderiv ℝ (fderiv ℝ (u m)) y‖ ≤
          (N : ℝ) ^ 2 * C_H * dist x y ^ (α : ℝ) := by
        have hbd := norm_clm_two_le_of_basis_le
          (fderiv ℝ (fderiv ℝ (u m)) x - fderiv ℝ (fderiv ℝ (u m)) y)
          (mul_nonneg hCH (Real.rpow_nonneg dist_nonneg _)) fun i j ↦ by
            simp only [sub_apply,
              fderiv_fderiv_single_eq_hessianMatrix (h2.differentiable one_ne_zero x),
              fderiv_fderiv_single_eq_hessianMatrix (h2.differentiable one_ne_zero y)]
            exact huH m x y i j
        simpa [mul_assoc] using hbd
      have hpow : dist x y ^ (α : ℝ) ≤
          max 1 ((2 * R) ^ ((α : ℝ) - (β : ℝ))) * dist x y ^ (β : ℝ) := by
        rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hd0 | hdpos
        · rw [← hd0, Real.zero_rpow (NNReal.coe_ne_zero.mpr hα.ne'),
            Real.zero_rpow (NNReal.coe_ne_zero.mpr hβ_pos.ne'), mul_zero]
        · have hexp_nn : 0 ≤ (α : ℝ) - (β : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hβ_leα)
          have hsplit : dist x y ^ (α : ℝ) =
              dist x y ^ ((α : ℝ) - (β : ℝ)) * dist x y ^ (β : ℝ) := by
            rw [← Real.rpow_add hdpos, sub_add_cancel]
          rw [hsplit]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hdpos.le _)
          exact (Real.rpow_le_rpow hdpos.le hdist_le hexp_nn).trans (le_max_right _ _)
      calc ‖fderiv ℝ (fderiv ℝ (u m)) x - fderiv ℝ (fderiv ℝ (u m)) y‖
          ≤ (N : ℝ) ^ 2 * C_H * dist x y ^ (α : ℝ) := hraw
        _ ≤ (N : ℝ) ^ 2 * C_H * (max 1 ((2 * R) ^ ((α : ℝ) - (β : ℝ))) * dist x y ^ (β : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = C2 * dist x y ^ (β : ℝ) := by dsimp only [C2]; ring
    rw [Prod.norm_def, Prod.norm_def]
    refine max_le ?_ (max_le ?_ ?_)
    · have h0 := hhol0.dist_le x y
      rw [dist_eq_norm] at h0
      refine h0.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _))
      have hcoe : ((max (2 * M0nn) L0nn : ℝ≥0) : ℝ) = C0 := rfl
      rw [hcoe]
      exact le_max_left C0 (max C1 C2)
    · have h1' := hhol1.dist_le x y
      rw [dist_eq_norm] at h1'
      refine h1'.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _))
      have hcoe : ((max (2 * L0nn) L1nn : ℝ≥0) : ℝ) = C1 := rfl
      rw [hcoe]
      exact (le_max_left C1 C2).trans (le_max_right C0 _)
    · exact h2xy.trans (mul_le_mul_of_nonneg_right
        ((le_max_right C1 C2).trans (le_max_right C0 _)) (Real.rpow_nonneg dist_nonneg _))
  -- Cantor diagonalization over `R = (k + 1 : ℝ)`.
  have hstep : ∀ (k : ℕ) (s : ℕ → ℕ), StrictMono s →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧
        ∃ G : E → Jet, TendstoUniformlyOn (fun m ↦ J (s (τ m))) G atTop
          (closedBall 0 ((k : ℝ) + 1)) := fun k s _ ↦ by
    obtain ⟨C_J, _, hCJ⟩ := hJ_hol ((k : ℝ) + 1) (by positivity)
    exact exists_subseq_tendstoUniformlyOn_closedBall hβ_pos ((k : ℝ) + 1)
      (fun m ↦ J (s m)) (fun m ↦ hJ_cont (s m)) (fun m x _ ↦ hJ_bd (s m) x)
      (fun m x hx y hy ↦ hCJ (s m) x hx y hy)
  let seq : ℕ → { s : ℕ → ℕ // StrictMono s } :=
    Nat.rec ⟨id, strictMono_id⟩ fun k prev ↦
      ⟨prev.val ∘ Classical.choose (hstep k prev.val prev.property),
       prev.property.comp (Classical.choose_spec (hstep k prev.val prev.property)).1⟩
  have hseq_sub : ∀ k m, k ≤ m → ∃ σ : ℕ → ℕ, StrictMono σ ∧ (seq m).val = (seq k).val ∘ σ := by
    intro k m hkm
    induction m with
    | zero =>
      have hk0 : k = 0 := Nat.le_zero.mp hkm
      subst hk0; exact ⟨id, strictMono_id, rfl⟩
    | succ m ih =>
      rcases eq_or_lt_of_le hkm with rfl | hlt
      · exact ⟨id, strictMono_id, rfl⟩
      · obtain ⟨σ, hσ, heq⟩ := ih (Nat.lt_succ_iff.mp hlt)
        let τ := Classical.choose (hstep m (seq m).val (seq m).property)
        have hτ : StrictMono τ := (Classical.choose_spec (hstep m (seq m).val (seq m).property)).1
        refine ⟨σ ∘ τ, hσ.comp hτ, ?_⟩
        change (seq m).val ∘ τ = (seq k).val ∘ (σ ∘ τ)
        rw [heq]; rfl
  let φ : ℕ → ℕ := fun n ↦ (seq n).val n
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    let τ := Classical.choose (hstep n (seq n).val (seq n).property)
    have hτ : StrictMono τ := (Classical.choose_spec (hstep n (seq n).val (seq n).property)).1
    have hlt : n < τ (n + 1) := lt_of_lt_of_le (Nat.lt_succ_self n) (hτ.id_le (n + 1))
    exact (seq n).property hlt
  -- Uniform convergence of `J (φ m)` on each `closedBall 0 (k + 1)` to `Gk k`.
  let Gk : ℕ → E → Jet := fun k ↦
    Classical.choose (Classical.choose_spec (hstep k (seq k).val (seq k).property)).2
  have hGk_tend : ∀ k : ℕ,
      TendstoUniformlyOn (fun m ↦ J (φ m)) (Gk k) atTop (closedBall 0 ((k : ℝ) + 1)) := by
    intro k
    have hbase : TendstoUniformlyOn (fun m ↦ J ((seq (k + 1)).val m)) (Gk k) atTop
        (closedBall 0 ((k : ℝ) + 1)) :=
      Classical.choose_spec (Classical.choose_spec (hstep k (seq k).val (seq k).property)).2
    rw [Metric.tendstoUniformlyOn_iff] at hbase ⊢
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hbase ε hε)
    refine eventually_atTop.mpr ⟨max (k + 1) N₀, fun m hm x hx ↦ ?_⟩
    obtain ⟨σ, hσ, heq⟩ := hseq_sub (k + 1) m ((le_max_left _ _).trans hm)
    have hφm : φ m = (seq (k + 1)).val (σ m) := by
      change (seq m).val m = (seq (k + 1)).val (σ m)
      rw [heq]; rfl
    rw [hφm]
    exact hN₀ (σ m) (((le_max_right _ _).trans hm).trans (hσ.id_le m)) x hx
  -- Glue the limits `Gk k` into a single global jet limit `GLim : E → Jet`.
  let GLim : E → Jet := fun x ↦ Gk ⌈‖x‖⌉₊ x
  have hGLim_eq : ∀ (k : ℕ) (x : E), x ∈ closedBall 0 ((k : ℝ) + 1) → GLim x = Gk k x := by
    intro k x hx
    have hx_ceil : x ∈ closedBall (0 : E) ((⌈‖x‖⌉₊ : ℝ) + 1) := by
      rw [mem_closedBall_zero_iff]
      linarith [Nat.le_ceil ‖x‖]
    have ht1 : Filter.Tendsto (fun m ↦ J (φ m) x) atTop (𝓝 (GLim x)) :=
      (hGk_tend ⌈‖x‖⌉₊).tendsto_at hx_ceil
    have ht2 : Filter.Tendsto (fun m ↦ J (φ m) x) atTop (𝓝 (Gk k x)) :=
      (hGk_tend k).tendsto_at hx
    exact tendsto_nhds_unique ht1 ht2
  have hJ_unif : ∀ R : ℝ, TendstoUniformlyOn (fun m ↦ J (φ m)) GLim atTop (closedBall 0 R) := by
    intro R
    set k : ℕ := ⌈max R 0⌉₊
    have hsub : closedBall (0 : E) R ⊆ closedBall 0 ((k : ℝ) + 1) :=
      closedBall_subset_closedBall (by linarith [le_max_left R 0, Nat.le_ceil (max R 0)])
    have ht := (hGk_tend k).mono hsub
    rw [Metric.tendstoUniformlyOn_iff] at ht ⊢
    intro ε hε
    filter_upwards [ht ε hε] with m hm x hx
    rw [hGLim_eq k x (hsub hx)]
    exact hm x hx
  let uLim : E → ℝ := fun x ↦ (GLim x).1
  let L1 : E → E →L[ℝ] ℝ := fun x ↦ (GLim x).2.1
  let L2 : E → E →L[ℝ] E →L[ℝ] ℝ := fun x ↦ (GLim x).2.2
  have hu_unif : ∀ R : ℝ,
      TendstoUniformlyOn (fun m ↦ u (φ m)) uLim atTop (closedBall 0 R) := fun R ↦ by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hJ_unif R)) ε hε] with m hm x hx
    exact lt_of_le_of_lt (le_max_left _ _) (hm x hx)
  have hL1_unif : ∀ R : ℝ,
      TendstoUniformlyOn (fun m ↦ fderiv ℝ (u (φ m))) L1 atTop (closedBall 0 R) := fun R ↦ by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hJ_unif R)) ε hε] with m hm x hx
    exact lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) (hm x hx)
  have hL2_unif : ∀ R : ℝ,
      TendstoUniformlyOn (fun m ↦ fderiv ℝ (fderiv ℝ (u (φ m)))) L2 atTop (closedBall 0 R) :=
      fun R ↦ by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hJ_unif R)) ε hε] with m hm x hx
    exact lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) (hm x hx)
  -- Identify `fderiv ℝ uLim = L1` and `fderiv ℝ L1 = L2` via `hasFDerivAt_of_tendstoUniformlyOn`.
  have huLim_has : ∀ x : E, HasFDerivAt uLim (L1 x) x := fun x ↦ by
    set R : ℝ := ‖x‖ + 1
    have hx_ball : x ∈ ball (0 : E) R := by simp [R]
    exact hasFDerivAt_of_tendstoUniformlyOn isOpen_ball
      ((hL1_unif R).mono ball_subset_closedBall)
      (fun m y _ ↦ ((hu_cd (φ m)).differentiable (by norm_num) y).hasFDerivAt)
      (fun y hy ↦ (hu_unif R).tendsto_at (ball_subset_closedBall hy)) hx_ball
  have hL1_eq : fderiv ℝ uLim = L1 := funext fun x ↦ (huLim_has x).fderiv
  have hL1_has : ∀ x : E, HasFDerivAt L1 (L2 x) x := fun x ↦ by
    set R : ℝ := ‖x‖ + 1
    have hx_ball : x ∈ ball (0 : E) R := by simp [R]
    exact hasFDerivAt_of_tendstoUniformlyOn isOpen_ball
      ((hL2_unif R).mono ball_subset_closedBall)
      (fun m y _ ↦
        (((contDiff_succ_iff_fderiv (n := 1)).mp (hu_cd (φ m))).2.2.differentiable one_ne_zero
          y).hasFDerivAt)
      (fun y hy ↦ (hL1_unif R).tendsto_at (ball_subset_closedBall hy)) hx_ball
  have hL2_eq : fderiv ℝ L1 = L2 := funext fun x ↦ (hL1_has x).fderiv
  have hL2_cont : Continuous L2 := by
    rw [continuous_iff_continuousAt]
    intro x
    set R : ℝ := ‖x‖ + 1
    have hcontOn : ContinuousOn L2 (ball (0 : E) R) :=
      ((hL2_unif R).mono ball_subset_closedBall).continuousOn (Eventually.of_forall fun m ↦
        (((contDiff_succ_iff_fderiv (n := 1)).mp (hu_cd (φ m))).2.2.continuous_fderiv
          one_ne_zero).continuousOn).frequently
    exact hcontOn.continuousAt (isOpen_ball.mem_nhds (by simp [R]))
  have huLim_cd : ContDiff ℝ 2 uLim := by
    have hL1_cd : ContDiff ℝ 1 L1 :=
      (contDiff_succ_iff_fderiv (n := 0)).mpr
        ⟨fun x ↦ (hL1_has x).differentiableAt, by simp, by rwa [hL2_eq, contDiff_zero]⟩
    exact (contDiff_succ_iff_fderiv (n := 1)).mpr
      ⟨fun x ↦ (huLim_has x).differentiableAt, by simp, by rwa [hL1_eq]⟩
  have hhess_unif : ∀ (R : ℝ) (i j : Fin N),
      TendstoUniformlyOn (fun m x ↦ euclidHessian (u (φ m)) x i j)
        (fun x ↦ euclidHessian uLim x i j) atTop (closedBall 0 R) := fun R i j ↦ by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hL2_unif R)) ε hε] with m hm x hx
    have hdiff : euclidHessian uLim x i j - euclidHessian (u (φ m)) x i j =
        (L2 x - fderiv ℝ (fderiv ℝ (u (φ m))) x) (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) := by
      rw [← fderiv_fderiv_single_eq_hessianMatrix
        (((contDiff_succ_iff_fderiv (n := 1)).mp huLim_cd).2.2.differentiable one_ne_zero x),
        ← fderiv_fderiv_single_eq_hessianMatrix
        (((contDiff_succ_iff_fderiv (n := 1)).mp (hu_cd (φ m))).2.2.differentiable one_ne_zero x),
        hL1_eq, hL2_eq]
      simp
    rw [Real.dist_eq, hdiff]
    calc |(L2 x - fderiv ℝ (fderiv ℝ (u (φ m))) x) (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)|
        ≤ ‖L2 x - fderiv ℝ (fderiv ℝ (u (φ m))) x‖ *
            ‖EuclideanSpace.single i (1 : ℝ)‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ := by
          rw [← Real.norm_eq_abs]
          exact ((L2 x - fderiv ℝ (fderiv ℝ (u (φ m))) x)
            (EuclideanSpace.single i 1)).le_opNorm _ |>.trans
            (mul_le_mul_of_nonneg_right ((L2 x - fderiv ℝ (fderiv ℝ (u (φ m))) x).le_opNorm _)
              (norm_nonneg _))
      _ = dist (L2 x) (fderiv ℝ (fderiv ℝ (u (φ m))) x) := by
          have he : ∀ k : Fin N, ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 :=
            (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1
          rw [he i, he j, mul_one, mul_one, dist_eq_norm]
      _ < ε := hm x hx
  -- Pointwise bounds pass to the limit.
  have huLim0 : ∀ x, |uLim x| ≤ M₀ := fun x ↦
    le_of_tendsto ((hu_unif ‖x‖).tendsto_at (mem_closedBall_zero_iff.mpr le_rfl)).abs
      (Eventually.of_forall fun m ↦ hu0 (φ m) x)
  have huLim1 : ∀ x (i : Fin N), |fderiv ℝ uLim x (EuclideanSpace.single i 1)| ≤ M₁ := fun x i ↦ by
    have ht : Filter.Tendsto (fun m ↦ |fderiv ℝ (u (φ m)) x (EuclideanSpace.single i 1)|) atTop
        (𝓝 |fderiv ℝ uLim x (EuclideanSpace.single i 1)|) := by
      rw [hL1_eq]
      exact (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).continuous.tendsto
        _).comp ((hL1_unif ‖x‖).tendsto_at (mem_closedBall_zero_iff.mpr le_rfl))).abs
    exact le_of_tendsto ht (Eventually.of_forall fun m ↦ hu1 (φ m) x i)
  have huLim2 : ∀ x (i j : Fin N), |euclidHessian uLim x i j| ≤ M₂ := fun x i j ↦
    le_of_tendsto ((hhess_unif ‖x‖ i j).tendsto_at (mem_closedBall_zero_iff.mpr le_rfl)).abs
      (Eventually.of_forall fun m ↦ hu2 (φ m) x i j)
  have huLimH : ∀ x y (i j : Fin N),
      |euclidHessian uLim x i j - euclidHessian uLim y i j| ≤ C_H * dist x y ^ (α : ℝ) :=
      fun x y i j ↦ by
    set R := max ‖x‖ ‖y‖
    have htx := (hhess_unif R i j).tendsto_at (mem_closedBall_zero_iff.mpr (le_max_left _ _))
    have hty := (hhess_unif R i j).tendsto_at (mem_closedBall_zero_iff.mpr (le_max_right _ _))
    exact le_of_tendsto (htx.sub hty).abs (Eventually.of_forall fun m ↦ huH (φ m) x y i j)
  refine ⟨φ, hφ_mono, uLim, huLim_cd, huLim0, huLim1, huLim2, huLimH, fun R ↦ ?_⟩
  refine ⟨hu_unif R, ?_, ?_, hhess_unif R⟩
  · simpa [hL1_eq] using hL1_unif R
  · simpa [hL1_eq, hL2_eq] using hL2_unif R

/-- **Higher-regularity bootstrap from coordinate partial derivatives**: if `u : ℝ^N → ℝ` is `C¹`
and every first partial derivative `x ↦ ∂_i u(x)` is `C^k`, then `u` is `C^{k+1}`. -/
theorem contDiff_succ_of_contDiff_partial {N k : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu1 : ContDiff ℝ 1 u)
    (hpart : ∀ i : Fin N, ContDiff ℝ k (fun x ↦ fderiv ℝ u x (EuclideanSpace.single i 1))) :
    ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) u := by
  have hcast : ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 := by push_cast; rfl
  rw [hcast, contDiff_succ_iff_fderiv]
  refine ⟨hu1.differentiable one_ne_zero, by simp, ?_⟩
  have hfd_eq : fderiv ℝ u = fun x ↦
      ∑ i : Fin N, (fderiv ℝ u x (EuclideanSpace.single i 1)) •
        innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) := by
    ext x v
    have hv : v = ∑ i : Fin N, v.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    have hlhs : fderiv ℝ u x v =
        ∑ i : Fin N, v.ofLp i * fderiv ℝ u x (EuclideanSpace.single i 1) := by
      conv_lhs => rw [hv]
      simp [map_sum, map_smul, smul_eq_mul]
    rw [hlhs, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
      EuclideanSpace.inner_single_left, map_one]
    ring
  rw [hfd_eq]
  exact ContDiff.sum fun i _ ↦ (hpart i).smul contDiff_const

end C2Compactness

end TauCeti.PDE
