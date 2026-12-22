/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import
  PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicContinuationProof.HolderNemytskii

import TauCeti.Analysis.PDE.Parabolic.Holder.Restriction

/-!
# Nemytskii Jet Operators and Cutoff Residual Estimates in Parabolic Hölder Spaces

Defines matrix-free 2-jet coordinates, directional Fréchet partial derivatives of second-order
nonlinearities `F(x, z, p, R)`, spatial slab restrictions, parabolic `C^{2, α}` perturbation
2-jets `nemWjet`, and the localized cutoff Nemytskii residual operator `nemNGlob` for arbitrary
Hölder exponent `α ∈ (0, 1]` on a space-time slab `ℝⁿ × [a, b]`, together with pointwise PDE
identities, reference-function residual bounds, slice-vanishing properties, and second-derivative
Hessian integrand bounds.

## Main declarations

* `PaperLib.Analysis.PDE.Parabolic.toJet4'`, `PaperLib.Analysis.PDE.Parabolic.ofJet4'`,
  `PaperLib.Analysis.PDE.Parabolic.nemPhi'`, `PaperLib.Analysis.PDE.Parabolic.nemDFZ`,
  `PaperLib.Analysis.PDE.Parabolic.nemDFP`, `PaperLib.Analysis.PDE.Parabolic.nemDFR`,
  `PaperLib.Analysis.PDE.Parabolic.nemD2FR`, `PaperLib.Analysis.PDE.Parabolic.nemJ0'`:
  matrix-free 2-jet coordinates and directional Fréchet partials.
* `PaperLib.Analysis.PDE.Parabolic.nemRestS`, `PaperLib.Analysis.PDE.Parabolic.nemWjet`,
  `PaperLib.Analysis.PDE.Parabolic.nemWjet_norm_le`,
  `PaperLib.Analysis.PDE.Parabolic.nemWjet_norm_le_uniform`:
  spatial slab restriction and small-time zero-initial bounds for the perturbation 2-jet.
* `PaperLib.Analysis.PDE.Parabolic.nemNGlob`,
  `PaperLib.Analysis.PDE.Parabolic.nemNGlob_pointwise_pde_eq`,
  `PaperLib.Analysis.PDE.Parabolic.nemNGlob_zero_norm_le`,
  `PaperLib.Analysis.PDE.Parabolic.nemNGlob_zero_init`,
  `PaperLib.Analysis.PDE.Parabolic.nemNGlob_hk_bound`:
  global cutoff Nemytskii residual operator and its pointwise, reference, trace, and
  Hessian-integrand estimates.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.Parabolic

open Filter Function Matrix Metric Set Topology TauCeti TauCeti.PDE
open TauCeti.ParabolicSpaceTime TauCeti.ParabolicC2HolderSpace
open scoped ContDiff Matrix.Norms.Elementwise NNReal ENNReal BoundedContinuousFunction

variable {n : ℕ}

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private abbrev Jet4 (n : ℕ) := Euc n × ℝ × Euc n × Mat n

private local instance : NormedAddCommGroup (Euc n →L[ℝ] ℝ) := inferInstance

private local instance : NormedSpace ℝ (Euc n →L[ℝ] ℝ) := inferInstance

private local instance : NormedAddCommGroup (Euc n →L[ℝ] Euc n →L[ℝ] ℝ) := inferInstance

private local instance : NormedSpace ℝ (Euc n →L[ℝ] Euc n →L[ℝ] ℝ) := inferInstance

private local instance : NormedAddCommGroup (Fin n → Fin n → ℝ) := Pi.normedAddCommGroup

private local instance : NormedSpace ℝ (Fin n → Fin n → ℝ) := Pi.normedSpace

/-- Map a 2-jet into the function-valued matrix representation `Jet4' n`. -/
@[expose] def toJet4'
    (q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ) :
    Jet4' n :=
  (q.1, q.2.1, q.2.2.1, fun i j ↦ q.2.2.2 i j)

/-- Map `Jet4' n` back into the `Matrix`-valued 2-jet space. -/
@[expose] def ofJet4' (q : Jet4' n) :
    EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ :=
  (q.1, q.2.1, q.2.2.1, Matrix.of q.2.2.2)

/-- Coordinate expansion of `toJet4' q`. -/
lemma toJet4'_def
    (q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ) :
    toJet4' q = (q.1, q.2.1, q.2.2.1, fun i j ↦ q.2.2.2 i j) := rfl

/-- Coordinate expansion of `ofJet4' q`. -/
lemma ofJet4'_def (q : Jet4' n) :
    ofJet4' q = (q.1, q.2.1, q.2.2.1, Matrix.of q.2.2.2) := rfl

/-- Left-inverse identity `toJet4' (ofJet4' q) = q`. -/
@[simp] lemma toJet4'_ofJet4' (q : Jet4' n) : toJet4' (ofJet4' q) = q :=
  Prod.ext rfl (Prod.ext rfl (Prod.ext rfl rfl))

/-- Global `C^∞` smoothness of `ofJet4'`. -/
@[fun_prop] lemma contDiff_ofJet4' (n : ℕ) : ContDiff ℝ ∞ (ofJet4' (n := n)) :=
  let ofMat : (Fin n → Fin n → ℝ) →L[ℝ] Mat n := LinearMap.toContinuousLinearMap
    { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd |>.prodMk
    ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).prodMk
      (ofMat.contDiff.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))))

/-- Global `C^∞` smoothness of `toJet4'`. -/
@[fun_prop] lemma contDiff_toJet4' (n : ℕ) : ContDiff ℝ ∞ (toJet4' (n := n)) :=
  let entry : Fin n → Fin n → Mat n →L[ℝ] ℝ := fun i j ↦ LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd |>.prodMk
    ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).prodMk
      (contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦
        (entry i j).contDiff.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))))

/-- Nonlinearity `F` expressed on the function-valued 2-jet space `Jet4' n`. -/
@[expose] def nemPhi'
    (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ)
    (q : Jet4' n) : ℝ :=
  F q.1 q.2.1 q.2.2.1 (Matrix.of q.2.2.2)

/-- Partial derivative of `nemPhi' F` with respect to the scalar value `z`. -/
@[expose] def nemDFZ
    (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ)
    (q : Jet4' n) : ℝ :=
  fderiv ℝ (nemPhi' F) q (0, 1, 0, 0)

/-- Partial derivative of `nemPhi' F` with respect to the gradient `p`. -/
@[expose] def nemDFP
    (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ)
    (q : Jet4' n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (fderiv ℝ (nemPhi' F) q).comp (injP' n)

/-- Partial derivative of `nemPhi' F` with respect to the Hessian `R`. -/
@[expose] def nemDFR
    (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ)
    (q : Jet4' n) : (Fin n → Fin n → ℝ) →L[ℝ] ℝ :=
  (fderiv ℝ (nemPhi' F) q).comp (injR' n)

/-- Second derivative of `nemPhi' F` pairing a jet increment with a Hessian increment. -/
@[expose] def nemD2FR
    (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ)
    (q : Jet4' n) : Jet4' n →L[ℝ] ((Fin n → Fin n → ℝ) →L[ℝ] ℝ) :=
  fderiv ℝ (nemDFR F) q

/-- Initial 2-jet of `u₀` expressed in `Jet4' n`. -/
@[expose] def nemJ0' (u₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Jet4' n :=
  toJet4' (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x)

/-- Coordinate expansion of the 2-jet `nemJ0' u₀ x`. -/
lemma nemJ0'_def (u₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    nemJ0' u₀ x = toJet4' (x, u₀ x, gradient u₀ x, hessianMatrix u₀ x) :=
  Prod.ext rfl (Prod.ext rfl (Prod.ext rfl rfl))

/-- Unfolding of the scalar partial derivative `nemDFZ`. -/
lemma nemDFZ_def
    (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ)
    (q : Jet4' n) :
    nemDFZ F q = fderiv ℝ (nemPhi' F) q (0, 1, 0, 0) := rfl

/-- Unfolding of the gradient partial derivative `nemDFP`. -/
lemma nemDFP_def
    (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ)
    (q : Jet4' n) (p : EuclideanSpace ℝ (Fin n)) :
    nemDFP F q p = fderiv ℝ (nemPhi' F) q (injP' n p) := rfl

/-- Unfolding of the Hessian partial derivative `nemDFR`. -/
lemma nemDFR_def
    (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ)
    (q : Jet4' n) (R : Fin n → Fin n → ℝ) :
    nemDFR F q R = fderiv ℝ (nemPhi' F) q (injR' n R) := rfl

/-- Unfolding of the second Hessian derivative `nemD2FR`. -/
lemma nemD2FR_def
    (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ)
    (q : Jet4' n) :
    nemD2FR F q = fderiv ℝ (nemDFR F) q := rfl

/-- Decomposes `fderiv ℝ (nemPhi' F) q (0, z, p, R)` into scalar, gradient, and Hessian
partials. -/
lemma nemDF_split_fderiv
    (F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ)
    (q : Jet4' n) (z : ℝ) (p : EuclideanSpace ℝ (Fin n)) (R : Fin n → Fin n → ℝ) :
    fderiv ℝ (nemPhi' F) q (0, z, p, R) =
      nemDFZ F q * z + nemDFP F q p + nemDFR F q R := by
  have hvec : (0, z, p, R) =
      z • ((0 : Euc n), (1 : ℝ), (0 : Euc n), (0 : Fin n → Fin n → ℝ)) +
        injP' n p + injR' n R := by
    rw [injP'_apply, injR'_apply]
    refine Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by simp) (by simp)))
  rw [hvec, map_add, map_add, map_smul, smul_eq_mul, mul_comm z]
  rfl

/-- Restriction of an `α`-Hölder map on the slab `E × [a, b]` to `{p | p.space ∈ K₁}`. -/
def nemRestS {α : ℝ≥0} {E : Type*} [MetricSpace E] {K₁ : Set E} {a b : ℝ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    HolderSpace α (slab (E := E) a b) Y →L[ℝ]
    HolderSpace α {p : slab (E := E) a b | p.val.space ∈ K₁} Y :=
  HolderSpace.compLipschitzL Subtype.val
    (LipschitzWith.subtypeVal {p : slab (E := E) a b | p.val.space ∈ K₁})

/-- Pointwise evaluation of the slab restriction `nemRestS`. -/
lemma nemRestS_apply {α : ℝ≥0} {E : Type*} [MetricSpace E] {K₁ : Set E} {a b : ℝ}
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : HolderSpace α (slab (E := E) a b) Y)
    (p : {p : slab (E := E) a b | p.val.space ∈ K₁}) :
    nemRestS (K₁ := K₁) f p = f p.val :=
  HolderSpace.compLipschitzL_apply _ f p

/-- Contraction bound `‖nemRestS f‖ ≤ ‖f‖`. -/
lemma nemRestS_norm_le {α : ℝ≥0} {E : Type*} [MetricSpace E] {K₁ : Set E} {a b : ℝ}
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : HolderSpace α (slab (E := E) a b) Y) :
    ‖nemRestS (K₁ := K₁) f‖ ≤ ‖f‖ := by
  simpa using (nemRestS (α := α) (E := E) (K₁ := K₁) (a := a) (b := b) (Y := Y)).le_of_opNorm_le
    (HolderSpace.norm_compLipschitzL_le_one _) f

/-- Spatial 2-jet of a `ParabolicC2HolderSpace α` function restricted to `K₁`. -/
def nemWjet {α : ℝ≥0} (hα : α ≤ 1) {K₁ : Set (EuclideanSpace ℝ (Fin n))} {a b : ℝ}
    {hab : a < b}
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab) :
    HolderSpace α {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁}
      (Jet4' n) :=
  HolderSpace.compLeftL (injZ' n) (nemRestS (valueHolderL hα w)) +
  HolderSpace.compLeftL (injP' n) (HolderSpace.compLeftL (dualSymmCLM n)
    (nemRestS (spatialFDerivHolderL hα w))) +
  HolderSpace.compLeftL (injR' n)
    (HolderSpace.compLeftL (hessOfCLM' n) (nemRestS (spatialSecondFDerivL w)))

/-- Pointwise evaluation of the restricted 2-jet `nemWjet hα w`. -/
lemma nemWjet_apply {α : ℝ≥0} {hα : α ≤ 1} {K₁ : Set (EuclideanSpace ℝ (Fin n))}
    {a b : ℝ} {hab : a < b}
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (p : {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁}) :
    nemWjet hα (K₁ := K₁) w p =
      (0, w p.val, dualSymmCLM n (spatialFDerivL w p.val),
        hessOfCLM' n (spatialSecondFDerivL w p.val)) := by
  dsimp only [nemWjet]
  rw [HolderSpace.add_apply, HolderSpace.add_apply, HolderSpace.compLeftL_apply,
    HolderSpace.compLeftL_apply, HolderSpace.compLeftL_apply, HolderSpace.compLeftL_apply,
    HolderSpace.compLeftL_apply]
  simp only [nemRestS, HolderSpace.compLipschitzL_apply, valueHolderL_apply,
    spatialFDerivHolderL_apply, injZ'_apply, injP'_apply, injR'_apply, Prod.mk_add_mk, add_zero,
    zero_add]

/-- Additivity of `nemWjet`. -/
lemma nemWjet_add {α : ℝ≥0} {hα : α ≤ 1} {K₁ : Set (EuclideanSpace ℝ (Fin n))}
    {a b : ℝ} {hab : a < b}
    (w₁ w₂ : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab) :
    nemWjet hα (K₁ := K₁) (w₁ + w₂) = nemWjet hα w₁ + nemWjet hα w₂ := by
  simp only [nemWjet, map_add]; abel

/-- Scalar homogeneity of `nemWjet`. -/
lemma nemWjet_smul {α : ℝ≥0} {hα : α ≤ 1} {K₁ : Set (EuclideanSpace ℝ (Fin n))}
    {a b : ℝ} {hab : a < b}
    (c : ℝ) (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab) :
    nemWjet hα (K₁ := K₁) (c • w) = c • nemWjet hα w := by
  simp only [nemWjet, map_smul, smul_add]

/-- Subtractivity of `nemWjet`. -/
lemma nemWjet_sub {α : ℝ≥0} {hα : α ≤ 1} {K₁ : Set (EuclideanSpace ℝ (Fin n))}
    {a b : ℝ} {hab : a < b}
    (w₁ w₂ : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab) :
    nemWjet hα (K₁ := K₁) (w₁ - w₂) = nemWjet hα w₁ - nemWjet hα w₂ := by
  simp only [nemWjet, map_sub]; abel

/-- Vanishing of `spatialFDerivL w (slabMk x t)` when `w (·, t) = 0`. -/
lemma spatialFDerivL_zero_of_slice_zero {α : ℝ≥0}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} {hab : a < b}
    (w : ParabolicC2HolderSpace α E F hab)
    (t : Icc a b) (hw0 : ∀ x, w (slabMk x t) = 0) (x : E) :
    spatialFDerivL w (slabMk x t) = 0 := by
  have hfd := w.hasSpatialFDerivAt t x
  rw [show (fun y ↦ w (slabMk y t)) = fun _ ↦ (0 : F) from funext hw0] at hfd
  exact hfd.unique (hasFDerivAt_const (0 : F) x)

/-- Vanishing of `spatialSecondFDerivL w (slabMk x t)` when `w (·, t) = 0`. -/
lemma spatialSecondFDerivL_zero_of_slice_zero {α : ℝ≥0}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} {hab : a < b}
    (w : ParabolicC2HolderSpace α E F hab)
    (t : Icc a b) (hw0 : ∀ x, w (slabMk x t) = 0) (x : E) :
    spatialSecondFDerivL w (slabMk x t) = 0 := by
  have hfd := w.hasSpatialSecondFDerivAt t x
  rw [show (fun y ↦ spatialFDerivL w (slabMk y t)) = fun _ ↦ 0 from
    funext (spatialFDerivL_zero_of_slice_zero w t hw0)] at hfd
  exact hfd.unique (hasFDerivAt_const (0 : E →L[ℝ] F) x)

/-- Vanishing of `nemWjet hα w` on a slice `t` where `w (·, t) = 0`. -/
lemma nemWjet_zero_of_slice_zero {α : ℝ≥0} {hα : α ≤ 1}
    {K₁ : Set (EuclideanSpace ℝ (Fin n))} {a b : ℝ} {hab : a < b}
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (t : Icc a b) (hw0 : ∀ x, w (slabMk x t) = 0)
    (p : {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁})
    (hp_t : p.val.val.time = t.val) :
    nemWjet hα (K₁ := K₁) w p = 0 := by
  have hp_eq : p.val = slabMk p.val.val.space t :=
    Subtype.ext (ParabolicSpaceTime.ext (space_slabMk p.val.val.space t).symm
      (hp_t.trans (time_slabMk p.val.val.space t).symm))
  rw [nemWjet_apply, hp_eq, hw0, spatialFDerivL_zero_of_slice_zero w t hw0,
    spatialSecondFDerivL_zero_of_slice_zero w t hw0, map_zero, map_zero]; rfl

/-- Small-time `HolderSpace α` bound `‖nemWjet hα w‖ ≤ (24 * τ ^ ((1 - α) / 2) + 1) * ‖w‖`
for zero-initial `w`. -/
lemma nemWjet_norm_le {α : ℝ≥0} {hα : α ≤ 1} {K₁ : Set (EuclideanSpace ℝ (Fin n))}
    {τ : ℝ} {hτ : 0 < τ} (hτ1 : τ ≤ 1)
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hw0 : ∀ x, w (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) :
    ‖nemWjet hα (K₁ := K₁) w‖ ≤ (24 * τ ^ ((1 - (α : ℝ)) / 2) + 1) * ‖w‖ := by
  have h01 := (norm_valueHolderL_add_spatialFDerivHolderL_le_rpow_of_zero_init
    hα hτ hτ1 w hw0).2
  have hz : ‖HolderSpace.compLeftL (injZ' n)
      (nemRestS (K₁ := K₁) (valueHolderL hα w))‖ ≤ ‖valueHolderL hα w‖ :=
    ((HolderSpace.compLeftL _).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      ((HolderSpace.norm_compLeftL_le _).trans (norm_injZ'_le n))).trans (nemRestS_norm_le _))
  have hp : ‖HolderSpace.compLeftL (injP' n) (HolderSpace.compLeftL (dualSymmCLM n)
      (nemRestS (K₁ := K₁) (spatialFDerivHolderL hα w)))‖ ≤
      ‖spatialFDerivHolderL hα w‖ :=
    ((HolderSpace.compLeftL _).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      ((HolderSpace.norm_compLeftL_le _).trans (norm_injP'_le n))).trans
      (((HolderSpace.compLeftL _).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _)
        ((HolderSpace.norm_compLeftL_le _).trans (norm_dualSymmCLM_le n))).trans
        (nemRestS_norm_le _))))
  have hr : ‖HolderSpace.compLeftL (injR' n) (HolderSpace.compLeftL (hessOfCLM' n)
      (nemRestS (K₁ := K₁) (spatialSecondFDerivL w)))‖ ≤ ‖w‖ :=
    ((HolderSpace.compLeftL _).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      ((HolderSpace.norm_compLeftL_le _).trans (norm_injR'_le n))).trans
      (((HolderSpace.compLeftL _).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _)
        ((HolderSpace.norm_compLeftL_le _).trans (norm_hessOfCLM'_le n))).trans
        ((nemRestS_norm_le _).trans (norm_spatialSecondFDerivL_le w)))))
  exact (((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add hz hp) hr)).trans ((add_le_add h01 le_rfl).trans_eq (by ring))

/-- Uniform `HolderSpace α` bound `‖nemWjet hα w‖ ≤ 25 * ‖w‖` for zero-initial `w` when
`0 < τ ≤ 1`. -/
lemma nemWjet_norm_le_uniform {α : ℝ≥0} {hα : α ≤ 1}
    {K₁ : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ} {hτ : 0 < τ} (hτ1 : τ ≤ 1)
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hw0 : ∀ x, w (slabMk x ⟨0, left_mem_Icc.mpr hτ.le⟩) = 0) :
    ‖nemWjet hα (K₁ := K₁) w‖ ≤ 25 * ‖w‖ := by
  have hexp : 0 ≤ (1 - (α : ℝ)) / 2 := by
    have hαr : (α : ℝ) ≤ 1 := by exact_mod_cast hα
    linarith only [hαr]
  have hrpow : τ ^ ((1 - (α : ℝ)) / 2) ≤ 1 := Real.rpow_le_one hτ.le hτ1 hexp
  have hw := nemWjet_norm_le (hα := hα) (K₁ := K₁) hτ1 w hw0
  have hnw : 0 ≤ ‖w‖ := norm_nonneg w
  nlinarith only [hw, hrpow, hnw]

/-- Vanishing of the bilinear Hessian pairing when `spatialSecondFDerivL w p.val = 0`. -/
lemma nem_compHolder₂_hess_zero {α : ℝ≥0} {K₁ : Set (EuclideanSpace ℝ (Fin n))}
    {a b : ℝ} {hab : a < b}
    (dfR : HolderSpace α {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁}
      ((Fin n → Fin n → ℝ) →L[ℝ] ℝ))
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (p : {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁})
    (hw : spatialSecondFDerivL w p.val = 0) :
    ((ContinuousLinearMap.id ℝ ((Fin n → Fin n → ℝ) →L[ℝ] ℝ)).compHolder₂ dfR
      (HolderSpace.compLeftL (hessOfCLM' n)
        (nemRestS (K₁ := K₁) (a := a) (b := b)
          (Y := EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
          (spatialSecondFDerivL w)))) p = 0 := by
  rw [ContinuousLinearMap.compHolder₂_apply, ContinuousLinearMap.id_apply,
    HolderSpace.compLeftL_apply, nemRestS, HolderSpace.compLipschitzL_apply]
  change dfR p (hessOfCLM' n (spatialSecondFDerivL w p.val)) = 0
  rw [hw, map_zero, map_zero]

private lemma grad_hess_add_w_eq' {α : ℝ≥0} {P : Euc n → ℝ} {a b : ℝ} {hab : a < b}
    (w : ParabolicC2HolderSpace α (Euc n) ℝ hab)
    (t : Icc a b) (x : Euc n) (hP : ContDiffAt ℝ 2 P x) :
    gradient (fun y ↦ P y + w (slabMk y t)) x =
      gradient P x + dualSymmCLM n (spatialFDerivL w (slabMk x t)) ∧
    hessianMatrix (fun y ↦ P y + w (slabMk y t)) x =
      hessianMatrix P x + Matrix.of (hessOfCLM' n (spatialSecondFDerivL w (slabMk x t))) := by
  have hw_cd : ContDiffAt ℝ 2 (fun y ↦ w (slabMk y t)) x := by
    refine (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr
      ⟨fun y ↦ spatialFDerivL w (slabMk y t),
        ⟨univ, univ_mem, fun y _ ↦ w.hasSpatialFDerivAt t y⟩, ?_⟩
    refine (contDiffAt_succ_iff_hasFDerivAt (n := 0)).mpr
      ⟨fun y ↦ spatialSecondFDerivL w (slabMk y t),
        ⟨univ, univ_mem, fun y _ ↦ w.hasSpatialSecondFDerivAt t y⟩, ?_⟩
    have hcont : Continuous (fun y : Euc n ↦ spatialSecondFDerivL w (slabMk y t)) := by
      simp_rw [← spatialSlice_apply t]
      exact (spatialSecondFDerivL w).continuous.comp (spatialSlice t).continuous
    exact contDiffAt_zero.mpr ⟨univ, univ_mem, hcont.continuousOn⟩
  refine ⟨?_, ?_⟩
  · have h2 : dualSymmCLM n (spatialFDerivL w (slabMk x t)) =
        gradient (fun y ↦ w (slabMk y t)) x := by
      rw [dualSymmCLM_apply]; apply (InnerProductSpace.toDual ℝ (Euc n)).injective
      simp [toDual_gradient, w.fderiv_eq t x]
    rw [h2]; apply (InnerProductSpace.toDual ℝ (Euc n)).injective
    simp only [map_add, toDual_gradient]
    exact fderiv_add (hP.differentiableAt (by decide)) (hw_cd.differentiableAt (by decide))
  · have h2 : Matrix.of (hessOfCLM' n (spatialSecondFDerivL w (slabMk x t))) =
        hessianMatrix (fun y ↦ w (slabMk y t)) x := by
      ext i j; simp [hessOfCLM'_apply, hessianMatrix_apply, w.fderiv_fderiv_eq t x]
    change hessianMatrix (P + fun y ↦ w (slabMk y t)) x = _
    rw [hessianMatrix_add hP hw_cd, h2]

private lemma mul_opNorm_le_one : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b ↦ by
      rw [one_mul, ContinuousLinearMap.mul_apply', Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_mul]

/-- Global cutoff Nemytskii residual operator around a reference 2-jet `J0_of + dJ_of` on a
parabolic slab `ℝⁿ × [a, b]`. -/
def nemNGlob {n : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    {K₁ : Set (EuclideanSpace ℝ (Fin n))}
    {K_tube : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {a b : ℝ} {hab : a < b}
    {Φ' : Jet4' n → ℝ} {L_Φ M_Φ : ℝ} (hLΦ : 0 ≤ L_Φ)
    (hΦ_bd : ∀ q ∈ toJet4' '' K_tube, ‖Φ' q‖ ≤ M_Φ)
    (hΦ_lip : ∀ q₁ ∈ toJet4' '' K_tube, ∀ q₂ ∈ toJet4' '' K_tube,
      ‖Φ' q₁ - Φ' q₂‖ ≤ L_Φ * ‖q₁ - q₂‖)
    {DF_R : Jet4' n → ((Fin n → Fin n → ℝ) →L[ℝ] ℝ)} {L_R M_R : ℝ} (hLR : 0 ≤ L_R)
    (hR_bd : ∀ q ∈ toJet4' '' K_tube, ‖DF_R q‖ ≤ M_R)
    (hR_lip : ∀ q₁ ∈ toJet4' '' K_tube, ∀ q₂ ∈ toJet4' '' K_tube,
      ‖DF_R q₁ - DF_R q₂‖ ≤ L_R * ‖q₁ - q₂‖)
    {r_jet : ℝ}
    (J0_of : HolderSpace α {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁}
      (Jet4' n))
    (hJ0_mem : ∀ p, J0_of p ∈ toJet4' '' K_tube)
    (dJ_of : HolderSpace α {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁}
      (Jet4' n))
    (θ_supp : supportedHolderSubmodule (Y := ℝ) α
      {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁})
    (hU_mem : ∀ w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab,
      ‖w‖ ≤ r_jet →
      ∀ p : {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁},
        ((J0_of + dJ_of + nemWjet hα1 w :
          HolderSpace α {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁}
            (Jet4' n)) p) ∈
        toJet4' '' K_tube)
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab) :
    HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ :=
  if hw : ‖w‖ ≤ r_jet then
    let U_s :
        HolderSpace α {p : slab (E := Euc n) a b | p.val.space ∈ K₁} (Jet4' n) :=
      J0_of + dJ_of + nemWjet hα1 w
    let F_U := holderComp hα hLΦ hΦ_bd hΦ_lip U_s (hU_mem w hw)
    let F_J0 := holderComp hα hLΦ hΦ_bd hΦ_lip J0_of hJ0_mem
    let DF_R_J0 := holderComp hα hLR hR_bd hR_lip J0_of hJ0_mem
    let w2_s := HolderSpace.compLeftL (hessOfCLM' n) (nemRestS (spatialSecondFDerivL w))
    let a_D2w := (ContinuousLinearMap.id ℝ ((Fin n → Fin n → ℝ) →L[ℝ] ℝ)).compHolder₂
      DF_R_J0 w2_s
    ((ContinuousLinearMap.mul ℝ ℝ).compHolder₂ExtendByZero θ_supp (F_U - a_D2w - F_J0) :
      HolderSpace α (slab (E := Euc n) a b) ℝ)
  else 0

/-- Unfolding of `nemNGlob` when `‖w‖ ≤ r_jet`. -/
lemma nemNGlob_of_norm_le {n : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    {K₁ : Set (EuclideanSpace ℝ (Fin n))}
    {K_tube : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {a b : ℝ} {hab : a < b}
    {Φ' : Jet4' n → ℝ} {L_Φ M_Φ : ℝ} (hLΦ : 0 ≤ L_Φ)
    (hΦ_bd : ∀ q ∈ toJet4' '' K_tube, ‖Φ' q‖ ≤ M_Φ)
    (hΦ_lip : ∀ q₁ ∈ toJet4' '' K_tube, ∀ q₂ ∈ toJet4' '' K_tube,
      ‖Φ' q₁ - Φ' q₂‖ ≤ L_Φ * ‖q₁ - q₂‖)
    {DF_R : Jet4' n → ((Fin n → Fin n → ℝ) →L[ℝ] ℝ)} {L_R M_R : ℝ} (hLR : 0 ≤ L_R)
    (hR_bd : ∀ q ∈ toJet4' '' K_tube, ‖DF_R q‖ ≤ M_R)
    (hR_lip : ∀ q₁ ∈ toJet4' '' K_tube, ∀ q₂ ∈ toJet4' '' K_tube,
      ‖DF_R q₁ - DF_R q₂‖ ≤ L_R * ‖q₁ - q₂‖)
    {r_jet : ℝ}
    (J0_of : HolderSpace α {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁}
      (Jet4' n))
    (hJ0_mem : ∀ p, J0_of p ∈ toJet4' '' K_tube)
    (dJ_of : HolderSpace α {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁}
      (Jet4' n))
    (θ_supp : supportedHolderSubmodule (Y := ℝ) α
      {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁})
    (hU_mem : ∀ w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab,
      ‖w‖ ≤ r_jet →
      ∀ p : {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁},
        ((J0_of + dJ_of + nemWjet hα1 w :
          HolderSpace α {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁}
            (Jet4' n)) p) ∈
        toJet4' '' K_tube)
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab) (hw : ‖w‖ ≤ r_jet) :
    nemNGlob hα hα1 hLΦ hΦ_bd hΦ_lip hLR hR_bd hR_lip J0_of hJ0_mem dJ_of θ_supp hU_mem w =
      ↑(((ContinuousLinearMap.mul ℝ ℝ).compHolder₂ExtendByZero θ_supp)
        (holderComp hα hLΦ hΦ_bd hΦ_lip (J0_of + dJ_of + nemWjet hα1 w) (hU_mem w hw) -
          (ContinuousLinearMap.id ℝ ((Fin n → Fin n → ℝ) →L[ℝ] ℝ)).compHolder₂
            (holderComp hα hLR hR_bd hR_lip J0_of hJ0_mem)
            (HolderSpace.compLeftL (hessOfCLM' n)
              (nemRestS (K₁ := K₁) (a := a) (b := b)
                (Y := EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
                (spatialSecondFDerivL w))) -
          holderComp hα hLΦ hΦ_bd hΦ_lip J0_of hJ0_mem)) := by
  dsimp only [nemNGlob]; rw [dite_eq_left hw]

/-- Pointwise nonlinear PDE residual formula for `nemNGlob` around a general reference function `P`
and initial profile `u₀`. -/
lemma nemNGlob_pointwise_pde_eq {n : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    {K₁ : Set (EuclideanSpace ℝ (Fin n))}
    {K_tube : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {a b : ℝ} {hab : a < b}
    {Ω'_jet : Set (Jet4' n)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {P : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hΦ'_sm : ContDiffOn ℝ ∞ (nemPhi' F) Ω'_jet)
    {L_Φ M_Φ L_R M_R r_jet : ℝ}
    (hLΦ : 0 ≤ L_Φ)
    (hΦ_bd : ∀ q ∈ toJet4' '' K_tube, ‖nemPhi' F q‖ ≤ M_Φ)
    (hΦ_lip : ∀ q₁ ∈ toJet4' '' K_tube, ∀ q₂ ∈ toJet4' '' K_tube,
      ‖nemPhi' F q₁ - nemPhi' F q₂‖ ≤ L_Φ * ‖q₁ - q₂‖)
    (hLR : 0 ≤ L_R)
    (hR_bd : ∀ q ∈ toJet4' '' K_tube, ‖nemDFR F q‖ ≤ M_R)
    (hR_lip : ∀ q₁ ∈ toJet4' '' K_tube, ∀ q₂ ∈ toJet4' '' K_tube,
      ‖nemDFR F q₁ - nemDFR F q₂‖ ≤ L_R * ‖q₁ - q₂‖)
    (J0_of : HolderSpace α {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁}
      (Jet4' n))
    (hJ0_eq : ∀ p, J0_of p = nemJ0' u₀ (ParabolicSpaceTime.space p.val.val))
    (hJ0_mem : ∀ p, J0_of p ∈ toJet4' '' K_tube)
    (dJ_of : HolderSpace α {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁}
      (Jet4' n))
    (hdJ_eq : ∀ p : {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁},
      dJ_of p =
        (0, P p.val.val.space p.val.val.time - u₀ p.val.val.space,
          gradient (fun y ↦ P y p.val.val.time) p.val.val.space - gradient u₀ p.val.val.space,
          fun i j ↦ hessianMatrix (fun y ↦ P y p.val.val.time) p.val.val.space i j -
            hessianMatrix u₀ p.val.val.space i j))
    (θ_supp : supportedHolderSubmodule (Y := ℝ) α
      {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁})
    (hU_mem : ∀ w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab,
      ‖w‖ ≤ r_jet →
      ∀ p : {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁},
        ((J0_of + dJ_of + nemWjet hα1 w :
          HolderSpace α {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁}
            (Jet4' n)) p) ∈
        toJet4' '' K_tube)
    (hΩ_open : IsOpen Ω'_jet)
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab) (hw : ‖w‖ ≤ r_jet)
    {x : EuclideanSpace ℝ (Fin n)} {t : Icc a b}
    (hx_K1 : x ∈ K₁)
    (hx_jet : nemJ0' u₀ x ∈ Ω'_jet)
    (hP_cd : ContDiffAt ℝ 2 (fun y ↦ P y t.val) x)
    (hθ : ((θ_supp : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ))
      (slabMk x t) = 1) :
    nemNGlob hα hα1 hLΦ hΦ_bd hΦ_lip hLR hR_bd hR_lip J0_of hJ0_mem dJ_of θ_supp hU_mem w
        (slabMk x t) =
      F x (P x t.val + w (slabMk x t))
        (gradient (fun y ↦ P y t.val + w (slabMk y t)) x)
        (hessianMatrix (fun y ↦ P y t.val + w (slabMk y t)) x) -
      (∑ i, ∑ j,
        matrixPartialDeriv (F x (u₀ x) (gradient u₀ x)) (hessianMatrix u₀ x) i j *
          spatialSecondFDerivL w (slabMk x t) (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)) -
      F x (u₀ x) (gradient u₀ x) (hessianMatrix u₀ x) := by
  have hp_mem : slabMk x t ∈ {p : slab (E := Euc n) a b | p.val.space ∈ K₁} := by
    change (slabMk x t).val.space ∈ K₁; rw [space_slabMk]; exact hx_K1
  let p_mem : {p : slab (E := Euc n) a b | p.val.space ∈ K₁} := ⟨slabMk x t, hp_mem⟩
  have hgh := grad_hess_add_w_eq' w t x hP_cd
  have hgrad_sum := hgh.1
  have hhess_sum := hgh.2
  have h1 : nemNGlob hα hα1 hLΦ hΦ_bd hΦ_lip hLR hR_bd hR_lip J0_of hJ0_mem dJ_of θ_supp
      hU_mem w (slabMk x t) =
      nemPhi' F (((J0_of + dJ_of + nemWjet hα1 w :
          HolderSpace α {p : slab (E := Euc n) a b | p.val.space ∈ K₁} (Jet4' n)) p_mem)) -
        nemDFR F (J0_of p_mem) (hessOfCLM' n (spatialSecondFDerivL w (slabMk x t))) -
        nemPhi' F (J0_of p_mem) := by
    dsimp only [nemNGlob]
    rw [dite_eq_left hw,
      ContinuousLinearMap.compHolder₂ExtendByZero_apply_of_mem (ContinuousLinearMap.mul ℝ ℝ)
        θ_supp _ hp_mem,
      ContinuousLinearMap.mul_apply']
    change _ * ((θ_supp : HolderSpace α (slab (E := Euc n) a b) ℝ) (slabMk x t)) = _
    rw [hθ, mul_one, HolderSpace.sub_apply, HolderSpace.sub_apply, holderComp_apply,
      holderComp_apply, ContinuousLinearMap.compHolder₂_apply, ContinuousLinearMap.id_apply,
      HolderSpace.compLeftL_apply, nemRestS, HolderSpace.compLipschitzL_apply, holderComp_apply]
  have hJ0_p : J0_of p_mem = nemJ0' u₀ x := by rw [hJ0_eq p_mem, space_slabMk]
  have hΦ'_diff : DifferentiableAt ℝ (nemPhi' F) (nemJ0' u₀ x) :=
    (hΦ'_sm.contDiffAt (hΩ_open.mem_nhds hx_jet)).differentiableAt (by simp)
  have ha_eq : nemDFR F (nemJ0' u₀ x) (hessOfCLM' n (spatialSecondFDerivL w (slabMk x t))) =
      ∑ i, ∑ j, matrixPartialDeriv (F x (u₀ x) (gradient u₀ x)) (hessianMatrix u₀ x) i j *
        spatialSecondFDerivL w (slabMk x t) (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) := by
    dsimp only [nemDFR, ContinuousLinearMap.comp_apply]
    rw [injR'_apply, ← matrixPartialDeriv_mul_eq_fderiv' hΦ'_diff]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hessOfCLM'_apply]
    have hfun : (fun R : Mat n ↦ nemPhi' F ((nemJ0' u₀ x).1, (nemJ0' u₀ x).2.1,
        (nemJ0' u₀ x).2.2.1, fun c d ↦ R c d)) = F x (u₀ x) (gradient u₀ x) := rfl
    have hmat0 : Matrix.of (nemJ0' u₀ x).2.2.2 = hessianMatrix u₀ x := rfl
    simp only [hfun, hmat0]
  have hU_eq : (J0_of + dJ_of + nemWjet hα1 w :
      HolderSpace α {p : slab (E := Euc n) a b | p.val.space ∈ K₁} (Jet4' n)) p_mem =
      (x, P x t.val + w (slabMk x t),
        gradient (fun y ↦ P y t.val + w (slabMk y t)) x,
        fun i j ↦ hessianMatrix (fun y ↦ P y t.val + w (slabMk y t)) x i j) := by
    rw [HolderSpace.add_apply, HolderSpace.add_apply, hJ0_eq p_mem, hdJ_eq p_mem,
      space_slabMk, time_slabMk]
    have hws : nemWjet hα1 w p_mem = (0, w (slabMk x t),
        dualSymmCLM n (spatialFDerivL w (slabMk x t)),
        hessOfCLM' n (spatialSecondFDerivL w (slabMk x t))) := nemWjet_apply w p_mem
    dsimp only [nemJ0', toJet4']
    rw [hws]
    simp only [Prod.mk_add_mk, add_zero, add_sub_cancel]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext hgrad_sum.symm ?_))
    funext i j; simp only [Pi.add_apply, add_sub_cancel]; rw [hhess_sum, Matrix.add_apply]
    rfl
  have hΦ_eq_F : nemPhi' F (x, P x t.val + w (slabMk x t),
      gradient (fun y ↦ P y t.val + w (slabMk y t)) x,
      fun i j ↦ hessianMatrix (fun y ↦ P y t.val + w (slabMk y t)) x i j) =
      F x (P x t.val + w (slabMk x t))
        (gradient (fun y ↦ P y t.val + w (slabMk y t)) x)
        (hessianMatrix (fun y ↦ P y t.val + w (slabMk y t)) x) := rfl
  have hΦ0_eq : nemPhi' F (nemJ0' u₀ x) =
      F x (u₀ x) (gradient u₀ x) (hessianMatrix u₀ x) := rfl
  rw [h1, hJ0_p, hU_eq, hΦ_eq_F, ha_eq, hΦ0_eq]

/-- Norm bound for `nemNGlob` evaluated at `0` in terms of the reference residual. -/
lemma nemNGlob_zero_norm_le {n : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    {K₁ : Set (EuclideanSpace ℝ (Fin n))}
    {K_tube : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {a b : ℝ} {hab : a < b}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {P : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {L_Φ M_Φ L_R M_R r_jet C_θ B_res : ℝ}
    (hLΦ : 0 ≤ L_Φ)
    (hΦ_bd : ∀ q ∈ toJet4' '' K_tube, ‖nemPhi' F q‖ ≤ M_Φ)
    (hΦ_lip : ∀ q₁ ∈ toJet4' '' K_tube, ∀ q₂ ∈ toJet4' '' K_tube,
      ‖nemPhi' F q₁ - nemPhi' F q₂‖ ≤ L_Φ * ‖q₁ - q₂‖)
    (hLR : 0 ≤ L_R)
    (hR_bd : ∀ q ∈ toJet4' '' K_tube, ‖nemDFR F q‖ ≤ M_R)
    (hR_lip : ∀ q₁ ∈ toJet4' '' K_tube, ∀ q₂ ∈ toJet4' '' K_tube,
      ‖nemDFR F q₁ - nemDFR F q₂‖ ≤ L_R * ‖q₁ - q₂‖)
    (J0_of : HolderSpace α {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁}
      (Jet4' n))
    (hJ0_eq : ∀ p, J0_of p = nemJ0' u₀ (ParabolicSpaceTime.space p.val.val))
    (hJ0_mem : ∀ p, J0_of p ∈ toJet4' '' K_tube)
    (dJ_of : HolderSpace α {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁}
      (Jet4' n))
    (hdJ_eq : ∀ p : {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁},
      dJ_of p =
        (0, P p.val.val.space p.val.val.time - u₀ p.val.val.space,
          gradient (fun y ↦ P y p.val.val.time) p.val.val.space - gradient u₀ p.val.val.space,
          fun i j ↦ hessianMatrix (fun y ↦ P y p.val.val.time) p.val.val.space i j -
            hessianMatrix u₀ p.val.val.space i j))
    (θ_supp : supportedHolderSubmodule (Y := ℝ) α
      {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁})
    (hθ_norm : ‖θ_supp‖ ≤ C_θ)
    (hU_mem : ∀ w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab,
      ‖w‖ ≤ r_jet →
      ∀ p : {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁},
        ((J0_of + dJ_of + nemWjet hα1 w :
          HolderSpace α {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁}
            (Jet4' n)) p) ∈
        toJet4' '' K_tube)
    (hr_jet : 0 < r_jet)
    (res : HolderSpace α {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁} ℝ)
    (hres_eq : ∀ p : {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁},
      res p = F p.val.val.space (u₀ p.val.val.space) (gradient u₀ p.val.val.space)
          (hessianMatrix u₀ p.val.val.space) -
        nlOp F P p.val.val.space p.val.val.time)
    (hres_norm : ‖res‖ ≤ B_res) :
    ‖nemNGlob hα hα1 hLΦ hΦ_bd hΦ_lip hLR hR_bd hR_lip J0_of hJ0_mem dJ_of θ_supp
        hU_mem 0‖ ≤
      C_θ * B_res := by
  have hBres_nn : 0 ≤ B_res := (norm_nonneg res).trans hres_norm
  let w0 : ParabolicC2HolderSpace α (Euc n) ℝ hab := 0
  have hw0_norm : ‖w0‖ ≤ r_jet := by rw [norm_zero]; exact hr_jet.le
  let U_z : HolderSpace α {p : slab (E := Euc n) a b | p.val.space ∈ K₁} (Jet4' n) :=
    J0_of + dJ_of + nemWjet hα1 (K₁ := K₁) w0
  let dfR_z : HolderSpace α {p : slab (E := Euc n) a b | p.val.space ∈ K₁}
      ((Fin n → Fin n → ℝ) →L[ℝ] ℝ) :=
    holderComp hα hLR hR_bd hR_lip J0_of hJ0_mem
  let w2_z : HolderSpace α {p : slab (E := Euc n) a b | p.val.space ∈ K₁}
      (Fin n → Fin n → ℝ) :=
    HolderSpace.compLeftL (hessOfCLM' n)
      (nemRestS (K₁ := K₁) (a := a) (b := b) (Y := Euc n →L[ℝ] Euc n →L[ℝ] ℝ)
        (spatialSecondFDerivL w0))
  let R0_s : HolderSpace α {p : slab (E := Euc n) a b | p.val.space ∈ K₁} ℝ :=
    holderComp hα hLΦ hΦ_bd hΦ_lip U_z (hU_mem w0 hw0_norm) -
    (ContinuousLinearMap.id ℝ ((Fin n → Fin n → ℝ) →L[ℝ] ℝ)).compHolder₂ dfR_z w2_z -
    holderComp hα hLΦ hΦ_bd hΦ_lip J0_of hJ0_mem
  have hN0_eq : nemNGlob hα hα1 hLΦ hΦ_bd hΦ_lip hLR hR_bd hR_lip J0_of hJ0_mem dJ_of θ_supp
      hU_mem w0 =
      ↑(((ContinuousLinearMap.mul ℝ ℝ).compHolder₂ExtendByZero θ_supp) R0_s) := by
    dsimp only [nemNGlob]; rw [dite_eq_left hw0_norm]
  change ‖nemNGlob hα hα1 hLΦ hΦ_bd hΦ_lip hLR hR_bd hR_lip J0_of hJ0_mem dJ_of θ_supp
    hU_mem w0‖ ≤ C_θ * B_res
  rw [hN0_eq]
  have hR0_eq : R0_s = -res := HolderSpace.ext fun p ↦ by
    have ha0 : (ContinuousLinearMap.id ℝ ((Fin n → Fin n → ℝ) →L[ℝ] ℝ)).compHolder₂
        dfR_z w2_z p = 0 := by
      rw [ContinuousLinearMap.compHolder₂_apply, ContinuousLinearMap.id_apply,
        HolderSpace.compLeftL_apply, nemRestS, HolderSpace.compLipschitzL_apply,
        map_zero, HolderSpace.zero_apply, map_zero, map_zero]
    have hwj0 : nemWjet hα1 (K₁ := K₁) w0 p = 0 := by
      simp only [w0, nemWjet, nemRestS, map_zero, HolderSpace.zero_apply, add_zero]
    have hU0 :
        U_z p = toJet4' (parJet2 P (ParabolicSpaceTime.space p.val.val, p.val.val.time)) := by
      dsimp only [U_z]
      rw [HolderSpace.add_apply, HolderSpace.add_apply, hwj0, add_zero, hJ0_eq p, hdJ_eq p,
        parJet2_apply]
      dsimp only [nemJ0', toJet4']
      refine Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by simp) (by ext i j; simp)))
    change R0_s p = (-res) p
    dsimp only [R0_s]
    rw [HolderSpace.sub_apply, HolderSpace.sub_apply, HolderSpace.neg_apply,
      hres_eq p, holderComp_apply, hU0, ha0, sub_zero,
      holderComp_apply, hJ0_eq p, parJet2_apply, nlOp_apply]
    dsimp only [nemPhi', nemJ0', toJet4', ofJet4']
    rw [show Matrix.of (fun i j ↦ hessianMatrix (fun y ↦ P y p.val.val.time)
        p.val.val.space i j) =
        hessianMatrix (fun y ↦ P y p.val.val.time) p.val.val.space from rfl,
      show Matrix.of (fun i j ↦ hessianMatrix u₀ p.val.val.space i j) =
        hessianMatrix u₀ p.val.val.space from rfl]
    ring
  have hsub_bd : ‖((ContinuousLinearMap.mul ℝ ℝ).compHolder₂ExtendByZero θ_supp) R0_s‖ ≤
      C_θ * B_res :=
    calc ‖((ContinuousLinearMap.mul ℝ ℝ).compHolder₂ExtendByZero θ_supp) R0_s‖
        ≤ ‖(ContinuousLinearMap.mul ℝ ℝ).compHolder₂ExtendByZero θ_supp‖ * ‖R0_s‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖ContinuousLinearMap.mul ℝ ℝ‖ * ‖θ_supp‖) * B_res := by
          refine mul_le_mul (ContinuousLinearMap.norm_compHolder₂ExtendByZero_le _ _) ?_
            (norm_nonneg _) (by positivity)
          rw [hR0_eq, norm_neg]; exact hres_norm
      _ ≤ (1 * C_θ) * B_res :=
          mul_le_mul_of_nonneg_right (mul_le_mul mul_opNorm_le_one hθ_norm (norm_nonneg _)
            zero_le_one) hBres_nn
      _ = C_θ * B_res := by ring
  exact (Submodule.norm_coe _).le.trans hsub_bd

/-- Vanishing of `nemNGlob ... w` on a time slice `t₀` where `P (·, t₀) = u₀` and
`w (·, t₀) = 0`. -/
lemma nemNGlob_zero_init {n : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    {K₁ : Set (EuclideanSpace ℝ (Fin n))}
    {K_tube : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {a b : ℝ} {hab : a < b}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {P : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {L_Φ M_Φ L_R M_R r_jet : ℝ}
    (hLΦ : 0 ≤ L_Φ)
    (hΦ_bd : ∀ q ∈ toJet4' '' K_tube, ‖nemPhi' F q‖ ≤ M_Φ)
    (hΦ_lip : ∀ q₁ ∈ toJet4' '' K_tube, ∀ q₂ ∈ toJet4' '' K_tube,
      ‖nemPhi' F q₁ - nemPhi' F q₂‖ ≤ L_Φ * ‖q₁ - q₂‖)
    (hLR : 0 ≤ L_R)
    (hR_bd : ∀ q ∈ toJet4' '' K_tube, ‖nemDFR F q‖ ≤ M_R)
    (hR_lip : ∀ q₁ ∈ toJet4' '' K_tube, ∀ q₂ ∈ toJet4' '' K_tube,
      ‖nemDFR F q₁ - nemDFR F q₂‖ ≤ L_R * ‖q₁ - q₂‖)
    (J0_of : HolderSpace α {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁}
      (Jet4' n))
    (hJ0_eq : ∀ p, J0_of p = nemJ0' u₀ (ParabolicSpaceTime.space p.val.val))
    (hJ0_mem : ∀ p, J0_of p ∈ toJet4' '' K_tube)
    (dJ_of : HolderSpace α {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁}
      (Jet4' n))
    (hdJ_eq : ∀ p : {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁},
      dJ_of p =
        (0, P p.val.val.space p.val.val.time - u₀ p.val.val.space,
          gradient (fun y ↦ P y p.val.val.time) p.val.val.space - gradient u₀ p.val.val.space,
          fun i j ↦ hessianMatrix (fun y ↦ P y p.val.val.time) p.val.val.space i j -
            hessianMatrix u₀ p.val.val.space i j))
    (θ_supp : supportedHolderSubmodule (Y := ℝ) α
      {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁})
    (hU_mem : ∀ w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab,
      ‖w‖ ≤ r_jet →
      ∀ p : {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁},
        ((J0_of + dJ_of + nemWjet hα1 w :
          HolderSpace α {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁}
            (Jet4' n)) p) ∈
        toJet4' '' K_tube)
    (t₀ : Icc a b) (hP0 : ∀ y, P y t₀.val = u₀ y)
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (hw0 : ∀ x, w (slabMk x t₀) = 0) (x : EuclideanSpace ℝ (Fin n)) :
    nemNGlob hα hα1 hLΦ hΦ_bd hΦ_lip hLR hR_bd hR_lip J0_of hJ0_mem dJ_of θ_supp hU_mem w
      (slabMk x t₀) = 0 := by
  by_cases hw : ‖w‖ ≤ r_jet
  · by_cases hx : x ∈ K₁
    · let p0 : {p : slab (E := Euc n) a b | p.val.space ∈ K₁} :=
        ⟨slabMk x t₀, by change (slabMk x t₀).val.space ∈ K₁; rw [space_slabMk]; exact hx⟩
      dsimp only [nemNGlob]
      rw [dite_eq_left hw,
        ContinuousLinearMap.compHolder₂ExtendByZero_apply_of_mem _ _ _ p0.property,
        ContinuousLinearMap.mul_apply', HolderSpace.sub_apply, HolderSpace.sub_apply]
      have hwj : nemWjet hα1 w p0 = 0 :=
        nemWjet_zero_of_slice_zero w t₀ hw0 p0 (by simp only [p0, time_slabMk])
      have hdJ0 : dJ_of p0 = 0 := by
        rw [hdJ_eq p0]
        have hpt : p0.val.val.time = t₀.val := time_slabMk x t₀
        have hP_slice : (fun y ↦ P y t₀.val) = u₀ := funext hP0
        rw [hpt, hP_slice, hP0, sub_self, sub_self]
        exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun _ ↦ funext fun _ ↦ sub_self _)))
      let U_s0 :
          HolderSpace α {p : slab (E := Euc n) a b | p.val.space ∈ K₁} (Jet4' n) :=
        J0_of + dJ_of + nemWjet hα1 w
      have hU0 : U_s0 p0 = nemJ0' u₀ x := by
        dsimp only [U_s0]
        rw [HolderSpace.add_apply, HolderSpace.add_apply, hdJ0, hwj, add_zero, add_zero,
          hJ0_eq p0, space_slabMk]
      have hF0 : holderComp hα hLΦ hΦ_bd hΦ_lip U_s0 (hU_mem w hw) p0 =
          nemPhi' F (nemJ0' u₀ x) := by rw [holderComp_apply, hU0]
      have hdt0 : holderComp hα hLΦ hΦ_bd hΦ_lip J0_of hJ0_mem p0 =
          nemPhi' F (nemJ0' u₀ x) := by rw [holderComp_apply, hJ0_eq p0, space_slabMk]
      have h2_p0 : spatialSecondFDerivL w p0.val = 0 :=
        spatialSecondFDerivL_zero_of_slice_zero w t₀ hw0 x
      have ha0 := nem_compHolder₂_hess_zero
        (holderComp hα hLR hR_bd hR_lip J0_of hJ0_mem) w p0 h2_p0
      rw [hF0, ha0, hdt0, sub_zero, sub_self, zero_mul]
    · dsimp only [nemNGlob]; rw [dite_eq_left hw]
      exact ContinuousLinearMap.compHolder₂ExtendByZero_apply_of_notMem _ _ _
        (by change ¬ (slabMk x t₀).val.space ∈ K₁; rw [space_slabMk]; exact hx)
  · have hN0 : nemNGlob hα hα1 hLΦ hΦ_bd hΦ_lip hLR hR_bd hR_lip J0_of hJ0_mem dJ_of θ_supp
        hU_mem w = 0 := by dsimp only [nemNGlob]; exact dite_eq_right hw
    rw [hN0, HolderSpace.zero_apply]

/-- Second-derivative Hessian integrand norm bound for `nemNGlob` contraction. -/
lemma nemNGlob_hk_bound {n : ℕ} {α : ℝ≥0} (hα : 0 < α)
    {K₁ : Set (EuclideanSpace ℝ (Fin n))}
    {K_tube : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ×
      Matrix (Fin n) (Fin n) ℝ)}
    {a b : ℝ} {hab : a < b}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    {M_DR L_DR C_J0 C_U_max C_DFR B_dev : ℝ}
    (hMDR : 0 ≤ M_DR) (hLDR : 0 ≤ L_DR) (hCDFR_nn : 0 ≤ C_DFR) (hBdev_nn : 0 ≤ B_dev)
    (hDR_bd : ∀ q ∈ toJet4' '' K_tube, ‖nemD2FR F q‖ ≤ M_DR)
    (hDR_lip : ∀ q₁ ∈ toJet4' '' K_tube, ∀ q₂ ∈ toJet4' '' K_tube,
      ‖nemD2FR F q₁ - nemD2FR F q₂‖ ≤ L_DR * ‖q₁ - q₂‖)
    (J0_of U_seg Y_r :
      HolderSpace α {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁}
        (Jet4' n))
    (hYr_mem : ∀ p, Y_r p ∈ toJet4' '' K_tube) (hYr_norm : ‖Y_r‖ ≤ C_J0 + C_U_max)
    (hUseg_dev : ‖U_seg - J0_of‖ ≤ B_dev) (hCDFR : C_DFR = M_DR + L_DR * (C_J0 + C_U_max))
    (Δw : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab) :
    ∃ K_r : HolderSpace α {p : slab (E := EuclideanSpace ℝ (Fin n)) a b | p.val.space ∈ K₁} ℝ,
      (∀ p, K_r p = nemD2FR F (Y_r p) (U_seg p - J0_of p)
        (hessOfCLM' n (spatialSecondFDerivL Δw p.val))) ∧
      ‖K_r‖ ≤ C_DFR * B_dev * ‖Δw‖ := by
  let DR_hs := holderComp (H := nemD2FR F) hα hLDR hDR_bd hDR_lip Y_r hYr_mem
  let id₁ := ContinuousLinearMap.id ℝ (Jet4' n →L[ℝ] ((Fin n → Fin n → ℝ) →L[ℝ] ℝ))
  let dDR := id₁.compHolder₂ DR_hs (U_seg - J0_of)
  let hess_Δw := HolderSpace.compLeftL (hessOfCLM' n)
    (nemRestS (K₁ := K₁) (a := a) (b := b) (Y := Euc n →L[ℝ] Euc n →L[ℝ] ℝ)
      (spatialSecondFDerivL Δw))
  have hDR_le : ‖DR_hs‖ ≤ C_DFR := by
    have h1 := norm_holderComp_le (H := nemD2FR F) hα hMDR hLDR hDR_bd hDR_lip Y_r hYr_mem
    rw [hCDFR]; exact h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hYr_norm hLDR))
  have hdDR_norm : ‖dDR‖ ≤ C_DFR * B_dev :=
    (ContinuousLinearMap.norm_id_compHolder₂_apply_le _ _).trans
      (mul_le_mul hDR_le hUseg_dev (norm_nonneg _) hCDFR_nn)
  have hhess_norm : ‖hess_Δw‖ ≤ ‖Δw‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      ((HolderSpace.norm_compLeftL_le _).trans (norm_hessOfCLM'_le n))).trans
      ((nemRestS_norm_le _).trans (norm_spatialSecondFDerivL_le Δw)))
  let id₂ := ContinuousLinearMap.id ℝ ((Fin n → Fin n → ℝ) →L[ℝ] ℝ)
  refine ⟨id₂.compHolder₂ dDR hess_Δw, fun p ↦ ?_,
    (ContinuousLinearMap.norm_id_compHolder₂_apply_le _ _).trans
      ((mul_le_mul hdDR_norm hhess_norm (norm_nonneg _)
        (mul_nonneg hCDFR_nn hBdev_nn)).trans_eq (by ring))⟩
  rw [ContinuousLinearMap.compHolder₂_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.compHolder₂_apply, ContinuousLinearMap.id_apply, HolderSpace.sub_apply,
    HolderSpace.compLeftL_apply, nemRestS_apply,
    show DR_hs p = nemD2FR F (Y_r p) from holderComp_apply _ _ _ _ _ _ p]

end PaperLib.Analysis.PDE.Parabolic

end
