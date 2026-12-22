/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.CartanLocalization
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Basic
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Esymm
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow.Trace

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.DifferentialForm.Integral
import TauCeti.Analysis.Calculus.DifferentialForm.Wedge
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Uncurry

/-!
# Euclidean Gaussian Model for Berline–Vergne Equivariant Localization

Local Euclidean model forms and the exact Gaussian cutoff integral used in the proof of the
Berline–Vergne equivariant localization theorem.

## Main declarations

- `TauCeti.modelOneForm`, `TauCeti.modelTwoForm`, `TauCeti.modelGamma`: local Euclidean model
  forms and their equivariant transgression primitives.
- `TauCeti.contDiff_modelOneForm`, `TauCeti.extDeriv_modelOneForm`,
  `TauCeti.modelTwoForm_apply_of_skew`, `TauCeti.contDiffOn_modelGamma`,
  `TauCeti.modelGamma_compContinuousLinearMap_smul`: regularity and scaling identities.
- `TauCeti.integral_extDeriv_cutoff_wedge_modelGamma`: exact Gaussian cutoff integral evaluation.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Module Set Topology
open Real (exp)
open ContinuousAlternatingMap (wedge ofSubsingleton ofSubsingletonLIE wedge_def
  curryLeftTopological_apply_apply ofSubsingleton_apply_apply)
open scoped ContDiff Matrix

namespace TauCeti

section ModelForms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma wedge_neg_left {k l : ℕ} (φ : E [⋀^Fin k]→L[ℝ] ℝ) (ψ : E [⋀^Fin l]→L[ℝ] ℝ) :
    wedge (-φ) ψ = -wedge φ ψ := by
  rw [← neg_one_smul ℝ φ, ContinuousAlternatingMap.wedge_smul_left, neg_one_smul ℝ (wedge φ ψ)]

private lemma extDeriv_const_eq_zero {n : ℕ} (c : E [⋀^Fin n]→L[ℝ] ℝ) (x : E) :
    extDeriv (fun _ ↦ c) x = 0 := by
  ext v; simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]

/-- Local linear model `1`-form `α₀(x)(v) = B (T x) v`. -/
def modelOneForm (B : E →L[ℝ] E →L[ℝ] ℝ) (T : E →L[ℝ] E) : E → E [⋀^Fin 1]→L[ℝ] ℝ :=
  fun x ↦ ofSubsingleton ℝ E ℝ (0 : Fin 1) (B (T x))

/-- Pointwise evaluation of `TauCeti.modelOneForm`. -/
@[simp] theorem modelOneForm_apply (B : E →L[ℝ] E →L[ℝ] ℝ) (T : E →L[ℝ] E) (x v : E) :
    modelOneForm B T x ![v] = B (T x) v := by
  simp [modelOneForm]

/-- Constant model `2`-form `ω₀ = d α₀ = extDeriv (modelOneForm B T) 0`. -/
def modelTwoForm (B : E →L[ℝ] E →L[ℝ] ℝ) (T : E →L[ℝ] E) : E [⋀^Fin 2]→L[ℝ] ℝ :=
  extDeriv (modelOneForm B T) 0

private abbrev toOneFormCLM : (E →L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ) :=
  (ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv

private lemma modelOneForm_eq_clm (B : E →L[ℝ] E →L[ℝ] ℝ) (T : E →L[ℝ] E) :
    modelOneForm B T = (toOneFormCLM (E := E)).comp (B.comp T) := by
  funext x; ext v; simp [modelOneForm, toOneFormCLM]

/-- `TauCeti.modelOneForm B T` is smooth (`C^∞`). -/
theorem contDiff_modelOneForm (B : E →L[ℝ] E →L[ℝ] ℝ) (T : E →L[ℝ] E) :
    ContDiff ℝ ∞ (modelOneForm B T) :=
  modelOneForm_eq_clm B T ▸ ((toOneFormCLM (E := E)).comp (B.comp T)).contDiff

/-- The exterior derivative of `TauCeti.modelOneForm B T` is `TauCeti.modelTwoForm B T`. -/
theorem extDeriv_modelOneForm (B : E →L[ℝ] E →L[ℝ] ℝ) (T : E →L[ℝ] E) (x : E) :
    extDeriv (modelOneForm B T) x = modelTwoForm B T := by
  simp only [modelTwoForm, extDeriv, modelOneForm_eq_clm, ContinuousLinearMap.fderiv]

/-- Pointwise evaluation of `TauCeti.modelTwoForm B T` for symmetric `B` and `B`-skew `T`. -/
theorem modelTwoForm_apply_of_skew (B : E →L[ℝ] E →L[ℝ] ℝ) (T : E →L[ℝ] E)
    (hBsymm : ∀ u v, B u v = B v u) (hTskew : ∀ u v, B (T u) v + B u (T v) = 0)
    (u v : E) : modelTwoForm B T ![u, v] = 2 * B (T u) v := by
  have h : modelTwoForm B T ![u, v] = B (T u) v - B (T v) u := by
    simp [modelTwoForm, extDeriv, modelOneForm_eq_clm, toOneFormCLM,
      ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two, Fin.removeNth_apply,
      sub_eq_add_neg, show (1 : Fin 2).succAbove 0 = 0 from rfl]
  linarith [hTskew u v, hBsymm (T v) u]

/-- Local Berline–Vergne `(2r + 1)`-form `-(B (T x) (T x))^{-(r + 1)} • ((d α₀)^r ∧ α₀(x))`. -/
def modelGamma (B : E →L[ℝ] E →L[ℝ] ℝ) (T : E →L[ℝ] E) (r : ℕ) :
    E → E [⋀^Fin (2 * r + 1)]→L[ℝ] ℝ :=
  fun x ↦ -((B (T x) (T x)) ^ (r + 1))⁻¹ •
    wedge ((modelTwoForm B T).wedgePow r) (modelOneForm B T x)

/-- `TauCeti.modelGamma B T r` is smooth on `{x | B (T x) (T x) ≠ 0}`. -/
theorem contDiffOn_modelGamma (B : E →L[ℝ] E →L[ℝ] ℝ) (T : E →L[ℝ] E) (r : ℕ) :
    ContDiffOn ℝ ∞ (modelGamma B T r) {x : E | B (T x) (T x) ≠ 0} :=
  ((((B.isBoundedBilinearMap.contDiff.comp (T.contDiff.prodMk T.contDiff)).contDiffOn.pow
      (r + 1)).inv fun _ hx ↦ pow_ne_zero _ hx).neg).smul
    (contDiff_const.wedge (contDiff_modelOneForm B T)).contDiffOn

private lemma compContinuousLinearMap_smul_id {k : ℕ} (A : E [⋀^Fin k]→L[ℝ] ℝ) (r : ℝ) :
    A.compContinuousLinearMap (r • ContinuousLinearMap.id ℝ E) = r ^ k • A := by
  ext u; simpa [comp_def, Finset.prod_const, Fintype.card_fin] using
    A.toMultilinearMap.map_smul_univ (fun _ : Fin k ↦ r) u

/-- Scale invariance of `TauCeti.modelGamma` under nonzero rescaling `r • id`. -/
theorem modelGamma_compContinuousLinearMap_smul (B : E →L[ℝ] E →L[ℝ] ℝ) (T : E →L[ℝ] E)
    (k : ℕ) {r : ℝ} (hr : r ≠ 0) (x : E) :
    (modelGamma B T k (r • x)).compContinuousLinearMap (r • ContinuousLinearMap.id ℝ E) =
      modelGamma B T k x := by
  rw [compContinuousLinearMap_smul_id]; ext v
  have h1 : modelOneForm B T (r • x) = r • modelOneForm B T x := by ext u; simp [modelOneForm]
  have hf : B (T (r • x)) (T (r • x)) = r ^ 2 * B (T x) (T x) := by simp [map_smul]; ring
  simp only [modelGamma, h1, hf, ContinuousAlternatingMap.wedge_smul_right,
    smul_apply, smul_eq_mul, mul_pow, ← pow_mul, mul_inv]
  have hrp : (r ^ (2 * (k + 1)))⁻¹ * (r ^ (2 * k + 1) * r) = 1 := by
    rw [← pow_succ, show 2 * (k + 1) = 2 * k + 2 by omega]
    exact inv_mul_cancel₀ (pow_ne_zero _ hr)
  linear_combination -(B (T x) (T x) ^ (k + 1))⁻¹ *
    wedge ((modelTwoForm B T).wedgePow k) (modelOneForm B T x) v * hrp

private abbrev d₀ (g : E → ℝ) (x : E) : E [⋀^Fin 1]→L[ℝ] ℝ :=
  extDeriv (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (g y)) x

private lemma d₀_eq_zero {g : E → ℝ} {x : E} {c : ℝ} (h : g =ᶠ[𝓝 x] fun _ ↦ c) : d₀ g x = 0 := by
  ext u; simp [d₀, extDeriv_constOfIsEmpty, h.fderiv_eq]

private lemma extDeriv_fun_smul_apply {l : ℕ} {g : E → ℝ} {ψ : E → E [⋀^Fin l]→L[ℝ] ℝ}
    {x : E} (hg : DifferentiableAt ℝ g x) (hψ : DifferentiableAt ℝ ψ x) (v : Fin (l + 1) → E) :
    extDeriv (fun y ↦ g y • ψ y) x v =
      wedge (d₀ g x) (ψ x) (v ∘ Fin.cast (show 0 + 1 + l = l + 1 by omega)) +
        g x * extDeriv ψ x v := by
  rw [show (fun y ↦ g y • ψ y) = g • ψ from rfl, extDeriv_function_smul hg hψ,
    add_apply, smul_apply, smul_eq_mul,
    ContinuousAlternatingMap.alternatizeUncurryFin_smulRight_apply,
    show ContinuousLinearMap.lsmul ℝ ℝ = ContinuousLinearMap.mul ℝ ℝ by ext; simp,
    add_comm, d₀, extDeriv_constOfIsEmpty, wedge_def]

end ModelForms

section GaussianEvaluation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def expTail (m' : ℕ) (t : ℝ) : ℝ :=
  exp (-t) * ∑ j ∈ Finset.range (m' + 1), t ^ j / (j.factorial : ℝ)

private lemma hasDerivAt_expTail :
    ∀ (m' : ℕ) (t : ℝ), HasDerivAt (expTail m') (-exp (-t) * t ^ m' / (m'.factorial : ℝ)) t
  | 0, t => by
    rw [show expTail 0 = fun s ↦ exp (-s) from funext fun _ ↦ by simp [expTail]]
    exact (hasDerivAt_neg t).exp.congr_deriv (by ring)
  | m' + 1, t => by
    rw [show expTail (m' + 1) =
        fun s ↦ expTail m' s + exp (-s) * (s ^ (m' + 1) / ((m' + 1).factorial : ℝ)) from
      funext fun _ ↦ by simp [expTail, Finset.sum_range_succ, mul_add]]
    refine ((hasDerivAt_expTail m' t).add
      ((hasDerivAt_neg t).exp.mul ((hasDerivAt_pow (m' + 1) t).div_const _))).congr_deriv ?_
    simp only [Nat.add_sub_cancel, Nat.factorial_succ]; push_cast
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m')]; ring

private lemma tendsto_expTail_atTop (m' : ℕ) : Tendsto (expTail m') atTop (𝓝 0) := by
  rw [show expTail m' = fun t ↦ ∑ j ∈ Finset.range (m' + 1),
      t ^ j * exp (-t) / (j.factorial : ℝ) from
    funext fun _ ↦ by rw [expTail, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring]
  simpa using tendsto_finsetSum (Finset.range (m' + 1)) fun j _ ↦
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).div_const (j.factorial : ℝ)

private lemma extDeriv_expTail_smul_modelGamma [FiniteDimensional ℝ E] {m' : ℕ}
    (hdim : finrank ℝ E = 2 * (m' + 1)) (B : E →L[ℝ] E →L[ℝ] ℝ) (T : E →L[ℝ] E)
    (hBsymm : ∀ u v, B u v = B v u) (hTskew : ∀ u v, B (T u) v + B u (T v) = 0)
    {x : E} (hx : B (T x) (T x) ≠ 0) :
    extDeriv (fun y ↦ expTail m' (B (T y) (T y)) • modelGamma B T m' y) x =
      (exp (-B (T x) (T x)) / ((m' + 1).factorial : ℝ)) •
        (modelTwoForm B T).wedgePow (m' + 1) := by
  let f : E → ℝ := fun y ↦ B (T y) (T y)
  let Ω := modelTwoForm B T; let α := modelOneForm B T
  let ψ := fun y ↦ wedge (Ω.wedgePow m') (α y)
  have hd : HasFDerivAt f _ x := HasFDerivAt.comp (g := fun p : E × E ↦ B p.1 p.2) x
    (B.isBoundedBilinearMap.hasFDerivAt (T x, T x)) (T.hasFDerivAt.prodMk T.hasFDerivAt)
  have hΩ : Ω.curryLeftTopological (T x) = -d₀ f x := by
    ext u
    rw [curryLeftTopological_apply_apply,
      show Matrix.vecCons (T x) u = ![T x, u 0] by ext i; fin_cases i <;> rfl,
      modelTwoForm_apply_of_skew B T hBsymm hTskew, neg_apply, d₀,
      extDeriv_constOfIsEmpty, ofSubsingleton_apply_apply, hd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      IsBoundedBilinearMap.deriv_apply]
    linarith [hBsymm (T (u 0)) (T x), hTskew (T x) (u 0)]
  have hdf (v : Fin (2 * m' + 2) → E) :
      wedge (d₀ f x) (ψ x) (v ∘ Fin.cast (by omega)) =
        (f x / (m' + 1 : ℝ)) * Ω.wedgePow (m' + 1) v := by
    let μ := ContinuousLinearMap.mul ℝ ℝ
    have hc := ContinuousAlternatingMap.curryLeftTopological_pairedWedge (k := 2 * m' + 1)
      (l := 0) μ μ.continuous₂ (Ω.wedgePow (m' + 1)) (α x) (T x) v
    rw [ContinuousAlternatingMap.eq_zero_of_finrank_lt
        (ContinuousAlternatingMap.pairedWedge μ μ.continuous₂ (Ω.wedgePow (m' + 1)) (α x))
        (by rw [Fintype.card_fin, hdim]; omega), curryLeftTopological_apply_apply,
      FunLike.coe_zero, Pi.zero_apply,
      ContinuousAlternatingMap.pairedWedge_apply_of_left_eq_smul_cast _ _
        (Nat.add_comm 1 (2 * m')) ((m' : ℝ) + 1) (fun w ↦ by
          rw [curryLeftTopological_apply_apply,
            ContinuousAlternatingMap.wedgePow_succ_apply_vecCons, smul_eq_mul]),
      Even.neg_one_pow ⟨m' + 1, by omega⟩, one_smul,
      ContinuousAlternatingMap.pairedWedge_apply_zero_right] at hc
    simp only [μ, ← wedge_def, hΩ, ContinuousAlternatingMap.wedge_assoc, wedge_neg_left,
      neg_apply, ContinuousLinearMap.mul_apply', smul_eq_mul, mul_neg]
      at hc
    rw [show ((α x).curryLeftTopological (T x)) 0 = f x by
        simp [α, modelOneForm, f, curryLeftTopological_apply_apply]] at hc
    change 0 = -((m' + 1 : ℝ) * wedge (d₀ f x) (ψ x) (v ∘ Fin.cast (by omega))) +
      Ω.wedgePow (m' + 1) v * f x at hc
    field_simp [show (m' + 1 : ℝ) ≠ 0 by positivity]; linarith
  have hψ : extDeriv ψ x = Ω.wedgePow (m' + 1) := by
    ext v
    have hL := extDeriv_pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
      (differentiableAt_const (Ω.wedgePow m'))
      ((contDiff_modelOneForm B T).differentiable (by simp) x) v
    rw [extDeriv_const_eq_zero,
      show (-1 : ℝ) ^ (2 * m') = 1 from Even.neg_one_pow ⟨m', by omega⟩] at hL
    simpa [ψ, α, Ω, wedge_def, ContinuousAlternatingMap.pairedWedge_zero_left,
      extDeriv_modelOneForm, ContinuousAlternatingMap.wedgePow_succ] using hL
  let g : ℝ → ℝ := fun t ↦ -(expTail m' t * (t ^ (m' + 1))⁻¹)
  have hg : HasDerivAt g _ (f x) := ((hasDerivAt_expTail m' (f x)).mul
    ((hasDerivAt_pow (m' + 1) (f x)).inv (pow_ne_zero _ hx))).neg
  have hd0g {c : ℝ} (h : HasDerivAt g c (f x)) : d₀ (g ∘ f) x = c • d₀ f x := by
    rw [d₀, extDeriv_constOfIsEmpty, (h.comp_hasFDerivAt x hd.differentiableAt.hasFDerivAt).fderiv]
    ext u; simp [d₀, extDeriv_constOfIsEmpty]
  ext v
  rw [show (fun y ↦ expTail m' (B (T y) (T y)) • modelGamma B T m' y) =
      fun y ↦ (g ∘ f) y • ψ y from
      funext fun y ↦ by simp [modelGamma, g, f, ψ, Ω, α, smul_smul],
    extDeriv_fun_smul_apply (hg.differentiableAt.comp x hd.differentiableAt)
      ((contDiff_const.wedge (contDiff_modelOneForm B T)).differentiable (by simp) x) v,
    hd0g hg, ContinuousAlternatingMap.wedge_smul_left, smul_apply,
    smul_eq_mul, hdf v, hψ, smul_apply, smul_eq_mul]
  simp only [comp_apply, Pi.inv_apply, g, Nat.add_sub_cancel, Nat.factorial_succ,
    pow_succ]; push_cast
  change _ = exp (-f x) / ((↑m' + 1) * ↑m'.factorial) * Ω.wedgePow (m' + 1) v
  field_simp [show f x ≠ 0 from hx, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m')]; ring

private lemma continuous_pfaffian : ∀ {m : ℕ} {A : ℝ → Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ}
    (hA : ∀ t, (A t).IsAlternating), (∀ i j, Continuous (fun t ↦ A t i j)) →
    Continuous (fun t ↦ (hA t).pfaffian)
  | 0, _, _, _ => by simp [continuous_const]
  | _ + 1, _, hA, hc => by
    simp_rw [(hA _).pfaffian_succ]
    exact continuous_finsetSum _ fun _ _ ↦ (continuous_const.mul (hc _ _)).mul
      (continuous_pfaffian (fun t ↦ (hA t).submatrix _) fun _ _ ↦ hc _ _)

private lemma wedgePow_apply_eq_factorial_mul_pfaffian (Ω : E [⋀^Fin 2]→L[ℝ] ℝ) :
    ∀ {m : ℕ} (v : Fin (2 * m) → E) (hA : (Matrix.of fun i j ↦ Ω ![v i, v j]).IsAlternating),
      Ω.wedgePow m v = (m.factorial : ℝ) * hA.pfaffian
  | 0, _, _ => by simp [ContinuousAlternatingMap.wedgePow_zero_apply]
  | m + 1, v, hA => by
    let w : Fin (2 * m + 1) → E := fun k ↦ v (Fin.cast (by omega) k.succ)
    let e := ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
    let a : E →L[ℝ] ℝ := e.symm (Ω.curryLeftTopological (v 0))
    have ha : ofSubsingleton ℝ E ℝ (0 : Fin 1) a = Ω.curryLeftTopological (v 0) :=
      e.apply_symm_apply _
    have hsm := ContinuousAlternatingMap.alternatizeUncurryFin_smulRight_apply a (Ω.wedgePow m) w
    rw [ha, show ContinuousLinearMap.lsmul ℝ ℝ = ContinuousLinearMap.mul ℝ ℝ by ext; simp] at hsm
    conv_lhs => rw [show v = Matrix.vecCons (v 0) w by ext i; cases i using Fin.cases <;> rfl]
    rw [ContinuousAlternatingMap.wedgePow_succ_apply_vecCons, ← hsm,
      ContinuousAlternatingMap.alternatizeUncurryFin_apply, hA.pfaffian_succ,
      Nat.factorial_succ, Nat.cast_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have haw : a (w k) = Ω ![v 0, v (Fin.cast (by omega) k.succ)] := by
      simpa [ofSubsingleton_apply_apply, curryLeftTopological_apply_apply,
        show Matrix.vecCons (v 0) ![w k] = ![v 0, v (Fin.cast (by omega) k.succ)] by
          ext i; fin_cases i <;> rfl] using congrArg (· ![w k]) ha
    rw [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
      zsmul_eq_mul, haw, wedgePow_apply_eq_factorial_mul_pfaffian Ω (k.removeNth w)
        (hA.submatrix _), Matrix.of_apply]
    push_cast; ac_rfl

private lemma modelTwoForm_wedgePow_apply_basis {m : ℕ}
    (b b₁ : Basis (Fin (2 * m)) ℝ E) (T : E →L[ℝ] E) (w : Fin m → ℝ)
    (hw : LinearMap.toMatrix b b (-T.toLinearMap) = rotationSkewMatrix w)
    (hnd : ∀ j : Fin m, w j ≠ 0) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hBsymm : ∀ u v, B u v = B v u) (hTskew : ∀ u v, B (T u) v + B u (T v) = 0)
    (hb₁_orth : ∀ i j, B (b₁ i) (b₁ j) = if i = j then 1 else 0)
    (hb₁_or : b₁.orientation = b.orientation) :
    (modelTwoForm B T).wedgePow m b₁ = 2 ^ m * (m.factorial : ℝ) * ∏ j : Fin m, w j := by
  set R := rotationSkewMatrix w
  have hR : R.IsAlternating := isAlternating_rotationSkewMatrix w
  let P := b.toMatrix b₁
  let M : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := Matrix.of fun i j ↦ B (b i) (b j)
  let N : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := Matrix.of fun i j ↦ B (T (b i)) (b j)
  have hcg (F : E →L[ℝ] E →L[ℝ] ℝ) :
      Pᵀ * Matrix.of (fun k l ↦ F (b k) (b l)) * P = Matrix.of (fun i j ↦ F (b₁ i) (b₁ j)) := by
    ext i j; conv_rhs => rw [Matrix.of_apply, ← b.sum_repr (b₁ i), ← b.sum_repr (b₁ j)]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, P, Basis.toMatrix_apply,
      map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, Finset.sum_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hNM : N = R * M := by
    ext i j
    have hT : T (b i) = ∑ k, R i k • b k := by
      conv_lhs => rw [← b.sum_repr (T (b i))]
      refine Finset.sum_congr rfl fun k _ ↦ congrArg (· • b k) ?_
      have hk := congrFun (congrFun hw k) i
      simp only [LinearMap.toMatrix_apply, LinearMap.neg_apply, map_neg, FunLike.coe_neg,
        Pi.neg_apply] at hk
      change -b.repr (T (b i)) k = R k i at hk; linarith [hR.apply_symm i k]
    simp [N, M, Matrix.mul_apply, hT, map_sum, map_smul, _root_.sum_apply]
  have hN : N.IsAlternating := Matrix.isAlternating_iff.mpr
    ⟨by ext i j; simp [N]; linarith [hTskew (b j) (b i), hBsymm (T (b i)) (b j)],
     fun i ↦ by simp [N]; linarith [hTskew (b i) (b i), hBsymm (T (b i)) (b i)]⟩
  have hPMP : Pᵀ * M * P = 1 := by
    rw [hcg B]; ext i j; simp [hb₁_orth, Matrix.one_apply]
  have hΩ : (modelTwoForm B T).wedgePow m b₁ =
      2 ^ m * (m.factorial : ℝ) * (P.det * hN.pfaffian) := by
    have hAe : Matrix.of (fun i j ↦ modelTwoForm B T ![b₁ i, b₁ j]) = (2 : ℝ) • (Pᵀ * N * P) := by
      rw [show Pᵀ * N * P = Matrix.of fun i j ↦ B (T (b₁ i)) (b₁ j) from hcg (B.comp T)]
      ext i j; simp [modelTwoForm_apply_of_skew B T hBsymm hTskew]
    have hA := hAe ▸ (hN.congr P).smul (2 : ℝ)
    rw [wedgePow_apply_eq_factorial_mul_pfaffian _ b₁ hA,
      Matrix.IsAlternating.pfaffian_eq_of_eq hA ((hN.congr P).smul (2 : ℝ)) rfl
        (fun i j ↦ congrFun (congrFun hAe i) j),
      (hN.congr P).pfaffian_smul (2 : ℝ), hN.pfaffian_congr P]; ring
  have hsq : (P.det * hN.pfaffian) ^ 2 = (∏ j : Fin m, w j) ^ 2 := by
    have h1 : P.det * M.det * P.det = 1 := by
      simpa [Matrix.det_mul, Matrix.det_transpose] using congrArg Matrix.det hPMP
    have h2 : hN.pfaffian ^ 2 = (∏ j : Fin m, w j) ^ 2 * M.det := by
      rw [hN.pfaffian_sq_eq_det, hNM, Matrix.det_mul, det_rotationSkewMatrix, Finset.prod_pow]
    linear_combination (∏ j : Fin m, w j) ^ 2 * h1 + P.det ^ 2 * h2
  have hP : 0 < P.det := by
    rw [← Basis.det_apply]; exact (b.orientation_eq_iff_det_pos b₁).mp hb₁_or.symm
  let Nt (t : ℝ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := (1 - t) • R + t • N
  have hNt (t : ℝ) : (Nt t).IsAlternating := (hR.smul (1 - t)).add (hN.smul t)
  have hfc : Continuous (fun t ↦ (hNt t).pfaffian) :=
    continuous_pfaffian hNt fun _ _ ↦ (by
      simp only [Nt, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; fun_prop)
  have hne (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (hNt t).pfaffian ≠ 0 := by
    let Mt : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := (1 - t) • 1 + t • M
    intro h0
    have hsqt := (hNt t).pfaffian_sq_eq_det
    rw [h0, zero_pow two_ne_zero, show Nt t = R * Mt by simp [Nt, Mt, hNM, Matrix.mul_add],
      Matrix.det_mul, det_rotationSkewMatrix] at hsqt
    have hMd : Mt.det = 0 := (mul_eq_zero.mp hsqt.symm).resolve_left
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero 2 (hnd j))
    obtain ⟨v, hv0, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
      (by simp [Matrix.det_mul, hMd] : (Pᵀ * Mt * P).det = 0)
    have h1 : Pᵀ * Mt * P = (1 - t) • (Pᵀ * P) + t • 1 := by
      simp [Mt, Matrix.mul_add, Matrix.add_mul, hPMP]
    have hdot : (1 - t) * ((P *ᵥ v) ⬝ᵥ (P *ᵥ v)) + t * (v ⬝ᵥ v) = 0 := by
      have h := congrArg (v ⬝ᵥ ·) (h1 ▸ hMv)
      simpa [Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] using h
    have hpd {u : Fin (2 * m) → ℝ} (hu : u ≠ 0) : 0 < u ⬝ᵥ u :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
        (Ne.symm <| mt dotProduct_self_eq_zero.mp hu)
    have := hpd hv0
    have := hpd fun h ↦ hP.ne' (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv0, h⟩)
    rcases eq_or_lt_of_le ht.1 with rfl | ht' <;> nlinarith [ht.2]
  have hs : 0 < (hNt 0).pfaffian * (hNt 1).pfaffian := by
    by_contra hle
    obtain ⟨t, ht, hft⟩ := intermediate_value_uIcc (a := (0 : ℝ)) (b := 1) hfc.continuousOn
      (mem_uIcc.mpr <| ((mul_nonpos_iff.mp (not_lt.mp hle)).imp And.symm id).symm)
    exact hne t (by simpa [uIcc_of_le zero_le_one] using ht) hft
  rw [hΩ, (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_right fun h ↦ by
    have hpos : 0 < P.det * ((∏ j : Fin m, w j) * hN.pfaffian) := by
      rw [← pfaffian_rotationSkewMatrix w,
        ← Matrix.IsAlternating.pfaffian_eq_of_eq (hNt 0) hR rfl (fun _ _ ↦ by simp [Nt]),
        ← Matrix.IsAlternating.pfaffian_eq_of_eq (hNt 1) hN rfl (fun _ _ ↦ by simp [Nt])]
      exact mul_pos hP hs
    nlinarith [hpos, sq_nonneg (∏ j : Fin m, w j)]]

private lemma tsupport_subset_ne_zero {α : Type*} [Zero α] {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hBc : Continuous fun x : E ↦ B x x) {f : E → α} {r : ℝ} (hr : 0 < r)
    (hf : ∀ x, B x x < 1 / 4 * r ^ 2 → f x = 0) : tsupport f ⊆ {x | x ≠ 0} :=
  (closure_minimal (s := support f) (fun x hx ↦ not_lt.mp fun h ↦ hx (hf x h))
    (isClosed_le continuous_const hBc)).trans fun x hx h0 ↦ by
      subst h0; change 1 / 4 * r ^ 2 ≤ B 0 0 at hx; simp at hx; nlinarith [sq_pos_of_pos hr]

/-- Local Euclidean Gaussian evaluation for Berline–Vergne localization: the integral of
`d(ρ ∘ B(·, ·)) ∧ modelGamma B T m'` equals `(2π)^{m' + 1} / ∏ j, w j`. -/
theorem integral_extDeriv_cutoff_wedge_modelGamma [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {m' : ℕ}
    (b b₁ : Basis (Fin (2 * (m' + 1))) ℝ E) (T : E →L[ℝ] E) (w : Fin (m' + 1) → ℝ)
    (hw : LinearMap.toMatrix b b (-T.toLinearMap) = rotationSkewMatrix w)
    (hnd : ∀ j : Fin (m' + 1), w j ≠ 0) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hBsymm : ∀ u v, B u v = B v u) (hBpos : ∀ u, u ≠ 0 → 0 < B u u)
    (hTskew : ∀ u v, B (T u) v + B u (T v) = 0)
    (hb₁_orth : ∀ i j, B (b₁ i) (b₁ j) = if i = j then 1 else 0)
    (hb₁_or : b₁.orientation = b.orientation)
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρ_range : ∀ t, ρ t ∈ Icc (0 : ℝ) 1)
    (hρ1 : ∀ t ∈ Icc (-1 : ℝ) (1 / 4), ρ t = 1) (hρ0 : ∀ t : ℝ, 3 / 4 ≤ t → ρ t = 0) :
    (∫ u, ContinuousAlternatingMap.wedge
        (extDeriv (fun x ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (ρ (B x x))) u)
        (modelGamma B T m' u) (b₁ ∘ Fin.cast (by omega)) ∂b₁.addHaar) =
      (2 * Real.pi) ^ (m' + 1) / ∏ j : Fin (m' + 1), w j := by
  let m := m' + 1
  have hcast : 0 + 1 + (2 * m' + 1) = 2 * (m' + 1) := by omega
  have hdim : finrank ℝ E = 2 * m := by rw [finrank_eq_card_basis b, Fintype.card_fin]
  have hdet : T.toLinearMap.det = ∏ j : Fin m, w j ^ 2 := by
    rw [show T.toLinearMap.det = (-T.toLinearMap).det by
        rw [← neg_one_smul ℝ T.toLinearMap, LinearMap.det_smul, hdim, Even.neg_one_pow ⟨m, by ring⟩,
          one_mul],
      ← LinearMap.det_toMatrix b (-T.toLinearMap), hw, det_rotationSkewMatrix]
  have hdp : 0 < T.toLinearMap.det := by
    rw [hdet]; exact Finset.prod_pos fun j _ ↦ sq_pos_of_ne_zero (hnd j)
  have hfp (x : E) (hx : x ≠ 0) : 0 < B (T x) (T x) :=
    hBpos (T x) fun h ↦ hx ((LinearMap.equivOfDetNeZero T.toLinearMap hdp.ne').injective
      (h.trans (map_zero T).symm))
  have hB : ContDiff ℝ ∞ (fun x : E ↦ B x x) :=
    B.isBoundedBilinearMap.contDiff.comp (contDiff_id.prodMk contDiff_id)
  have hf : ContDiff ℝ ∞ (fun x : E ↦ B (T x) (T x)) := hB.comp T.contDiff
  have hBnn (x : E) : 0 ≤ B x x := by
    by_cases hx : x = 0 <;> [subst hx; exact (hBpos x hx).le]; simp
  have hE : ContDiff ℝ ∞ (expTail m') :=
    (Real.contDiff_exp.comp contDiff_neg).mul
      (ContDiff.sum fun j _ ↦ (contDiff_id.pow j).div_const _)
  let Φ : E → E [⋀^Fin (2 * m' + 1)]→L[ℝ] ℝ :=
    fun x ↦ expTail m' (B (T x) (T x)) • modelGamma B T m' x
  have hΦ : ContDiffOn ℝ ∞ Φ {x : E | x ≠ 0} :=
    (hE.comp hf).contDiffOn.smul ((contDiffOn_modelGamma B T m').mono fun x hx ↦ (hfp x hx).ne')
  let ρr : ℝ → E → ℝ := fun r x ↦ ρ (B x x / r ^ 2)
  have hρs (r : ℝ) : ContDiff ℝ ∞ (ρr r) := hρ.comp (hB.div_const (r ^ 2))
  have h1 {r : ℝ} (hr : 0 < r) {u : E} (hu : B u u < 1 / 4 * r ^ 2) : ρr r =ᶠ[𝓝 u] fun _ ↦ 1 := by
    filter_upwards [(isOpen_lt hB.continuous continuous_const).mem_nhds hu] with x hx
    exact hρ1 _ ⟨by linarith [div_nonneg (hBnn x) (sq_nonneg r)],
      (div_le_iff₀ (sq_pos_of_pos hr)).mpr (by linarith)⟩
  have h0 {r : ℝ} (hr : 0 < r) {u : E} (hu : 3 / 4 * r ^ 2 < B u u) : ρr r =ᶠ[𝓝 u] fun _ ↦ 0 := by
    filter_upwards [(isOpen_lt continuous_const hB.continuous).mem_nhds hu] with x hx
    exact hρ0 _ ((le_div_iff₀ (sq_pos_of_pos hr)).mpr hx.le)
  let L : (Fin (2 * (m' + 1)) → ℝ) ≃L[ℝ] E := b₁.equivFun.symm.toContinuousLinearEquiv
  have hBL (x : Fin (2 * (m' + 1)) → ℝ) : B (L x) (L x) = ∑ i, x i ^ 2 := by
    simp [L, Basis.equivFun_symm_apply, map_sum, map_smul, _root_.sum_apply, hb₁_orth, sq]
  have hcpt (r : ℝ) {f : E → ℝ} (hf0 : ∀ x, r ^ 2 < B x x → f x = 0) : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact
      (((isCompact_closedBall (0 : Fin (2 * (m' + 1)) → ℝ) |r|).of_isClosed_subset
        (isClosed_le (hB.continuous.comp L.continuous) (continuous_const (y := r ^ 2)))
        fun y hy ↦ by
          rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (abs_nonneg r)]
          intro i; exact sq_le_sq.mp ((Finset.single_le_sum (fun _ _ ↦ sq_nonneg _)
            (Finset.mem_univ i)).trans (hBL y ▸ hy))).image L.continuous)
      fun x hx ↦ ⟨L.symm x, by
        simpa [L.apply_symm_apply] using not_lt.mp fun h ↦ hx (hf0 x h), L.apply_symm_apply x⟩
  have hdρ {Ψ : E → E [⋀^Fin (2 * m' + 1)]→L[ℝ] ℝ} (hΨ : ContDiffOn ℝ ∞ Ψ {x | x ≠ 0})
      {r : ℝ} (hr : 0 < r) :
      Continuous (fun u ↦ wedge (d₀ (ρr r) u) (Ψ u) (b₁ ∘ Fin.cast hcast)) ∧
      HasCompactSupport (fun u ↦ wedge (d₀ (ρr r) u) (Ψ u) (b₁ ∘ Fin.cast hcast)) := by
    have hds : ContDiff ℝ ∞ (d₀ (ρr r)) := by
      rw [show d₀ (ρr r) = fun u ↦ toOneFormCLM (E := E) (fderiv ℝ (ρr r) u) by
        ext u v; simp [d₀, toOneFormCLM, extDeriv_constOfIsEmpty]]
      exact (toOneFormCLM (E := E)).contDiff.comp
        ((hρs r).fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞))
    have hc : ContDiff ℝ ∞ (fun u ↦ wedge (d₀ (ρr r) u) (Ψ u)) := by
      simpa only [ContinuousLinearMap.flip_apply, ContinuousAlternatingMap.pairedWedgeCLM_apply,
        wedge_def] using
        ((ContinuousAlternatingMap.pairedWedgeCLM (E := E) (k := 1) (l := 2 * m' + 1)
          (ContinuousLinearMap.mul ℝ ℝ)).flip).contDiff_of_tsupport_subset_right hΨ
          hds.contDiffOn isOpen_ne
          (tsupport_subset_ne_zero hB.continuous hr fun x hx ↦ d₀_eq_zero (h1 hr hx))
    exact ⟨(continuous_eval_const _).comp hc.continuous, hcpt r fun x hx ↦ by
      simp [d₀_eq_zero (h0 hr (u := x) (by nlinarith [sq_pos_of_pos hr])), wedge_def]⟩
  let Cw : ℝ := (modelTwoForm B T).wedgePow m b₁ / (m.factorial : ℝ)
  let G (r : ℝ) (u : E) : ℝ := wedge (d₀ (ρr r) u) (Φ u) (b₁ ∘ Fin.cast hcast)
  let eg : E → ℝ := fun v ↦ exp (-B v v)
  have hst {δ R : ℝ} (hδ : 0 < δ) (hδR : 2 * δ < R) :
      (∫ u, G δ u ∂b₁.addHaar) = (∫ u, G R u ∂b₁.addHaar) +
        ∫ u, (1 - ρr δ u) * ρr R u * eg (T u) * Cw ∂b₁.addHaar := by
    have hR : 0 < R := by linarith
    let χ : E → ℝ := fun x ↦ (1 - ρr δ x) * ρr R x
    have hχs : ContDiff ℝ ∞ χ := (contDiff_const.sub (hρs δ)).mul (hρs R)
    have hχc : HasCompactSupport χ := hcpt R fun x hx ↦ by
      simp [χ, (h0 hR (u := x) (by nlinarith [sq_pos_of_pos hR])).self_of_nhds]
    let Ψ : E → E [⋀^Fin (2 * m' + 1)]→L[ℝ] ℝ := fun x ↦ χ x • Φ x
    obtain ⟨_, hz⟩ := b₁.integral_extDeriv_eq_zero
      ((hΦ.contDiff_smul_of_tsupport_subset isOpen_ne hχs.contDiffOn
        (tsupport_subset_ne_zero hB.continuous hδ fun x hx ↦ by
          simp [χ, (h1 hδ hx).self_of_nhds])).of_le (by simp))
      (hχc.mono fun x hx h ↦ hx (by simp [h]))
    have hpt (u : E) : extDeriv Ψ u b₁ =
        -G δ u + G R u + (1 - ρr δ u) * ρr R u * eg (T u) * Cw := by
      by_cases hu0 : B u u < 1 / 4 * δ ^ 2
      · have hδ1 := h1 hδ hu0; have hR1 := h1 hR (u := u) (by nlinarith)
        simp [EventuallyEq.extDeriv_eq (hδ1.mono fun x hx ↦ by simp [Ψ, χ, hx] :
            Ψ =ᶠ[𝓝 u] fun _ ↦ 0), extDeriv_const_eq_zero, G, d₀_eq_zero hδ1, d₀_eq_zero hR1,
          wedge_def, hδ1.self_of_nhds]
      · have hu : u ≠ 0 := fun h ↦ by subst h; simp at hu0; nlinarith [sq_pos_of_pos hδ]
        rw [extDeriv_fun_smul_apply (hχs.differentiable (by simp) u)
            ((hΦ.differentiableOn (by simp) u hu).differentiableAt (isOpen_ne.mem_nhds hu)) b₁,
          extDeriv_expTail_smul_modelGamma hdim B T hBsymm hTskew (hfp u hu).ne',
          smul_apply, smul_eq_mul]
        have hdχ : d₀ χ u = -d₀ (ρr δ) u + d₀ (ρr R) u := by
          by_cases hmid : B u u < 1 / 4 * R ^ 2
          · have hR1 := h1 hR hmid
            have he : χ =ᶠ[𝓝 u] fun x ↦ 1 - ρr δ x := hR1.mono fun x hx ↦ by simp [χ, hx]
            rw [d₀_eq_zero hR1, add_zero]
            ext v; simp [d₀, extDeriv_constOfIsEmpty, he.fderiv_eq, fderiv_const_sub]
          · have hδ0 := h0 hδ (u := u) (by nlinarith)
            have he : χ =ᶠ[𝓝 u] ρr R := hδ0.mono fun x hx ↦ by simp [χ, hx]
            rw [d₀_eq_zero hδ0, neg_zero, zero_add]
            ext v; simp [d₀, extDeriv_constOfIsEmpty, he.fderiv_eq]
        rw [hdχ, ContinuousAlternatingMap.wedge_add_left, wedge_neg_left,
          add_apply, neg_apply]
        simp only [G, χ, Cw, eg, m, div_eq_mul_inv]; ring
    have hG (r : ℝ) (hr : 0 < r) : Integrable (G r) b₁.addHaar :=
      (hdρ hΦ hr).1.integrable_of_hasCompactSupport (hdρ hΦ hr).2
    have h1i : Integrable (fun u ↦ -G δ u) b₁.addHaar := (hG δ hδ).neg
    have h12 : Integrable (fun u ↦ -G δ u + G R u) b₁.addHaar := h1i.add (hG R hR)
    have hmid : Integrable (fun u ↦ (1 - ρr δ u) * ρr R u * eg (T u) * Cw) b₁.addHaar := by
      have := (hρs δ).continuous; have := (hρs R).continuous; have := hf.continuous
      exact (by fun_prop : Continuous _).integrable_of_hasCompactSupport
        (hχc.mono fun x hx h ↦ hx (by dsimp only [χ] at h ⊢; rw [h, zero_mul, zero_mul]))
    rw [integral_congr_ae (Eventually.of_forall hpt), integral_add h12 hmid,
      integral_add h1i (hG R hR), integral_neg] at hz
    linarith
  let F₁ : E → ℝ := fun z ↦ wedge (d₀ (fun x ↦ ρ (B x x)) z) (modelGamma B T m' z)
    (b₁ ∘ Fin.cast hcast)
  have hF₁ : Continuous F₁ ∧ HasCompactSupport F₁ := by
    simpa [F₁, ρr] using hdρ ((contDiffOn_modelGamma B T m').mono fun x hx ↦ (hfp x hx).ne')
      zero_lt_one
  have hrsc (r : ℝ) (hr : 0 < r) :
      (∫ u, G r u ∂b₁.addHaar) = ∫ z, expTail m' (r ^ 2 * B (T z) (T z)) * F₁ z ∂b₁.addHaar := by
    let S : E →L[ℝ] E := r • ContinuousLinearMap.id ℝ E
    have h2 := Measure.integral_comp_smul_of_nonneg b₁.addHaar (G r) r (hR := hr.le)
    rw [hdim, smul_eq_mul] at h2
    rw [show ∫ u, G r u ∂b₁.addHaar = r ^ (2 * m) * ∫ z, G r (r • z) ∂b₁.addHaar by
        rw [h2, mul_inv_cancel_left₀ (pow_ne_zero _ hr.ne')], ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    have hcomp : (fun x ↦ ρ (B x x)) = ρr r ∘ S := funext fun x ↦ by
      simp only [comp_apply, ρr, S, smul_apply, ContinuousLinearMap.id_apply, map_smul,
        smul_eq_mul]; congr 1; field_simp [hr.ne']
    have hSd : (d₀ (ρr r) (r • z)).compContinuousLinearMap S = d₀ (fun x ↦ ρ (B x x)) z := by
      ext u; simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, d₀,
        extDeriv_constOfIsEmpty, ofSubsingleton_apply_apply, comp_apply, hcomp,
        (((hρs r).differentiable (by simp) (S z)).hasFDerivAt.comp z S.hasFDerivAt).fderiv]; rfl
    have hSΦ : (Φ (r • z)).compContinuousLinearMap S =
        expTail m' (r ^ 2 * B (T z) (T z)) • modelGamma B T m' z := by
      rw [← modelGamma_compContinuousLinearMap_smul B T m' hr.ne' z]
      ext u; simp [Φ, S, map_smul, show r * (r * B (T z) (T z)) = r ^ 2 * B (T z) (T z) by ring]
    have hLv := congrArg (· (b₁ ∘ Fin.cast hcast))
      (ContinuousAlternatingMap.wedge_compContinuousLinearMap S (d₀ (ρr r) (r • z)) (Φ (r • z)))
    rw [hSd, hSΦ, ContinuousAlternatingMap.wedge_smul_right, compContinuousLinearMap_smul_id] at hLv
    simpa [G, F₁, m, hcast] using hLv.symm
  have hLm : Measure.map L volume = b₁.addHaar := by
    rw [← Basis.addHaar_basisFun, Basis.map_addHaar,
      show (Pi.basisFun ℝ (Fin (2 * (m' + 1)))).map L.toLinearEquiv = b₁ by ext; simp [L]]
  have heL (x : Fin (2 * (m' + 1)) → ℝ) : eg (L x) = ∏ i, exp (-(x i) ^ 2) := by
    change exp (-B (L x) (L x)) = _; rw [hBL, ← Finset.sum_neg_distrib, Real.exp_sum]
  have hBm (μ : Measure E) : AEStronglyMeasurable eg μ :=
    (Real.continuous_exp.comp hB.continuous.neg).aestronglyMeasurable
  have hTm : Measure.map T b₁.addHaar = ENNReal.ofReal |(T.toLinearMap.det)⁻¹| • b₁.addHaar :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar (f := T.toLinearMap) b₁.addHaar hdp.ne'
  have hLa := L.continuous.measurable.aemeasurable (μ := volume)
  have hTa := T.continuous.measurable.aemeasurable (μ := b₁.addHaar)
  have hig : Integrable (fun u ↦ eg (T u)) b₁.addHaar := by
    have hI : Integrable eg b₁.addHaar := by
      rw [← hLm, integrable_map_measure (hBm _) hLa]; simp_rw [comp_def, heL]
      exact Integrable.fintype_prod (ι := Fin (2 * (m' + 1))) (μ := fun _ ↦ volume) fun _ ↦ by
        simpa using integrable_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one
    exact (integrable_map_measure (hBm _) hTa).mp (hTm ▸ hI.smul_measure ENNReal.ofReal_ne_top)
  have hvg : (∫ u, eg (T u) ∂b₁.addHaar) = (∏ j : Fin m, w j ^ 2)⁻¹ * Real.pi ^ m := by
    have hBi : (∫ v : E, eg v ∂b₁.addHaar) = Real.pi ^ m := by
      rw [← hLm, integral_map hLa (hBm _)]; simp_rw [heL]
      rw [integral_fintype_prod_volume_eq_pow (ι := Fin (2 * (m' + 1)))
          (f := fun t : ℝ ↦ exp (-t ^ 2)), Fintype.card_fin,
        show (∫ t : ℝ, exp (-t ^ 2)) = Real.sqrt Real.pi by simpa using integral_gaussian (1 : ℝ),
        pow_mul, Real.sq_sqrt Real.pi_pos.le]
    have h1 := (integral_map hTa (hBm _)).symm
    rw [hTm, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv,
      abs_of_pos hdp, hdet, hBi] at h1
    simpa [smul_eq_mul] using h1
  have hdom (c : ℕ → ℝ) (g : E → ℝ)
      (hg : ∀ z, Tendsto (fun n ↦ expTail m' ((c n) ^ 2 * B (T z) (T z)) * F₁ z) atTop (𝓝 (g z))) :
      Tendsto (fun n ↦ ∫ z, expTail m' ((c n) ^ 2 * B (T z) (T z)) * F₁ z ∂b₁.addHaar)
        atTop (𝓝 (∫ z, g z ∂b₁.addHaar)) :=
    tendsto_integral_of_dominated_convergence (fun z ↦ ‖F₁ z‖)
      (fun _ ↦ ((hE.continuous.comp (continuous_const.mul hf.continuous)).mul
        hF₁.1).aestronglyMeasurable)
      (hF₁.1.integrable_of_hasCompactSupport hF₁.2).norm
      (fun n ↦ Eventually.of_forall fun z ↦ by
        set t := (c n) ^ 2 * B (T z) (T z)
        have hnn : 0 ≤ t := mul_nonneg (sq_nonneg _) (hBnn (T z))
        have hle : expTail m' t ≤ 1 := by
          rw [expTail, Real.exp_neg, ← inv_mul_cancel₀ (Real.exp_pos t).ne']
          gcongr; exact Real.sum_le_exp_of_nonneg hnn (m' + 1)
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ expTail m' t from
          mul_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg fun _ _ ↦ by positivity))]
        exact mul_le_of_le_one_left (norm_nonneg _) hle)
      (Eventually.of_forall hg)
  let Rn : ℕ → ℝ := fun n ↦ (n : ℝ) + 3
  have hRn : Tendsto Rn atTop atTop := tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop
  have hp2 : Tendsto (fun t : ℝ ↦ t ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have hl1 := hdom (fun n ↦ (Rn n)⁻¹) F₁ fun z ↦ by
    have hδ := (tendsto_inv_atTop_zero.comp hRn).pow 2
    simpa [comp_def, expTail, Finset.sum_range_succ'] using
      ((hE.continuous.tendsto 0).comp (by simpa using hδ.mul_const (B (T z) (T z)))).mul_const
        (F₁ z)
  have hl2 := hdom Rn (fun _ ↦ 0) fun z ↦ by
    by_cases hz : z = 0
    · subst hz
      simp [F₁, d₀_eq_zero (by simpa [ρr] using h1 zero_lt_one (u := 0) (by simp)), wedge_def]
    · simpa using ((tendsto_expTail_atTop m').comp
        ((hp2.comp hRn).atTop_mul_const (hfp z hz))).mul_const (F₁ z)
  have hl3 := tendsto_integral_of_dominated_convergence (μ := b₁.addHaar)
    (F := fun n u ↦ (1 - ρr (Rn n)⁻¹ u) * ρr (Rn n) u * eg (T u) * Cw)
    (f := fun u ↦ eg (T u) * Cw) (fun u ↦ eg (T u) * |Cw|)
    (fun n ↦ by have := (hρs (Rn n)⁻¹).continuous; have := (hρs (Rn n)).continuous
                have := hf.continuous; exact (by fun_prop : Continuous _).aestronglyMeasurable)
    (hig.mul_const |Cw|) (fun n ↦ Eventually.of_forall fun u ↦ by
      have ha := hρ_range (B u u / ((Rn n)⁻¹) ^ 2); have hb := hρ_range (B u u / (Rn n) ^ 2)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (by dsimp [ρr]; linarith [ha.2]), abs_of_nonneg hb.1]
      have h12 : (1 - ρr (Rn n)⁻¹ u) * ρr (Rn n) u ≤ 1 := by
        dsimp [ρr]; nlinarith [ha.1, ha.2, hb.1, hb.2]
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right h12
        (by positivity : 0 ≤ eg (T u) * |Cw|))
    (by
      have : Nontrivial E := nontrivial_of_finrank_pos (by rw [hdim]; omega)
      filter_upwards [show ∀ᵐ u ∂b₁.addHaar, u ≠ 0 by simp [ae_iff]] with u hu
      have hsq : Tendsto (fun n ↦ B u u / ((Rn n)⁻¹) ^ 2) atTop atTop := by
        simpa [div_eq_mul_inv] using (hp2.comp hRn).const_mul_atTop (hBpos u hu)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hsq.eventually_ge_atTop (3 / 4 : ℝ),
        (tendsto_order.mp (tendsto_const_nhds.div_atTop (hp2.comp hRn) :
          Tendsto (fun n ↦ B u u / (Rn n) ^ 2) atTop (𝓝 0))).2 (1 / 4) (by norm_num)] with n ha hb
      simp [ρr, hρ0 _ ha, hρ1 _ ⟨by linarith [div_nonneg (hBnn u) (sq_nonneg (Rn n))], hb.le⟩])
  have hEq : (∫ z, F₁ z ∂b₁.addHaar) = ∫ u, eg (T u) * Cw ∂b₁.addHaar := by
    have hsum := hl2.add hl3; rw [integral_zero, zero_add] at hsum
    exact tendsto_nhds_unique hl1 (hsum.congr fun n ↦ by
      have hR3 : (3 : ℝ) ≤ Rn n := by dsimp [Rn]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hle : (Rn n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      rw [← hrsc (Rn n)⁻¹ (inv_pos.mpr (by linarith)), ← hrsc (Rn n) (by linarith)]
      exact (hst (inv_pos.mpr (by linarith)) (by linarith)).symm)
  change ∫ z, F₁ z ∂b₁.addHaar = _
  rw [hEq, integral_mul_const, hvg]
  simp only [Cw, modelTwoForm_wedgePow_apply_basis b b₁ T w hw hnd B hBsymm hTskew
    hb₁_orth hb₁_or, m]
  rw [Finset.prod_pow]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m' + 1)),
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ hnd j]
  rw [mul_pow]; ring

end GaussianEvaluation

end TauCeti
