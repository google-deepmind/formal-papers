/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
public import TauCeti.Analysis.Sobolev.Wkp.Zero

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Real 1D Higher-Order Interval Hilbert Sobolev Foundations

This module develops the real one-dimensional higher-order Hilbert Sobolev foundations on open
subsets `Ω ⊆ ℝ` and bounded open intervals `(a, b)` (`a < b`), built directly on `TauCeti.W1p`,
`TauCeti.Wkp`, and `TauCeti.Wkp0`:

1. **Real 1D higher-order Hilbert structure (`W^{k,2}(Ω)`)**: isometric scalar weak derivatives
   `Sobolev.scalarDerivL`, step constructor `Sobolev.mkScalar`, differentiation operator
   `Sobolev.iteratedDerivToW1pL`, diamond-free real inner product space constructions
   `Sobolev.sobolevStageInnerReal`, `Sobolev.instSobolevStageInnerProductSpaceReal`, and
   `Sobolev.instWkpInnerProductSpaceReal` (exported as `def`s rather than global instances),
   orthogonal inner-product recursion `Sobolev.wkpInner_succ_eq`, the 1D Poincaré inequality on
   `W^{1,2}_0(a, b)`, and first-order integration by parts.
2. **Exact trace characterization of `W^{2,2}_0(a, b)`**: `w ∈ W^{2,2}_0(a, b)` iff both `w`
   and `w'` belong to `W^{1,2}_0(a, b)` (equivalently `w(a) = w(b) = w'(a) = w'(b) = 0`).
3. **Real clamped biharmonic surjectivity**: every `f ∈ L²(a, b; ℝ)` is the fourth scalar weak
   derivative of some `w ∈ W^{4,2}(a, b)` whose second-order projection lies in `W^{2,2}_0(a, b)`.

## Main declarations

* `Sobolev.scalarDerivL`, `Sobolev.scalarDerivL_zero`, `Sobolev.scalarDerivL_one_ae`,
  `Sobolev.norm_scalarDerivL`, `Sobolev.hasWeakLineDerivOn_scalarDerivL`,
  `Sobolev.mkScalar`, `Sobolev.lowerOrder_mkScalar`, `Sobolev.scalarDerivL_mkScalar`,
  `Sobolev.iteratedDerivToW1pL`, `Sobolev.value_iteratedDerivToW1pL`,
  `Sobolev.gradient_iteratedDerivToW1pL`, `Sobolev.iteratedDerivToW1pL_zero_eq_derivW1pL`.
* `Sobolev.sobolevStageInnerReal`, `Sobolev.instSobolevStageInnerProductSpaceReal`,
  `Sobolev.instWkpInnerProductSpaceReal`, `Sobolev.wkpInner_succ_eq`.
* `Sobolev.norm_value_le_mul_norm_gradient_interval`,
  `Sobolev.inner_value_gradient_eq_neg_of_mem_w1p0Submodule`.
* `Sobolev.mem_wkp0Submodule_two_Ioo_iff`, `Sobolev.mem_wkp0Submodule_two_Ioo_iff_trace`,
  `Sobolev.exists_four_of_weakChain`, `Sobolev.hasWeakLineDerivOn_of_continuous_hasDerivAt`,
  `Sobolev.exists_four_mem_wkp0Submodule_and_scalarDerivL_eq`.

## References

* Kaïs Ammari, Vilmos Komornik, Mauricio Sepúlveda, Octavio Vera, *Stability of the Rao-Nakra
  sandwich beam with a dissipation of fractional derivative type: theoretical and numerical
  study*, arXiv:2405.18619 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff Distributions ENNReal InnerProductSpace Interval NNReal Topology

/-! ### Section 1: Real 1D higher-order Hilbert Sobolev structure -/

namespace Sobolev

open TauCeti

section ScalarWeakDerivatives

private lemma norm_apply_one_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : ℝ →L[ℝ] F) : ‖A 1‖ = ‖A‖ := by
  refine le_antisymm (by simpa only [norm_one, mul_one] using A.le_opNorm 1)
    (opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_)
  have hx : A x = x • A 1 := by simpa only [smul_eq_mul, mul_one] using A.map_smul x (1 : ℝ)
  rw [hx, norm_smul, Real.norm_eq_abs, mul_comm]

private def evalOneIterated : (k : ℕ) → IteratedGradient ℝ k →L[ℝ] ℝ
  | 0 => ContinuousLinearMap.id ℝ ℝ
  | k + 1 => (evalOneIterated k).comp (ContinuousLinearMap.apply ℝ (IteratedGradient ℝ k) (1 : ℝ))

private def insertOneIterated : (k : ℕ) → ℝ →L[ℝ] IteratedGradient ℝ k
  | 0 => ContinuousLinearMap.id ℝ ℝ
  | k + 1 => (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ (IteratedGradient ℝ k)
      (1 : ℝ →L[ℝ] ℝ)).comp (insertOneIterated k)

private lemma evalOneIterated_insertOneIterated : ∀ (k : ℕ) (r : ℝ),
    evalOneIterated k (insertOneIterated k r) = r
  | 0, _ => rfl
  | k + 1, r => by
      change evalOneIterated k (((1 : ℝ →L[ℝ] ℝ) 1) • insertOneIterated k r) = r
      simp [evalOneIterated_insertOneIterated k r]

private lemma insertOneIterated_evalOneIterated : ∀ (k : ℕ) (A : IteratedGradient ℝ k),
    insertOneIterated k (evalOneIterated k A) = A
  | 0, _ => rfl
  | k + 1, A => ContinuousLinearMap.ext fun t ↦ by
      change t • insertOneIterated k (evalOneIterated k (A 1)) = A t
      rw [insertOneIterated_evalOneIterated k (A 1)]
      simpa only [smul_eq_mul, mul_one] using (A.map_smul t (1 : ℝ)).symm

private lemma norm_evalOneIterated : ∀ (k : ℕ) (A : IteratedGradient ℝ k),
    ‖evalOneIterated k A‖ = ‖A‖
  | 0, _ => rfl
  | k + 1, A => (norm_evalOneIterated k (A 1)).trans (norm_apply_one_clm A)

/-- The canonical scalar `(k + 1)`-st weak derivative map
`W^{k+1,2}(Ω) →L[ℝ] L²(Ω; ℝ)` for an open subset `Ω ⊆ ℝ`. -/
def scalarDerivL (Omega : Opens ℝ) (k : ℕ) :
    Wkp (volume : Measure ℝ) Omega 2 (k + 1) →L[ℝ] Lp ℝ 2 (volume.restrict (Omega : Set ℝ)) :=
  ((evalOneIterated k).compLpL 2 (volume.restrict (Omega : Set ℝ))).comp
    (Wkp.iteratedGradientL k)

/-- At order `k = 0`, `Sobolev.scalarDerivL` agrees with `TauCeti.W1p.gradient`. -/
@[grind =]
theorem scalarDerivL_zero (Omega : Opens ℝ) (u : Wkp (volume : Measure ℝ) Omega 2 1) :
    scalarDerivL Omega 0 u = W1p.gradient u := Lp.ext <| by
  rw [scalarDerivL, comp_apply, Wkp.iteratedGradientL_apply, Wkp.iteratedGradient_zero]
  filter_upwards [(evalOneIterated 0).coeFn_compLpL (W1p.gradient u)] with x hx; exact hx

/-- Almost everywhere on `Ω`, `scalarDerivL Omega 1 u` equals `Wkp.iteratedGradient 1 u x 1`. -/
theorem scalarDerivL_one_ae (Omega : Opens ℝ) (u : Wkp (volume : Measure ℝ) Omega 2 2) :
    (scalarDerivL Omega 1 u : ℝ → ℝ) =ᵐ[volume.restrict (Omega : Set ℝ)]
      fun x ↦ Wkp.iteratedGradient 1 u x 1 := by
  rw [scalarDerivL, comp_apply, Wkp.iteratedGradientL_apply]
  filter_upwards [(evalOneIterated 1).coeFn_compLpL (Wkp.iteratedGradient 1 u)] with x hx; exact hx

/-- `Sobolev.scalarDerivL` preserves the `L²` norm of the iterated weak gradient. -/
@[grind =]
theorem norm_scalarDerivL (Omega : Opens ℝ) (k : ℕ)
    (u : Wkp (volume : Measure ℝ) Omega 2 (k + 1)) :
    ‖scalarDerivL Omega k u‖ = ‖Wkp.iteratedGradient k u‖ := by
  rw [scalarDerivL, comp_apply, Wkp.iteratedGradientL_apply, Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [(evalOneIterated k).coeFn_compLpL (Wkp.iteratedGradient k u)] with x hx
  rw [hx, norm_evalOneIterated]

/-- Consecutive scalar derivatives satisfy the weak-derivative identity on `Ω`. -/
theorem hasWeakLineDerivOn_scalarDerivL (Omega : Opens ℝ) (k : ℕ)
    (u : Wkp (volume : Measure ℝ) Omega 2 (k + 2)) :
    HasWeakLineDerivOn (volume : Measure ℝ) Omega
      (scalarDerivL Omega k (Wkp.lowerOrder (k + 1) u))
      (scalarDerivL Omega (k + 1) u) 1 := by
  have hL := ((Wkp.hasWeakFDerivOn_iteratedGradient k u).clm_comp
    (evalOneIterated k)).hasWeakLineDerivOn (1 : ℝ)
  refine (hL.congr_ae ?_).congr_ae_deriv ?_
  · rw [scalarDerivL, comp_apply, Wkp.iteratedGradientL_apply]
    exact ((evalOneIterated k).coeFn_compLpL _).symm
  · rw [scalarDerivL, comp_apply, Wkp.iteratedGradientL_apply]
    filter_upwards [(evalOneIterated (k + 1)).coeFn_compLpL (Wkp.iteratedGradient (k + 1) u)]
      with x hx; exact hx.symm

/-- Step constructor for 1D `W^{k+2,2}(Ω)` adjoining a scalar weak derivative `h ∈ L²(Ω; ℝ)`. -/
def mkScalar (Omega : Opens ℝ) (k : ℕ) (u : Wkp (volume : Measure ℝ) Omega 2 (k + 1))
    (h : Lp ℝ 2 (volume.restrict (Omega : Set ℝ)))
    (hw : HasWeakLineDerivOn (volume : Measure ℝ) Omega (scalarDerivL Omega k u) h 1) :
    Wkp (volume : Measure ℝ) Omega 2 (k + 2) :=
  let D : Lp (IteratedGradient ℝ (k + 1)) 2 (volume.restrict (Omega : Set ℝ)) :=
    (insertOneIterated (k + 1)).compLpL 2 (volume.restrict (Omega : Set ℝ)) h
  Wkp.mk k u D <| hasWeakFDerivOn_iff.2 fun v ↦ by
    have hv := (hw.smul_direction v).clm_comp (insertOneIterated k)
    rw [smul_eq_mul, mul_one] at hv
    refine (hv.congr_ae ?_).congr_ae_deriv ?_
    · rw [scalarDerivL, comp_apply, Wkp.iteratedGradientL_apply]
      filter_upwards [(evalOneIterated k).coeFn_compLpL (Wkp.iteratedGradient k u)] with x hx
      simp only [hx, insertOneIterated_evalOneIterated]
    · filter_upwards [(insertOneIterated (k + 1)).coeFn_compLpL h] with x hx
      simp only [D, Pi.smul_apply, hx]
      change insertOneIterated k (v • h x) = ((1 : ℝ →L[ℝ] ℝ) v) • insertOneIterated k (h x)
      rw [map_smul]; rfl

/-- The lower-order projection of `Sobolev.mkScalar` recovers the base element `u`. -/
@[simp, grind =]
theorem lowerOrder_mkScalar (Omega : Opens ℝ) (k : ℕ)
    (u : Wkp (volume : Measure ℝ) Omega 2 (k + 1)) (h : Lp ℝ 2 (volume.restrict (Omega : Set ℝ)))
    (hw : HasWeakLineDerivOn (volume : Measure ℝ) Omega (scalarDerivL Omega k u) h 1) :
    Wkp.lowerOrder (k + 1) (mkScalar Omega k u h hw) = u := Wkp.lowerOrder_mk k u _ _

/-- The highest scalar weak derivative of `Sobolev.mkScalar` recovers `h`. -/
@[grind =]
theorem scalarDerivL_mkScalar (Omega : Opens ℝ) (k : ℕ)
    (u : Wkp (volume : Measure ℝ) Omega 2 (k + 1)) (h : Lp ℝ 2 (volume.restrict (Omega : Set ℝ)))
    (hw : HasWeakLineDerivOn (volume : Measure ℝ) Omega (scalarDerivL Omega k u) h 1) :
    scalarDerivL Omega (k + 1) (mkScalar Omega k u h hw) = h := Lp.ext <| by
  rw [scalarDerivL, comp_apply, Wkp.iteratedGradientL_apply, mkScalar, Wkp.iteratedGradient_mk]
  filter_upwards [(evalOneIterated (k + 1)).coeFn_compLpL
      ((insertOneIterated (k + 1)).compLpL 2 (volume.restrict (Omega : Set ℝ)) h),
    (insertOneIterated (k + 1)).coeFn_compLpL h] with x h1 h2
  rw [h1, h2, evalOneIterated_insertOneIterated]

private def iteratedDerivToW1pFun (Omega : Opens ℝ) (k : ℕ)
    (u : Wkp (volume : Measure ℝ) Omega 2 (k + 2)) : W1p (volume : Measure ℝ) Omega 2 :=
  W1p.mk (scalarDerivL Omega k (Wkp.lowerOrder (k + 1) u))
    (scalarDerivL Omega (k + 1) u) <| hasWeakFDerivOn_iff.2 fun v ↦ by
      have hv := (hasWeakLineDerivOn_scalarDerivL Omega k u).smul_direction v
      simp only [smul_eq_mul, mul_one] at hv
      exact hv.congr_ae_deriv (Eventually.of_forall fun x ↦ by simp [Pi.smul_apply, smul_eq_mul])

/-- Continuous differentiation map `W^{k+2,2}(Ω) →L[ℝ] W^{1,2}(Ω)` sending
`u ↦ (u^{(k+1)}, u^{(k+2)})`. -/
def iteratedDerivToW1pL (Omega : Opens ℝ) (k : ℕ) :
    Wkp (volume : Measure ℝ) Omega 2 (k + 2) →L[ℝ] W1p (volume : Measure ℝ) Omega 2 :=
  LinearMap.mkContinuous
    { toFun := iteratedDerivToW1pFun Omega k
      map_add' := fun u v ↦ W1p.ext_value <| by
        have h1 : W1p.value (iteratedDerivToW1pFun Omega k (u + v)) =
            scalarDerivL Omega k (Wkp.lowerOrder (k + 1) (u + v)) := W1p.value_mk _ _ _
        have h2 : W1p.value (iteratedDerivToW1pFun Omega k u + iteratedDerivToW1pFun Omega k v) =
            scalarDerivL Omega k (Wkp.lowerOrder (k + 1) u) +
              scalarDerivL Omega k (Wkp.lowerOrder (k + 1) v) := by
          rw [map_add]
          exact congrArg₂ (· + ·) (W1p.value_mk _ _ _) (W1p.value_mk _ _ _)
        rw [h1, h2, ← Wkp.lowerOrderL_apply, map_add, map_add, Wkp.lowerOrderL_apply,
          Wkp.lowerOrderL_apply]
      map_smul' := fun c u ↦ W1p.ext_value <| by
        have h1 : W1p.value (iteratedDerivToW1pFun Omega k (c • u)) =
            scalarDerivL Omega k (Wkp.lowerOrder (k + 1) (c • u)) := W1p.value_mk _ _ _
        have h2 : W1p.value (c • iteratedDerivToW1pFun Omega k u) =
            c • scalarDerivL Omega k (Wkp.lowerOrder (k + 1) u) := by
          rw [map_smul]
          exact congrArg (c • ·) (W1p.value_mk _ _ _)
        rw [RingHom.id_apply, h1, h2, ← Wkp.lowerOrderL_apply, map_smul, map_smul,
          Wkp.lowerOrderL_apply] }
    1 fun u ↦ by
      rw [one_mul]; change ‖iteratedDerivToW1pFun Omega k u‖ ≤ ‖u‖
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
          show W1p.value (iteratedDerivToW1pFun Omega k u) =
            scalarDerivL Omega k (Wkp.lowerOrder (k + 1) u) from W1p.value_mk _ _ _,
          show W1p.gradient (iteratedDerivToW1pFun Omega k u) =
            scalarDerivL Omega (k + 1) u from W1p.gradient_mk _ _ _,
          norm_scalarDerivL, norm_scalarDerivL,
          Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq (k + 1) u]
        have hle := Wkp.norm_iteratedGradient_le k (Wkp.lowerOrder (k + 1) u)
        nlinarith [norm_nonneg (Wkp.iteratedGradient k (Wkp.lowerOrder (k + 1) u)),
          norm_nonneg (Wkp.lowerOrder (k + 1) u)]

/-- The value of `Sobolev.iteratedDerivToW1pL Omega k u` is the `(k + 1)`-st scalar weak
derivative of `u`. -/
@[grind =]
theorem value_iteratedDerivToW1pL (Omega : Opens ℝ) (k : ℕ)
    (u : Wkp (volume : Measure ℝ) Omega 2 (k + 2)) :
    W1p.value (iteratedDerivToW1pL Omega k u) =
      scalarDerivL Omega k (Wkp.lowerOrder (k + 1) u) := W1p.value_mk _ _ _

/-- The gradient of `Sobolev.iteratedDerivToW1pL Omega k u` is the `(k + 2)`-nd scalar weak
derivative of `u`. -/
@[grind =]
theorem gradient_iteratedDerivToW1pL (Omega : Opens ℝ) (k : ℕ)
    (u : Wkp (volume : Measure ℝ) Omega 2 (k + 2)) :
    W1p.gradient (iteratedDerivToW1pL Omega k u) = scalarDerivL Omega (k + 1) u :=
  W1p.gradient_mk _ _ _

/-- On an interval `(a, b)`, `Sobolev.iteratedDerivToW1pL` at `k = 0` agrees with
`Wkp.derivW1pL`. -/
theorem iteratedDerivToW1pL_zero_eq_derivW1pL (a b : ℝ)
    (u : Wkp (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2 2) :
    iteratedDerivToW1pL ⟨Ioo a b, isOpen_Ioo⟩ 0 u = Wkp.derivW1pL a b 2 u :=
  W1p.ext_value <| by rw [value_iteratedDerivToW1pL, scalarDerivL_zero, Wkp.value_derivW1pL]

end ScalarWeakDerivatives

/-- Real inner product on the `j`-th one-dimensional Sobolev stage `W^{j+1,2}(Ω)`. -/
def sobolevStageInnerReal (Omega : Opens ℝ) :
    (j : ℕ) →
      (sobolevStage (mu := (volume : Measure ℝ)) (Omega := Omega) (p := 2) j).Space →
      (sobolevStage (mu := (volume : Measure ℝ)) (Omega := Omega) (p := 2) j).Space → ℝ
  | 0, u, v =>
      let u1 : W1p (volume : Measure ℝ) Omega 2 := u
      let v1 : W1p (volume : Measure ℝ) Omega 2 := v
      ⟪u1, v1⟫_ℝ
  | j + 1, u, v =>
      sobolevStageInnerReal Omega j (Wkp.lowerOrder (j + 1) u) (Wkp.lowerOrder (j + 1) v) +
        ⟪scalarDerivL Omega (j + 1) u, scalarDerivL Omega (j + 1) v⟫_ℝ

/-- Real Hilbert space structure on the `j`-th one-dimensional Sobolev stage `W^{j+1,2}(Ω)`,
agreeing definitionally with `SobolevStage.instNormedSpace`. Defined as a `def` rather than a
global instance to avoid orphan-instance pollution; register locally via
`attribute [local instance]` when needed. -/
@[instance_reducible, expose]
def instSobolevStageInnerProductSpaceReal (Omega : Opens ℝ) (j : ℕ) :
    InnerProductSpace ℝ
      (sobolevStage (mu := (volume : Measure ℝ)) (Omega := Omega) (p := 2) j).Space where
  toNormedSpace :=
    (sobolevStage (mu := (volume : Measure ℝ)) (Omega := Omega) (p := 2) j).normedSpace
  inner := sobolevStageInnerReal Omega j
  norm_sq_eq_re_inner u := by
    induction j with
    | zero =>
        let u1 : W1p (volume : Measure ℝ) Omega 2 := u
        exact norm_sq_eq_re_inner (𝕜 := ℝ) u1
    | succ j ih =>
        simp only [sobolevStageInnerReal, RCLike.re_to_real]
        have hprev : ‖Wkp.lowerOrder (j + 1) u‖ ^ 2 =
            sobolevStageInnerReal Omega j (Wkp.lowerOrder (j + 1) u) (Wkp.lowerOrder (j + 1) u) :=
          ih (Wkp.lowerOrder (j + 1) u)
        rw [← hprev, real_inner_self_eq_norm_sq, norm_scalarDerivL]
        exact Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq (j + 1) u
  conj_inner_symm u v := by
    induction j with
    | zero =>
        let u1 : W1p (volume : Measure ℝ) Omega 2 := u
        let v1 : W1p (volume : Measure ℝ) Omega 2 := v
        exact inner_conj_symm (𝕜 := ℝ) u1 v1
    | succ j ih =>
        simp only [sobolevStageInnerReal, conj_trivial]
        have hprev := ih (Wkp.lowerOrder (j + 1) u) (Wkp.lowerOrder (j + 1) v)
        simp only [conj_trivial] at hprev; rw [hprev, real_inner_comm]
  add_left u v w := by
    induction j with
    | zero =>
        let u1 : W1p (volume : Measure ℝ) Omega 2 := u
        let v1 : W1p (volume : Measure ℝ) Omega 2 := v
        let w1 : W1p (volume : Measure ℝ) Omega 2 := w
        exact inner_add_left (𝕜 := ℝ) u1 v1 w1
    | succ j ih =>
        simp only [sobolevStageInnerReal]
        have hlo : Wkp.lowerOrder (j + 1) (u + v) =
            Wkp.lowerOrder (j + 1) u + Wkp.lowerOrder (j + 1) v := by
          rw [← Wkp.lowerOrderL_apply, map_add, Wkp.lowerOrderL_apply, Wkp.lowerOrderL_apply]
        rw [hlo, map_add, ih, inner_add_left]; ring
  smul_left u v r := by
    induction j with
    | zero =>
        let u1 : W1p (volume : Measure ℝ) Omega 2 := u
        let v1 : W1p (volume : Measure ℝ) Omega 2 := v
        exact inner_smul_left (𝕜 := ℝ) u1 v1 r
    | succ j ih =>
        simp only [sobolevStageInnerReal, conj_trivial]
        have hlo : Wkp.lowerOrder (j + 1) (r • u) = r • Wkp.lowerOrder (j + 1) u := by
          rw [← Wkp.lowerOrderL_apply, map_smul, Wkp.lowerOrderL_apply]
        have hprev := ih (Wkp.lowerOrder (j + 1) u) (Wkp.lowerOrder (j + 1) v)
        simp only [conj_trivial] at hprev; rw [hlo, map_smul, hprev, real_inner_smul_left]; ring

/-- Real Hilbert space structure on one-dimensional `W^{k,2}(Ω)` for every `k : ℕ`, agreeing
definitionally with the canonical `NormedSpace ℝ` structure. Defined as a `def` rather than a
global instance; register locally via `attribute [local instance]` when needed. -/
@[instance_reducible, expose]
def instWkpInnerProductSpaceReal (Omega : Opens ℝ) :
    (k : ℕ) → InnerProductSpace ℝ (Wkp (volume : Measure ℝ) Omega 2 k)
  | 0 => inferInstance
  | k + 1 => instSobolevStageInnerProductSpaceReal Omega k

attribute [local instance] instSobolevStageInnerProductSpaceReal instWkpInnerProductSpaceReal in
/-- Orthogonal decomposition of the inner product on one-dimensional `W^{k+2,2}(Ω)` under
`Sobolev.instWkpInnerProductSpaceReal`. -/
theorem wkpInner_succ_eq (Omega : Opens ℝ) (k : ℕ)
    (u v : Wkp (volume : Measure ℝ) Omega 2 (k + 2)) :
    ⟪u, v⟫_ℝ =
      ⟪Wkp.lowerOrder (k + 1) u, Wkp.lowerOrder (k + 1) v⟫_ℝ +
        ⟪scalarDerivL Omega (k + 1) u, scalarDerivL Omega (k + 1) v⟫_ℝ := by
  change sobolevStageInnerReal Omega (k + 1) u v = _
  rw [sobolevStageInnerReal]; rfl

/-- **One-dimensional real Poincaré inequality on `W^{1,2}_0(a, b)`**: for `a < b` and
`u ∈ W^{1,2}_0(a, b)`, `‖u‖_{L²(a, b)} ≤ (b - a) * ‖u'‖_{L²(a, b)}`. -/
theorem norm_value_le_mul_norm_gradient_interval {a b : ℝ} (hab : a < b)
    {u : W1p (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hu : u ∈ w1p0Submodule (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ‖W1p.value u‖ ≤ (b - a) * ‖W1p.gradient u‖ := by
  have hL : 0 < b - a := sub_pos.2 hab
  have : IsFiniteMeasure (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
    Real.isFiniteMeasure_restrict_Ioo a b
  have hmeas : (measureUnivNNReal
      (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) : ℝ) = b - a := by
    rw [measureUnivNNReal, ENNReal.coe_toNNReal_eq_toReal, Measure.restrict_apply_univ,
      Opens.coe_mk, Real.volume_Ioo, ENNReal.toReal_ofReal hL.le]
  set N := ∫ x in a..b, ‖W1p.gradient u x‖
  have hgn : IntervalIntegrable (fun x ↦ ‖W1p.gradient u x‖) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2
      ((Lp.memLp (W1p.gradient u)).integrable one_le_two).norm
  have hbound : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖W1p.value u t‖ ≤ N := by
    filter_upwards [W1p.value_ae_eq_intervalIntegral_gradient_of_mem_w1p0Submodule hu,
      ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht]
    exact (intervalIntegral.norm_integral_le_integral_norm htI.1.le).trans
      (integral_mono_interval le_rfl htI.1.le htI.2.le (ae_of_all _ fun _ ↦ norm_nonneg _) hgn)
  have hN : N ≤ (b - a) ^ (1 - (2 : ℝ≥0∞).toReal⁻¹) * ‖W1p.gradient u‖ := by
    have h := Lp.integral_norm_le_mul_norm (W1p.gradient u)
    simp only [Measure.restrict_apply_univ, Opens.coe_mk] at h
    rwa [Real.volume_Ioo, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hL.le, one_div,
      ← integral_Ioc_eq_integral_Ioo, ← integral_of_le hab.le] at h
  refine (Lp.norm_le_of_ae_bound (integral_nonneg hab.le fun _ _ ↦ norm_nonneg _) hbound).trans ?_
  rw [hmeas]
  calc (b - a) ^ (2 : ℝ≥0∞).toReal⁻¹ * N
      ≤ (b - a) ^ (2 : ℝ≥0∞).toReal⁻¹ *
          ((b - a) ^ (1 - (2 : ℝ≥0∞).toReal⁻¹) * ‖W1p.gradient u‖) :=
        mul_le_mul_of_nonneg_left hN (by positivity)
    _ = (b - a) * ‖W1p.gradient u‖ := by
        rw [← mul_assoc, ← Real.rpow_add hL, add_sub_cancel, Real.rpow_one]

/-- **One-dimensional real first-order integration by parts**: for any open set `Ω ⊆ ℝ`,
`u ∈ W^{1,2}_0(Ω)`, and `v ∈ W^{1,2}(Ω)`,
`⟪W1p.value u, W1p.gradient v⟫_{L²(Ω)} = -⟪W1p.gradient u, W1p.value v⟫_{L²(Ω)}`. -/
theorem inner_value_gradient_eq_neg_of_mem_w1p0Submodule {Omega : Opens ℝ}
    {u : W1p (volume : Measure ℝ) Omega 2}
    (hu : u ∈ w1p0Submodule (volume : Measure ℝ) Omega 2)
    (v : W1p (volume : Measure ℝ) Omega 2) :
    ⟪W1p.value u, W1p.gradient v⟫_ℝ = -⟪W1p.gradient u, W1p.value v⟫_ℝ := by
  have hclosed : IsClosed {w : W1p (volume : Measure ℝ) Omega 2 |
      ⟪W1p.value w, W1p.gradient v⟫_ℝ = -⟪W1p.gradient w, W1p.value v⟫_ℝ} :=
    isClosed_eq ((W1p.value.continuous).inner continuous_const)
      (((W1p.gradient.continuous).inner continuous_const).neg)
  have hmem : u ∈ {w : W1p (volume : Measure ℝ) Omega 2 |
      ⟪W1p.value w, W1p.gradient v⟫_ℝ = -⟪W1p.gradient w, W1p.value v⟫_ℝ} := by
    refine w1p0Submodule_subset_of_isClosed hclosed (fun φ ↦ ?_) hu
    simp only [Set.mem_ofPred_eq, W1p.value_ofTestFunctionₗ, W1p.gradient_ofTestFunctionₗ,
      L2.inner_def, RCLike.inner_apply, conj_trivial]
    have hibp := ((W1p.hasWeakFDerivOn v).hasWeakLineDerivOn
      (1 : ℝ)).integral_lineDeriv_smul_eq_neg_integral_smul φ
    have hL : ∫ x in Omega, W1p.gradient v x * testFunctionLp (mu := volume) 2 φ x =
        ∫ x, (φ : ℝ → ℝ) x * W1p.gradient v x := by
      rw [← MeasureTheory.integral_indicator Omega.isOpen.measurableSet]
      refine integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' Omega.isOpen.measurableSet).1
        (testFunctionLp_apply_ae (mu := volume) 2 φ)] with x hx
      by_cases hxΩ : x ∈ (Omega : Set ℝ)
      · rw [indicator_of_mem hxΩ, hx hxΩ, mul_comm]
      · rw [indicator_of_notMem hxΩ,
          image_eq_zero_of_notMem_tsupport fun h ↦ hxΩ (φ.tsupport_subset h), zero_mul]
    have hR : ∫ x in Omega, W1p.value v x * gradientTestFunctionLp (mu := volume) 2 φ x =
        ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 * W1p.value v x := by
      rw [← MeasureTheory.integral_indicator Omega.isOpen.measurableSet]
      refine integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' Omega.isOpen.measurableSet).1
        (gradientTestFunctionLp_apply_ae (mu := volume) 2 φ)] with x hx
      by_cases hxΩ : x ∈ (Omega : Set ℝ)
      · rw [indicator_of_mem hxΩ, hx hxΩ, mul_comm]
        congr 1
        rw [((φ.contDiff.differentiable (by simp)) x).lineDeriv_eq_fderiv, _root_.gradient]
        simpa using (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := (1 : ℝ))
          (y := fderiv ℝ (φ : ℝ → ℝ) x))
      · rw [indicator_of_notMem hxΩ,
          lineDeriv_of_notMem_tsupport (fun h ↦ hxΩ (φ.tsupport_subset h)) 1, zero_mul]
    rw [hL, hR]
    simp only [innerSL_apply_apply, RCLike.inner_apply, conj_trivial, one_mul, smul_eq_mul] at hibp
    linarith
  simpa only [Set.mem_ofPred_eq] using hmem

/-! ### Section 2: Trace characterization of `W^{2,2}_0(a, b)` and real biharmonic surjectivity -/

/-- A globally `C¹` real function `g` with continuous derivative `g'` has weak line derivative `g'`
in direction `1` on every open interval `(a, b)`. -/
theorem hasWeakLineDerivOn_of_continuous_hasDerivAt {a b : ℝ} {g g' : ℝ → ℝ}
    (hg : Continuous g) (hg' : Continuous g') (hd : ∀ t, HasDerivAt g (g' t) t) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ g g' 1 :=
  hasWeakLineDerivOn_of_hasLineDerivAt
    (hg.continuousOn.locallyIntegrableOn measurableSet_Ioo)
    (hg'.continuousOn.locallyIntegrableOn measurableSet_Ioo) fun x _ ↦ by
      simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
        (hd x).hasFDerivAt.hasLineDerivAt (1 : ℝ)

section RealW220AndBiharmonic

private lemma exists_testFunction_integral_one {a b : ℝ} (hab : a < b) :
    ∃ ψ : 𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ), ∫ t in a..b, (ψ : ℝ → ℝ) t = 1 := by
  have hr : 0 < (b - a) / 4 := by linarith
  let bump : ContDiffBump ((a + b) / 2) :=
    ⟨((b - a) / 4) / 2, (b - a) / 4, half_pos hr, half_lt_self hr⟩
  let f : ℝ → ℝ := bump.normed volume
  have hts : tsupport f ⊆ Ioo a b := by
    rw [bump.tsupport_normed_eq]; intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
    change -((b - a) / 4) ≤ x - (a + b) / 2 ∧ x - (a + b) / 2 ≤ (b - a) / 4 at hx
    exact ⟨by linarith, by linarith⟩
  refine ⟨⟨f, bump.contDiff_normed, bump.hasCompactSupport_normed, hts⟩, ?_⟩
  rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
  have heq : ∫ t in Ioo a b, f t = ∫ t, f t := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Ioo a b
    · rw [indicator_of_mem ht]
    · rw [indicator_of_notMem ht,
        image_eq_zero_of_notMem_tsupport fun h ↦ ht (hts h)]
  exact heq.trans bump.integral_normed

private def primitiveTestFunction {a b : ℝ} (hab : a < b)
    (φ : 𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ))
    (h0 : ∫ t in a..b, (φ : ℝ → ℝ) t = 0) :
    𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ) :=
  let F : ℝ → ℝ := fun x ↦ ∫ t in a..x, (φ : ℝ → ℝ) t
  have hF_hasDeriv : ∀ x, HasDerivAt F ((φ : ℝ → ℝ) x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (φ.contDiff.continuous.intervalIntegrable a x)
      (φ.contDiff.continuous.stronglyMeasurableAtFilter (volume : Measure ℝ) (𝓝 x))
      φ.contDiff.continuous.continuousAt
  have hF_smooth : ContDiff ℝ ∞ F := contDiff_infty_iff_deriv.mpr
    ⟨fun x ↦ (hF_hasDeriv x).differentiableAt, (funext fun x ↦ (hF_hasDeriv x).deriv) ▸ φ.contDiff⟩
  have hsupp_sub : ∃ c d, a < c ∧ d < b ∧ tsupport (φ : ℝ → ℝ) ⊆ Icc c d := by
    by_cases hne : (tsupport (φ : ℝ → ℝ)).Nonempty
    · obtain ⟨c, hc_mem, hc_min⟩ := φ.hasCompactSupport.exists_isMinOn hne continuousOn_id
      obtain ⟨d, hd_mem, hd_max⟩ := φ.hasCompactSupport.exists_isMaxOn hne continuousOn_id
      exact ⟨c, d, (φ.tsupport_subset hc_mem).1, (φ.tsupport_subset hd_mem).2,
        fun x hx ↦ ⟨hc_min hx, hd_max hx⟩⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨(a + b) / 2, (a + b) / 2, by linarith, by linarith, by simp [hne]⟩
  have hts_F : tsupport F ⊆ Ioo a b := by
    obtain ⟨c, d, hac, hdb, hsub⟩ := hsupp_sub
    have hzero_out : ∀ x, x ∉ Icc c d → F x = 0 := fun x hx ↦ by
      rcases lt_or_ge x c with hxc | hcx
      · refine (intervalIntegral.integral_congr fun s hs ↦ ?_).trans integral_zero
        exact image_eq_zero_of_notMem_tsupport fun h ↦ by
          have hs' := hsub h
          rcases le_total a x with hax | hxa
          · rw [uIcc_of_le hax] at hs; linarith [hs.2, hs'.1]
          · rw [uIcc_of_ge hxa] at hs; linarith [hs.2, hs'.1]
      · have hdx : d < x := lt_of_not_ge fun h ↦ hx ⟨hcx, h⟩
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (φ.contDiff.continuous.intervalIntegrable (μ := (volume : Measure ℝ)) a b)
          (φ.contDiff.continuous.intervalIntegrable (μ := (volume : Measure ℝ)) b x)
        have htail : ∫ s in b..x, (φ : ℝ → ℝ) s = 0 := by
          refine (intervalIntegral.integral_congr fun s hs ↦ ?_).trans integral_zero
          exact image_eq_zero_of_notMem_tsupport fun h ↦ by
            have hs' := hsub h
            rcases le_total b x with hbx | hxb
            · rw [uIcc_of_le hbx] at hs; linarith [hs.1, hs'.2]
            · rw [uIcc_of_ge hxb] at hs; linarith [hs.1, hs'.2]
        change ∫ s in a..x, (φ : ℝ → ℝ) s = 0
        rw [← hsplit, h0, htail, add_zero]
    have hsup : Function.support F ⊆ Icc c d := fun x hx ↦ by
      by_contra hnot; exact hx (hzero_out x hnot)
    exact (closure_minimal hsup isClosed_Icc).trans fun x hx ↦
      ⟨hac.trans_le hx.1, hx.2.trans_lt hdb⟩
  ⟨F, hF_smooth, isCompact_Icc.of_isClosed_subset (isClosed_tsupport F)
    (hts_F.trans Ioo_subset_Icc_self), hts_F⟩

private lemma deriv_primitiveTestFunction {a b : ℝ} (hab : a < b)
    (φ : 𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ))
    (h0 : ∫ t in a..b, (φ : ℝ → ℝ) t = 0) (x : ℝ) :
    deriv (primitiveTestFunction hab φ h0 : ℝ → ℝ) x = φ x := by
  change deriv (fun y ↦ ∫ t in a..y, (φ : ℝ → ℝ) t) x = φ x
  exact (intervalIntegral.integral_hasDerivAt_right (φ.contDiff.continuous.intervalIntegrable a x)
    (φ.contDiff.continuous.stronglyMeasurableAtFilter volume (𝓝 x))
    φ.contDiff.continuous.continuousAt).deriv

private lemma grad_eq_deriv_real {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    _root_.gradient f x = deriv f x := by
  rw [_root_.gradient, hf.hasDerivAt.hasFDerivAt.fderiv]
  simpa using InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := (1 : ℝ))
    (y := ContinuousLinearMap.toSpanSingleton ℝ (deriv f x))

private lemma mem_w1p0Submodule_iteratedDerivToW1pL_of_mem_wkp0 {a b : ℝ}
    {w : Wkp (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    (hw : w ∈ wkp0Submodule (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2 2) :
    iteratedDerivToW1pL ⟨Ioo a b, isOpen_Ioo⟩ 0 w ∈
      w1p0Submodule (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2 := by
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  have hcl : IsClosed {u : Wkp (volume : Measure ℝ) Ω 2 2 |
      iteratedDerivToW1pL Ω 0 u ∈ w1p0Submodule (volume : Measure ℝ) Ω 2} :=
    (w1p0Submodule (volume : Measure ℝ) Ω 2).isClosed.preimage
      (iteratedDerivToW1pL Ω 0).continuous
  refine wkp0Submodule_subset_of_isClosed 2 hcl (fun φ ↦ ?_) hw
  let φ' : 𝓓(Ω, ℝ) := ⟨deriv (φ : ℝ → ℝ), (contDiff_infty_iff_deriv.mp φ.contDiff).2,
    φ.hasCompactSupport.deriv,
    (tsupport_deriv_subset (f := (φ : ℝ → ℝ))).trans φ.tsupport_subset⟩
  have heq : iteratedDerivToW1pL Ω 0 (Wkp.ofTestFunctionₗ 2 φ) =
      W1p.ofTestFunctionₗ (volume : Measure ℝ) Ω 2 φ' := W1p.ext_value <| by
    rw [value_iteratedDerivToW1pL, Wkp.lowerOrder_ofTestFunctionₗ, scalarDerivL_zero]
    have h1 : Wkp.ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) 1 φ =
        W1p.ofTestFunctionₗ (volume : Measure ℝ) Ω 2 φ :=
      congrFun (congrArg DFunLike.coe (Wkp.ofTestFunctionₗ_one (mu := volume) (Omega := Ω)
        (p := 2))) φ
    change W1p.gradient (Wkp.ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) 1 φ) = _
    rw [h1, W1p.gradient_ofTestFunctionₗ, W1p.value_ofTestFunctionₗ]
    apply Lp.ext
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ,
      testFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ'] with x h1 h2
    rw [h1, h2]; exact grad_eq_deriv_real ((φ.contDiff.differentiable (by simp)) x)
  rw [Set.mem_ofPred_eq, heq]; exact W1p.ofTestFunctionₗ_mem_w1p0Submodule φ'

private lemma abs_integral_testFunction_le_of_mem_w1p0 {a b : ℝ} (hab : a < b)
    {w : Wkp (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    (hw0 : Wkp.firstOrder 1 w ∈ w1p0Submodule (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (φ : 𝓓((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ), ℝ)) :
    |∫ t in a..b, (φ : ℝ → ℝ) t| ≤
      (b - a) ^ (1 / 2 : ℝ) *
        ‖iteratedDerivToW1pL ⟨Ioo a b, isOpen_Ioo⟩ 0 w -
          W1p.ofTestFunctionₗ volume ⟨Ioo a b, isOpen_Ioo⟩ 2 φ‖ := by
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  have hL : 0 < b - a := sub_pos.2 hab
  have hw'_int : ∫ t in a..b, (W1p.value (iteratedDerivToW1pL Ω 0 w) : ℝ → ℝ) t = 0 := by
    rw [value_iteratedDerivToW1pL, scalarDerivL_zero, ← Wkp.firstOrder_one]
    exact W1p.intervalIntegral_gradient_eq_zero_of_mem_w1p0Submodule hab.le hw0
  set d_val : Lp ℝ 2 (volume.restrict (Ioo a b)) :=
    W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ - iteratedDerivToW1pL Ω 0 w)
  have hc_eq : ∫ t in a..b, (d_val : ℝ → ℝ) t = ∫ t in a..b, (φ : ℝ → ℝ) t := by
    have hdiff_ae : (d_val : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        fun t ↦ (φ : ℝ → ℝ) t - (W1p.value (iteratedDerivToW1pL Ω 0 w) : ℝ → ℝ) t := by
      have hv : d_val = W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ) -
          W1p.value (iteratedDerivToW1pL Ω 0 w) := by
        rw [show d_val = W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ -
            iteratedDerivToW1pL Ω 0 w) from rfl, map_sub]
      rw [hv]
      filter_upwards [Lp.coeFn_sub (W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ))
          (W1p.value (iteratedDerivToW1pL Ω 0 w)),
        W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) φ] with t h1 h2
      rw [h1, Pi.sub_apply, h2]
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo,
      integral_congr_ae hdiff_ae, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hab.le,
      intervalIntegral.integral_sub (φ.contDiff.continuous.intervalIntegrable a b)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2
          ((Lp.memLp _).integrable one_le_two)), hw'_int, sub_zero]
  have hL1 : ∫ t in a..b, ‖(d_val : ℝ → ℝ) t‖ ≤ (b - a) ^ (1 / 2 : ℝ) * ‖d_val‖ := by
    have h := Lp.integral_norm_le_mul_norm d_val
    simp only [Measure.restrict_apply_univ] at h
    have hpow : (1 : ℝ) - 1 / (2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
    rwa [Real.volume_Ioo, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hL.le, hpow,
      ← integral_Ioc_eq_integral_Ioo, ← integral_of_le hab.le] at h
  calc |∫ t in a..b, (φ : ℝ → ℝ) t| = ‖∫ t in a..b, (d_val : ℝ → ℝ) t‖ := by
        rw [← hc_eq, Real.norm_eq_abs]
    _ ≤ ∫ t in a..b, ‖(d_val : ℝ → ℝ) t‖ :=
        intervalIntegral.norm_integral_le_integral_norm hab.le
    _ ≤ (b - a) ^ (1 / 2 : ℝ) * ‖d_val‖ := hL1
    _ ≤ (b - a) ^ (1 / 2 : ℝ) *
        ‖W1p.ofTestFunctionₗ volume Ω 2 φ - iteratedDerivToW1pL Ω 0 w‖ :=
        mul_le_mul_of_nonneg_left (W1p.norm_value_le _) (by positivity)
    _ = (b - a) ^ (1 / 2 : ℝ) *
        ‖iteratedDerivToW1pL Ω 0 w - W1p.ofTestFunctionₗ volume Ω 2 φ‖ := by
        rw [norm_sub_rev]

private lemma norm_two_le_of_firstOrder_mem_w1p0 {a b : ℝ} (hab : a < b)
    {diffW : Wkp (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    (hdiff0 : Wkp.firstOrder 1 diffW ∈ w1p0Submodule (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2) :
    ‖diffW‖ ≤ (1 + (b - a)) * ‖iteratedDerivToW1pL ⟨Ioo a b, isOpen_Ioo⟩ 0 diffW‖ := by
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  have hL : 0 < b - a := sub_pos.2 hab
  have hval_le : ‖W1p.value (Wkp.firstOrder 1 diffW)‖ ≤
      (b - a) * ‖iteratedDerivToW1pL Ω 0 diffW‖ := by
    refine (norm_value_le_mul_norm_gradient_interval hab hdiff0).trans
      (mul_le_mul_of_nonneg_left ?_ hL.le)
    rw [Wkp.firstOrder_one, ← scalarDerivL_zero, ← value_iteratedDerivToW1pL Ω 0 diffW]
    exact W1p.norm_value_le _
  have hlo_sq : ‖Wkp.lowerOrder 1 diffW‖ ^ 2 =
      ‖W1p.value (Wkp.firstOrder 1 diffW)‖ ^ 2 +
        ‖W1p.gradient (Wkp.lowerOrder 1 diffW)‖ ^ 2 := by
    have h := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (Wkp.firstOrder 1 diffW)
    rw [Wkp.firstOrder_one] at h ⊢
    exact h
  have hsq : ‖diffW‖ ^ 2 =
      ‖W1p.value (Wkp.firstOrder 1 diffW)‖ ^ 2 + ‖iteratedDerivToW1pL Ω 0 diffW‖ ^ 2 := by
    rw [Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 diffW, hlo_sq,
      W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (iteratedDerivToW1pL Ω 0 diffW),
      value_iteratedDerivToW1pL, gradient_iteratedDerivToW1pL,
      scalarDerivL_zero, norm_scalarDerivL]; ring
  have hsq_le : ‖diffW‖ ^ 2 ≤ ((1 + (b - a)) * ‖iteratedDerivToW1pL Ω 0 diffW‖) ^ 2 := by
    rw [hsq]
    have hv2 := pow_le_pow_left₀ (norm_nonneg _) hval_le 2
    rw [mul_pow] at hv2; nlinarith [sq_nonneg ‖iteratedDerivToW1pL Ω 0 diffW‖]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_le

/-- **Exact characterization of `W^{2,2}_0(a, b)` via first-order zero boundary spaces.**
For `a < b`, `w ∈ W^{2,2}(a, b)` belongs to `W^{2,2}_0(a, b)` if and only if both
`w ∈ W^{1,2}_0(a, b)` and `w' ∈ W^{1,2}_0(a, b)`. -/
theorem mem_wkp0Submodule_two_Ioo_iff {a b : ℝ} (hab : a < b)
    (w : Wkp (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2 2) :
    w ∈ wkp0Submodule (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2 2 ↔
      Wkp.firstOrder 1 w ∈ w1p0Submodule (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2 ∧
      iteratedDerivToW1pL ⟨Ioo a b, isOpen_Ioo⟩ 0 w ∈
        w1p0Submodule (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2 := by
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  constructor
  · intro hw
    refine ⟨?_, mem_w1p0Submodule_iteratedDerivToW1pL_of_mem_wkp0 hw⟩
    have h1 : Wkp.lowerOrder 1 w ∈ wkp0Submodule (volume : Measure ℝ) Ω 2 1 :=
      Wkp.lowerOrder_mem_wkp0Submodule 1 hw
    rw [wkp0Submodule_one] at h1
    exact (Wkp.firstOrder_one w).symm ▸ h1
  · rintro ⟨hw0, hw'0⟩
    have hmem_cl : iteratedDerivToW1pL Ω 0 w ∈
        closure (Set.range (W1p.ofTestFunctionₗ (volume : Measure ℝ) Ω 2)) := by
      rwa [← coe_w1p0Submodule]
    rw [Metric.mem_closure_iff] at hmem_cl
    obtain ⟨ψ, hψ_int⟩ := exists_testFunction_integral_one hab
    have hL : 0 < b - a := sub_pos.2 hab
    set hψ_w1p : W1p (volume : Measure ℝ) Ω 2 := W1p.ofTestFunctionₗ (volume : Measure ℝ) Ω 2 ψ
    have hgoal : w ∈ closure (Set.range
        (Wkp.ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) 2)) := by
      rw [Metric.mem_closure_iff]; intro ε hε
      set C_ψ : ℝ := 1 + (b - a) ^ (1 / 2 : ℝ) * ‖hψ_w1p‖
      set K : ℝ := (1 + (b - a)) * C_ψ
      have hK_pos : 0 < K := by positivity
      obtain ⟨_, ⟨φ, rfl⟩, hdist⟩ := hmem_cl (ε / (2 * K)) (by positivity)
      set c : ℝ := ∫ t in a..b, (φ : ℝ → ℝ) t
      let η : 𝓓(Ω, ℝ) := φ - c • ψ
      have hη_int : ∫ t in a..b, (η : ℝ → ℝ) t = 0 := by
        have h1 : (η : ℝ → ℝ) = fun t ↦ (φ : ℝ → ℝ) t - c * (ψ : ℝ → ℝ) t :=
          funext fun t ↦ by simp [η]
        rw [h1, intervalIntegral.integral_sub (φ.contDiff.continuous.intervalIntegrable a b)
          ((ψ.contDiff.continuous.intervalIntegrable a b).const_mul c),
          intervalIntegral.integral_const_mul, hψ_int, mul_one, sub_self]
      let Φ : 𝓓(Ω, ℝ) := primitiveTestFunction hab η hη_int
      refine ⟨Wkp.ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) 2 Φ, ⟨Φ, rfl⟩, ?_⟩
      have hΦ_lo : Wkp.firstOrder 1 (Wkp.ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) 2 Φ) =
          W1p.ofTestFunctionₗ (volume : Measure ℝ) Ω 2 Φ := by
        rw [Wkp.firstOrder_one, Wkp.lowerOrder_ofTestFunctionₗ]
        exact congrFun (congrArg DFunLike.coe
          (Wkp.ofTestFunctionₗ_one (mu := volume) (Omega := Ω) (p := 2))) Φ
      have hΦ_deriv : iteratedDerivToW1pL Ω 0 (Wkp.ofTestFunctionₗ 2 Φ) =
          W1p.ofTestFunctionₗ (volume : Measure ℝ) Ω 2 η := W1p.ext_value <| by
        rw [value_iteratedDerivToW1pL, scalarDerivL_zero]
        have hlo : Wkp.lowerOrder 1 (Wkp.ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) 2 Φ) =
            W1p.ofTestFunctionₗ (volume : Measure ℝ) Ω 2 Φ :=
          (Wkp.firstOrder_one _).symm.trans hΦ_lo
        change W1p.gradient (Wkp.lowerOrder 1 (Wkp.ofTestFunctionₗ 2 Φ)) = _
        rw [hlo, W1p.gradient_ofTestFunctionₗ, W1p.value_ofTestFunctionₗ]
        apply Lp.ext
        filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 Φ,
          testFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 η] with x h1 h2
        rw [h1, h2]
        exact (grad_eq_deriv_real ((Φ.contDiff.differentiable (by simp)) x)).trans
          (deriv_primitiveTestFunction hab η hη_int x)
      set err : ℝ := ‖iteratedDerivToW1pL Ω 0 w - W1p.ofTestFunctionₗ volume Ω 2 φ‖
      have hc_bound : |c| ≤ (b - a) ^ (1 / 2 : ℝ) * err :=
        abs_integral_testFunction_le_of_mem_w1p0 hab hw0 φ
      set diffW : Wkp (volume : Measure ℝ) Ω 2 2 := w - Wkp.ofTestFunctionₗ 2 Φ
      have hdiff_deriv : ‖iteratedDerivToW1pL Ω 0 diffW‖ ≤ C_ψ * err := by
        have hsplit : iteratedDerivToW1pL Ω 0 diffW =
            (iteratedDerivToW1pL Ω 0 w - W1p.ofTestFunctionₗ volume Ω 2 φ) + c • hψ_w1p := by
          simp only [diffW, map_sub, hΦ_deriv, η, map_smul, hψ_w1p]; abel
        rw [hsplit]
        have h1 : |c| * ‖hψ_w1p‖ ≤ ((b - a) ^ (1 / 2 : ℝ) * err) * ‖hψ_w1p‖ :=
          mul_le_mul_of_nonneg_right hc_bound (norm_nonneg _)
        calc ‖(iteratedDerivToW1pL Ω 0 w - W1p.ofTestFunctionₗ volume Ω 2 φ) + c • hψ_w1p‖
            ≤ err + ‖c • hψ_w1p‖ := norm_add_le _ _
          _ = err + |c| * ‖hψ_w1p‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ err + ((b - a) ^ (1 / 2 : ℝ) * err) * ‖hψ_w1p‖ := by linarith
          _ = C_ψ * err := by dsimp only [C_ψ]; ring
      have hdiff0 : Wkp.firstOrder 1 diffW ∈ w1p0Submodule (volume : Measure ℝ) Ω 2 := by
        have hlo : Wkp.firstOrder 1 diffW =
            Wkp.firstOrder 1 w - W1p.ofTestFunctionₗ volume Ω 2 Φ := by
          rw [← Wkp.firstOrderL_apply, map_sub, Wkp.firstOrderL_apply, Wkp.firstOrderL_apply,
            hΦ_lo]
        rw [hlo]
        exact (w1p0Submodule volume Ω 2).toSubmodule.sub_mem hw0
          (W1p.ofTestFunctionₗ_mem_w1p0Submodule Φ)
      rw [dist_eq_norm] at hdist ⊢
      calc ‖diffW‖ ≤ (1 + (b - a)) * ‖iteratedDerivToW1pL Ω 0 diffW‖ :=
            norm_two_le_of_firstOrder_mem_w1p0 hab hdiff0
        _ ≤ (1 + (b - a)) * (C_ψ * err) := mul_le_mul_of_nonneg_left hdiff_deriv (by positivity)
        _ = K * err := by dsimp only [K]; ring
        _ < K * (ε / (2 * K)) := mul_lt_mul_of_pos_left hdist hK_pos
        _ = ε / 2 := by field_simp
        _ < ε := half_lt_self hε
    rwa [← coe_wkp0Submodule] at hgoal

/-- **Endpoint-trace characterization of `W^{2,2}_0(a, b)`.**
For `a < b`, `w ∈ W^{2,2}(a, b)` belongs to `W^{2,2}_0(a, b)` if and only if the endpoint traces of
both `w` and its weak derivative `w'` vanish at `a` and `b`. -/
theorem mem_wkp0Submodule_two_Ioo_iff_trace {a b : ℝ} (hab : a < b)
    (w : Wkp (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2 2) :
    w ∈ wkp0Submodule (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2 2 ↔
      W1p.intervalTraceL hab (Wkp.firstOrder 1 w) = 0 ∧
      W1p.intervalTraceL hab (Wkp.derivW1pL a b 2 w) = 0 := by
  rw [mem_wkp0Submodule_two_Ioo_iff hab, iteratedDerivToW1pL_zero_eq_derivW1pL a b w,
    W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (p := 2) ENNReal.ofNat_ne_top hab,
    W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (p := 2) ENNReal.ofNat_ne_top hab]

/-- Assemble `w ∈ W^{4,2}(a, b)` from a chain of four scalar weak derivatives in `L²(a, b; ℝ)`. -/
theorem exists_four_of_weakChain {a b : ℝ} {u₀ u₁ u₂ u₃ u₄ : ℝ → ℝ}
    (hm₀ : MemLp u₀ 2 (volume.restrict (Ioo a b)))
    (hm₁ : MemLp u₁ 2 (volume.restrict (Ioo a b)))
    (hm₂ : MemLp u₂ 2 (volume.restrict (Ioo a b)))
    (hm₃ : MemLp u₃ 2 (volume.restrict (Ioo a b)))
    (hm₄ : MemLp u₄ 2 (volume.restrict (Ioo a b)))
    (hd₀ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u₀ u₁ 1)
    (hd₁ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u₁ u₂ 1)
    (hd₂ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u₂ u₃ 1)
    (hd₃ : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ u₃ u₄ 1) :
    ∃ w : Wkp (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2 4,
      (Wkp.value 4 w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] u₀ ∧
      (W1p.value (iteratedDerivToW1pL ⟨Ioo a b, isOpen_Ioo⟩ 0
        (Wkp.lowerOrder 2 (Wkp.lowerOrder 3 w))) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] u₁ ∧
      (scalarDerivL ⟨Ioo a b, isOpen_Ioo⟩ 3 w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] u₄ := by
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  have hF₁ : HasWeakFDerivOn (volume : Measure ℝ) Ω (hm₀.toLp u₀)
      (fun x ↦ innerSL ℝ (hm₁.toLp u₁ x)) := hasWeakFDerivOn_iff.2 fun v ↦ by
    have hv := hd₀.smul_direction v; simp only [smul_eq_mul, mul_one] at hv
    refine (hv.congr_ae hm₀.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hm₁.coeFn_toLp] with x hx; simp [Pi.smul_apply, smul_eq_mul, hx]
  let w₁_raw : W1p (volume : Measure ℝ) Ω 2 := W1p.mk (hm₀.toLp u₀) (hm₁.toLp u₁) hF₁
  let w₁ : Wkp (volume : Measure ℝ) Ω 2 1 := w₁_raw
  have hw₁_d : (scalarDerivL Ω 0 w₁ : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] u₁ := by
    rw [scalarDerivL_zero]
    have hg : W1p.gradient w₁_raw = hm₁.toLp u₁ := W1p.gradient_mk _ _ _
    exact hg.symm ▸ hm₁.coeFn_toLp
  have hwd₁ : HasWeakLineDerivOn volume Ω (scalarDerivL Ω 0 w₁) (hm₂.toLp u₂) 1 :=
    (hd₁.congr_ae hw₁_d.symm).congr_ae_deriv hm₂.coeFn_toLp.symm
  let w₂ : Wkp (volume : Measure ℝ) Ω 2 2 := mkScalar Ω 0 w₁ (hm₂.toLp u₂) hwd₁
  have hwd₂ : HasWeakLineDerivOn volume Ω (scalarDerivL Ω 1 w₂) (hm₃.toLp u₃) 1 := by
    rw [scalarDerivL_mkScalar]
    exact (hd₂.congr_ae hm₂.coeFn_toLp.symm).congr_ae_deriv hm₃.coeFn_toLp.symm
  let w₃ : Wkp (volume : Measure ℝ) Ω 2 3 := mkScalar Ω 1 w₂ (hm₃.toLp u₃) hwd₂
  have hwd₃ : HasWeakLineDerivOn volume Ω (scalarDerivL Ω 2 w₃) (hm₄.toLp u₄) 1 := by
    rw [scalarDerivL_mkScalar]
    exact (hd₃.congr_ae hm₃.coeFn_toLp.symm).congr_ae_deriv hm₄.coeFn_toLp.symm
  let w₄ : Wkp (volume : Measure ℝ) Ω 2 4 := mkScalar Ω 2 w₃ (hm₄.toLp u₄) hwd₃
  refine ⟨w₄, ?_, ?_, ?_⟩
  · rw [Wkp.value_succ, lowerOrder_mkScalar, Wkp.value_succ, lowerOrder_mkScalar,
      Wkp.value_succ, lowerOrder_mkScalar, Wkp.value_one]
    have hv : W1p.value w₁_raw = hm₀.toLp u₀ := W1p.value_mk _ _ _
    exact hv.symm ▸ hm₀.coeFn_toLp
  · rw [lowerOrder_mkScalar, lowerOrder_mkScalar, value_iteratedDerivToW1pL,
      lowerOrder_mkScalar]; exact hw₁_d
  · rw [scalarDerivL_mkScalar]; exact hm₄.coeFn_toLp

/-- **One-dimensional real clamped biharmonic surjectivity (`w'''' = f` with `w ∈ W^{2,2}_0`).**
For every `a < b` and `f ∈ L²(a, b; ℝ)`, there exists `w ∈ W^{4,2}(a, b)` whose second-order
projection lies in `W^{2,2}_0(a, b)` and whose fourth scalar weak derivative equals `f`. -/
theorem exists_four_mem_wkp0Submodule_and_scalarDerivL_eq {a b : ℝ} (hab : a < b)
    (f : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    ∃ w : Wkp (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2 4,
      Wkp.lowerOrder 2 (Wkp.lowerOrder 3 w) ∈
        wkp0Submodule (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2 2 ∧
      scalarDerivL ⟨Ioo a b, isOpen_Ioo⟩ 3 w = f := by
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  have hL : 0 < b - a := sub_pos.2 hab
  have hfi : IntegrableOn (f : ℝ → ℝ) (Ioo a b) volume := (Lp.memLp f).integrable one_le_two
  set F₁ : ℝ → ℝ := fun t ↦ ∫ s in a..t, (f : ℝ → ℝ) s
  have hF₁c : ContinuousOn F₁ (Icc a b) :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hfi
      (left_mem_Icc.2 hab.le)
  have hF₁i : IntegrableOn F₁ (Ioo a b) volume := hF₁c.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  set F₂ : ℝ → ℝ := fun t ↦ ∫ s in a..t, F₁ s
  have hF₂c : ContinuousOn F₂ (Icc a b) :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hF₁i
      (left_mem_Icc.2 hab.le)
  have hF₂i : IntegrableOn F₂ (Ioo a b) volume := hF₂c.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  set F₃ : ℝ → ℝ := fun t ↦ ∫ s in a..t, F₂ s
  have hF₃c : ContinuousOn F₃ (Icc a b) :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hF₂i
      (left_mem_Icc.2 hab.le)
  have hF₃i : IntegrableOn F₃ (Ioo a b) volume := hF₃c.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  set F₄ : ℝ → ℝ := fun t ↦ ∫ s in a..t, F₃ s
  have hF₄c : ContinuousOn F₄ (Icc a b) :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hF₃i
      (left_mem_Icc.2 hab.le)
  set L : ℝ := b - a
  set c₂ : ℝ := (6 * F₄ b - 2 * L * F₃ b) / L ^ 2
  set c₃ : ℝ := (6 * L * F₃ b - 12 * F₄ b) / L ^ 3
  set u₀ : ℝ → ℝ := fun t ↦ F₄ t - c₂ * (t - a) ^ 2 / 2 - c₃ * (t - a) ^ 3 / 6
  set u₁ : ℝ → ℝ := fun t ↦ F₃ t - c₂ * (t - a) - c₃ * (t - a) ^ 2 / 2
  set u₂ : ℝ → ℝ := fun t ↦ F₂ t - c₂ - c₃ * (t - a)
  set u₃ : ℝ → ℝ := fun t ↦ F₁ t - c₃
  have hmemLp_of_cont : ∀ g : ℝ → ℝ, ContinuousOn g (Icc a b) →
      MemLp g 2 (volume.restrict (Ioo a b)) := fun g hg ↦
    hg.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2
  have hu₀c : ContinuousOn u₀ (Icc a b) :=
    (hF₄c.sub (by fun_prop : Continuous fun t : ℝ ↦ c₂ * (t - a) ^ 2 / 2).continuousOn).sub
      (by fun_prop : Continuous fun t : ℝ ↦ c₃ * (t - a) ^ 3 / 6).continuousOn
  have hu₁c : ContinuousOn u₁ (Icc a b) :=
    (hF₃c.sub (by fun_prop : Continuous fun t : ℝ ↦ c₂ * (t - a)).continuousOn).sub
      (by fun_prop : Continuous fun t : ℝ ↦ c₃ * (t - a) ^ 2 / 2).continuousOn
  have hu₂c : ContinuousOn u₂ (Icc a b) :=
    (hF₂c.sub continuousOn_const).sub
      (by fun_prop : Continuous fun t : ℝ ↦ c₃ * (t - a)).continuousOn
  have hu₃c : ContinuousOn u₃ (Icc a b) := hF₁c.sub continuousOn_const
  have hd0 : HasWeakLineDerivOn volume Ω u₀ u₁ 1 := by
    have hp1 : HasWeakLineDerivOn volume Ω
        (fun t ↦ c₂ * (t - a) ^ 2 / 2 + c₃ * (t - a) ^ 3 / 6)
        (fun t ↦ c₂ * (t - a) + c₃ * (t - a) ^ 2 / 2) 1 :=
      Sobolev.hasWeakLineDerivOn_of_continuous_hasDerivAt (by fun_prop) (by fun_prop) fun t ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ c₂ * (s - a) ^ 2 / 2) (c₂ * (t - a)) t := by
          convert (((hasDerivAt_id' t).sub_const a).pow 2 |>.const_mul c₂ |>.div_const 2) using 1
          ring
        have h2 : HasDerivAt (fun s : ℝ ↦ c₃ * (s - a) ^ 3 / 6) (c₃ * (t - a) ^ 2 / 2) t := by
          convert (((hasDerivAt_id' t).sub_const a).pow 3 |>.const_mul c₃ |>.div_const 6) using 1
          ring
        exact h1.add h2
    refine ((hasWeakLineDerivOn_intervalIntegral_left hF₃i).sub hp1).congr_ae
      (Eventually.of_forall fun t ↦ by dsimp only [u₀, Pi.sub_apply]; ring) |>.congr_ae_deriv
      (Eventually.of_forall fun t ↦ by dsimp only [u₁, Pi.sub_apply]; ring)
  have hd1 : HasWeakLineDerivOn volume Ω u₁ u₂ 1 := by
    have hp2 : HasWeakLineDerivOn volume Ω
        (fun t ↦ c₂ * (t - a) + c₃ * (t - a) ^ 2 / 2)
        (fun t ↦ c₂ + c₃ * (t - a)) 1 :=
      Sobolev.hasWeakLineDerivOn_of_continuous_hasDerivAt (by fun_prop) (by fun_prop) fun t ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ c₂ * (s - a)) c₂ t := by
          convert ((hasDerivAt_id' t).sub_const a).const_mul c₂ using 1; ring
        have h2 : HasDerivAt (fun s : ℝ ↦ c₃ * (s - a) ^ 2 / 2) (c₃ * (t - a)) t := by
          convert (((hasDerivAt_id' t).sub_const a).pow 2 |>.const_mul c₃ |>.div_const 2) using 1
          ring
        exact h1.add h2
    refine ((hasWeakLineDerivOn_intervalIntegral_left hF₂i).sub hp2).congr_ae
      (Eventually.of_forall fun t ↦ by dsimp only [u₁, Pi.sub_apply]; ring) |>.congr_ae_deriv
      (Eventually.of_forall fun t ↦ by dsimp only [u₂, Pi.sub_apply]; ring)
  have hd2 : HasWeakLineDerivOn volume Ω u₂ u₃ 1 := by
    have hp3 : HasWeakLineDerivOn volume Ω (fun t ↦ c₂ + c₃ * (t - a)) (fun _ ↦ c₃) 1 :=
      Sobolev.hasWeakLineDerivOn_of_continuous_hasDerivAt (by fun_prop) continuous_const fun t ↦ by
        convert (((hasDerivAt_id' t).sub_const a).const_mul c₃).const_add c₂ using 1; ring
    refine ((hasWeakLineDerivOn_intervalIntegral_left hF₁i).sub hp3).congr_ae
      (Eventually.of_forall fun t ↦ by dsimp only [u₂, Pi.sub_apply]; ring) |>.congr_ae_deriv
      (Eventually.of_forall fun t ↦ by dsimp only [u₃, Pi.sub_apply])
  have hd3 : HasWeakLineDerivOn volume Ω u₃ (f : ℝ → ℝ) 1 :=
    ((hasWeakLineDerivOn_intervalIntegral_left hfi).sub
      (hasWeakLineDerivOn_const c₃)).congr_ae_deriv (EventuallyEq.of_eq (sub_zero _))
  obtain ⟨w₄, hw₄_val, hw₄_d1, hw₄_d4⟩ := exists_four_of_weakChain
    (hmemLp_of_cont u₀ hu₀c) (hmemLp_of_cont u₁ hu₁c) (hmemLp_of_cont u₂ hu₂c)
    (hmemLp_of_cont u₃ hu₃c) (Lp.memLp f) hd0 hd1 hd2 hd3
  refine ⟨w₄, ?_, Lp.ext hw₄_d4⟩
  rw [mem_wkp0Submodule_two_Ioo_iff hab]
  have hLne : b - a ≠ 0 := hL.ne'
  have hu₀_a : u₀ a = 0 := by simp [u₀, F₄]
  have hu₀_b : u₀ b = 0 := by dsimp only [u₀, c₂, c₃, L]; field_simp; ring
  have hu₁_a : u₁ a = 0 := by simp [u₁, F₃]
  have hu₁_b : u₁ b = 0 := by dsimp only [u₁, c₂, c₃, L]; field_simp; ring
  constructor
  · refine W1p.mem_w1p0Submodule_of_continuousOn_closure ENNReal.ofNat_ne_top
      (by simpa [Ω] using Metric.isBounded_Ioo a b) (g := u₀)
      (by simpa [Ω, closure_Ioo hab.ne] using hu₀c) (fun t ht ↦ ?_) ?_
    · simp only [Opens.coe_mk, frontier_Ioo hab, mem_insert_iff, mem_singleton_iff] at ht
      rcases ht with rfl | rfl <;> assumption
    · rwa [Wkp.value_firstOrder, ← Wkp.value_succ, ← Wkp.value_succ]
  · refine W1p.mem_w1p0Submodule_of_continuousOn_closure ENNReal.ofNat_ne_top
      (by simpa [Ω] using Metric.isBounded_Ioo a b) (g := u₁)
      (by simpa [Ω, closure_Ioo hab.ne] using hu₁c) (fun t ht ↦ ?_) hw₄_d1
    simp only [Opens.coe_mk, frontier_Ioo hab, mem_insert_iff, mem_singleton_iff] at ht
    rcases ht with rfl | rfl <;> assumption

end RealW220AndBiharmonic

end Sobolev
