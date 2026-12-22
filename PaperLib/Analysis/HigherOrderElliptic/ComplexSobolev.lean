/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HigherOrderElliptic.MultiIndexDeriv
public import PaperLib.Data.Finset.MultiIndex
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.Normed.Module.Complexification
public import TauCeti.Analysis.Sobolev.Wkp.Restriction
public import TauCeti.Analysis.Sobolev.Wkp.Zero

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Gluing
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Assembly
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Classical
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Contraction
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Examples
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Iterated
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Seminorm
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.Topology.Sets.Opens

/-!
# Complex Sobolev Spaces, Zero-Trace Subspaces, and Local Regularity Classes

This module constructs the complex Sobolev space `ComplexWkp μ Ω p k` as the Taylor-normed
complexification `TauCeti.Complexification (TauCeti.Wkp μ Ω p k)`, defines the zero-boundary
subspace `ComplexWkp0` and higher-order zero Dirichlet trace predicate `HasZeroDirichletTraceM`,
defines local Lebesgue/Sobolev/Hölder regularity classes `MemComplexLpLoc`, `MemComplexWkpLoc`,
and `MemComplexCkHolderLoc`, and builds directional and coordinate-list weak derivative operators
`weakLineDerivWkpL` and `weakCoordDerivWkpAddL`.

## Main declarations

* `HigherOrderElliptic.ComplexWkp`, `HigherOrderElliptic.ComplexWkp.toLp`,
  `HigherOrderElliptic.ComplexWkp.equivWithLp2`, `HigherOrderElliptic.ComplexWkp.lowerOrderL`,
  `HigherOrderElliptic.ComplexWkp.lowerOrderLeL`, `HigherOrderElliptic.ComplexWkp.restrictL`,
  `HigherOrderElliptic.ComplexWkp.ofTestFunction`,
  `HigherOrderElliptic.ComplexWkp.ofComplexTestFunction`.
* `HigherOrderElliptic.complexWkp0Submodule`, `HigherOrderElliptic.ComplexWkp0`,
  `HigherOrderElliptic.HasZeroDirichletTraceM`.
* `HigherOrderElliptic.IsCompactlyContained`, `HigherOrderElliptic.MemComplexLpLoc`,
  `HigherOrderElliptic.MemComplexWkpLoc`, `HigherOrderElliptic.MemComplexCkHolderLoc`,
  `HigherOrderElliptic.memComplexLpLoc_iff_forall_ball`,
  `HigherOrderElliptic.memComplexWkpLoc_iff_forall_ball`,
  `HigherOrderElliptic.memComplexCkHolderLoc_iff_isCompactlyContained`.
* `HigherOrderElliptic.weakLineDerivWkpL`, `HigherOrderElliptic.weakCoordDerivWkpAddL`.

## References

* Jakub Siemianowski, *Brezis--Kato Type Regularity Results for Higher Order Elliptic
  Operators*, arXiv:2202.11408 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace HigherOrderElliptic

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Complex Sobolev Spaces `ComplexWkp`, `ComplexWkp0`, and `HasZeroDirichletTraceM` -/

section ComplexWkpSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Complex Sobolev space `W^{k, p}(Ω, μ; ℂ)` realized as the Taylor-normed complexification
`TauCeti.Complexification (TauCeti.Wkp μ Ω p k)`. -/
abbrev ComplexWkp (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (k : ℕ) :=
  TauCeti.Complexification (TauCeti.Wkp μ Ω p k)

namespace ComplexWkp

variable (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E) (p : ℝ≥0∞) [Fact (1 ≤ p)]
  (k : ℕ)

/-- Real-part continuous `ℝ`-linear projection `ComplexWkp μ Ω p k →L[ℝ] TauCeti.Wkp μ Ω p k`. -/
@[expose] def rePart : ComplexWkp μ Ω p k →L[ℝ] TauCeti.Wkp μ Ω p k :=
  TauCeti.Complexification.reCLM (TauCeti.Wkp μ Ω p k)

/-- Imaginary-part continuous `ℝ`-linear projection
`ComplexWkp μ Ω p k →L[ℝ] TauCeti.Wkp μ Ω p k`. -/
@[expose] def imPart : ComplexWkp μ Ω p k →L[ℝ] TauCeti.Wkp μ Ω p k :=
  TauCeti.Complexification.imCLM (TauCeti.Wkp μ Ω p k)

/-- Real-linear isometric embedding `TauCeti.Wkp μ Ω p k →ₗᵢ[ℝ] ComplexWkp μ Ω p k`. -/
@[expose] def ofRealWkp : TauCeti.Wkp μ Ω p k →ₗᵢ[ℝ] ComplexWkp μ Ω p k :=
  TauCeti.Complexification.ofRealLI (TauCeti.Wkp μ Ω p k)

variable {μ Ω p k} {U V : Opens E}

@[simp] theorem rePart_apply (u : ComplexWkp μ Ω p k) : rePart μ Ω p k u = u.re :=
  TauCeti.Complexification.reCLM_apply u

@[simp] theorem imPart_apply (u : ComplexWkp μ Ω p k) : imPart μ Ω p k u = u.im :=
  TauCeti.Complexification.imCLM_apply u

theorem pairNorm_div_sqrt_two_le_norm (u : ComplexWkp μ Ω p k) :
    Real.sqrt (‖u.re‖ ^ 2 + ‖u.im‖ ^ 2) / Real.sqrt 2 ≤ ‖u‖ := by
  rw [div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  nlinarith [TauCeti.Complexification.norm_re_le u, TauCeti.Complexification.norm_im_le u,
    norm_nonneg u.re, norm_nonneg u.im, norm_nonneg u]

theorem norm_le_sqrt_two_mul_pairNorm (u : ComplexWkp μ Ω p k) :
    ‖u‖ ≤ Real.sqrt 2 * Real.sqrt (‖u.re‖ ^ 2 + ‖u.im‖ ^ 2) := by
  rw [← Real.sqrt_mul (by norm_num)]
  refine Real.le_sqrt_of_sq_le ?_
  have hs : ‖u‖ ^ 2 ≤ (‖u.re‖ + ‖u.im‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg u) (TauCeti.Complexification.norm_le_norm_re_add_norm_im u) 2
  nlinarith [sq_nonneg (‖u.re‖ - ‖u.im‖)]

/-- `ℝ`-linear homeomorphism onto `WithLp 2 (TauCeti.Wkp μ Ω p k × TauCeti.Wkp μ Ω p k)`. -/
def equivWithLp2 :
    ComplexWkp μ Ω p k ≃L[ℝ] WithLp 2 (TauCeti.Wkp μ Ω p k × TauCeti.Wkp μ Ω p k) :=
  (TauCeti.Complexification.equivProd (TauCeti.Wkp μ Ω p k)).trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ (TauCeti.Wkp μ Ω p k) (TauCeti.Wkp μ Ω p k)).symm

theorem norm_toLp_bound (u : ComplexWkp μ Ω p k) :
    ‖Complex.ofRealCLM.compLpL (μ := μ.restrict Ω) p (Wkp.value k u.re) +
      Complex.I • Complex.ofRealCLM.compLpL (μ := μ.restrict Ω) p (Wkp.value k u.im)‖ ≤
      2 * ‖u‖ := by
  have hof : ‖(Complex.ofRealCLM : ℝ →L[ℝ] ℂ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ by simp
  have h1 : ‖Complex.ofRealCLM.compLpL (μ := μ.restrict Ω) p (Wkp.value k u.re)‖ ≤ ‖u.re‖ :=
    (ContinuousLinearMap.norm_compLp_le Complex.ofRealCLM _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hof).trans (Wkp.norm_value_le k u.re))
  have h2 : ‖Complex.ofRealCLM.compLpL (μ := μ.restrict Ω) p (Wkp.value k u.im)‖ ≤ ‖u.im‖ :=
    (ContinuousLinearMap.norm_compLp_le Complex.ofRealCLM _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hof).trans (Wkp.norm_value_le k u.im))
  calc ‖Complex.ofRealCLM.compLpL (μ := μ.restrict Ω) p (Wkp.value k u.re) +
          Complex.I • Complex.ofRealCLM.compLpL (μ := μ.restrict Ω) p (Wkp.value k u.im)‖
      ≤ ‖Complex.ofRealCLM.compLpL (μ := μ.restrict Ω) p (Wkp.value k u.re)‖ +
          ‖Complex.I • Complex.ofRealCLM.compLpL (μ := μ.restrict Ω) p (Wkp.value k u.im)‖ :=
        norm_add_le _ _
    _ = ‖Complex.ofRealCLM.compLpL (μ := μ.restrict Ω) p (Wkp.value k u.re)‖ +
          ‖Complex.ofRealCLM.compLpL (μ := μ.restrict Ω) p (Wkp.value k u.im)‖ := by
        simp [norm_smul]
    _ ≤ ‖u.re‖ + ‖u.im‖ := add_le_add h1 h2
    _ ≤ ‖u‖ + ‖u‖ := add_le_add (TauCeti.Complexification.norm_re_le u)
        (TauCeti.Complexification.norm_im_le u)
    _ = 2 * ‖u‖ := by ring

/-- Canonical continuous `ℂ`-linear embedding `ComplexWkp μ Ω p k →L[ℂ] Lp ℂ p (μ.restrict Ω)`. -/
@[expose] def toLp : ComplexWkp μ Ω p k →L[ℂ] Lp ℂ p (μ.restrict Ω) :=
  let L := Complex.ofRealCLM.compLpL (μ := μ.restrict Ω) p
  LinearMap.mkContinuous
    { toFun := fun u ↦ L (Wkp.value k u.re) + Complex.I • L (Wkp.value k u.im)
      map_add' := fun u v ↦ by
        simp only [TauCeti.Complexification.add_re, TauCeti.Complexification.add_im,
          Wkp.value_add, map_add, smul_add]
        abel_nf
      map_smul' := fun c u ↦ by
        have hre_v : Wkp.value k (c • u).re =
            c.re • Wkp.value k u.re - c.im • Wkp.value k u.im := by
          rw [TauCeti.Complexification.smul_re, ← Wkp.valueL_apply, map_sub, map_smul, map_smul]
          simp only [Wkp.valueL_apply]
        have him_v : Wkp.value k (c • u).im =
            c.im • Wkp.value k u.re + c.re • Wkp.value k u.im := by
          rw [TauCeti.Complexification.smul_im, ← Wkp.valueL_apply, map_add, map_smul, map_smul]
          simp only [Wkp.valueL_apply]
        have hcs : ∀ (r : ℝ) (z : Lp ℂ p (μ.restrict Ω)), (r : ℂ) • z = r • z := fun _ _ ↦ rfl
        rw [hre_v, him_v, map_sub, map_add, L.map_smul, L.map_smul, L.map_smul, L.map_smul]
        symm
        calc c • (L (Wkp.value k u.re) + Complex.I • L (Wkp.value k u.im))
            = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) •
                (L (Wkp.value k u.re) + Complex.I • L (Wkp.value k u.im)) := by
              rw [Complex.re_add_im]
          _ = (c.re : ℂ) • L (Wkp.value k u.re) +
                ((c.re : ℂ) • (Complex.I • L (Wkp.value k u.im)) +
                (((c.im : ℂ) * Complex.I) • L (Wkp.value k u.re) +
                ((c.im : ℂ) * Complex.I) • (Complex.I • L (Wkp.value k u.im)))) := by
              rw [add_smul, smul_add, smul_add, add_assoc]
          _ = (c.re • L (Wkp.value k u.re) - c.im • L (Wkp.value k u.im)) +
                Complex.I • (c.im • L (Wkp.value k u.re) + c.re • L (Wkp.value k u.im)) := by
              simp only [← hcs]
              rw [mul_smul, mul_smul, smul_smul Complex.I Complex.I, Complex.I_mul_I,
                neg_one_smul, smul_neg, smul_comm (c.re : ℂ) Complex.I,
                smul_comm (c.im : ℂ) Complex.I, smul_add]
              abel }
    2 fun u ↦ norm_toLp_bound u

/-- Explicit formula for `ComplexWkp.toLp`. -/
theorem toLp_apply (u : ComplexWkp μ Ω p k) :
    toLp u = Complex.ofRealCLM.compLpL (μ := μ.restrict Ω) p (Wkp.value k u.re) +
      Complex.I • Complex.ofRealCLM.compLpL (μ := μ.restrict Ω) p (Wkp.value k u.im) := rfl

theorem toLp_ae_eq (u : ComplexWkp μ Ω p k) :
    (toLp u : E → ℂ) =ᵐ[μ.restrict Ω]
      fun x ↦ (Wkp.value k u.re x : ℂ) + Complex.I * (Wkp.value k u.im x : ℂ) := by
  let L := Complex.ofRealCLM.compLpL (μ := μ.restrict Ω) p
  have hL (f : Lp ℝ p (μ.restrict Ω)) : (L f : E → ℂ) =ᵐ[μ.restrict Ω] fun x ↦ (f x : ℂ) :=
    ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM f
  filter_upwards [Lp.coeFn_add (L (Wkp.value k u.re)) (Complex.I • L (Wkp.value k u.im)),
    Lp.coeFn_smul Complex.I (L (Wkp.value k u.im)),
    hL (Wkp.value k u.re), hL (Wkp.value k u.im)] with x h1 h2 h3 h4
  have h0 : (toLp u : E → ℂ) x = (L (Wkp.value k u.re) + Complex.I • L (Wkp.value k u.im)) x := rfl
  rw [h0, h1]
  dsimp only [Pi.add_apply]
  rw [h2, Pi.smul_apply, h3, h4, smul_eq_mul]

theorem norm_toLp_le (u : ComplexWkp μ Ω p k) : ‖toLp u‖ ≤ 2 * ‖u‖ := by
  change ‖Complex.ofRealCLM.compLpL (μ := μ.restrict Ω) p (Wkp.value k u.re) +
      Complex.I • Complex.ofRealCLM.compLpL (μ := μ.restrict Ω) p (Wkp.value k u.im)‖ ≤
    2 * ‖u‖
  exact norm_toLp_bound u

theorem toLp_injective : Function.Injective (toLp (μ := μ) (Ω := Ω) (p := p) (k := k)) := by
  intro u v huv
  have hae : (toLp u : E → ℂ) =ᵐ[μ.restrict Ω] (toLp v : E → ℂ) := by rw [huv]
  have hre : (Wkp.value k u.re : E → ℝ) =ᵐ[μ.restrict Ω] Wkp.value k v.re := by
    filter_upwards [hae, toLp_ae_eq u, toLp_ae_eq v] with x hxy hu hv
    simpa using congrArg Complex.re (hu.symm.trans (hxy.trans hv))
  have him : (Wkp.value k u.im : E → ℝ) =ᵐ[μ.restrict Ω] Wkp.value k v.im := by
    filter_upwards [hae, toLp_ae_eq u, toLp_ae_eq v] with x hxy hu hv
    simpa using congrArg Complex.im (hu.symm.trans (hxy.trans hv))
  exact TauCeti.Complexification.ext (Wkp.ext k (Lp.ext hre)) (Wkp.ext k (Lp.ext him))

theorem toLp_ofRealWkp_ae (u : TauCeti.Wkp μ Ω p k) :
    (toLp (ofRealWkp μ Ω p k u) : E → ℂ) =ᵐ[μ.restrict Ω] fun x ↦ (Wkp.value k u x : ℂ) := by
  have hz : ((0 : Lp ℝ p (μ.restrict Ω)) : E → ℝ) =ᵐ[μ.restrict Ω] 0 := Lp.coeFn_zero ℝ p _
  filter_upwards [toLp_ae_eq (ofRealWkp μ Ω p k u), hz] with x hx hz'
  rw [hx]
  simpa [ofRealWkp] using hz'

/-- Canonical `ℂ`-linear lowering map `W^{k+1, p}(Ω, μ; ℂ) →L[ℂ] W^{k, p}(Ω, μ; ℂ)`. -/
@[expose] def lowerOrderL (k : ℕ) : ComplexWkp μ Ω p (k + 1) →L[ℂ] ComplexWkp μ Ω p k :=
  (Wkp.lowerOrderL (mu := μ) (Omega := Ω) (p := p) k).complexify

/-- Underlying lowering map `ComplexWkp μ Ω p (k + 1) → ComplexWkp μ Ω p k`. -/
@[expose] def lowerOrder (k : ℕ) (u : ComplexWkp μ Ω p (k + 1)) : ComplexWkp μ Ω p k :=
  lowerOrderL k u

theorem lowerOrderL_apply (k : ℕ) (u : ComplexWkp μ Ω p (k + 1)) :
    lowerOrderL k u = lowerOrder k u := rfl

@[simp] theorem re_lowerOrder (k : ℕ) (u : ComplexWkp μ Ω p (k + 1)) :
    (lowerOrder k u).re = Wkp.lowerOrder k u.re := by
  rw [lowerOrder, lowerOrderL, ContinuousLinearMap.complexify_apply_re, Wkp.lowerOrderL_apply]

@[simp] theorem im_lowerOrder (k : ℕ) (u : ComplexWkp μ Ω p (k + 1)) :
    (lowerOrder k u).im = Wkp.lowerOrder k u.im := by
  rw [lowerOrder, lowerOrderL, ContinuousLinearMap.complexify_apply_im, Wkp.lowerOrderL_apply]

theorem norm_lowerOrder_le (k : ℕ) (u : ComplexWkp μ Ω p (k + 1)) :
    ‖lowerOrder k u‖ ≤ ‖u‖ := by
  have hop : ‖(Wkp.lowerOrderL (mu := μ) (Omega := Ω) (p := p) k).complexify‖ ≤ 1 := by
    rw [ContinuousLinearMap.norm_complexify]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
      rw [Wkp.lowerOrderL_apply, one_mul]; exact Wkp.norm_lowerOrder_le k w
  exact ((Wkp.lowerOrderL (mu := μ) (Omega := Ω) (p := p) k).complexify.le_opNorm u).trans
    (mul_le_of_le_one_left (norm_nonneg _) hop)

@[simp]
theorem toLp_lowerOrder (k : ℕ) (u : ComplexWkp μ Ω p (k + 1)) :
    toLp (lowerOrder k u) = toLp u := by
  apply Lp.ext
  filter_upwards [toLp_ae_eq (lowerOrder k u), toLp_ae_eq u] with x h1 h2
  simp [h1, h2, Wkp.value_succ]

/-- Order-casting `ℂ`-linear isometry equivalence `ComplexWkp μ Ω p k₁ ≃ₗᵢ[ℂ] ComplexWkp μ Ω p k₂`
along `k₁ = k₂`. -/
@[expose] def castOrder {k₁ k₂ : ℕ} (h : k₁ = k₂) :
    ComplexWkp μ Ω p k₁ ≃ₗᵢ[ℂ] ComplexWkp μ Ω p k₂ := by
  subst h; exact LinearIsometryEquiv.refl ℂ _

@[simp]
theorem toLp_castOrder {k₁ k₂ : ℕ} (h : k₁ = k₂) (u : ComplexWkp μ Ω p k₁) :
    toLp (castOrder h u) = toLp u := by subst h; rfl

/-- Iterated `ℂ`-linear lowering map `W^{m + d, p}(Ω, μ; ℂ) →L[ℂ] W^{m, p}(Ω, μ; ℂ)`. -/
@[expose] def lowerOrderAddL (m : ℕ) :
    (d : ℕ) → ComplexWkp μ Ω p (m + d) →L[ℂ] ComplexWkp μ Ω p m
  | 0 => ContinuousLinearMap.id ℂ _
  | d + 1 => (lowerOrderAddL m d).comp (lowerOrderL (m + d))

theorem norm_lowerOrderAddL_le (m d : ℕ) (u : ComplexWkp μ Ω p (m + d)) :
    ‖lowerOrderAddL m d u‖ ≤ ‖u‖ := by
  induction d with
  | zero => simp [lowerOrderAddL]
  | succ d ih => exact (ih (lowerOrderL (m + d) u)).trans (norm_lowerOrder_le (m + d) u)

@[simp]
theorem toLp_lowerOrderAddL (m d : ℕ) (u : ComplexWkp μ Ω p (m + d)) :
    toLp (lowerOrderAddL m d u) = toLp u := by
  induction d with
  | zero => rfl
  | succ d ih => exact (ih _).trans (toLp_lowerOrder (m + d) u)

/-- Canonical `ℂ`-linear projection `W^{k, p}(Ω, μ; ℂ) →L[ℂ] W^{m, p}(Ω, μ; ℂ)` for `m ≤ k`. -/
@[expose] def lowerOrderLeL {m k : ℕ} (hmk : m ≤ k) :
    ComplexWkp μ Ω p k →L[ℂ] ComplexWkp μ Ω p m :=
  (lowerOrderAddL m (k - m)).comp
    (castOrder (Nat.add_sub_of_le hmk).symm).toLinearIsometry.toContinuousLinearMap

/-- Underlying projection map `ComplexWkp μ Ω p k → ComplexWkp μ Ω p m` for `m ≤ k`. -/
@[expose] def lowerOrderLe {m k : ℕ} (hmk : m ≤ k) (u : ComplexWkp μ Ω p k) :
    ComplexWkp μ Ω p m :=
  lowerOrderLeL hmk u

theorem norm_lowerOrderLe_le {m k : ℕ} (hmk : m ≤ k) (u : ComplexWkp μ Ω p k) :
    ‖lowerOrderLe hmk u‖ ≤ ‖u‖ :=
  (norm_lowerOrderAddL_le m (k - m) _).trans_eq (LinearIsometryEquiv.norm_map _ u)

@[simp]
theorem toLp_lowerOrderLe {m k : ℕ} (hmk : m ≤ k) (u : ComplexWkp μ Ω p k) :
    toLp (lowerOrderLe hmk u) = toLp u := by
  simp [lowerOrderLe, lowerOrderLeL]

theorem lowerOrderLe_self (u : ComplexWkp μ Ω p k) : lowerOrderLe le_rfl u = u :=
  toLp_injective (by simp)

theorem lowerOrderLe_trans {l m k : ℕ} (hlm : l ≤ m) (hmk : m ≤ k) (u : ComplexWkp μ Ω p k) :
    lowerOrderLe hlm (lowerOrderLe hmk u) = lowerOrderLe (hlm.trans hmk) u :=
  toLp_injective (by simp)

/-- Domain restriction `ComplexWkp μ Ω p k →L[ℂ] ComplexWkp μ U p k` for `U ≤ Ω`. -/
@[expose] def restrictL (hU : U ≤ Ω) (k : ℕ) : ComplexWkp μ Ω p k →L[ℂ] ComplexWkp μ U p k :=
  (Wkp.restrictL (mu := μ) (p := p) hU k).complexify

@[simp] theorem re_restrictL (hU : U ≤ Ω) (k : ℕ) (u : ComplexWkp μ Ω p k) :
    (restrictL hU k u).re = Wkp.restrictL hU k u.re :=
  ContinuousLinearMap.complexify_apply_re _ _

@[simp] theorem im_restrictL (hU : U ≤ Ω) (k : ℕ) (u : ComplexWkp μ Ω p k) :
    (restrictL hU k u).im = Wkp.restrictL hU k u.im :=
  ContinuousLinearMap.complexify_apply_im _ _

theorem norm_restrictL_le (hU : U ≤ Ω) (k : ℕ) (u : ComplexWkp μ Ω p k) :
    ‖restrictL hU k u‖ ≤ ‖u‖ := by
  have hop : ‖(Wkp.restrictL (mu := μ) (p := p) hU k).complexify‖ ≤ 1 := by
    rw [ContinuousLinearMap.norm_complexify]
    exact Wkp.norm_restrictL_le_one hU k
  exact ((Wkp.restrictL (mu := μ) (p := p) hU k).complexify.le_opNorm u).trans
    (mul_le_of_le_one_left (norm_nonneg _) hop)

theorem toLp_restrictL_ae (hU : U ≤ Ω) (k : ℕ) (u : ComplexWkp μ Ω p k) :
    (toLp (restrictL hU k u) : E → ℂ) =ᵐ[μ.restrict U] toLp u := by
  filter_upwards [toLp_ae_eq (restrictL hU k u),
    ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hU) (toLp_ae_eq u),
    Wkp.value_restrictL_ae hU k u.re, Wkp.value_restrictL_ae hU k u.im] with x h1 h2 h3 h4
  simp only [re_restrictL, im_restrictL] at h1
  rw [h1, h2, h3, h4]

theorem restrictL_self (k : ℕ) (u : ComplexWkp μ Ω p k) : restrictL le_rfl k u = u :=
  TauCeti.Complexification.ext (by simp [Wkp.restrictL_self]) (by simp [Wkp.restrictL_self])

theorem restrictL_restrictL (hU : U ≤ Ω) (hV : V ≤ U) (k : ℕ) (u : ComplexWkp μ Ω p k) :
    restrictL hV k (restrictL hU k u) = restrictL (hV.trans hU) k u :=
  TauCeti.Complexification.ext (by simp [Wkp.restrictL_restrictL])
    (by simp [Wkp.restrictL_restrictL])

/-- Embedding real test functions `𝓓(Ω, ℝ)` into `ComplexWkp μ Ω p k`. -/
def ofTestFunction (k : ℕ) : 𝓓(Ω, ℝ) →ₗ[ℝ] ComplexWkp μ Ω p k :=
  (ofRealWkp μ Ω p k).toLinearMap.comp (Wkp.ofTestFunctionₗ k)

@[simp] theorem re_ofTestFunction (k : ℕ) (φ : 𝓓(Ω, ℝ)) :
    (ofTestFunction (μ := μ) (Ω := Ω) (p := p) k φ).re = Wkp.ofTestFunctionₗ k φ := by
  simp [ofTestFunction, ofRealWkp]

@[simp] theorem im_ofTestFunction (k : ℕ) (φ : 𝓓(Ω, ℝ)) :
    (ofTestFunction (μ := μ) (Ω := Ω) (p := p) k φ).im = 0 := by
  simp [ofTestFunction, ofRealWkp]

theorem toLp_ofTestFunction_ae (k : ℕ) (φ : 𝓓(Ω, ℝ)) :
    (toLp (ofTestFunction (μ := μ) (Ω := Ω) (p := p) k φ) : E → ℂ) =ᵐ[μ.restrict Ω]
      fun x ↦ (φ x : ℂ) := by
  have hcoe : (Wkp.value k (Wkp.ofTestFunctionₗ (mu := μ) (Omega := Ω) (p := p) k φ) : E → ℝ)
      =ᵐ[μ.restrict Ω] φ := by
    rw [Wkp.value_ofTestFunctionₗ]
    exact testFunctionLp_apply_ae p φ
  filter_upwards [toLp_ofRealWkp_ae (Wkp.ofTestFunctionₗ (mu := μ) (Omega := Ω) (p := p) k φ),
    hcoe] with x hx1 hx2
  change (toLp (ofRealWkp μ Ω p k (Wkp.ofTestFunctionₗ k φ)) : E → ℂ) x = (φ x : ℂ) at *
  rw [hx1, hx2]

/-- Embedding complex test functions `𝓓(Ω, ℂ)` into `ComplexWkp μ Ω p k`. -/
@[expose] def ofComplexTestFunction (k : ℕ) : 𝓓(Ω, ℂ) →ₗ[ℂ] ComplexWkp μ Ω p k where
  toFun φ :=
    ⟨Wkp.ofTestFunctionₗ k (TestFunction.postcompCLM Complex.reCLM φ),
     Wkp.ofTestFunctionₗ k (TestFunction.postcompCLM Complex.imCLM φ)⟩
  map_add' _ _ := TauCeti.Complexification.ext (by simp [map_add]) (by simp [map_add])
  map_smul' c φ := by
    apply TauCeti.Complexification.ext
    · have hre : TestFunction.postcompCLM Complex.reCLM (c • φ) =
          c.re • TestFunction.postcompCLM Complex.reCLM φ -
            c.im • TestFunction.postcompCLM Complex.imCLM φ := by ext x; simp [smul_eq_mul]
      simp [TauCeti.Complexification.smul_re, hre]
    · have him : TestFunction.postcompCLM Complex.imCLM (c • φ) =
          c.im • TestFunction.postcompCLM Complex.reCLM φ +
            c.re • TestFunction.postcompCLM Complex.imCLM φ := by ext x; simp [smul_eq_mul]; ring
      simp [TauCeti.Complexification.smul_im, him]

@[simp] theorem re_ofComplexTestFunction (k : ℕ) (φ : 𝓓(Ω, ℂ)) :
    (ofComplexTestFunction (μ := μ) (Ω := Ω) (p := p) k φ).re =
      Wkp.ofTestFunctionₗ k (TestFunction.postcompCLM Complex.reCLM φ) := rfl

@[simp] theorem im_ofComplexTestFunction (k : ℕ) (φ : 𝓓(Ω, ℂ)) :
    (ofComplexTestFunction (μ := μ) (Ω := Ω) (p := p) k φ).im =
      Wkp.ofTestFunctionₗ k (TestFunction.postcompCLM Complex.imCLM φ) := rfl

theorem toLp_ofComplexTestFunction_ae (k : ℕ) (φ : 𝓓(Ω, ℂ)) :
    (toLp (ofComplexTestFunction (μ := μ) (Ω := Ω) (p := p) k φ) : E → ℂ) =ᵐ[μ.restrict Ω]
      (φ : E → ℂ) := by
  have hre : (Wkp.value k (ofComplexTestFunction (μ := μ) (Ω := Ω) (p := p) k φ).re : E → ℝ)
      =ᵐ[μ.restrict Ω] fun x ↦ (φ x).re := by
    rw [re_ofComplexTestFunction, Wkp.value_ofTestFunctionₗ]
    exact testFunctionLp_apply_ae (mu := μ) (Omega := Ω) p
      (TestFunction.postcompCLM Complex.reCLM φ)
  have him : (Wkp.value k (ofComplexTestFunction (μ := μ) (Ω := Ω) (p := p) k φ).im : E → ℝ)
      =ᵐ[μ.restrict Ω] fun x ↦ (φ x).im := by
    rw [im_ofComplexTestFunction, Wkp.value_ofTestFunctionₗ]
    exact testFunctionLp_apply_ae (mu := μ) (Omega := Ω) p
      (TestFunction.postcompCLM Complex.imCLM φ)
  filter_upwards [toLp_ae_eq (ofComplexTestFunction (μ := μ) (Ω := Ω) (p := p) k φ),
    hre, him] with x hx h1 h2
  rw [hx, h1, h2, mul_comm Complex.I _]
  exact Complex.re_add_im (φ x)

theorem ofComplexTestFunction_injective (k : ℕ) :
    Function.Injective (ofComplexTestFunction (μ := μ) (Ω := Ω) (p := p) k) := by
  intro φ ψ h
  have hre := Wkp.ofTestFunctionₗ_injective (mu := μ) (Omega := Ω) (p := p) k
    (congrArg TauCeti.Complexification.re h)
  have him := Wkp.ofTestFunctionₗ_injective (mu := μ) (Omega := Ω) (p := p) k
    (congrArg TauCeti.Complexification.im h)
  ext x
  exact Complex.ext (DFunLike.congr_fun hre x) (DFunLike.congr_fun him x)

end ComplexWkp

section ComplexWkp0Space

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (Ω : Opens E)
  (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- Closed `ℂ`-linear subspace `W^{k, p}_0(Ω, μ; ℂ)` of elements whose real and imaginary parts lie
in `TauCeti.wkp0Submodule μ Ω p k` (equivalently, the `W^{k, p}`-closure of `C^∞_c(Ω; ℂ)`). -/
@[expose] def complexWkp0Submodule (k : ℕ) : ClosedSubmodule ℂ (ComplexWkp μ Ω p k) where
  carrier := {u : ComplexWkp μ Ω p k |
    u.re ∈ TauCeti.wkp0Submodule μ Ω p k ∧ u.im ∈ TauCeti.wkp0Submodule μ Ω p k}
  zero_mem' := ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  add_mem' := fun ⟨hu1, hu2⟩ ⟨hv1, hv2⟩ ↦
    ⟨Submodule.add_mem _ hu1 hv1, Submodule.add_mem _ hu2 hv2⟩
  smul_mem' := fun c _ ⟨hu1, hu2⟩ ↦
    ⟨Submodule.sub_mem _ (Submodule.smul_mem _ c.re hu1) (Submodule.smul_mem _ c.im hu2),
     Submodule.add_mem _ (Submodule.smul_mem _ c.im hu1) (Submodule.smul_mem _ c.re hu2)⟩
  isClosed' := by
    have hre : {u : ComplexWkp μ Ω p k | u.re ∈ TauCeti.wkp0Submodule μ Ω p k} =
        ComplexWkp.rePart μ Ω p k ⁻¹'
          (↑(TauCeti.wkp0Submodule μ Ω p k) : Set (TauCeti.Wkp μ Ω p k)) := by ext u; simp
    have him : {u : ComplexWkp μ Ω p k | u.im ∈ TauCeti.wkp0Submodule μ Ω p k} =
        ComplexWkp.imPart μ Ω p k ⁻¹'
          (↑(TauCeti.wkp0Submodule μ Ω p k) : Set (TauCeti.Wkp μ Ω p k)) := by ext u; simp
    change IsClosed ({u : ComplexWkp μ Ω p k | u.re ∈ TauCeti.wkp0Submodule μ Ω p k} ∩
      {u : ComplexWkp μ Ω p k | u.im ∈ TauCeti.wkp0Submodule μ Ω p k})
    rw [hre, him]
    exact ((TauCeti.wkp0Submodule μ Ω p k).isClosed.preimage
      (ComplexWkp.rePart μ Ω p k).continuous).inter
      ((TauCeti.wkp0Submodule μ Ω p k).isClosed.preimage
        (ComplexWkp.imPart μ Ω p k).continuous)

/-- Bundled Banach space `W^{k, p}_0(Ω, μ; ℂ)`. -/
abbrev ComplexWkp0 (k : ℕ) := (complexWkp0Submodule μ Ω p k).toSubmodule

variable {μ Ω p}

theorem mem_complexWkp0Submodule_iff {k : ℕ} {u : ComplexWkp μ Ω p k} :
    u ∈ complexWkp0Submodule μ Ω p k ↔
      u.re ∈ TauCeti.wkp0Submodule μ Ω p k ∧ u.im ∈ TauCeti.wkp0Submodule μ Ω p k := Iff.rfl

theorem ofComplexTestFunction_mem_complexWkp0Submodule (k : ℕ) (φ : 𝓓(Ω, ℂ)) :
    ComplexWkp.ofComplexTestFunction (μ := μ) (Ω := Ω) (p := p) k φ ∈
      complexWkp0Submodule μ Ω p k :=
  ⟨Wkp.ofTestFunctionₗ_mem_wkp0Submodule k _, Wkp.ofTestFunctionₗ_mem_wkp0Submodule k _⟩

theorem complexWkp0Submodule_eq_closure_range (k : ℕ) :
    (complexWkp0Submodule μ Ω p k : Set (ComplexWkp μ Ω p k)) =
      closure (Set.range (ComplexWkp.ofComplexTestFunction (μ := μ) (Ω := Ω) (p := p) k)) := by
  apply Set.Subset.antisymm
  · intro u hu
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hre : u.re ∈ closure (Set.range (Wkp.ofTestFunctionₗ (mu := μ) (Omega := Ω)
        (p := p) k)) := by rw [← TauCeti.coe_wkp0Submodule]; exact hu.1
    have him : u.im ∈ closure (Set.range (Wkp.ofTestFunctionₗ (mu := μ) (Omega := Ω)
        (p := p) k)) := by rw [← TauCeti.coe_wkp0Submodule]; exact hu.2
    obtain ⟨_, ⟨φ, rfl⟩, hφ⟩ := Metric.mem_closure_iff.1 hre (ε / 2) (half_pos hε)
    obtain ⟨_, ⟨ψ, rfl⟩, hψ⟩ := Metric.mem_closure_iff.1 him (ε / 2) (half_pos hε)
    let Φ : 𝓓(Ω, ℂ) := TestFunction.postcompCLM Complex.ofRealCLM φ +
      Complex.I • TestFunction.postcompCLM Complex.ofRealCLM ψ
    have hreΦ : TestFunction.postcompCLM Complex.reCLM Φ = φ := by ext x; simp [Φ]
    have himΦ : TestFunction.postcompCLM Complex.imCLM Φ = ψ := by ext x; simp [Φ]
    refine ⟨ComplexWkp.ofComplexTestFunction k Φ, ⟨Φ, rfl⟩, ?_⟩
    rw [dist_eq_norm] at hφ hψ ⊢
    have hd := TauCeti.Complexification.norm_le_norm_re_add_norm_im
      (u - ComplexWkp.ofComplexTestFunction k Φ)
    simp only [TauCeti.Complexification.sub_re, TauCeti.Complexification.sub_im,
      ComplexWkp.re_ofComplexTestFunction, ComplexWkp.im_ofComplexTestFunction, hreΦ, himΦ] at hd
    linarith
  · exact closure_minimal
      (Set.range_subset_iff.2 (ofComplexTestFunction_mem_complexWkp0Submodule k))
      (complexWkp0Submodule μ Ω p k).isClosed

private lemma castOrder_mem_complexWkp0Submodule {k₁ k₂ : ℕ} (h : k₁ = k₂)
    {u : ComplexWkp μ Ω p k₁} (hu : u ∈ complexWkp0Submodule μ Ω p k₁) :
    ComplexWkp.castOrder h u ∈ complexWkp0Submodule μ Ω p k₂ := by subst h; exact hu

theorem lowerOrder_mem_complexWkp0Submodule {k : ℕ} {u : ComplexWkp μ Ω p (k + 1)}
    (hu : u ∈ complexWkp0Submodule μ Ω p (k + 1)) :
    ComplexWkp.lowerOrder k u ∈ complexWkp0Submodule μ Ω p k :=
  ⟨by rw [ComplexWkp.re_lowerOrder]; exact Wkp.lowerOrder_mem_wkp0Submodule k hu.1,
   by rw [ComplexWkp.im_lowerOrder]; exact Wkp.lowerOrder_mem_wkp0Submodule k hu.2⟩

theorem lowerOrderLe_mem_complexWkp0Submodule {m k : ℕ} (hmk : m ≤ k) {u : ComplexWkp μ Ω p k}
    (hu : u ∈ complexWkp0Submodule μ Ω p k) :
    ComplexWkp.lowerOrderLe hmk u ∈ complexWkp0Submodule μ Ω p m := by
  have aux : ∀ (d : ℕ) (w : ComplexWkp μ Ω p (m + d)),
      w ∈ complexWkp0Submodule μ Ω p (m + d) →
        ComplexWkp.lowerOrderAddL m d w ∈ complexWkp0Submodule μ Ω p m := by
    intro d; induction d with
    | zero => exact fun _ hw ↦ hw
    | succ d ih => exact fun w hw ↦ ih _ (lowerOrder_mem_complexWkp0Submodule hw)
  exact aux (k - m) _ (castOrder_mem_complexWkp0Submodule (Nat.add_sub_of_le hmk).symm hu)

/-- Higher-order zero Dirichlet trace predicate: `u ∈ W^{k, p}(Ω, μ; ℂ)` has zero Dirichlet
trace of order `m ≤ k` if its projection into `W^{m, p}(Ω, μ; ℂ)` belongs to
`W^{m, p}_0(Ω, μ; ℂ)`. -/
@[expose] def HasZeroDirichletTraceM {k : ℕ} (m : ℕ) (hmk : m ≤ k)
    (u : ComplexWkp μ Ω p k) : Prop :=
  ComplexWkp.lowerOrderLe hmk u ∈ complexWkp0Submodule μ Ω p m

theorem hasZeroDirichletTraceM_def {k : ℕ} (m : ℕ) (hmk : m ≤ k) (u : ComplexWkp μ Ω p k) :
    HasZeroDirichletTraceM m hmk u ↔
      ComplexWkp.lowerOrderLe hmk u ∈ complexWkp0Submodule μ Ω p m := Iff.rfl

theorem hasZeroDirichletTraceM_iff {k : ℕ} (m : ℕ) (hmk : m ≤ k) (u : ComplexWkp μ Ω p k) :
    HasZeroDirichletTraceM m hmk u ↔
      (ComplexWkp.lowerOrderLe hmk u).re ∈ TauCeti.wkp0Submodule μ Ω p m ∧
      (ComplexWkp.lowerOrderLe hmk u).im ∈ TauCeti.wkp0Submodule μ Ω p m := Iff.rfl

theorem isClosed_hasZeroDirichletTraceM {k : ℕ} (m : ℕ) (hmk : m ≤ k) :
    IsClosed {u : ComplexWkp μ Ω p k | HasZeroDirichletTraceM m hmk u} :=
  (complexWkp0Submodule μ Ω p m).isClosed.preimage (ComplexWkp.lowerOrderLeL hmk).continuous

theorem hasZeroDirichletTraceM_zero {k : ℕ} (m : ℕ) (hmk : m ≤ k) :
    HasZeroDirichletTraceM m hmk (0 : ComplexWkp μ Ω p k) := by
  simp [HasZeroDirichletTraceM, ComplexWkp.lowerOrderLe]

theorem hasZeroDirichletTraceM_add {k : ℕ} (m : ℕ) (hmk : m ≤ k)
    {u v : ComplexWkp μ Ω p k} (hu : HasZeroDirichletTraceM m hmk u)
    (hv : HasZeroDirichletTraceM m hmk v) : HasZeroDirichletTraceM m hmk (u + v) := by
  simpa [HasZeroDirichletTraceM, ComplexWkp.lowerOrderLe] using Submodule.add_mem _ hu hv

theorem hasZeroDirichletTraceM_sub {k : ℕ} (m : ℕ) (hmk : m ≤ k)
    {u v : ComplexWkp μ Ω p k} (hu : HasZeroDirichletTraceM m hmk u)
    (hv : HasZeroDirichletTraceM m hmk v) : HasZeroDirichletTraceM m hmk (u - v) := by
  simpa [HasZeroDirichletTraceM, ComplexWkp.lowerOrderLe] using Submodule.sub_mem _ hu hv

theorem hasZeroDirichletTraceM_smul {k : ℕ} (m : ℕ) (hmk : m ≤ k) (c : ℂ)
    {u : ComplexWkp μ Ω p k} (hu : HasZeroDirichletTraceM m hmk u) :
    HasZeroDirichletTraceM m hmk (c • u) := by
  simpa [HasZeroDirichletTraceM, ComplexWkp.lowerOrderLe] using Submodule.smul_mem _ c hu

theorem hasZeroDirichletTraceM_mono {l m k : ℕ} (hlm : l ≤ m) (hmk : m ≤ k)
    {u : ComplexWkp μ Ω p k} (hu : HasZeroDirichletTraceM m hmk u) :
    HasZeroDirichletTraceM l (hlm.trans hmk) u := by
  rw [hasZeroDirichletTraceM_def, ← ComplexWkp.lowerOrderLe_trans hlm hmk]
  exact lowerOrderLe_mem_complexWkp0Submodule hlm hu

theorem hasZeroDirichletTraceM_of_mem_complexWkp0Submodule {k : ℕ} (m : ℕ) (hmk : m ≤ k)
    {u : ComplexWkp μ Ω p k} (hu : u ∈ complexWkp0Submodule μ Ω p k) :
    HasZeroDirichletTraceM m hmk u :=
  lowerOrderLe_mem_complexWkp0Submodule hmk hu

end ComplexWkp0Space

end ComplexWkpSpace

/-! ### 2. Local Complex Lebesgue, Sobolev, and Hölder Classes -/

section LocalSpaces

variable {N : ℕ}

/-- An open subset `U` is compactly contained in `Ω` (`U ⋐ Ω`) when `closure U` is compact and
contained in `Ω`. -/
@[expose] def IsCompactlyContained (U Ω : Opens (EuclideanSpace ℝ (Fin N))) : Prop :=
  IsCompact (closure (U : Set (EuclideanSpace ℝ (Fin N)))) ∧
    closure (U : Set (EuclideanSpace ℝ (Fin N))) ⊆ Ω

theorem isCompactlyContained_def (U Ω : Opens (EuclideanSpace ℝ (Fin N))) :
    IsCompactlyContained U Ω ↔
      IsCompact (closure (U : Set (EuclideanSpace ℝ (Fin N)))) ∧
        closure (U : Set (EuclideanSpace ℝ (Fin N))) ⊆ Ω := Iff.rfl

theorem IsCompactlyContained.le {U Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (h : IsCompactlyContained U Ω) : U ≤ Ω :=
  SetLike.coe_subset_coe.1 (subset_closure.trans h.2)

theorem isCompactlyContained_ball {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {x₀ : EuclideanSpace ℝ (Fin N)} {r : ℝ} (hball : Metric.closedBall x₀ r ⊆ Ω) :
    IsCompactlyContained ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ Ω :=
  ⟨(isCompact_closedBall x₀ r).of_isClosed_subset isClosed_closure
    Metric.closure_ball_subset_closedBall,
    Metric.closure_ball_subset_closedBall.trans hball⟩

/-- Local complex Lebesgue class `L^p_loc(Ω; ℂ)`: `u` belongs to `L^p(U; ℂ)` on every open
`U ⋐ Ω`. -/
@[expose] def MemComplexLpLoc (Ω : Opens (EuclideanSpace ℝ (Fin N))) (p : ℝ≥0∞)
    (u : EuclideanSpace ℝ (Fin N) → ℂ) : Prop :=
  ∀ U : Opens (EuclideanSpace ℝ (Fin N)), IsCompactlyContained U Ω →
    MemLp u p (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N))))

/-- Local complex Sobolev class `W^{k, p}_loc(Ω; ℂ)`: on every open `U ⋐ Ω`, `u` agrees a.e. on
`U` with the `L^p` image of an element of `ComplexWkp volume U p k`. -/
@[expose] def MemComplexWkpLoc (Ω : Opens (EuclideanSpace ℝ (Fin N))) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (k : ℕ) (u : EuclideanSpace ℝ (Fin N) → ℂ) : Prop :=
  ∀ U : Opens (EuclideanSpace ℝ (Fin N)), IsCompactlyContained U Ω →
    ∃ w : ComplexWkp volume U p k,
      (ComplexWkp.toLp w : EuclideanSpace ℝ (Fin N) → ℂ) =ᵐ[volume.restrict (U : Set _)] u

/-- Local complex Hölder class `C^{k, γ}_loc(Ω; ℂ)` (`0 < γ ≤ 1`). -/
@[expose] def MemComplexCkHolderLoc (Ω : Opens (EuclideanSpace ℝ (Fin N))) (k : ℕ) (γ : ℝ≥0)
    (u : EuclideanSpace ℝ (Fin N) → ℂ) : Prop :=
  0 < γ ∧ γ ≤ 1 ∧ ∃ uTilde : EuclideanSpace ℝ (Fin N) → ℂ,
    u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] uTilde ∧
    ContDiffOn ℝ k uTilde Ω ∧
    ∀ α : MultiIndex N, MultiIndex.degree α = k →
      ∀ K : Set (EuclideanSpace ℝ (Fin N)), K ⊆ Ω → IsCompact K →
        ∃ C : ℝ≥0, HolderOnWith C γ (coordMultiDeriv α uTilde) K

theorem memComplexLpLoc_def (Ω : Opens (EuclideanSpace ℝ (Fin N))) (p : ℝ≥0∞)
    (u : EuclideanSpace ℝ (Fin N) → ℂ) :
    MemComplexLpLoc Ω p u ↔
      ∀ U : Opens (EuclideanSpace ℝ (Fin N)), IsCompactlyContained U Ω →
        MemLp u p (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))) := Iff.rfl

theorem memComplexWkpLoc_def (Ω : Opens (EuclideanSpace ℝ (Fin N))) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (k : ℕ) (u : EuclideanSpace ℝ (Fin N) → ℂ) :
    MemComplexWkpLoc Ω p k u ↔
      ∀ U : Opens (EuclideanSpace ℝ (Fin N)), IsCompactlyContained U Ω →
        ∃ w : ComplexWkp volume U p k,
          (ComplexWkp.toLp w : EuclideanSpace ℝ (Fin N) → ℂ) =ᵐ[volume.restrict (U : Set _)] u :=
  Iff.rfl

theorem memComplexCkHolderLoc_def (Ω : Opens (EuclideanSpace ℝ (Fin N))) (k : ℕ) (γ : ℝ≥0)
    (u : EuclideanSpace ℝ (Fin N) → ℂ) :
    MemComplexCkHolderLoc Ω k γ u ↔
      0 < γ ∧ γ ≤ 1 ∧ ∃ uTilde : EuclideanSpace ℝ (Fin N) → ℂ,
        u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] uTilde ∧
        ContDiffOn ℝ k uTilde Ω ∧
        ∀ α : MultiIndex N, MultiIndex.degree α = k →
          ∀ K : Set (EuclideanSpace ℝ (Fin N)), K ⊆ Ω → IsCompact K →
            ∃ C : ℝ≥0, HolderOnWith C γ (coordMultiDeriv α uTilde) K := Iff.rfl

section LocalProperties

variable {Ω V : Opens (EuclideanSpace ℝ (Fin N))} {p q : ℝ≥0∞} {k : ℕ}
  {u v : EuclideanSpace ℝ (Fin N) → ℂ}

theorem MemComplexLpLoc.mono_set (hu : MemComplexLpLoc Ω p u) (hV : V ≤ Ω) :
    MemComplexLpLoc V p u := fun U hU ↦
  hu U ⟨hU.1, hU.2.trans (SetLike.coe_subset_coe.2 hV)⟩

theorem MemComplexLpLoc.congr_ae (hu : MemComplexLpLoc Ω p u)
    (huv : u =ᵐ[volume.restrict (Ω : Set _)] v) : MemComplexLpLoc Ω p v := fun U hU ↦
  (hu U hU).ae_eq (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hU.le) huv)

theorem MemComplexLpLoc.mono_exponent (hu : MemComplexLpLoc Ω p u) (hqp : q ≤ p) :
    MemComplexLpLoc Ω q u := fun U hU ↦ by
  have : IsFiniteMeasure (volume.restrict (U : Set (EuclideanSpace ℝ (Fin N)))) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (measure_mono subset_closure).trans_lt hU.1.measure_lt_top⟩
  exact (hu U hU).mono_exponent hqp

theorem memComplexLpLoc_zero : MemComplexLpLoc Ω p 0 := fun _ _ ↦ MemLp.zero

theorem MemComplexLpLoc.add (hu : MemComplexLpLoc Ω p u) (hv : MemComplexLpLoc Ω p v) :
    MemComplexLpLoc Ω p (u + v) := fun U hU ↦ (hu U hU).add (hv U hU)

theorem MemComplexLpLoc.neg (hu : MemComplexLpLoc Ω p u) :
    MemComplexLpLoc Ω p (-u) := fun U hU ↦ (hu U hU).neg

theorem MemComplexLpLoc.sub (hu : MemComplexLpLoc Ω p u) (hv : MemComplexLpLoc Ω p v) :
    MemComplexLpLoc Ω p (u - v) := fun U hU ↦ (hu U hU).sub (hv U hU)

theorem MemComplexLpLoc.smul (hu : MemComplexLpLoc Ω p u) (c : ℂ) :
    MemComplexLpLoc Ω p (c • u) := fun U hU ↦ (hu U hU).const_smul c

theorem MemComplexLpLoc.locallyIntegrableOn (hu : MemComplexLpLoc Ω p u) (hp : 1 ≤ p) :
    LocallyIntegrableOn u Ω volume := by
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
  have h1 : MemLp u 1 (volume.restrict (Metric.ball x (r / 2))) :=
    (hu.mono_exponent hp ⟨Metric.ball x (r / 2), Metric.isOpen_ball⟩
      (isCompactlyContained_ball ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hball)))
  exact ⟨Metric.ball x (r / 2), nhdsWithin_le_nhds (Metric.ball_mem_nhds x (half_pos hr)),
    memLp_one_iff_integrable.1 h1⟩

private lemma exists_ball_subcover_of_isCompactlyContained
    {U Ω : Opens (EuclideanSpace ℝ (Fin N))} (hU : IsCompactlyContained U Ω) :
    ∃ (rad : EuclideanSpace ℝ (Fin N) → ℝ) (s : Finset (EuclideanSpace ℝ (Fin N))),
      (∀ x ∈ s, 0 < rad x ∧ Metric.closedBall x (rad x) ⊆ Ω) ∧
      (U : Set (EuclideanSpace ℝ (Fin N))) ⊆ ⋃ x ∈ s, Metric.ball x (rad x) := by
  classical
  let rad : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
    if hx : x ∈ (Ω : Set _) then Classical.choose (Metric.isOpen_iff.1 Ω.isOpen x hx) / 2 else 0
  have hrad : ∀ x ∈ closure (U : Set _),
      0 < rad x ∧ Metric.closedBall x (rad x) ⊆ Ω := fun x hx ↦ by
    have hxΩ : x ∈ (Ω : Set _) := hU.2 hx
    have hrx : rad x = Classical.choose (Metric.isOpen_iff.1 Ω.isOpen x hxΩ) / 2 :=
      dite_eq_left hxΩ
    rw [hrx]
    have hsp := Classical.choose_spec (Metric.isOpen_iff.1 Ω.isOpen x hxΩ)
    exact ⟨half_pos hsp.1, (Metric.closedBall_subset_ball (half_lt_self hsp.1)).trans hsp.2⟩
  obtain ⟨s, hsc, hs⟩ := hU.1.elim_nhds_subcover (fun x ↦ Metric.ball x (rad x))
    fun x hx ↦ Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hrad x hx).1)
  exact ⟨rad, s, fun x hx ↦ hrad x (hsc x hx), subset_closure.trans hs⟩

/-- Finite-ball characterization of `MemComplexLpLoc`. -/
theorem memComplexLpLoc_iff_forall_ball :
    MemComplexLpLoc Ω p u ↔
      ∀ (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ), 0 < r → Metric.closedBall x₀ r ⊆ Ω →
        MemLp u p (volume.restrict (Metric.ball x₀ r)) := by
  refine ⟨fun hu x₀ r _ hr ↦ hu _ (isCompactlyContained_ball hr), fun h U hU ↦ ?_⟩
  obtain ⟨rad, s, hs_ball, hs⟩ := exists_ball_subcover_of_isCompactlyContained hU
  exact MemLp.restrict_of_subset_iUnion
    (t := fun x : s ↦ Metric.ball (x : EuclideanSpace ℝ (Fin N)) (rad x))
    (hs.trans (Set.iUnion₂_subset fun x hx ↦ Set.subset_iUnion
      (fun y : s ↦ Metric.ball (y : EuclideanSpace ℝ (Fin N)) (rad y)) ⟨x, hx⟩))
    fun x ↦ h x (rad x) (hs_ball x x.property).1 (hs_ball x x.property).2

theorem MemComplexWkpLoc.memComplexLpLoc [Fact (1 ≤ p)] (hu : MemComplexWkpLoc Ω p k u) :
    MemComplexLpLoc Ω p u := fun U hU ↦ by
  obtain ⟨w, hw⟩ := hu U hU
  exact (Lp.memLp (ComplexWkp.toLp w)).ae_eq hw

theorem MemComplexWkpLoc.mono_set [Fact (1 ≤ p)] (hu : MemComplexWkpLoc Ω p k u) (hV : V ≤ Ω) :
    MemComplexWkpLoc V p k u := fun U hU ↦
  hu U ⟨hU.1, hU.2.trans (SetLike.coe_subset_coe.2 hV)⟩

theorem MemComplexWkpLoc.mono_order [Fact (1 ≤ p)] (hu : MemComplexWkpLoc Ω p k u) {m : ℕ}
    (hm : m ≤ k) : MemComplexWkpLoc Ω p m u := fun U hU ↦ by
  obtain ⟨w, hw⟩ := hu U hU
  exact ⟨ComplexWkp.lowerOrderLe hm w, by simpa using hw⟩

theorem MemComplexWkpLoc.congr_ae [Fact (1 ≤ p)] (hu : MemComplexWkpLoc Ω p k u)
    (huv : u =ᵐ[volume.restrict (Ω : Set _)] v) : MemComplexWkpLoc Ω p k v := fun U hU ↦ by
  obtain ⟨w, hw⟩ := hu U hU
  exact ⟨w, hw.trans (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hU.le) huv)⟩

/-- Finite-ball characterization of `MemComplexWkpLoc` via finite-cover gluing. -/
theorem memComplexWkpLoc_iff_forall_ball [Fact (1 ≤ p)] :
    MemComplexWkpLoc Ω p k u ↔
      ∀ (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ), 0 < r → Metric.closedBall x₀ r ⊆ Ω →
        ∃ w : ComplexWkp volume ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ p k,
          (ComplexWkp.toLp w : EuclideanSpace ℝ (Fin N) → ℂ) =ᵐ[volume.restrict (Metric.ball x₀ r)]
            u := by
  refine ⟨fun hu x₀ r _ hr ↦ hu _ (isCompactlyContained_ball hr), fun h U hU ↦ ?_⟩
  obtain ⟨rad, s, hs_ball, hs⟩ := exists_ball_subcover_of_isCompactlyContained hU
  let B : s → Opens (EuclideanSpace ℝ (Fin N)) := fun x ↦
    ⟨Metric.ball (x : EuclideanSpace ℝ (Fin N)) (rad x), Metric.isOpen_ball⟩
  let V : s → Opens (EuclideanSpace ℝ (Fin N)) := fun x ↦ U ⊓ B x
  have hV_le : ∀ x : s, V x ≤ U := fun _ ↦ inf_le_left
  have hU_le : U ≤ ⨆ x : s, V x := by
    intro y hy
    obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.1 (hs hy)
    exact Opens.mem_iSup.2 ⟨⟨x, hx⟩, hy, hyx⟩
  choose wB hwB using fun x : s ↦ h x (rad x) (hs_ball x x.property).1 (hs_ball x x.property).2
  let wV : ∀ x : s, ComplexWkp volume (V x) p k := fun x ↦
    ComplexWkp.restrictL inf_le_right k (wB x)
  have hwV_ae : ∀ x : s,
      (ComplexWkp.toLp (wV x) : EuclideanSpace ℝ (Fin N) → ℂ) =ᵐ[volume.restrict (V x : Set _)] u :=
    fun x ↦ (ComplexWkp.toLp_restrictL_ae inf_le_right k (wB x)).trans
      (ae_restrict_of_ae_restrict_of_subset inf_le_right (hwB x))
  have hwre_ae : ∀ x : s,
      (Wkp.value k (wV x).re : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume.restrict (V x : Set _)]
        fun z ↦ (u z).re := fun x ↦ by
    filter_upwards [ComplexWkp.toLp_ae_eq (wV x), hwV_ae x] with z h1 h2
    simpa using congrArg Complex.re (h1.symm.trans h2)
  have hwim_ae : ∀ x : s,
      (Wkp.value k (wV x).im : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume.restrict (V x : Set _)]
        fun z ↦ (u z).im := fun x ↦ by
    filter_upwards [ComplexWkp.toLp_ae_eq (wV x), hwV_ae x] with z h1 h2
    simpa using congrArg Complex.im (h1.symm.trans h2)
  obtain ⟨wre, hwre, -, _⟩ := Wkp.exists_glue hV_le hU_le k (fun x ↦ (wV x).re) hwre_ae
  obtain ⟨wim, hwim, -, _⟩ := Wkp.exists_glue hV_le hU_le k (fun x ↦ (wV x).im) hwim_ae
  refine ⟨⟨wre, wim⟩, ?_⟩
  filter_upwards [ComplexWkp.toLp_ae_eq (⟨wre, wim⟩ : ComplexWkp volume U p k), hwre, hwim]
    with z hz1 hz2 hz3
  rw [hz1, hz2, hz3, mul_comm Complex.I _]
  exact Complex.re_add_im (u z)

/-- Smooth representatives of `C^{k, γ}_loc(Ω; ℂ)` lie in `W^{k, p}_loc(Ω; ℂ)` for all
`1 ≤ p ≤ ∞`. -/
theorem MemComplexCkHolderLoc.memComplexWkpLoc [Fact (1 ≤ p)] {γ : ℝ≥0}
    (hu : MemComplexCkHolderLoc Ω k γ u) : MemComplexWkpLoc Ω p k u := by
  obtain ⟨_, _, uTilde, huv, hcd, _⟩ := hu
  intro U hU
  have hre : ContDiffOn ℝ k (fun x ↦ (uTilde x).re) Ω := Complex.reCLM.contDiff.comp_contDiffOn hcd
  have him : ContDiffOn ℝ k (fun x ↦ (uTilde x).im) Ω := Complex.imCLM.contDiff.comp_contDiffOn hcd
  obtain ⟨wre, hwre⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (p := p) k
    Ω.isOpen hre hU.1 (subset_closure) hU.2
  obtain ⟨wim, hwim⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (p := p) k
    Ω.isOpen him hU.1 (subset_closure) hU.2
  refine ⟨⟨wre, wim⟩, ?_⟩
  filter_upwards [ComplexWkp.toLp_ae_eq (⟨wre, wim⟩ : ComplexWkp volume U p k), hwre, hwim,
    ae_restrict_of_ae_restrict_of_subset hU.le huv] with x h1 h2 h3 h4
  rw [h1, h2, h3, mul_comm Complex.I _, Complex.re_add_im, ← h4]

/-- Compactly-contained open subset characterization of `MemComplexCkHolderLoc`. -/
theorem memComplexCkHolderLoc_iff_isCompactlyContained {γ : ℝ≥0} :
    MemComplexCkHolderLoc Ω k γ u ↔
      0 < γ ∧ γ ≤ 1 ∧ ∃ uTilde : EuclideanSpace ℝ (Fin N) → ℂ,
        u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] uTilde ∧
        ContDiffOn ℝ k uTilde Ω ∧
        ∀ α : MultiIndex N, MultiIndex.degree α = k →
          ∀ U : Opens (EuclideanSpace ℝ (Fin N)), IsCompactlyContained U Ω →
            ∃ C : ℝ≥0, HolderOnWith C γ (coordMultiDeriv α uTilde) U := by
  refine ⟨fun ⟨hγ0, hγ1, uTilde, huv, hcd, hhol⟩ ↦
      ⟨hγ0, hγ1, uTilde, huv, hcd, fun α hα U hU ↦ ?_⟩,
    fun ⟨hγ0, hγ1, uTilde, huv, hcd, hhol⟩ ↦
      ⟨hγ0, hγ1, uTilde, huv, hcd, fun α hα K hKΩ hKc ↦ ?_⟩⟩
  · obtain ⟨C, hC⟩ := hhol α hα (closure (U : Set _)) hU.2 hU.1
    exact ⟨C, hC.mono subset_closure⟩
  · obtain ⟨V, hVo, hKV, hVΩ, hVc⟩ :=
      exists_open_between_and_isCompact_closure hKc Ω.isOpen hKΩ
    obtain ⟨C, hC⟩ := hhol α hα ⟨V, hVo⟩ ⟨hVc, hVΩ⟩
    exact ⟨C, hC.mono hKV⟩

end LocalProperties

end LocalSpaces

/-! ### 3. Weak Multi-Index Derivatives and Smooth Cutoff Leibniz Rule -/

section WeakLineDeriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω U : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Order-casting `ℝ`-linear isometry equivalence `Wkp μ Ω p k₁ ≃ₗᵢ[ℝ] Wkp μ Ω p k₂`. -/
def wkpCastOrder {k₁ k₂ : ℕ} (h : k₁ = k₂) :
    TauCeti.Wkp μ Ω p k₁ ≃ₗᵢ[ℝ] TauCeti.Wkp μ Ω p k₂ := by
  subst h; exact LinearIsometryEquiv.refl ℝ _

private lemma value_wkpCastOrder {k₁ k₂ : ℕ} (h : k₁ = k₂) (w : TauCeti.Wkp μ Ω p k₁) :
    Wkp.value k₂ (wkpCastOrder h w) = Wkp.value k₁ w := by subst h; rfl

/-- Order-cast on `TauCeti.Wkp μ Ω p` along an equality `k₁ = k₂`. -/
@[expose] def wkpCast {k₁ k₂ : ℕ} (w : TauCeti.Wkp μ Ω p k₁) (h : k₁ = k₂) :
    TauCeti.Wkp μ Ω p k₂ :=
  wkpCastOrder h w

theorem wkpCast_def {k₁ k₂ : ℕ} (w : TauCeti.Wkp μ Ω p k₁) (h : k₁ = k₂) :
    wkpCast w h = wkpCastOrder h w := rfl

@[simp] theorem norm_wkpCast {k₁ k₂ : ℕ} (w : TauCeti.Wkp μ Ω p k₁) (h : k₁ = k₂) :
    ‖wkpCast w h‖ = ‖w‖ := LinearIsometryEquiv.norm_map _ w

theorem value_wkpCast {k₁ k₂ : ℕ} (w : TauCeti.Wkp μ Ω p k₁) (h : k₁ = k₂) :
    Wkp.value k₂ (wkpCast w h) = Wkp.value k₁ w := by subst h; rfl

/-- Iterated `ℝ`-linear lowering map `Wkp μ Ω p (m + d) →L[ℝ] Wkp μ Ω p m`. -/
def wkpLowerOrderAddL (m : ℕ) :
    (d : ℕ) → TauCeti.Wkp μ Ω p (m + d) →L[ℝ] TauCeti.Wkp μ Ω p m
  | 0 => ContinuousLinearMap.id ℝ _
  | d + 1 => (wkpLowerOrderAddL m d).comp (Wkp.lowerOrderL (m + d))

private lemma norm_wkpLowerOrderAddL_le (m d : ℕ) (w : TauCeti.Wkp μ Ω p (m + d)) :
    ‖wkpLowerOrderAddL m d w‖ ≤ ‖w‖ := by
  induction d with
  | zero => simp [wkpLowerOrderAddL]
  | succ d ih =>
    rw [wkpLowerOrderAddL, ContinuousLinearMap.comp_apply, Wkp.lowerOrderL_apply]
    exact (ih (Wkp.lowerOrder (m + d) w)).trans (Wkp.norm_lowerOrder_le (m + d) w)

private lemma value_wkpLowerOrderAddL (m d : ℕ) (w : TauCeti.Wkp μ Ω p (m + d)) :
    Wkp.value m (wkpLowerOrderAddL m d w) = Wkp.value (m + d) w := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [wkpLowerOrderAddL, ContinuousLinearMap.comp_apply, Wkp.lowerOrderL_apply]
    exact (ih (Wkp.lowerOrder (m + d) w)).trans (Wkp.value_succ (m + d) w).symm

/-- Canonical `ℝ`-linear lowering map `Wkp μ Ω p k →L[ℝ] Wkp μ Ω p m` for `m ≤ k`. -/
def wkpLowerOrderLeL {m k : ℕ} (hmk : m ≤ k) :
    TauCeti.Wkp μ Ω p k →L[ℝ] TauCeti.Wkp μ Ω p m :=
  (wkpLowerOrderAddL m (k - m)).comp
    (wkpCastOrder (Nat.add_sub_of_le hmk).symm).toLinearIsometry.toContinuousLinearMap

theorem norm_wkpLowerOrderLeL_le {m k : ℕ} (hmk : m ≤ k) (w : TauCeti.Wkp μ Ω p k) :
    ‖wkpLowerOrderLeL hmk w‖ ≤ ‖w‖ :=
  (norm_wkpLowerOrderAddL_le m (k - m) _).trans_eq (LinearIsometryEquiv.norm_map _ w)

theorem value_wkpLowerOrderLeL {m k : ℕ} (hmk : m ≤ k) (w : TauCeti.Wkp μ Ω p k) :
    Wkp.value m (wkpLowerOrderLeL hmk w) = Wkp.value k w := by
  simp [wkpLowerOrderLeL, value_wkpLowerOrderAddL, value_wkpCastOrder]

private lemma eq_of_hasWeakLineDerivOn {k : ℕ} {v : E} {w : TauCeti.Wkp μ Ω p (k + 1)}
    {d₁ d₂ : TauCeti.Wkp μ Ω p k}
    (h₁ : HasWeakLineDerivOn μ Ω (Wkp.value (k + 1) w) (Wkp.value k d₁) v)
    (h₂ : HasWeakLineDerivOn μ Ω (Wkp.value (k + 1) w) (Wkp.value k d₂) v) : d₁ = d₂ :=
  Wkp.ext k (Lp.ext (h₁.ae_eq h₂))

/-- Unbounded underlying linear map for directional weak derivative on `Wkp`. -/
def weakLineDerivWkpₗ {k : ℕ} (v : E) :
    TauCeti.Wkp μ Ω p (k + 1) →ₗ[ℝ] TauCeti.Wkp μ Ω p k where
  toFun w := (Wkp.exists_hasWeakLineDerivOn_value k w v).choose
  map_add' w₁ w₂ := by
    have h₁ := (Wkp.exists_hasWeakLineDerivOn_value k w₁ v).choose_spec
    have h₂ := (Wkp.exists_hasWeakLineDerivOn_value k w₂ v).choose_spec
    have h₁₂ := (Wkp.exists_hasWeakLineDerivOn_value k (w₁ + w₂) v).choose_spec
    refine eq_of_hasWeakLineDerivOn (v := v) (w := w₁ + w₂) h₁₂ ?_
    rw [Wkp.value_add, Wkp.value_add]
    refine ((h₁.add h₂).congr_ae ?_).congr_ae_deriv ?_
    · exact (Lp.coeFn_add (Wkp.value (k + 1) w₁) (Wkp.value (k + 1) w₂)).symm
    · exact (Lp.coeFn_add (Wkp.value k _) (Wkp.value k _)).symm
  map_smul' c w := by
    have hw := (Wkp.exists_hasWeakLineDerivOn_value k w v).choose_spec
    have hcw := (Wkp.exists_hasWeakLineDerivOn_value k (c • w) v).choose_spec
    refine eq_of_hasWeakLineDerivOn (v := v) (w := c • w) hcw ?_
    rw [RingHom.id_apply, Wkp.value_smul, Wkp.value_smul]
    refine ((hw.const_smul c).congr_ae ?_).congr_ae_deriv ?_
    · exact (Lp.coeFn_smul c (Wkp.value (k + 1) w)).symm
    · exact (Lp.coeFn_smul c (Wkp.value k _)).symm

private lemma hasWeakLineDerivOn_weakLineDerivWkpₗ {k : ℕ} (v : E)
    (w : TauCeti.Wkp μ Ω p (k + 1)) :
    HasWeakLineDerivOn μ Ω (Wkp.value (k + 1) w)
      (Wkp.value k (weakLineDerivWkpₗ (μ := μ) (Ω := Ω) (p := p) (k := k) v w)) v :=
  (Wkp.exists_hasWeakLineDerivOn_value k w v).choose_spec

/-- Continuous `ℝ`-linear directional weak derivative `W^{k+1, p}(Ω, μ) →L[ℝ] W^{k, p}(Ω, μ)`
along direction `v : E`. -/
def weakLineDerivWkpL (k : ℕ) (v : E) :
    TauCeti.Wkp μ Ω p (k + 1) →L[ℝ] TauCeti.Wkp μ Ω p k :=
  ContinuousLinearMap.ofSeqClosedGraph
    (g := weakLineDerivWkpₗ (μ := μ) (Ω := Ω) (p := p) (k := k) v)
    fun u x y hx hy ↦ by
      refine eq_of_hasWeakLineDerivOn ?_ (hasWeakLineDerivOn_weakLineDerivWkpₗ v x)
      rw [hasWeakLineDerivOn_iff_testFunction]
      refine ⟨inferInstance, Lp.locallyIntegrableOn _ Fact.out,
        Lp.locallyIntegrableOn _ Fact.out, fun φ ↦ ?_⟩
      obtain ⟨V, hVo, hKV, hVΩ, hVc⟩ :=
        exists_open_between_and_isCompact_closure φ.hasCompactSupport.isCompact Ω.isOpen
          φ.tsupport_subset
      let Vop : Opens E := ⟨V, hVo⟩
      have hVle : Vop ≤ Ω := SetLike.coe_subset_coe.2 (subset_closure.trans hVΩ)
      have hVsub : V ⊆ (Ω : Set E) := hVle
      have hVop : (Vop : Set E) = V := rfl
      have hμV : (μ.restrict (Ω : Set E)) V < ⊤ := by
        rw [Measure.restrict_apply hVo.measurableSet, Set.inter_eq_left.2 hVsub]
        exact (measure_mono subset_closure).trans_lt hVc.measure_lt_top
      have hxu : Tendsto (fun n ↦ Wkp.value (k + 1) (u n)) atTop (𝓝 (Wkp.value (k + 1) x)) := by
        have h0 := ((Wkp.valueL (mu := μ) (Omega := Ω) (p := p) (k + 1)).continuous.tendsto x).comp
          hx
        rw [← Wkp.valueL_apply (k + 1) x]
        exact h0.congr (fun n ↦ Wkp.valueL_apply (k + 1) (u n))
      have hyd : Tendsto (fun n ↦ Wkp.value k (weakLineDerivWkpₗ (μ := μ) (Ω := Ω) (p := p)
          (k := k) v (u n))) atTop (𝓝 (Wkp.value k y)) := by
        have h0 := ((Wkp.valueL (mu := μ) (Omega := Ω) (p := p) k).continuous.tendsto y).comp hy
        rw [← Wkp.valueL_apply k y]
        exact h0.congr (fun n ↦ Wkp.valueL_apply k
          (weakLineDerivWkpₗ (μ := μ) (Ω := Ω) (p := p) (k := k) v (u n)))
      have hx1 : Tendsto (fun n ↦ ∫⁻ z in (Vop : Set E),
          ‖Wkp.value (k + 1) (u n) z - Wkp.value (k + 1) x z‖ₑ ∂μ) atTop (𝓝 0) := by
        rw [hVop]
        simpa only [Measure.restrict_restrict_of_subset hVsub] using
          tendsto_setLIntegral_enorm_sub_of_tendsto_Lp hμV hxu
            (fun _ ↦ EventuallyEq.rfl) EventuallyEq.rfl
      have hy1 : Tendsto (fun n ↦ ∫⁻ z in (Vop : Set E),
          ‖Wkp.value k (weakLineDerivWkpₗ (μ := μ) (Ω := Ω) (p := p) (k := k) v (u n)) z -
            Wkp.value k y z‖ₑ ∂μ) atTop (𝓝 0) := by
        rw [hVop]
        simpa only [Measure.restrict_restrict_of_subset hVsub] using
          tendsto_setLIntegral_enorm_sub_of_tendsto_Lp hμV hyd
            (fun _ ↦ EventuallyEq.rfl) EventuallyEq.rfl
      have hlimV : HasWeakLineDerivOn μ Vop (Wkp.value (k + 1) x) (Wkp.value k y) v :=
        hasWeakLineDerivOn_of_tendsto_lintegral_enorm_sub
          ((Lp.locallyIntegrableOn _ Fact.out).mono_set hVle)
          ((Lp.locallyIntegrableOn _ Fact.out).mono_set hVle)
          (fun n ↦ (hasWeakLineDerivOn_weakLineDerivWkpₗ v (u n)).mono hVle) hx1 hy1
      let φV : 𝓓(Vop, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hKV⟩
      exact hlimV.integral_lineDeriv_smul_eq_neg_integral_smul φV

theorem hasWeakLineDerivOn_weakLineDerivWkpL {k : ℕ} (v : E) (w : TauCeti.Wkp μ Ω p (k + 1)) :
    HasWeakLineDerivOn μ Ω (Wkp.value (k + 1) w)
      (Wkp.value k (weakLineDerivWkpL (μ := μ) (Ω := Ω) (p := p) k v w)) v := by
  rw [weakLineDerivWkpL, ContinuousLinearMap.coeFn_ofSeqClosedGraph]
  exact hasWeakLineDerivOn_weakLineDerivWkpₗ v w

theorem eq_weakLineDerivWkpL_of_hasWeakLineDerivOn {k : ℕ} {v : E}
    {w : TauCeti.Wkp μ Ω p (k + 1)} {d : TauCeti.Wkp μ Ω p k}
    (hd : HasWeakLineDerivOn μ Ω (Wkp.value (k + 1) w) (Wkp.value k d) v) :
    d = weakLineDerivWkpL (μ := μ) (Ω := Ω) (p := p) k v w :=
  eq_of_hasWeakLineDerivOn hd (hasWeakLineDerivOn_weakLineDerivWkpL v w)

theorem lowerOrder_weakLineDerivWkpL {k : ℕ} (v : E) (w : TauCeti.Wkp μ Ω p (k + 2)) :
    Wkp.lowerOrder k (weakLineDerivWkpL (μ := μ) (Ω := Ω) (p := p) (k + 1) v w) =
      weakLineDerivWkpL k v (Wkp.lowerOrder (k + 1) w) := by
  refine eq_weakLineDerivWkpL_of_hasWeakLineDerivOn ?_
  rw [← Wkp.value_succ k, ← Wkp.value_succ (k + 1)]
  exact hasWeakLineDerivOn_weakLineDerivWkpL v w

theorem weakLineDerivWkpL_zero (v : E) (w : TauCeti.Wkp μ Ω p 1) :
    Wkp.value 0 (weakLineDerivWkpL (μ := μ) (Ω := Ω) (p := p) 0 v w) =
      (innerSL ℝ v).compLp (Wkp.iteratedGradient 0 w) := by
  refine Lp.ext (HasWeakLineDerivOn.ae_eq (u := Wkp.value 1 w) (v := v) ?_ ?_)
  · exact hasWeakLineDerivOn_weakLineDerivWkpL (μ := μ) (Ω := Ω) (p := p) v w
  · refine ((Wkp.hasWeakFDerivOn_value (mu := μ) (Omega := Ω) (p := p) w).hasWeakLineDerivOn
        v).congr_ae_deriv ?_
    filter_upwards [(innerSL ℝ v).coeFn_compLp (Wkp.iteratedGradient 0 w)] with x hx
    rw [hx, innerSL_apply_apply, innerSL_apply_apply, real_inner_comm]

theorem weakLineDerivWkpL_restrictL (hU : U ≤ Ω) (k : ℕ) (v : E)
    (w : TauCeti.Wkp μ Ω p (k + 1)) :
    Wkp.restrictL hU k (weakLineDerivWkpL (μ := μ) (Ω := Ω) (p := p) k v w) =
      weakLineDerivWkpL k v (Wkp.restrictL hU (k + 1) w) := by
  refine eq_weakLineDerivWkpL_of_hasWeakLineDerivOn ?_
  exact ((hasWeakLineDerivOn_weakLineDerivWkpL v w).mono hU).congr_ae
    (Wkp.value_restrictL_ae hU (k + 1) w).symm |>.congr_ae_deriv
    (Wkp.value_restrictL_ae hU k _).symm

/-- Continuous `ℂ`-linear directional weak derivative
`ComplexWkp μ Ω p (k + 1) →L[ℂ] ComplexWkp μ Ω p k` along `v : E`. -/
def weakLineDerivComplexWkpL (k : ℕ) (v : E) :
    ComplexWkp μ Ω p (k + 1) →L[ℂ] ComplexWkp μ Ω p k :=
  (weakLineDerivWkpL k v).complexify

theorem re_weakLineDerivComplexWkpL (k : ℕ) (v : E) (u : ComplexWkp μ Ω p (k + 1)) :
    (weakLineDerivComplexWkpL k v u).re = weakLineDerivWkpL k v u.re :=
  ContinuousLinearMap.complexify_apply_re _ _

theorem im_weakLineDerivComplexWkpL (k : ℕ) (v : E) (u : ComplexWkp μ Ω p (k + 1)) :
    (weakLineDerivComplexWkpL k v u).im = weakLineDerivWkpL k v u.im :=
  ContinuousLinearMap.complexify_apply_im _ _

end WeakLineDeriv

section WeakMultiDeriv

variable {N : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin N))} [μ.IsAddHaarMeasure]
  {Ω U : Opens (EuclideanSpace ℝ (Fin N))} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Iterated directional weak derivative along a coordinate list `l : List (Fin N)` on
`Wkp μ Ω p (m + l.length)`. -/
@[expose] def weakCoordDerivWkpAddL : ∀ (l : List (Fin N)) (m : ℕ),
    TauCeti.Wkp μ Ω p (m + l.length) →L[ℝ] TauCeti.Wkp μ Ω p m
  | [], _ => ContinuousLinearMap.id ℝ _
  | j :: js, m =>
    (weakLineDerivWkpL m (EuclideanSpace.single j 1)).comp
      ((weakCoordDerivWkpAddL js (m + 1)).comp
        ((wkpCastOrder (μ := μ) (Ω := Ω) (p := p)
          (Nat.succ_add m js.length).symm).toLinearIsometry.toContinuousLinearMap))

theorem weakCoordDerivWkpAddL_nil (m : ℕ)
    (w : TauCeti.Wkp μ Ω p (m + ([] : List (Fin N)).length)) :
    weakCoordDerivWkpAddL (μ := μ) (Ω := Ω) (p := p) [] m w = w := rfl

theorem weakCoordDerivWkpAddL_cons (j : Fin N) (js : List (Fin N)) (m : ℕ)
    (w : TauCeti.Wkp μ Ω p (m + (j :: js).length)) :
    weakCoordDerivWkpAddL (μ := μ) (Ω := Ω) (p := p) (j :: js) m w =
      weakLineDerivWkpL m (EuclideanSpace.single j 1)
        (weakCoordDerivWkpAddL js (m + 1) (wkpCast w (Nat.succ_add m js.length).symm)) := rfl

private def evalIteratedGradient :
    ∀ (j : ℕ), List (Fin N) → IteratedGradient (EuclideanSpace ℝ (Fin N)) j →L[ℝ] ℝ
  | 0, l => match l with
    | i :: _ => innerSL ℝ (EuclideanSpace.single i 1)
    | [] => 0
  | j + 1, l => match l with
    | i :: js =>
      (evalIteratedGradient j js).comp
        (ContinuousLinearMap.apply ℝ (IteratedGradient (EuclideanSpace ℝ (Fin N)) j)
          (EuclideanSpace.single i 1))
    | [] => 0

private lemma norm_evalIteratedGradient_le (j : ℕ) (l : List (Fin N)) :
    ‖evalIteratedGradient (N := N) j l‖ ≤ 1 := by
  induction j generalizing l with
  | zero =>
    cases l with
    | nil => simp [evalIteratedGradient]
    | cons i _ =>
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      simpa [evalIteratedGradient, PiLp.norm_single] using
        (abs_real_inner_le_norm (EuclideanSpace.single i (1 : ℝ)) x).trans
          (mul_le_of_le_one_left (norm_nonneg x) (by simp [PiLp.norm_single]))
  | succ j ih =>
    cases l with
    | nil => simp [evalIteratedGradient]
    | cons i js =>
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have happ : ‖ContinuousLinearMap.apply ℝ (IteratedGradient (EuclideanSpace ℝ (Fin N)) j)
          (EuclideanSpace.single i (1 : ℝ))‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦
          (A.le_opNorm _).trans (by simp [PiLp.norm_single])
      exact (mul_le_mul (ih js) happ (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- Integration by parts for `weakCoordDerivWkpAddL` against any real test function. -/
theorem integral_mul_coordinateDeriv_weakCoordDerivWkpAddL :
    ∀ (l : List (Fin N)) (m : ℕ) (w : TauCeti.Wkp μ Ω p (m + l.length)) (φ : 𝓓(Ω, ℝ)),
      ∫ x, Wkp.value (m + l.length) w x * TauCeti.coordinateDeriv l (φ : _ → ℝ) x ∂μ =
        (-1 : ℝ) ^ l.length *
          ∫ x, Wkp.value m (weakCoordDerivWkpAddL (μ := μ) (Ω := Ω) (p := p) l m w) x * φ x ∂μ
  | [], m, w, φ => by simp [weakCoordDerivWkpAddL, TauCeti.coordinateDeriv_nil]
  | j :: js, m, w, φ => by
    let v : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single j 1
    let w' : TauCeti.Wkp μ Ω p ((m + 1) + js.length) :=
      wkpCastOrder (μ := μ) (Ω := Ω) (p := p) (Nat.succ_add m js.length).symm w
    let dφ : 𝓓(Ω, ℝ) :=
      ⟨fun x ↦ fderiv ℝ (φ : _ → ℝ) x v,
        (φ.contDiff.fderiv_right (by simp)).clm_apply contDiff_const,
        HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport.isCompact
          ((subset_tsupport _).trans (tsupport_fderiv_apply_subset ℝ v)),
        (tsupport_fderiv_apply_subset ℝ v).trans φ.tsupport_subset⟩
    have hibp1 :=
      (hasWeakLineDerivOn_weakLineDerivWkpL (μ := μ) (Ω := Ω) (p := p) v
        (weakCoordDerivWkpAddL js (m + 1) w')).integral_lineDeriv_smul_eq_neg_integral_smul φ
    have hcoord : TauCeti.coordinateDeriv js (dφ : _ → ℝ) =
        TauCeti.coordinateDeriv (j :: js) (φ : _ → ℝ) := by
      funext x
      have h1 : TauCeti.coordinateDeriv [j] (φ : _ → ℝ) = (dφ : _ → ℝ) :=
        funext fun y ↦ by rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]; rfl
      rw [coordinateDeriv_perm_eq (List.perm_append_singleton j js).symm
          (φ.contDiff.contDiffAt.of_le (by simp)),
        TauCeti.coordinateDeriv_append, h1]
    have hih := integral_mul_coordinateDeriv_weakCoordDerivWkpAddL js (m + 1) w' dφ
    rw [hcoord] at hih
    have hcast_val : Wkp.value ((m + 1) + js.length) w' =
        Wkp.value (m + (j :: js).length) w :=
      value_wkpCastOrder (Nat.succ_add m js.length).symm w
    rw [hcast_val] at hih
    have hw_eq : weakLineDerivWkpL m v (weakCoordDerivWkpAddL js (m + 1) w') =
        weakCoordDerivWkpAddL (j :: js) m w := rfl
    have hdφ_line : ∀ x, lineDeriv ℝ (φ : _ → ℝ) x v = dφ x := fun x ↦
      (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
    have hdφ_eq : ∫ x, Wkp.value (m + 1) (weakCoordDerivWkpAddL js (m + 1) w') x * dφ x ∂μ =
        -∫ x, Wkp.value m (weakCoordDerivWkpAddL (j :: js) m w) x * φ x ∂μ := by
      rw [← hw_eq]
      have hsub1 : (fun x ↦ Wkp.value (m + 1) (weakCoordDerivWkpAddL js (m + 1) w') x * dφ x) =
          fun x ↦ lineDeriv ℝ (φ : _ → ℝ) x v •
            Wkp.value (m + 1) (weakCoordDerivWkpAddL js (m + 1) w') x := by
        funext x; rw [hdφ_line x, smul_eq_mul, mul_comm]
      have hsub2 : (fun x ↦ Wkp.value m (weakLineDerivWkpL m v
            (weakCoordDerivWkpAddL js (m + 1) w')) x * φ x) =
          fun x ↦ φ x • Wkp.value m (weakLineDerivWkpL m v
            (weakCoordDerivWkpAddL js (m + 1) w')) x := by
        funext x; rw [smul_eq_mul, mul_comm]
      rw [hsub1, hsub2]
      exact hibp1
    rw [hih, hdφ_eq]
    simp only [List.length_cons, pow_succ]
    ring

private lemma ae_eq_of_integral_mul_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    {Ω : Opens E} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f g : E → F} (hf : LocallyIntegrableOn f Ω μ)
    (hg : LocallyIntegrableOn g Ω μ)
    (h : ∀ φ : 𝓓(Ω, ℝ), ∫ x, (φ x : ℝ) • f x ∂μ = ∫ x, (φ x : ℝ) • g x ∂μ) :
    f =ᵐ[μ.restrict Ω] g := by
  have hzero := Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hf.sub hg)
    fun φ hφ hφc hφs ↦ by
      let Φ : 𝓓(Ω, ℝ) := ⟨φ, hφ, hφc, hφs⟩
      have hi1 := Φ.integrable_smul hf
      have hi2 := Φ.integrable_smul hg
      have heq : (fun x ↦ φ x • (f - g) x) =
          fun x ↦ (Φ x • f x) - (Φ x • g x) := by funext x; simp [Φ, smul_sub]
      rw [heq, integral_sub hi1 hi2, sub_eq_zero.2 (h Φ)]
  rw [Filter.EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet]
  filter_upwards [hzero] with x hx hxΩ
  simpa [sub_eq_zero] using hx hxΩ

private lemma eq_of_integral_mul_coordinateDeriv_eq (l : List (Fin N)) (m : ℕ)
    (w : TauCeti.Wkp μ Ω p (m + l.length)) (d : TauCeti.Wkp μ Ω p m)
    (h : ∀ φ : 𝓓(Ω, ℝ),
      ∫ x, Wkp.value (m + l.length) w x * TauCeti.coordinateDeriv l (φ : _ → ℝ) x ∂μ =
        (-1 : ℝ) ^ l.length * ∫ x, Wkp.value m d x * φ x ∂μ) :
    d = weakCoordDerivWkpAddL (μ := μ) (Ω := Ω) (p := p) l m w := by
  refine Wkp.ext m (Lp.ext (ae_eq_of_integral_mul_eq
    (Lp.locallyIntegrableOn _ Fact.out) (Lp.locallyIntegrableOn _ Fact.out) fun φ ↦ ?_))
  have hpow : ((-1 : ℝ) ^ l.length) ≠ 0 := by simp
  have h1 := (h φ).symm.trans (integral_mul_coordinateDeriv_weakCoordDerivWkpAddL l m w φ)
  simpa only [smul_eq_mul, mul_comm (φ _ : ℝ) _] using mul_left_cancel₀ hpow h1

private lemma lowerOrder_weakCoordDerivWkpAddL (l : List (Fin N)) (m : ℕ)
    (w : TauCeti.Wkp μ Ω p ((m + 1) + l.length)) :
    Wkp.lowerOrder m (weakCoordDerivWkpAddL (μ := μ) (Ω := Ω) (p := p) l (m + 1) w) =
      weakCoordDerivWkpAddL l m
        (Wkp.lowerOrder (m + l.length) (wkpCast w (Nat.succ_add m l.length))) := by
  refine eq_of_integral_mul_coordinateDeriv_eq l m
    (Wkp.lowerOrder (m + l.length) (wkpCast w (Nat.succ_add m l.length)))
    (Wkp.lowerOrder m (weakCoordDerivWkpAddL (μ := μ) (Ω := Ω) (p := p) l (m + 1) w)) fun φ ↦ ?_
  rw [← Wkp.value_succ, value_wkpCast, ← Wkp.value_succ]
  exact integral_mul_coordinateDeriv_weakCoordDerivWkpAddL l (m + 1) w φ

private lemma value_weakCoordDerivWkpAddL_eq_lower (l : List (Fin N)) (m : ℕ)
    (w : TauCeti.Wkp μ Ω p (m + l.length)) :
    Wkp.value m (weakCoordDerivWkpAddL (μ := μ) (Ω := Ω) (p := p) l m w) =
      Wkp.value 0 (weakCoordDerivWkpAddL l 0
        (wkpCast (wkpLowerOrderLeL (Nat.le_add_left l.length m) w)
          (Nat.zero_add l.length).symm)) := by
  induction m with
  | zero =>
    apply congrArg (Wkp.value 0 ∘ weakCoordDerivWkpAddL (μ := μ) (Ω := Ω) (p := p) l 0)
    refine Wkp.ext (0 + l.length) ?_
    rw [value_wkpCast, value_wkpLowerOrderLeL]
  | succ m ih =>
    rw [Wkp.value_succ m (weakCoordDerivWkpAddL (μ := μ) (Ω := Ω) (p := p) l (m + 1) w),
      lowerOrder_weakCoordDerivWkpAddL l m w,
      ih (Wkp.lowerOrder (m + l.length) (wkpCast w (Nat.succ_add m l.length)))]
    congr 1
    refine congrArg (weakCoordDerivWkpAddL (μ := μ) (Ω := Ω) (p := p) l 0) ?_
    refine Wkp.ext (0 + l.length) ?_
    rw [value_wkpCast, value_wkpLowerOrderLeL, value_wkpCast, value_wkpLowerOrderLeL,
      ← Wkp.value_succ, value_wkpCast]

theorem weakCoordDerivWkpAddL_perm {l₁ l₂ : List (Fin N)} (hperm : l₁.Perm l₂) (m : ℕ)
    (w : TauCeti.Wkp μ Ω p (m + l₁.length)) :
    weakCoordDerivWkpAddL (μ := μ) (Ω := Ω) (p := p) l₁ m w =
      weakCoordDerivWkpAddL l₂ m (wkpCast w (by rw [hperm.length_eq])) := by
  symm
  refine eq_of_integral_mul_coordinateDeriv_eq l₁ m w _ fun φ ↦ ?_
  have hc : TauCeti.coordinateDeriv l₁ (φ : _ → ℝ) = TauCeti.coordinateDeriv l₂ (φ : _ → ℝ) :=
    funext fun x ↦ coordinateDeriv_perm_eq hperm (φ.contDiff.contDiffAt.of_le (by simp))
  have hl : m + l₁.length = m + l₂.length := by rw [hperm.length_eq]
  have h1 := integral_mul_coordinateDeriv_weakCoordDerivWkpAddL l₂ m (wkpCast w hl) φ
  have hpow : (-1 : ℝ) ^ l₂.length = (-1 : ℝ) ^ l₁.length := by rw [hperm.length_eq]
  rw [value_wkpCast w hl, ← hc, hpow] at h1
  exact h1

theorem weakCoordDerivWkpAddL_append (l₁ l₂ : List (Fin N)) (m : ℕ)
    (w : TauCeti.Wkp μ Ω p (m + (l₁ ++ l₂).length)) :
    weakCoordDerivWkpAddL (μ := μ) (Ω := Ω) (p := p) (l₁ ++ l₂) m w =
      weakCoordDerivWkpAddL l₁ m
        (weakCoordDerivWkpAddL l₂ (m + l₁.length)
          (wkpCast w (by rw [List.length_append, add_assoc]))) := by
  symm
  refine eq_of_integral_mul_coordinateDeriv_eq (l₁ ++ l₂) m w _ fun φ ↦ ?_
  let ψ : 𝓓(Ω, ℝ) :=
    ⟨TauCeti.coordinateDeriv l₁ (φ : _ → ℝ),
      φ.contDiff.coordinateDeriv l₁,
      (coordinateDeriv_hasCompactSupport_tsupport φ l₁).1,
      (coordinateDeriv_hasCompactSupport_tsupport φ l₁).2⟩
  have hcast : m + (l₁ ++ l₂).length = (m + l₁.length) + l₂.length := by
    rw [List.length_append, add_assoc]
  have h1 := integral_mul_coordinateDeriv_weakCoordDerivWkpAddL l₁ m
    (weakCoordDerivWkpAddL l₂ (m + l₁.length) (wkpCast w hcast)) φ
  have h2 := integral_mul_coordinateDeriv_weakCoordDerivWkpAddL l₂ (m + l₁.length)
    (wkpCast w hcast) ψ
  have hc : TauCeti.coordinateDeriv l₂ (ψ : _ → ℝ) =
      TauCeti.coordinateDeriv (l₁ ++ l₂) (φ : _ → ℝ) := by
    funext x
    rw [coordinateDeriv_perm_eq (List.perm_comm.1 (List.perm_append_comm))
        (φ.contDiff.contDiffAt.of_le (by simp)),
      TauCeti.coordinateDeriv_append]
    rfl
  rw [hc, value_wkpCast] at h2
  have hpow : (-1 : ℝ) ^ l₂.length * (-1 : ℝ) ^ l₁.length =
      (-1 : ℝ) ^ (l₁ ++ l₂).length := by
    rw [List.length_append, pow_add, mul_comm]
  calc
    ∫ x, Wkp.value (m + (l₁ ++ l₂).length) w x *
        TauCeti.coordinateDeriv (l₁ ++ l₂) (φ : _ → ℝ) x ∂μ
      = (-1 : ℝ) ^ l₂.length * ∫ x, Wkp.value (m + l₁.length)
          (weakCoordDerivWkpAddL l₂ (m + l₁.length) (wkpCast w hcast)) x * ψ x ∂μ := h2
    _ = (-1 : ℝ) ^ l₂.length * ((-1 : ℝ) ^ l₁.length * ∫ x, Wkp.value m
          (weakCoordDerivWkpAddL l₁ m (weakCoordDerivWkpAddL l₂ (m + l₁.length)
            (wkpCast w hcast))) x * φ x ∂μ) := by
        congr 1
    _ = (-1 : ℝ) ^ (l₁ ++ l₂).length * ∫ x, Wkp.value m
          (weakCoordDerivWkpAddL l₁ m (weakCoordDerivWkpAddL l₂ (m + l₁.length)
            (wkpCast w (by rw [List.length_append, add_assoc])))) x * φ x ∂μ := by
        rw [← mul_assoc, hpow]

theorem weakCoordDerivWkpAddL_restrictL (hU : U ≤ Ω) (l : List (Fin N)) (m : ℕ)
    (w : TauCeti.Wkp μ Ω p (m + l.length)) :
    Wkp.restrictL hU m (weakCoordDerivWkpAddL (μ := μ) (Ω := Ω) (p := p) l m w) =
      weakCoordDerivWkpAddL l m (Wkp.restrictL hU (m + l.length) w) := by
  refine eq_of_integral_mul_coordinateDeriv_eq l m (Wkp.restrictL hU (m + l.length) w)
    (Wkp.restrictL hU m (weakCoordDerivWkpAddL (μ := μ) (Ω := Ω) (p := p) l m w)) fun φ ↦ ?_
  let φΩ : 𝓓(Ω, ℝ) := TestFunction.monoCLM ℝ φ
  have hφ_eq : ∀ x, (φΩ : _ → ℝ) x = φ x := fun x ↦ by
    simp [φΩ, TestFunction.monoCLM_apply, hU]
  have hibp := integral_mul_coordinateDeriv_weakCoordDerivWkpAddL l m w φΩ
  have hlhs : ∫ x, Wkp.value (m + l.length) (Wkp.restrictL hU (m + l.length) w) x *
      TauCeti.coordinateDeriv l (φ : _ → ℝ) x ∂μ =
      ∫ x, Wkp.value (m + l.length) w x * TauCeti.coordinateDeriv l (φΩ : _ → ℝ) x ∂μ := by
    refine integral_congr_ae ?_
    have hzero : ∀ x ∉ (U : Set _), TauCeti.coordinateDeriv l (φ : _ → ℝ) x = 0 := fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun hmem ↦ hx
        ((coordinateDeriv_hasCompactSupport_tsupport φ l).2 hmem)
    have hres := (ae_restrict_iff' U.isOpen.measurableSet).1
      (Wkp.value_restrictL_ae hU (m + l.length) w)
    filter_upwards [hres] with x hx
    by_cases hxU : x ∈ (U : Set _)
    · rw [hx hxU, show (φΩ : _ → ℝ) = φ from funext hφ_eq]
    · simp [hzero x hxU, show (φΩ : _ → ℝ) = φ from funext hφ_eq]
  have hrhs : ∫ x, Wkp.value m (Wkp.restrictL hU m (weakCoordDerivWkpAddL l m w)) x * φ x ∂μ =
      ∫ x, Wkp.value m (weakCoordDerivWkpAddL l m w) x * φΩ x ∂μ := by
    refine integral_congr_ae ?_
    have hres := (ae_restrict_iff' U.isOpen.measurableSet).1
      (Wkp.value_restrictL_ae hU m (weakCoordDerivWkpAddL (μ := μ) (Ω := Ω) (p := p) l m w))
    filter_upwards [hres] with x hx
    by_cases hxU : x ∈ (U : Set _)
    · rw [hx hxU, hφ_eq]
    · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hxU (φ.tsupport_subset hmem)
      simp [h0, hφ_eq]
  rw [hlhs, hrhs, hibp]


private lemma value_weakCoordDerivWkpAddL_zero_eq_compLp :
    ∀ (l : List (Fin N)) (hne : l ≠ []) (w : TauCeti.Wkp μ Ω p (0 + l.length)),
      Wkp.value 0 (weakCoordDerivWkpAddL (μ := μ) (Ω := Ω) (p := p) l 0 w) =
        (evalIteratedGradient (l.length - 1) l).compLp
          (Wkp.iteratedGradient (l.length - 1)
            (wkpCast w (by
              rw [Nat.zero_add]
              exact (Nat.sub_add_cancel
                (Nat.succ_le_of_lt (List.length_pos_iff.2 hne))).symm))) := by
  intro l hne w
  cases l with
  | nil => exact absurd rfl hne
  | cons j js =>
    induction js generalizing j with
    | nil =>
      have hw1 : weakCoordDerivWkpAddL [j] 0 w =
          weakLineDerivWkpL 0 (EuclideanSpace.single j 1) (wkpCast w (Nat.zero_add 1)) := by
        rw [weakCoordDerivWkpAddL_cons, weakCoordDerivWkpAddL_nil]
      rw [hw1, weakLineDerivWkpL_zero]
      congr 1
    | cons k ks ih =>
      let w' : TauCeti.Wkp μ Ω p (ks.length + 2) :=
        wkpCast w (by simp [List.length_cons])
      let wPrev : TauCeti.Wkp μ Ω p (0 + (k :: ks).length) :=
        wkpCast (Wkp.lowerOrder (ks.length + 1) w') (by simp [List.length_cons])
      have hih := ih k (List.cons_ne_nil k ks) wPrev
      have hval1 : Wkp.value 1 (weakCoordDerivWkpAddL (k :: ks) 1
          (wkpCast w (Nat.succ_add 0 (k :: ks).length).symm)) =
          Wkp.value 0 (weakCoordDerivWkpAddL (k :: ks) 0 wPrev) := by
        rw [value_weakCoordDerivWkpAddL_eq_lower]
        congr 2
        refine Wkp.ext _ ?_
        rw [value_wkpCast, value_wkpLowerOrderLeL, value_wkpCast]
        dsimp [wPrev]
        rw [value_wkpCast, ← Wkp.value_succ]
        dsimp [w']
        rw [value_wkpCast]
      have hprev_ig :
          Wkp.iteratedGradient ((k :: ks).length - 1)
            (wkpCast wPrev (by
              rw [Nat.zero_add]
              exact (Nat.sub_add_cancel
                (Nat.succ_le_of_lt (List.length_pos_iff.2 (List.cons_ne_nil k ks)))).symm)) =
          Wkp.iteratedGradient ks.length (Wkp.lowerOrder (ks.length + 1) w') := by
        congr 1
        exact Wkp.ext _ (by simp [wPrev, value_wkpCast])
      rw [hprev_ig] at hih
      have hweak_grad :=
        (Wkp.hasWeakFDerivOn_iteratedGradient ks.length w').clm_comp
          (evalIteratedGradient ks.length (k :: ks))
      have hline := (hweak_grad.hasWeakLineDerivOn (EuclideanSpace.single j 1)).congr_ae
        (EventuallyEq.symm ((evalIteratedGradient ks.length (k :: ks)).coeFn_compLp
          (Wkp.iteratedGradient ks.length (Wkp.lowerOrder (ks.length + 1) w'))))
        |>.congr_ae_deriv (EventuallyEq.symm
          ((evalIteratedGradient (ks.length + 1) (j :: k :: ks)).coeFn_compLp
            (Wkp.iteratedGradient (ks.length + 1) w')))
      have hih' : Wkp.value 0 (weakCoordDerivWkpAddL (k :: ks) 0 wPrev) =
          (evalIteratedGradient ks.length (k :: ks)).compLp
            (Wkp.iteratedGradient ks.length (Wkp.lowerOrder (ks.length + 1) w')) := hih
      rw [← hih', ← hval1] at hline
      have hw_line := hasWeakLineDerivOn_weakLineDerivWkpL (μ := μ) (Ω := Ω) (p := p)
        (k := 0) (EuclideanSpace.single j 1)
        (weakCoordDerivWkpAddL (k :: ks) 1 (wkpCast w (Nat.succ_add 0 (k :: ks).length).symm))
      have hae_eq : Wkp.value 0 (weakLineDerivWkpL 0 (EuclideanSpace.single j 1)
            (weakCoordDerivWkpAddL (k :: ks) 1
              (wkpCast w (Nat.succ_add 0 (k :: ks).length).symm))) =
          (evalIteratedGradient (ks.length + 1) (j :: k :: ks)).compLp
            (Wkp.iteratedGradient (ks.length + 1) w') :=
        Lp.ext (hw_line.ae_eq hline)
      have heq2 : weakCoordDerivWkpAddL (j :: k :: ks) 0 w =
          weakLineDerivWkpL 0 (EuclideanSpace.single j 1)
            (weakCoordDerivWkpAddL (k :: ks) 1
              (wkpCast w (Nat.succ_add 0 (k :: ks).length).symm)) :=
        weakCoordDerivWkpAddL_cons j (k :: ks) 0 w
      have hfin : (evalIteratedGradient (ks.length + 1) (j :: k :: ks)).compLp
            (Wkp.iteratedGradient (ks.length + 1) w') =
          (evalIteratedGradient ((j :: k :: ks).length - 1) (j :: k :: ks)).compLp
            (Wkp.iteratedGradient ((j :: k :: ks).length - 1) (wkpCast w (by
              rw [Nat.zero_add]
              exact (Nat.sub_add_cancel
                (Nat.succ_le_of_lt (List.length_pos_iff.2 hne))).symm))) := by
        congr 1
      rw [heq2, hae_eq, hfin]

/-- Norm bound on `weakCoordDerivWkpAddL`: `‖Wkp.value m (weakCoordDerivWkpAddL l m w)‖ ≤ ‖w‖`. -/
theorem norm_value_weakCoordDerivWkpAddL_le (l : List (Fin N)) (m : ℕ)
    (w : TauCeti.Wkp μ Ω p (m + l.length)) :
    ‖Wkp.value m (weakCoordDerivWkpAddL (μ := μ) (Ω := Ω) (p := p) l m w)‖ ≤ ‖w‖ := by
  cases l with
  | nil =>
    rw [weakCoordDerivWkpAddL_nil]; exact Wkp.norm_value_le m w
  | cons j js =>
    rw [value_weakCoordDerivWkpAddL_eq_lower, value_weakCoordDerivWkpAddL_zero_eq_compLp
      (j :: js) (List.cons_ne_nil j js)]
    refine (ContinuousLinearMap.norm_compLp_le _ _).trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg _) (norm_evalIteratedGradient_le _ _)).trans ?_
    exact (Wkp.norm_iteratedGradient_le _ _).trans
      (by rw [norm_wkpCast, norm_wkpCast]
          exact norm_wkpLowerOrderLeL_le (Nat.le_add_left (j :: js).length m) w)

end WeakMultiDeriv

end HigherOrderElliptic
