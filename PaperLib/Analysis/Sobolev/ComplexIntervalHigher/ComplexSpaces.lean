/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.ComplexIntervalHigher.RealFoundations
public import PaperLib.Analysis.Sobolev.ComplexW12.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import TauCeti.Analysis.Normed.Lp.ProdLp

/-!
# Complex One-Dimensional Higher-Order Interval Hilbert Sobolev Spaces

This module builds the complex one-dimensional higher-order Hilbert Sobolev spaces on open
subsets `Ω ⊆ ℝ` and bounded open intervals `(a, b)` (`a < b`), on top of
`PaperLib.Analysis.Sobolev.ComplexIntervalHigher.RealFoundations` and
`PaperLib.Analysis.Sobolev.ComplexW12.Basic`:

1. **Complex `L²` bridge and operator complexification**: the isometric `ℂ`-linear isomorphism
   `Sobolev.mkComplexLp` identifying the `L²`-Hilbert complexification of `L²(Ω; ℝ)` with
   `L²(Ω; ℂ)`, together with compactness preservation under `L²`-complexification
   (`ContinuousLinearMap.isCompactOperator_complexifyL2`).
2. **Higher-order complex 1D Sobolev spaces (`Sobolev.WkpComplex Ω k`)**: the `L²`-Hilbert
   complexification `H^k(Ω; ℂ)` of `W^{k,2}(Ω; ℝ)`, with real/imaginary projections, lower-order
   forgetting maps, injective `L²(Ω; ℂ)` value embedding, scalar `(k + 1)`-st weak derivatives,
   orthogonal squared-norm recursion, differentiation into `W^{1,2}(Ω; ℂ)`, and first-order
   projection from `H²(Ω; ℂ)`.
3. **One-dimensional complex `W^{1,2}` weak derivative (`Sobolev.W12Complex.derivL`)**:
   norm-squared decomposition and first-order complex integration by parts on `W^{1,2}_0(Ω; ℂ)`.
4. **Zero-boundary Hilbert spaces `H¹₀(a, b; ℂ)` (`Sobolev.H10Complex a b`) and
   `H²₀(a, b; ℂ)` (`Sobolev.H20Complex a b`)**: complete complex Hilbert spaces with injective,
   dense-range, Rellich–Kondrachov compact `L²(a, b; ℂ)` value embeddings, weak derivatives,
   first- and second-order Poincaré inequalities, two-sided norm equivalences, and first-order and
   cross integration by parts.

## Main declarations

* `Sobolev.mkComplexLp`, `Sobolev.mkComplexLp_apply_ae`, `Sobolev.inner_mkComplexLp`,
  `Sobolev.norm_mkComplexLp`, `Sobolev.mkComplexLp_injective`, `Sobolev.mkComplexLp_surjective`,
  `ContinuousLinearMap.isCompactOperator_complexifyL2`.
* `Sobolev.WkpComplex`, `Sobolev.WkpComplex.re`, `Sobolev.WkpComplex.im`,
  `Sobolev.WkpComplex.mk`, `Sobolev.WkpComplex.ext`, `Sobolev.WkpComplex.instInnerProductSpace`,
  `Sobolev.WkpComplex.lowerOrderL`, `Sobolev.WkpComplex.valueL`,
  `Sobolev.WkpComplex.valueL_injective`, `Sobolev.WkpComplex.derivL`,
  `Sobolev.WkpComplex.norm_derivL_sq`, `Sobolev.WkpComplex.norm_sq_succ`,
  `Sobolev.WkpComplex.iteratedDerivToW12L`, `Sobolev.WkpComplex.firstOrderTwoL`,
  `Sobolev.WkpComplex.norm_firstOrderTwoL`.
* `Sobolev.W12Complex.derivL`, `Sobolev.W12Complex.derivL_apply_ae`,
  `Sobolev.W12Complex.norm_derivL_sq`, `Sobolev.W12Complex.norm_sq_eq_value_deriv`,
  `Sobolev.W12Complex.inner_value_deriv_eq_neg_of_mem_w12Zero`.
* `Sobolev.H10Complex`, `Sobolev.H10Complex.instCompleteSpace`, `Sobolev.H10Complex.valueL`,
  `Sobolev.H10Complex.derivL`, `Sobolev.H10Complex.valueL_injective`,
  `Sobolev.H10Complex.denseRange_valueL`, `Sobolev.H10Complex.isCompactOperator_valueL`,
  `Sobolev.H10Complex.norm_sq_eq`, `Sobolev.H10Complex.norm_valueL_le`,
  `Sobolev.H10Complex.norm_le_mul_norm_derivL`, `Sobolev.H10Complex.norm_derivL_le`,
  `Sobolev.H10Complex.inner_valueL_derivL`.
* `Sobolev.w22ZeroSubmodule`, `Sobolev.mem_w22ZeroSubmodule_iff`,
  `Sobolev.w22ZeroSubmodule_isClosed`, `Sobolev.H20Complex`,
  `Sobolev.H20Complex.instCompleteSpace`, `Sobolev.H20Complex.instInnerProductSpace`,
  `Sobolev.H20Complex.valueL`, `Sobolev.H20Complex.toH10ComplexL`,
  `Sobolev.H20Complex.valueL_toH10ComplexL`, `Sobolev.H20Complex.derivToH10ComplexL`,
  `Sobolev.H20Complex.deriv1L`, `Sobolev.H20Complex.deriv2L`,
  `Sobolev.H20Complex.valueL_derivToH10ComplexL`, `Sobolev.H20Complex.derivL_derivToH10ComplexL`,
  `Sobolev.H20Complex.valueL_injective`, `Sobolev.H20Complex.denseRange_valueL`,
  `Sobolev.H20Complex.isCompactOperator_valueL`, `Sobolev.H20Complex.norm_sq_eq`,
  `Sobolev.H20Complex.norm_deriv1L_le`, `Sobolev.H20Complex.norm_valueL_le`,
  `Sobolev.H20Complex.norm_le_mul_norm_deriv2L`, `Sobolev.H20Complex.norm_deriv2L_le`,
  `Sobolev.H20Complex.inner_deriv1L_h10`.

## References

* Kaïs Ammari, Vilmos Komornik, Mauricio Sepúlveda, Octavio Vera, *Stability of the Rao-Nakra
  sandwich beam with a dissipation of fractional derivative type: theoretical and numerical
  study*, arXiv:2405.18619 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace TauCeti
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

namespace Sobolev

/-! ### Section 1: Complex `L²` bridge and operator complexification -/

section ComplexL2Bridge

private def mkComplexLpReal (Omega : Opens ℝ) :
    WithLp 2 (Complexification (Lp ℝ 2 (volume.restrict (Omega : Set ℝ)))) →L[ℝ]
      Lp ℂ 2 (volume.restrict (Omega : Set ℝ)) :=
  ((TauCeti.W12Complex.ofRealLpCLM (volume : Measure ℝ) Omega).comp
    ((WithLp.fstL 2 ℝ _ _).comp
      (WithLp.complexificationEquivProd _).toLinearIsometry.toContinuousLinearMap)) +
  ((TauCeti.W12Complex.iMulOfRealLpCLM (volume : Measure ℝ) Omega).comp
    ((WithLp.sndL 2 ℝ _ _).comp
      (WithLp.complexificationEquivProd _).toLinearIsometry.toContinuousLinearMap))

private lemma mkComplexLpReal_apply_ae (Omega : Opens ℝ)
    (z : WithLp 2 (Complexification (Lp ℝ 2 (volume.restrict (Omega : Set ℝ))))) :
    ∀ᵐ x ∂volume.restrict (Omega : Set ℝ),
      mkComplexLpReal Omega z x = (z.ofLp.re x : ℂ) + Complex.I * (z.ofLp.im x : ℂ) := by
  have him : ⇑(TauCeti.W12Complex.iMulOfRealLpCLM (volume : Measure ℝ) Omega z.ofLp.im) =ᵐ[
      volume.restrict (Omega : Set ℝ)] fun x ↦ Complex.I * (z.ofLp.im x : ℂ) := by
    filter_upwards [((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).coeFn_compLpL (p := 2)
      (μ := volume.restrict (Omega : Set ℝ)) z.ofLp.im] with x hx
    change ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLpL 2
      (volume.restrict (Omega : Set ℝ)) z.ofLp.im x = _
    rw [hx]; simp [Complex.real_smul, mul_comm]
  have heq : mkComplexLpReal Omega z =
      TauCeti.W12Complex.ofRealLpCLM (volume : Measure ℝ) Omega z.ofLp.re +
        TauCeti.W12Complex.iMulOfRealLpCLM (volume : Measure ℝ) Omega z.ofLp.im := by
    simp [mkComplexLpReal]
  rw [heq]
  filter_upwards [Lp.coeFn_add
      (TauCeti.W12Complex.ofRealLpCLM (volume : Measure ℝ) Omega z.ofLp.re)
      (TauCeti.W12Complex.iMulOfRealLpCLM (volume : Measure ℝ) Omega z.ofLp.im),
    Complex.ofRealCLM.coeFn_compLpL (p := 2) (μ := volume.restrict (Omega : Set ℝ)) z.ofLp.re,
    him] with x hadd h1 h2
  rw [hadd, Pi.add_apply, h2]
  change (Complex.ofRealCLM.compLpL 2 (volume.restrict (Omega : Set ℝ)) z.ofLp.re) x + _ = _
  rw [h1]; rfl

/-- Canonical `ℂ`-linear isometric isomorphism from the `L²`-complexification of `L²(Ω; ℝ)` to
`L²(Ω; ℂ)`. -/
def mkComplexLp (Omega : Opens ℝ) :
    WithLp 2 (Complexification (Lp ℝ 2 (volume.restrict (Omega : Set ℝ)))) →L[ℂ]
      Lp ℂ 2 (volume.restrict (Omega : Set ℝ)) where
  toFun := mkComplexLpReal Omega
  map_add' := (mkComplexLpReal Omega).map_add
  map_smul' := fun c z ↦ Lp.ext <| by
    filter_upwards [mkComplexLpReal_apply_ae Omega (c • z),
      Lp.coeFn_smul c (mkComplexLpReal Omega z), mkComplexLpReal_apply_ae Omega z,
      Lp.coeFn_sub (c.re • z.ofLp.re) (c.im • z.ofLp.im),
      Lp.coeFn_smul c.re z.ofLp.re, Lp.coeFn_smul c.im z.ofLp.im,
      Lp.coeFn_add (c.im • z.ofLp.re) (c.re • z.ofLp.im),
      Lp.coeFn_smul c.im z.ofLp.re, Lp.coeFn_smul c.re z.ofLp.im]
      with x hcz hsm hz hsub hs1 hs2 hadd hs3 hs4
    change mkComplexLpReal Omega (c • z) x = (c • mkComplexLpReal Omega z) x
    rw [hcz, hsm, Pi.smul_apply, smul_eq_mul, hz]
    have hre' : (c • z).ofLp.re x = c.re * z.ofLp.re x - c.im * z.ofLp.im x := by
      change (c.re • z.ofLp.re - c.im • z.ofLp.im) x = _
      rw [hsub, Pi.sub_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have him' : (c • z).ofLp.im x = c.im * z.ofLp.re x + c.re * z.ofLp.im x := by
      change (c.im • z.ofLp.re + c.re • z.ofLp.im) x = _
      rw [hadd, Pi.add_apply, hs3, hs4, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    rw [hre', him']; apply Complex.ext <;> simp; ring
  cont := (mkComplexLpReal Omega).continuous

/-- Almost everywhere on `Ω`, `mkComplexLp Omega z x = z.re x + i z.im x`. -/
theorem mkComplexLp_apply_ae (Omega : Opens ℝ)
    (z : WithLp 2 (Complexification (Lp ℝ 2 (volume.restrict (Omega : Set ℝ))))) :
    ∀ᵐ x ∂volume.restrict (Omega : Set ℝ),
      mkComplexLp Omega z x = (z.ofLp.re x : ℂ) + Complex.I * (z.ofLp.im x : ℂ) :=
  mkComplexLpReal_apply_ae Omega z

/-- `Sobolev.mkComplexLp` preserves the complex `L²` inner product. -/
theorem inner_mkComplexLp (Omega : Opens ℝ)
    (z w : WithLp 2 (Complexification (Lp ℝ 2 (volume.restrict (Omega : Set ℝ))))) :
    ⟪mkComplexLp Omega z, mkComplexLp Omega w⟫_ℂ = ⟪z, w⟫_ℂ := by
  rw [L2.inner_def]
  have h1 := L2.integrable_inner (𝕜 := ℝ) z.ofLp.re w.ofLp.re
  have h2 := L2.integrable_inner (𝕜 := ℝ) z.ofLp.im w.ofLp.im
  have h3 := L2.integrable_inner (𝕜 := ℝ) z.ofLp.re w.ofLp.im
  have h4 := L2.integrable_inner (𝕜 := ℝ) z.ofLp.im w.ofLp.re
  have hint_c : Integrable (fun x ↦ ⟪mkComplexLp Omega z x, mkComplexLp Omega w x⟫_ℂ)
      (volume.restrict (Omega : Set ℝ)) :=
    L2.integrable_inner (𝕜 := ℂ) (mkComplexLp Omega z) (mkComplexLp Omega w)
  apply Complex.ext
  · have hre_int := Complex.reCLM.integral_comp_comm hint_c
    simp only [Complex.reCLM_apply] at hre_int
    change (∫ x, ⟪mkComplexLp Omega z x, mkComplexLp Omega w x⟫_ℂ
      ∂volume.restrict (Omega : Set ℝ)).re = _
    rw [← hre_int, WithLp.complexification_re_inner, L2.inner_def, L2.inner_def,
      ← integral_add h1 h2]
    refine integral_congr_ae ?_
    filter_upwards [mkComplexLp_apply_ae Omega z, mkComplexLp_apply_ae Omega w] with x hz hw
    simp only [hz, hw, RCLike.inner_apply]; simp [mul_comm]
  · have him_int := Complex.imCLM.integral_comp_comm hint_c
    simp only [Complex.imCLM_apply] at him_int
    change (∫ x, ⟪mkComplexLp Omega z x, mkComplexLp Omega w x⟫_ℂ
      ∂volume.restrict (Omega : Set ℝ)).im = _
    rw [← him_int, WithLp.complexification_im_inner, L2.inner_def, L2.inner_def,
      ← integral_sub h3 h4]
    refine integral_congr_ae ?_
    filter_upwards [mkComplexLp_apply_ae Omega z, mkComplexLp_apply_ae Omega w] with x hz hw
    simp only [hz, hw, RCLike.inner_apply]; simp [mul_comm]; ring

/-- `Sobolev.mkComplexLp` is an isometry. -/
theorem norm_mkComplexLp (Omega : Opens ℝ)
    (z : WithLp 2 (Complexification (Lp ℝ 2 (volume.restrict (Omega : Set ℝ))))) :
    ‖mkComplexLp Omega z‖ = ‖z‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), inner_mkComplexLp]

/-- `Sobolev.mkComplexLp` is injective. -/
theorem mkComplexLp_injective (Omega : Opens ℝ) :
    Function.Injective (mkComplexLp Omega) := fun z w h ↦ by
  rw [← sub_eq_zero]
  have h0 : ‖mkComplexLp Omega (z - w)‖ = 0 := by rw [map_sub, h, sub_self, norm_zero]
  rwa [norm_mkComplexLp, norm_eq_zero] at h0

/-- `Sobolev.mkComplexLp` is surjective onto `L²(Ω; ℂ)`. -/
theorem mkComplexLp_surjective (Omega : Opens ℝ) :
    Function.Surjective (mkComplexLp Omega) := fun f ↦ by
  let fRe := Complex.reCLM.compLpL 2 (volume.restrict (Omega : Set ℝ)) f
  let fIm := Complex.imCLM.compLpL 2 (volume.restrict (Omega : Set ℝ)) f
  refine ⟨WithLp.toLp 2 ⟨fRe, fIm⟩, Lp.ext ?_⟩
  filter_upwards [mkComplexLp_apply_ae Omega (WithLp.toLp 2 ⟨fRe, fIm⟩),
    Complex.reCLM.coeFn_compLpL (p := 2) (μ := volume.restrict (Omega : Set ℝ)) f,
    Complex.imCLM.coeFn_compLpL (p := 2) (μ := volume.restrict (Omega : Set ℝ)) f]
    with x hm hr hi
  rw [hm, hr, hi, Complex.reCLM_apply, Complex.imCLM_apply]; exact Complex.ext (by simp) (by simp)

end ComplexL2Bridge

end Sobolev

namespace ContinuousLinearMap

/-- `L²`-complexification preserves compactness of bounded real linear operators. -/
theorem isCompactOperator_complexifyL2 {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : X →L[ℝ] Y} (hT : IsCompactOperator T) : IsCompactOperator T.complexifyL2 := by
  let eX := WithLp.complexificationEquivProd X
  let eY := WithLp.complexificationEquivProd Y
  let f1 : WithLp 2 (X × X) →L[ℝ] X := WithLp.fstL 2 ℝ X X
  let f2 : WithLp 2 (X × X) →L[ℝ] X := WithLp.sndL 2 ℝ X X
  let pY := (WithLp.prodContinuousLinearEquiv 2 ℝ Y Y).symm.toContinuousLinearMap
  let i1 : Y →L[ℝ] WithLp 2 (Y × Y) := pY.comp (ContinuousLinearMap.inl ℝ Y Y)
  let i2 : Y →L[ℝ] WithLp 2 (Y × Y) := pY.comp (ContinuousLinearMap.inr ℝ Y Y)
  have h1 : IsCompactOperator (i1.comp (T.comp f1)) := (hT.comp_clm f1).clm_comp i1
  have h2 : IsCompactOperator (i2.comp (T.comp f2)) := (hT.comp_clm f2).clm_comp i2
  have hsum : IsCompactOperator
      (eY.symm.toLinearIsometry.toContinuousLinearMap.comp
        ((i1.comp (T.comp f1) + i2.comp (T.comp f2)).comp
          eX.toLinearIsometry.toContinuousLinearMap)) :=
    ((h1.add h2).comp_clm eX.toLinearIsometry.toContinuousLinearMap).clm_comp
      eY.symm.toLinearIsometry.toContinuousLinearMap
  have heq : (T.complexifyL2 : WithLp 2 (Complexification X) → WithLp 2 (Complexification Y)) =
      (eY.symm.toLinearIsometry.toContinuousLinearMap.comp
        ((i1.comp (T.comp f1) + i2.comp (T.comp f2)).comp
          eX.toLinearIsometry.toContinuousLinearMap)) := funext fun z ↦
    WithLp.ofLp_injective 2 (by ext <;> simp [eX, eY, f1, f2, i1, i2, pY])
  exact heq ▸ hsum

end ContinuousLinearMap

namespace Sobolev

/-! ### Section 2: Higher-order complex 1D Hilbert Sobolev spaces `WkpComplex` -/

/-- The canonical complex `k`-th order one-dimensional Hilbert Sobolev space `H^k(Ω; ℂ)`,
defined as the `L²`-Hilbert complexification of `TauCeti.Wkp volume Omega 2 k`. -/
@[ext]
structure WkpComplex (Omega : Opens ℝ) (k : ℕ) : Type _ where
  /-- Real part in `W^{k,2}(Ω; ℝ)`. -/
  re : Wkp (volume : Measure ℝ) Omega 2 k
  /-- Imaginary part in `W^{k,2}(Ω; ℝ)`. -/
  im : Wkp (volume : Measure ℝ) Omega 2 k

namespace WkpComplex

/-- Additive commutative group structure on `H^k(Ω; ℂ)`. -/
instance instAddCommGroup (Omega : Opens ℝ) (k : ℕ) : AddCommGroup (WkpComplex Omega k) :=
  let _ : Zero (WkpComplex Omega k) := ⟨⟨0, 0⟩⟩
  let _ : Add (WkpComplex Omega k) := ⟨fun u v ↦ ⟨u.re + v.re, u.im + v.im⟩⟩
  let _ : Neg (WkpComplex Omega k) := ⟨fun u ↦ ⟨-u.re, -u.im⟩⟩
  let _ : Sub (WkpComplex Omega k) := ⟨fun u v ↦ ⟨u.re - v.re, u.im - v.im⟩⟩
  let _ : SMul ℕ (WkpComplex Omega k) := ⟨fun n u ↦ ⟨n • u.re, n • u.im⟩⟩
  let _ : SMul ℤ (WkpComplex Omega k) := ⟨fun n u ↦ ⟨n • u.re, n • u.im⟩⟩
  Function.Injective.addCommGroup
    (fun u : WkpComplex Omega k ↦ (u.re, u.im))
    (fun _ _ h ↦ WkpComplex.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Complex vector space structure on `H^k(Ω; ℂ)`. -/
instance instModuleComplex (Omega : Opens ℝ) (k : ℕ) : Module ℂ (WkpComplex Omega k) :=
  let _ : SMul ℂ (WkpComplex Omega k) :=
    ⟨fun c u ↦ ⟨c.re • u.re - c.im • u.im, c.im • u.re + c.re • u.im⟩⟩
  { one_smul := fun u ↦ WkpComplex.ext
      (by change (1 : ℝ) • u.re - (0 : ℝ) • u.im = u.re; simp)
      (by change (0 : ℝ) • u.re + (1 : ℝ) • u.im = u.im; simp)
    mul_smul := fun c d u ↦ WkpComplex.ext
      (by
        change (c * d).re • u.re - (c * d).im • u.im =
          c.re • (d.re • u.re - d.im • u.im) - c.im • (d.im • u.re + d.re • u.im)
        simp only [Complex.mul_re, Complex.mul_im, sub_smul, add_smul, smul_sub, smul_add,
          smul_smul]
        abel)
      (by
        change (c * d).im • u.re + (c * d).re • u.im =
          c.im • (d.re • u.re - d.im • u.im) + c.re • (d.im • u.re + d.re • u.im)
        simp only [Complex.mul_re, Complex.mul_im, sub_smul, add_smul, smul_sub, smul_add,
          smul_smul]
        abel)
    smul_zero := fun c ↦ WkpComplex.ext
      (by change c.re • (0 : Wkp volume Omega 2 k) - c.im • 0 = 0; simp)
      (by change c.im • (0 : Wkp volume Omega 2 k) + c.re • 0 = 0; simp)
    smul_add := fun c u v ↦ WkpComplex.ext
      (by
        change c.re • (u.re + v.re) - c.im • (u.im + v.im) =
          (c.re • u.re - c.im • u.im) + (c.re • v.re - c.im • v.im)
        simp only [smul_add]; abel)
      (by
        change c.im • (u.re + v.re) + c.re • (u.im + v.im) =
          (c.im • u.re + c.re • u.im) + (c.im • v.re + c.re • v.im)
        simp only [smul_add]; abel)
    add_smul := fun c d u ↦ WkpComplex.ext
      (by
        change (c + d).re • u.re - (c + d).im • u.im =
          (c.re • u.re - c.im • u.im) + (d.re • u.re - d.im • u.im)
        simp only [Complex.add_re, Complex.add_im, add_smul]; abel)
      (by
        change (c + d).im • u.re + (c + d).re • u.im =
          (c.im • u.re + c.re • u.im) + (d.im • u.re + d.re • u.im)
        simp only [Complex.add_re, Complex.add_im, add_smul]; abel)
    zero_smul := fun u ↦ WkpComplex.ext
      (by change (0 : ℝ) • u.re - (0 : ℝ) • u.im = 0; simp)
      (by change (0 : ℝ) • u.re + (0 : ℝ) • u.im = 0; simp) }

/-- Real vector space structure on `H^k(Ω; ℂ)`. -/
instance instModuleReal (Omega : Opens ℝ) (k : ℕ) : Module ℝ (WkpComplex Omega k) :=
  let _ : SMul ℝ (WkpComplex Omega k) := ⟨fun r u ↦ ⟨r • u.re, r • u.im⟩⟩
  Function.Injective.module ℝ
    { toFun := fun u : WkpComplex Omega k ↦ (u.re, u.im)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ WkpComplex.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    (fun _ _ ↦ rfl)

/-- Scalar compatibility between `ℝ` and `ℂ` on `H^k(Ω; ℂ)`. -/
instance instIsScalarTowerRealComplex (Omega : Opens ℝ) (k : ℕ) :
    IsScalarTower ℝ ℂ (WkpComplex Omega k) where
  smul_assoc r c u := WkpComplex.ext
    (by
      change (r • c).re • u.re - (r • c).im • u.im = r • (c.re • u.re - c.im • u.im)
      simp [smul_sub, mul_smul])
    (by
      change (r • c).im • u.re + (r • c).re • u.im = r • (c.im • u.re + c.re • u.im)
      simp [smul_add, mul_smul])

theorem re_mk {Omega : Opens ℝ} {k : ℕ}
    (uRe uIm : Wkp (volume : Measure ℝ) Omega 2 k) : (mk uRe uIm).re = uRe := rfl

theorem im_mk {Omega : Opens ℝ} {k : ℕ}
    (uRe uIm : Wkp (volume : Measure ℝ) Omega 2 k) : (mk uRe uIm).im = uIm := rfl

@[grind =] theorem mk_re_im {Omega : Opens ℝ} {k : ℕ} (u : WkpComplex Omega k) :
    mk u.re u.im = u := rfl

@[simp, grind =] theorem re_zero {Omega : Opens ℝ} {k : ℕ} : (0 : WkpComplex Omega k).re = 0 := rfl

@[simp, grind =] theorem im_zero {Omega : Opens ℝ} {k : ℕ} : (0 : WkpComplex Omega k).im = 0 := rfl

@[simp, grind =] theorem re_add {Omega : Opens ℝ} {k : ℕ} (u v : WkpComplex Omega k) :
    (u + v).re = u.re + v.re := rfl

@[simp, grind =] theorem im_add {Omega : Opens ℝ} {k : ℕ} (u v : WkpComplex Omega k) :
    (u + v).im = u.im + v.im := rfl

@[simp, grind =] theorem re_sub {Omega : Opens ℝ} {k : ℕ} (u v : WkpComplex Omega k) :
    (u - v).re = u.re - v.re := rfl

@[simp, grind =] theorem im_sub {Omega : Opens ℝ} {k : ℕ} (u v : WkpComplex Omega k) :
    (u - v).im = u.im - v.im := rfl

@[simp, grind =] theorem re_neg {Omega : Opens ℝ} {k : ℕ} (u : WkpComplex Omega k) :
    (-u).re = -u.re := rfl

@[simp, grind =] theorem im_neg {Omega : Opens ℝ} {k : ℕ} (u : WkpComplex Omega k) :
    (-u).im = -u.im := rfl

@[simp, grind =] theorem re_smul_real {Omega : Opens ℝ} {k : ℕ} (r : ℝ)
    (u : WkpComplex Omega k) : (r • u).re = r • u.re := rfl

@[simp, grind =] theorem im_smul_real {Omega : Opens ℝ} {k : ℕ} (r : ℝ)
    (u : WkpComplex Omega k) : (r • u).im = r • u.im := rfl

@[simp, grind =] theorem re_smul {Omega : Opens ℝ} {k : ℕ} (c : ℂ) (u : WkpComplex Omega k) :
    (c • u).re = c.re • u.re - c.im • u.im := rfl

@[simp, grind =] theorem im_smul {Omega : Opens ℝ} {k : ℕ} (c : ℂ) (u : WkpComplex Omega k) :
    (c • u).im = c.im • u.re + c.re • u.im := rfl

/-- Normed additive commutative group structure on `H^k(Ω; ℂ)`, induced from the canonical
`L²`-complexification of `TauCeti.Wkp volume Omega 2 k`. -/
instance instNormedAddCommGroup (Omega : Opens ℝ) (k : ℕ) :
    NormedAddCommGroup (WkpComplex Omega k) :=
  NormedAddCommGroup.induced (WkpComplex Omega k)
    (WithLp 2 (Complexification (Wkp (volume : Measure ℝ) Omega 2 k)))
    ({ toFun := fun u ↦ WithLp.toLp 2 ⟨u.re, u.im⟩
       map_zero' := rfl
       map_add' := fun _ _ ↦ rfl } :
      WkpComplex Omega k →+ WithLp 2 (Complexification (Wkp (volume : Measure ℝ) Omega 2 k)))
    (fun _ _ h ↦ WkpComplex.ext (congrArg (fun z ↦ z.ofLp.re) h)
      (congrArg (fun z ↦ z.ofLp.im) h))

/-- Complex Hilbert space structure on `H^k(Ω; ℂ)` induced from
`Sobolev.instWkpInnerProductSpaceReal`, agreeing definitionally with the canonical
`L²`-complexification norm. -/
instance instInnerProductSpace (Omega : Opens ℝ) (k : ℕ) :
    InnerProductSpace ℂ (WkpComplex Omega k) where
  norm_smul_le c u := by
    cases k with
    | zero =>
        let _ : InnerProductSpace ℝ (Wkp (volume : Measure ℝ) Omega 2 0) :=
          Sobolev.instWkpInnerProductSpaceReal Omega 0
        change ‖WithLp.toLp 2 (c • (⟨u.re, u.im⟩ : Complexification _))‖ ≤
          ‖c‖ * ‖WithLp.toLp 2 (⟨u.re, u.im⟩ : Complexification _)‖
        exact (WithLp.complexification_norm_smul c (WithLp.toLp 2 ⟨u.re, u.im⟩)).le
    | succ k =>
        let _ : InnerProductSpace ℝ (Wkp (volume : Measure ℝ) Omega 2 (k + 1)) :=
          Sobolev.instWkpInnerProductSpaceReal Omega (k + 1)
        change ‖WithLp.toLp 2 (c • (⟨u.re, u.im⟩ : Complexification _))‖ ≤
          ‖c‖ * ‖WithLp.toLp 2 (⟨u.re, u.im⟩ : Complexification _)‖
        exact (WithLp.complexification_norm_smul c (WithLp.toLp 2 ⟨u.re, u.im⟩)).le
  inner u v :=
    let _ : InnerProductSpace ℝ (Wkp (volume : Measure ℝ) Omega 2 k) :=
      Sobolev.instWkpInnerProductSpaceReal Omega k
    ⟨⟪u.re, v.re⟫_ℝ + ⟪u.im, v.im⟫_ℝ, ⟪u.re, v.im⟫_ℝ - ⟪u.im, v.re⟫_ℝ⟩
  norm_sq_eq_re_inner u := by
    let _ : InnerProductSpace ℝ (Wkp (volume : Measure ℝ) Omega 2 k) :=
      Sobolev.instWkpInnerProductSpaceReal Omega k
    change ‖WithLp.toLp 2 (⟨u.re, u.im⟩ : Complexification _)‖ ^ 2 =
      ⟪u.re, u.re⟫_ℝ + ⟪u.im, u.im⟫_ℝ
    rw [WithLp.complexification_norm_sq_eq]
    cases k with
    | zero => rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    | succ k => rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  conj_inner_symm u v := by
    let _ : InnerProductSpace ℝ (Wkp (volume : Measure ℝ) Omega 2 k) :=
      Sobolev.instWkpInnerProductSpaceReal Omega k
    apply Complex.ext <;> simp [real_inner_comm]
  add_left u v w := by
    let _ : InnerProductSpace ℝ (Wkp (volume : Measure ℝ) Omega 2 k) :=
      Sobolev.instWkpInnerProductSpaceReal Omega k
    cases k <;> (apply Complex.ext <;> simp [inner_add_left] <;> ring)
  smul_left u v c := by
    let _ : InnerProductSpace ℝ (Wkp (volume : Measure ℝ) Omega 2 k) :=
      Sobolev.instWkpInnerProductSpaceReal Omega k
    cases k <;>
      (apply Complex.ext <;>
        simp [inner_add_left, inner_sub_left, real_inner_smul_left, Complex.mul_re,
          Complex.mul_im] <;> ring)

/-- Real normed space structure on `H^k(Ω; ℂ)`. -/
instance instNormedSpaceReal (Omega : Opens ℝ) (k : ℕ) :
    NormedSpace ℝ (WkpComplex Omega k) where
  norm_smul_le r u := by
    have h1 : r • u = (r : ℂ) • u := WkpComplex.ext
      (by change r • u.re = r • u.re - (0 : ℝ) • u.im; simp)
      (by change r • u.im = (0 : ℝ) • u.re + r • u.im; simp)
    rw [h1, norm_smul, Complex.norm_real]

/-- Squared Hilbert norm decomposition into real and imaginary parts on `H^k(Ω; ℂ)`. -/
theorem norm_sq_eq {Omega : Opens ℝ} {k : ℕ} (u : WkpComplex Omega k) :
    ‖u‖ ^ 2 = ‖u.re‖ ^ 2 + ‖u.im‖ ^ 2 :=
  WithLp.complexification_norm_sq_eq (WithLp.toLp 2 ⟨u.re, u.im⟩)

section HilbertModel

private def toModel {Omega : Opens ℝ} {k : ℕ} (u : WkpComplex Omega k) :
    WithLp 2 (Complexification (Wkp (volume : Measure ℝ) Omega 2 k)) :=
  WithLp.toLp 2 ⟨u.re, u.im⟩

private def toModelLinearEquiv (Omega : Opens ℝ) (k : ℕ) :
    WkpComplex Omega k ≃ₗ[ℂ] WithLp 2 (Complexification (Wkp (volume : Measure ℝ) Omega 2 k)) where
  toFun := toModel
  invFun z := ⟨z.ofLp.re, z.ofLp.im⟩
  left_inv _ := rfl
  right_inv _ := WithLp.ofLp_injective 2 rfl
  map_add' _ _ := rfl
  map_smul' _ _ := WithLp.ofLp_injective 2 (Complexification.ext rfl rfl)

private def toModelLinearIsometryEquiv (Omega : Opens ℝ) (k : ℕ) :
    WkpComplex Omega k ≃ₗᵢ[ℂ] WithLp 2 (Complexification (Wkp (volume : Measure ℝ) Omega 2 k)) where
  toLinearEquiv := toModelLinearEquiv Omega k
  norm_map' _ := rfl

/-- `H^k(Ω; ℂ)` is a complete complex Hilbert space. -/
instance instCompleteSpace (Omega : Opens ℝ) (k : ℕ) : CompleteSpace (WkpComplex Omega k) :=
  (Equiv.toUniformEquivOfIsUniformInducing
    (toModelLinearIsometryEquiv Omega k).toEquiv
    (toModelLinearIsometryEquiv Omega k).isometry.isUniformInducing
    ).completeSpace_iff.mpr inferInstance

/-- Continuous `ℂ`-linear lower-order forgetting map `H^{k+1}(Ω; ℂ) →L[ℂ] H^k(Ω; ℂ)`. -/
def lowerOrderL (Omega : Opens ℝ) (k : ℕ) :
    WkpComplex Omega (k + 1) →L[ℂ] WkpComplex Omega k :=
  (toModelLinearIsometryEquiv Omega k).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((Wkp.lowerOrderL (mu := volume) (Omega := Omega) (p := 2) k).complexifyL2.comp
      (toModelLinearIsometryEquiv Omega (k + 1)).toLinearIsometry.toContinuousLinearMap)

@[simp, grind =]
theorem re_lowerOrderL (Omega : Opens ℝ) (k : ℕ) (u : WkpComplex Omega (k + 1)) :
    (lowerOrderL Omega k u).re = Wkp.lowerOrder k u.re := by
  change ((Wkp.lowerOrderL (mu := volume) (Omega := Omega) (p := 2) k).complexifyL2
    (toModel u)).ofLp.re = Wkp.lowerOrder k u.re
  rw [ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_re]
  exact Wkp.lowerOrderL_apply k u.re

@[simp, grind =]
theorem im_lowerOrderL (Omega : Opens ℝ) (k : ℕ) (u : WkpComplex Omega (k + 1)) :
    (lowerOrderL Omega k u).im = Wkp.lowerOrder k u.im := by
  change ((Wkp.lowerOrderL (mu := volume) (Omega := Omega) (p := 2) k).complexifyL2
    (toModel u)).ofLp.im = Wkp.lowerOrder k u.im
  rw [ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_im]
  exact Wkp.lowerOrderL_apply k u.im

/-- Continuous `ℂ`-linear value embedding `H^k(Ω; ℂ) →L[ℂ] L²(Ω; ℂ)`. -/
def valueL (Omega : Opens ℝ) (k : ℕ) :
    WkpComplex Omega k →L[ℂ] Lp ℂ 2 (volume.restrict (Omega : Set ℝ)) :=
  (mkComplexLp Omega).comp
    ((Wkp.valueL (mu := volume) (Omega := Omega) (p := 2) k).complexifyL2.comp
      (toModelLinearIsometryEquiv Omega k).toLinearIsometry.toContinuousLinearMap)

/-- Almost-everywhere evaluation of `Sobolev.WkpComplex.valueL` in terms of real and imaginary
parts. -/
theorem valueL_apply_ae (Omega : Opens ℝ) (k : ℕ) (u : WkpComplex Omega k) :
    ∀ᵐ x ∂volume.restrict (Omega : Set ℝ),
      valueL Omega k u x = (Wkp.value k u.re x : ℂ) + Complex.I * (Wkp.value k u.im x : ℂ) := by
  filter_upwards [mkComplexLp_apply_ae Omega
    ((Wkp.valueL (mu := volume) (Omega := Omega) (p := 2) k).complexifyL2 (toModel u))] with x hx
  have hdef : valueL Omega k u =
      mkComplexLp Omega
        ((Wkp.valueL (mu := volume) (Omega := Omega) (p := 2) k).complexifyL2 (toModel u)) := by
    dsimp [valueL, toModelLinearIsometryEquiv, toModelLinearEquiv]; rfl
  rw [hdef]
  simpa only [ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_re, ContinuousLinearMap.complexify_apply_im,
    Wkp.valueL_apply, toModel] using hx

/-- The value embedding `Sobolev.WkpComplex.valueL` is injective. -/
theorem valueL_injective (Omega : Opens ℝ) (k : ℕ) : Function.Injective (valueL Omega k) :=
  fun u v h ↦ by
    have hdef : ∀ w : WkpComplex Omega k, valueL Omega k w =
        mkComplexLp Omega
          ((Wkp.valueL (mu := volume) (Omega := Omega) (p := 2) k).complexifyL2 (toModel w)) :=
      fun _ ↦ by dsimp [valueL, toModelLinearIsometryEquiv, toModelLinearEquiv]; rfl
    rw [hdef u, hdef v] at h
    have h' := mkComplexLp_injective Omega h
    have hre : Wkp.value k u.re = Wkp.value k v.re := by
      have h1 := congrArg (fun z ↦ z.ofLp.re) h'
      simpa only [ContinuousLinearMap.ofLp_complexifyL2_apply,
        ContinuousLinearMap.complexify_apply_re, Wkp.valueL_apply, toModel] using h1
    have him : Wkp.value k u.im = Wkp.value k v.im := by
      have h1 := congrArg (fun z ↦ z.ofLp.im) h'
      simpa only [ContinuousLinearMap.ofLp_complexifyL2_apply,
        ContinuousLinearMap.complexify_apply_im, Wkp.valueL_apply, toModel] using h1
    exact WkpComplex.ext (Wkp.ext k hre) (Wkp.ext k him)

/-- Continuous `ℂ`-linear `(k + 1)`-st weak derivative map `H^{k+1}(Ω; ℂ) →L[ℂ] L²(Ω; ℂ)`. -/
def derivL (Omega : Opens ℝ) (k : ℕ) :
    WkpComplex Omega (k + 1) →L[ℂ] Lp ℂ 2 (volume.restrict (Omega : Set ℝ)) :=
  (mkComplexLp Omega).comp
    ((Sobolev.scalarDerivL Omega k).complexifyL2.comp
      (toModelLinearIsometryEquiv Omega (k + 1)).toLinearIsometry.toContinuousLinearMap)

/-- Almost-everywhere evaluation of `Sobolev.WkpComplex.derivL` in terms of real and imaginary
scalar weak derivatives. -/
theorem derivL_apply_ae (Omega : Opens ℝ) (k : ℕ) (u : WkpComplex Omega (k + 1)) :
    ∀ᵐ x ∂volume.restrict (Omega : Set ℝ),
      derivL Omega k u x =
        (Sobolev.scalarDerivL Omega k u.re x : ℂ) +
          Complex.I * (Sobolev.scalarDerivL Omega k u.im x : ℂ) := by
  filter_upwards [mkComplexLp_apply_ae Omega
    ((Sobolev.scalarDerivL Omega k).complexifyL2 (toModel u))] with x hx
  have hdef : derivL Omega k u =
      mkComplexLp Omega ((Sobolev.scalarDerivL Omega k).complexifyL2 (toModel u)) := by
    dsimp [derivL, toModelLinearIsometryEquiv, toModelLinearEquiv]; rfl
  rw [hdef]
  simpa only [ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_re, ContinuousLinearMap.complexify_apply_im,
    toModel] using hx

/-- Norm-squared decomposition `‖derivL Omega k u‖² = ‖u_re^{(k+1)}‖² + ‖u_im^{(k+1)}‖²`. -/
theorem norm_derivL_sq (Omega : Opens ℝ) (k : ℕ) (u : WkpComplex Omega (k + 1)) :
    ‖derivL Omega k u‖ ^ 2 =
      ‖Sobolev.scalarDerivL Omega k u.re‖ ^ 2 + ‖Sobolev.scalarDerivL Omega k u.im‖ ^ 2 := by
  have hdef : derivL Omega k u =
      mkComplexLp Omega ((Sobolev.scalarDerivL Omega k).complexifyL2 (toModel u)) := by
    dsimp [derivL, toModelLinearIsometryEquiv, toModelLinearEquiv]; rfl
  rw [hdef, norm_mkComplexLp, WithLp.complexification_norm_sq_eq]
  simp only [ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_re,
    ContinuousLinearMap.complexify_apply_im, toModel]

/-- Orthogonal decomposition of the `H^{k+1}(Ω; ℂ)` squared norm. -/
theorem norm_sq_succ (Omega : Opens ℝ) (k : ℕ) (u : WkpComplex Omega (k + 1)) :
    ‖u‖ ^ 2 = ‖lowerOrderL Omega k u‖ ^ 2 + ‖derivL Omega k u‖ ^ 2 := by
  rw [norm_sq_eq, norm_sq_eq, norm_derivL_sq, re_lowerOrderL, im_lowerOrderL,
    Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq k u.re,
    Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq k u.im,
    ← Sobolev.norm_scalarDerivL, ← Sobolev.norm_scalarDerivL]; ring

/-- Continuous `ℂ`-linear differentiation map `H^{k+2}(Ω; ℂ) →L[ℂ] W^{1,2}(Ω; ℂ)`. -/
def iteratedDerivToW12L (Omega : Opens ℝ) (k : ℕ) :
    WkpComplex Omega (k + 2) →L[ℂ] TauCeti.W12Complex (volume : Measure ℝ) Omega :=
  (Sobolev.iteratedDerivToW1pL Omega k).complexifyL2.comp
    (toModelLinearIsometryEquiv Omega (k + 2)).toLinearIsometry.toContinuousLinearMap

@[simp, grind =]
theorem re_iteratedDerivToW12L (Omega : Opens ℝ) (k : ℕ) (u : WkpComplex Omega (k + 2)) :
    (iteratedDerivToW12L Omega k u).re = Sobolev.iteratedDerivToW1pL Omega k u.re := by
  dsimp [iteratedDerivToW12L, toModelLinearIsometryEquiv, toModelLinearEquiv, toModel]
  rw [TauCeti.W12Complex.re_def, ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_re]; rfl

@[simp, grind =]
theorem im_iteratedDerivToW12L (Omega : Opens ℝ) (k : ℕ) (u : WkpComplex Omega (k + 2)) :
    (iteratedDerivToW12L Omega k u).im = Sobolev.iteratedDerivToW1pL Omega k u.im := by
  dsimp [iteratedDerivToW12L, toModelLinearIsometryEquiv, toModelLinearEquiv, toModel]
  rw [TauCeti.W12Complex.im_def, ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_im]; rfl

/-- First-order projection `H²(Ω; ℂ) →L[ℂ] W^{1,2}(Ω; ℂ)` with exact `W12Complex` codomain. -/
def firstOrderTwoL (Omega : Opens ℝ) :
    WkpComplex Omega 2 →L[ℂ] TauCeti.W12Complex (volume : Measure ℝ) Omega :=
  (Wkp.firstOrderL (mu := volume) (Omega := Omega) (p := 2) 1).complexifyL2.comp
    (toModelLinearIsometryEquiv Omega 2).toLinearIsometry.toContinuousLinearMap

@[simp, grind =]
theorem re_firstOrderTwoL (Omega : Opens ℝ) (u : WkpComplex Omega 2) :
    (firstOrderTwoL Omega u).re = Wkp.firstOrder 1 u.re := by
  dsimp [firstOrderTwoL, toModelLinearIsometryEquiv, toModelLinearEquiv, toModel]
  rw [TauCeti.W12Complex.re_def, ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_re]
  exact Wkp.firstOrderL_apply 1 u.re

@[simp, grind =]
theorem im_firstOrderTwoL (Omega : Opens ℝ) (u : WkpComplex Omega 2) :
    (firstOrderTwoL Omega u).im = Wkp.firstOrder 1 u.im := by
  dsimp [firstOrderTwoL, toModelLinearIsometryEquiv, toModelLinearEquiv, toModel]
  rw [TauCeti.W12Complex.im_def, ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_im]
  exact Wkp.firstOrderL_apply 1 u.im

/-- The first-order projection `firstOrderTwoL` has the same norm as `lowerOrderL Omega 1`. -/
theorem norm_firstOrderTwoL (Omega : Opens ℝ) (u : WkpComplex Omega 2) :
    ‖firstOrderTwoL Omega u‖ = ‖lowerOrderL Omega 1 u‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [TauCeti.W12Complex.norm_sq_eq, re_firstOrderTwoL, im_firstOrderTwoL,
      norm_sq_eq, re_lowerOrderL, im_lowerOrderL]
    have hre : ‖Wkp.firstOrder 1 u.re‖ = ‖Wkp.lowerOrder 1 u.re‖ :=
      congrArg norm (Wkp.firstOrder_one u.re)
    have him : ‖Wkp.firstOrder 1 u.im‖ = ‖Wkp.lowerOrder 1 u.im‖ :=
      congrArg norm (Wkp.firstOrder_one u.im)
    rw [hre, him]

end HilbertModel

end WkpComplex

/-! ### Section 3: One-dimensional weak derivative on `W^{1,2}(Ω; ℂ)` -/

namespace W12Complex

/-- In one dimension, the complex weak first derivative
`W^{1,2}(Ω; ℂ) →L[ℂ] L²(Ω; ℂ)`. -/
def derivL (Omega : Opens ℝ) :
    TauCeti.W12Complex (volume : Measure ℝ) Omega →L[ℂ] Lp ℂ 2 (volume.restrict (Omega : Set ℝ)) :=
  (mkComplexLp Omega).comp (W1p.gradient (mu := volume) (Omega := Omega) (p := 2)).complexifyL2

/-- Almost-everywhere evaluation of `Sobolev.W12Complex.derivL` in terms of `gradRe` and
`gradIm`. -/
theorem derivL_apply_ae (Omega : Opens ℝ) (u : TauCeti.W12Complex (volume : Measure ℝ) Omega) :
    ∀ᵐ x ∂volume.restrict (Omega : Set ℝ),
      derivL Omega u x =
        (TauCeti.W12Complex.gradRe u x : ℂ) + Complex.I * (TauCeti.W12Complex.gradIm u x : ℂ) := by
  filter_upwards [mkComplexLp_apply_ae Omega
    ((W1p.gradient (mu := volume) (Omega := Omega) (p := 2)).complexifyL2 u)] with x hx
  simpa only [derivL, comp_apply, ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_re, ContinuousLinearMap.complexify_apply_im,
    TauCeti.W12Complex.gradRe_def, TauCeti.W12Complex.gradIm_def,
    TauCeti.W12Complex.re_def, TauCeti.W12Complex.im_def] using hx

/-- Norm-squared decomposition `‖derivL Omega u‖² = ‖∇ u.re‖² + ‖∇ u.im‖²`. -/
theorem norm_derivL_sq (Omega : Opens ℝ) (u : TauCeti.W12Complex (volume : Measure ℝ) Omega) :
    ‖derivL Omega u‖ ^ 2 = ‖W1p.gradient u.re‖ ^ 2 + ‖W1p.gradient u.im‖ ^ 2 := by
  rw [derivL, comp_apply, norm_mkComplexLp, WithLp.complexification_norm_sq_eq]
  simp only [ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_re,
    ContinuousLinearMap.complexify_apply_im, TauCeti.W12Complex.re_def,
    TauCeti.W12Complex.im_def]

/-- Exact squared-norm decomposition on 1D `W^{1,2}(Ω; ℂ)`:
`‖u‖² = ‖u‖_{L²}² + ‖u'‖_{L²}²`. -/
theorem norm_sq_eq_value_deriv (Omega : Opens ℝ)
    (u : TauCeti.W12Complex (volume : Measure ℝ) Omega) :
    ‖u‖ ^ 2 = ‖TauCeti.W12Complex.value u‖ ^ 2 + ‖derivL Omega u‖ ^ 2 := by
  rw [TauCeti.W12Complex.norm_sq_eq_value_grad, norm_derivL_sq,
    TauCeti.W12Complex.gradRe_def, TauCeti.W12Complex.gradIm_def]; ring

/-- **Complex 1D first-order integration by parts**: for `u ∈ W^{1,2}_0(Ω; ℂ)` and
`v ∈ W^{1,2}(Ω; ℂ)`,
`⟪value u, derivL Ω v⟫ = -⟪derivL Ω u, value v⟫`. -/
theorem inner_value_deriv_eq_neg_of_mem_w12Zero {Omega : Opens ℝ}
    {u : TauCeti.W12Complex (volume : Measure ℝ) Omega}
    (hu : u ∈ w12ZeroSubmodule (volume : Measure ℝ) Omega)
    (v : TauCeti.W12Complex (volume : Measure ℝ) Omega) :
    ⟪TauCeti.W12Complex.value u, derivL Omega v⟫_ℂ =
      -⟪derivL Omega u, TauCeti.W12Complex.value v⟫_ℂ := by
  have ⟨hre, him⟩ := (mem_w12ZeroSubmodule_iff u).mp hu
  have hval : ∀ w : TauCeti.W12Complex (volume : Measure ℝ) Omega,
      TauCeti.W12Complex.value w =
        mkComplexLp Omega ((W1p.value (mu := volume) (Omega := Omega) (p := 2)).complexifyL2 w) :=
    fun w ↦ Lp.ext <| by
      filter_upwards [TauCeti.W12Complex.value_apply_ae w, mkComplexLp_apply_ae Omega
        ((W1p.value (mu := volume) (Omega := Omega) (p := 2)).complexifyL2 w)] with x h1 h2
      rw [h1, h2]
      simp only [ContinuousLinearMap.ofLp_complexifyL2_apply,
        ContinuousLinearMap.complexify_apply_re, ContinuousLinearMap.complexify_apply_im,
        TauCeti.W12Complex.re_def, TauCeti.W12Complex.im_def]
  rw [hval u, hval v, derivL, comp_apply, comp_apply, inner_mkComplexLp, inner_mkComplexLp]
  apply Complex.ext
  · simp only [WithLp.complexification_re_inner, Complex.neg_re,
      ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_re,
      ContinuousLinearMap.complexify_apply_im]
    rw [← TauCeti.W12Complex.re_def u, ← TauCeti.W12Complex.im_def u,
      ← TauCeti.W12Complex.re_def v, ← TauCeti.W12Complex.im_def v,
      Sobolev.inner_value_gradient_eq_neg_of_mem_w1p0Submodule hre v.re,
      Sobolev.inner_value_gradient_eq_neg_of_mem_w1p0Submodule him v.im]; ring
  · simp only [WithLp.complexification_im_inner, Complex.neg_im,
      ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_re,
      ContinuousLinearMap.complexify_apply_im]
    rw [← TauCeti.W12Complex.re_def u, ← TauCeti.W12Complex.im_def u,
      ← TauCeti.W12Complex.re_def v, ← TauCeti.W12Complex.im_def v,
      Sobolev.inner_value_gradient_eq_neg_of_mem_w1p0Submodule hre v.im,
      Sobolev.inner_value_gradient_eq_neg_of_mem_w1p0Submodule him v.re]; ring

end W12Complex

/-! ### Section 4: Complex Hilbert Sobolev space `H¹₀(a, b; ℂ)` -/

/-- The canonical complex Hilbert Sobolev space `H¹₀(a, b; ℂ)` on the bounded open interval
`(a, b)`, wrapping the closed subspace `w12ZeroSubmodule volume ⟨Ioo a b, isOpen_Ioo⟩`. -/
@[ext]
structure H10Complex (a b : ℝ) : Type _ where
  /-- Underlying element of `W^{1,2}(a, b; ℂ)`. -/
  val : TauCeti.W12Complex (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩
  /-- Zero-boundary membership in `W^{1,2}_0(a, b; ℂ)`. -/
  mem : val ∈ w12ZeroSubmodule (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩

namespace H10Complex

/-- Additive commutative group structure on `H¹₀(a, b; ℂ)`. -/
instance instAddCommGroup (a b : ℝ) : AddCommGroup (H10Complex a b) :=
  let _ : Zero (H10Complex a b) := ⟨⟨0, Submodule.zero_mem _⟩⟩
  let _ : Add (H10Complex a b) := ⟨fun u v ↦ ⟨u.val + v.val, Submodule.add_mem _ u.mem v.mem⟩⟩
  let _ : Neg (H10Complex a b) := ⟨fun u ↦ ⟨-u.val, Submodule.neg_mem _ u.mem⟩⟩
  let _ : Sub (H10Complex a b) := ⟨fun u v ↦ ⟨u.val - v.val, Submodule.sub_mem _ u.mem v.mem⟩⟩
  let _ : SMul ℕ (H10Complex a b) :=
    ⟨fun n u ↦ ⟨n • u.val, Submodule.smul_of_tower_mem _ n u.mem⟩⟩
  let _ : SMul ℤ (H10Complex a b) :=
    ⟨fun n u ↦ ⟨n • u.val, Submodule.smul_of_tower_mem _ n u.mem⟩⟩
  Function.Injective.addCommGroup val (fun _ _ h ↦ H10Complex.ext h) rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Complex vector space structure on `H¹₀(a, b; ℂ)`. -/
instance instModuleComplex (a b : ℝ) : Module ℂ (H10Complex a b) :=
  let _ : SMul ℂ (H10Complex a b) := ⟨fun c u ↦ ⟨c • u.val, Submodule.smul_mem _ c u.mem⟩⟩
  Function.Injective.module ℂ
    { toFun := val
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ H10Complex.ext h) (fun _ _ ↦ rfl)

/-- Real vector space structure on `H¹₀(a, b; ℂ)`. -/
instance instModuleReal (a b : ℝ) : Module ℝ (H10Complex a b) :=
  let _ : SMul ℝ (H10Complex a b) := ⟨fun r u ↦ ⟨r • u.val, Submodule.smul_of_tower_mem _ r u.mem⟩⟩
  Function.Injective.module ℝ
    { toFun := val
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ H10Complex.ext h) (fun _ _ ↦ rfl)

/-- Scalar compatibility between `ℝ` and `ℂ` on `H¹₀(a, b; ℂ)`. -/
instance instIsScalarTowerRealComplex (a b : ℝ) : IsScalarTower ℝ ℂ (H10Complex a b) where
  smul_assoc r c u := H10Complex.ext (smul_assoc r c u.val)

/-- Normed additive commutative group structure on `H¹₀(a, b; ℂ)`, induced from
`TauCeti.W12Complex`. -/
instance instNormedAddCommGroup (a b : ℝ) : NormedAddCommGroup (H10Complex a b) :=
  NormedAddCommGroup.induced (H10Complex a b)
    (TauCeti.W12Complex (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩)
    ({ toFun := val
       map_zero' := rfl
       map_add' := fun _ _ ↦ rfl } :
      H10Complex a b →+ TauCeti.W12Complex (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩)
    (fun _ _ h ↦ H10Complex.ext h)

/-- Complex Hilbert inner-product space structure on `H¹₀(a, b; ℂ)`. -/
instance instInnerProductSpace (a b : ℝ) : InnerProductSpace ℂ (H10Complex a b) where
  norm_smul_le c u := norm_smul_le c u.val
  inner u v := ⟪u.val, v.val⟫_ℂ
  norm_sq_eq_re_inner u := norm_sq_eq_re_inner u.val
  conj_inner_symm u v := inner_conj_symm u.val v.val
  add_left u v w := inner_add_left u.val v.val w.val
  smul_left u v c := inner_smul_left u.val v.val c

/-- Real normed space structure on `H¹₀(a, b; ℂ)`. -/
instance instNormedSpaceReal (a b : ℝ) : NormedSpace ℝ (H10Complex a b) where
  norm_smul_le r u := norm_smul_le r u.val

@[simp, grind =] theorem val_zero (a b : ℝ) : (0 : H10Complex a b).val = 0 := rfl

@[simp, grind =] theorem val_add {a b : ℝ} (u v : H10Complex a b) :
    (u + v).val = u.val + v.val := rfl

@[simp, grind =] theorem val_neg {a b : ℝ} (u : H10Complex a b) : (-u).val = -u.val := rfl

@[simp, grind =] theorem val_sub {a b : ℝ} (u v : H10Complex a b) :
    (u - v).val = u.val - v.val := rfl

@[simp, grind =] theorem val_smul_real {a b : ℝ} (r : ℝ) (u : H10Complex a b) :
    (r • u).val = r • u.val := rfl

@[simp, grind =] theorem val_smul {a b : ℝ} (c : ℂ) (u : H10Complex a b) :
    (c • u).val = c • u.val := rfl

/-- The norm on `H¹₀(a, b; ℂ)` coincides with the `W^{1,2}(a, b; ℂ)` norm of `u.val`. -/
theorem norm_val {a b : ℝ} (u : H10Complex a b) : ‖u‖ = ‖u.val‖ := rfl

private def toSubtypeLinearIsometryEquiv (a b : ℝ) :
    H10Complex a b ≃ₗᵢ[ℂ] w12ZeroSubmodule (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ where
  toFun u := ⟨u.val, u.mem⟩
  invFun u := ⟨u.val, u.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- `H¹₀(a, b; ℂ)` is a complete complex Hilbert space. -/
instance instCompleteSpace (a b : ℝ) : CompleteSpace (H10Complex a b) :=
  let _ : CompleteSpace (w12ZeroSubmodule (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩) :=
    (w12ZeroSubmodule_isClosed (mu := (volume : Measure ℝ))
      (Omega := ⟨Ioo a b, isOpen_Ioo⟩)).completeSpace_coe
  (Equiv.toUniformEquivOfIsUniformInducing
    (toSubtypeLinearIsometryEquiv a b).toEquiv
    (toSubtypeLinearIsometryEquiv a b).isometry.isUniformInducing
    ).completeSpace_iff.mpr inferInstance

private def valL (a b : ℝ) :
    H10Complex a b →L[ℂ] TauCeti.W12Complex (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ :=
  (w12ZeroSubmodule (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩).subtypeL.comp
    (toSubtypeLinearIsometryEquiv a b).toLinearIsometry.toContinuousLinearMap

/-- Continuous `ℂ`-linear value embedding `H¹₀(a, b; ℂ) →L[ℂ] L²(a, b; ℂ)`. -/
def valueL (a b : ℝ) : H10Complex a b →L[ℂ] Lp ℂ 2 (volume.restrict (Ioo a b)) :=
  (TauCeti.W12Complex.valueL (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)).comp (valL a b)

@[grind =] theorem valueL_apply (a b : ℝ) (u : H10Complex a b) :
    valueL a b u = TauCeti.W12Complex.value u.val := by
  unfold valueL valL; rfl

/-- Continuous `ℂ`-linear weak first-derivative map `H¹₀(a, b; ℂ) →L[ℂ] L²(a, b; ℂ)`. -/
def derivL (a b : ℝ) : H10Complex a b →L[ℂ] Lp ℂ 2 (volume.restrict (Ioo a b)) :=
  (W12Complex.derivL ⟨Ioo a b, isOpen_Ioo⟩).comp (valL a b)

@[grind =] theorem derivL_apply (a b : ℝ) (u : H10Complex a b) :
    derivL a b u = W12Complex.derivL ⟨Ioo a b, isOpen_Ioo⟩ u.val := by
  unfold derivL valL; rfl

/-- The value embedding `Sobolev.H10Complex.valueL` is injective. -/
theorem valueL_injective (a b : ℝ) : Function.Injective (valueL a b) := fun u v h ↦ by
  rw [valueL_apply, valueL_apply] at h
  exact H10Complex.ext (TauCeti.W12Complex.valueL_injective h)

/-- The value embedding `Sobolev.H10Complex.valueL` has dense range in `L²(a, b; ℂ)`. -/
theorem denseRange_valueL (a b : ℝ) : DenseRange (valueL a b) := by
  have hr : Set.range (valueL a b) =
      TauCeti.W12Complex.valueL ''
        (w12ZeroSubmodule (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ :
          Set (TauCeti.W12Complex (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩)) := by
    refine Set.ext fun f ↦ ?_; constructor
    · rintro ⟨u, rfl⟩; exact ⟨u.val, u.mem, rfl⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨⟨u, hu⟩, rfl⟩
  change Dense (Set.range (valueL a b)); rw [hr]; exact w12ZeroSubmodule_dense_in_L2

/-- **Rellich–Kondrachov compactness of `H¹₀(a, b; ℂ) → L²(a, b; ℂ)`**. -/
theorem isCompactOperator_valueL {a b : ℝ} (hab : a < b) : IsCompactOperator (valueL a b) := by
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  have hW1p := W1p.isCompactOperator_valueL_interval (p := 2) ENNReal.ofNat_ne_top hab
  have hcx : IsCompactOperator (TauCeti.W12Complex.valueL (mu := volume) (Omega := Ω)) := by
    have hcomp : IsCompactOperator
        ((mkComplexLp Ω).comp (W1p.value (mu := volume) (Omega := Ω) (p := 2)).complexifyL2) :=
      (ContinuousLinearMap.isCompactOperator_complexifyL2 hW1p).clm_comp (mkComplexLp Ω)
    have heq : (TauCeti.W12Complex.valueL (mu := volume) (Omega := Ω) :
        TauCeti.W12Complex (volume : Measure ℝ) Ω → Lp ℂ 2 (volume.restrict (Ioo a b))) =
        (mkComplexLp Ω).comp (W1p.value (mu := volume) (Omega := Ω) (p := 2)).complexifyL2 := by
      funext u; apply Lp.ext
      filter_upwards [TauCeti.W12Complex.value_apply_ae u, mkComplexLp_apply_ae Ω
        ((W1p.value (mu := volume) (Omega := Ω) (p := 2)).complexifyL2 u)] with x h1 h2
      rw [TauCeti.W12Complex.valueL_apply, h1, comp_apply, h2]
      simp only [ContinuousLinearMap.ofLp_complexifyL2_apply,
        ContinuousLinearMap.complexify_apply_re, ContinuousLinearMap.complexify_apply_im,
        TauCeti.W12Complex.re_def, TauCeti.W12Complex.im_def]
    exact heq ▸ hcomp
  exact hcx.comp_clm (valL a b)

/-- Exact norm-squared decomposition on `H¹₀(a, b; ℂ)`: `‖u‖² = ‖u‖_{L²}² + ‖u'‖_{L²}²`. -/
theorem norm_sq_eq (a b : ℝ) (u : H10Complex a b) :
    ‖u‖ ^ 2 = ‖valueL a b u‖ ^ 2 + ‖derivL a b u‖ ^ 2 := by
  rw [norm_val, valueL_apply, derivL_apply]
  exact W12Complex.norm_sq_eq_value_deriv ⟨Ioo a b, isOpen_Ioo⟩ u.val

/-- **Complex 1D Poincaré inequality on `H¹₀(a, b; ℂ)`**:
`‖valueL a b u‖ ≤ (b - a) * ‖derivL a b u‖`. -/
theorem norm_valueL_le {a b : ℝ} (hab : a < b) (u : H10Complex a b) :
    ‖valueL a b u‖ ≤ (b - a) * ‖derivL a b u‖ := by
  have ⟨hre, him⟩ := (mem_w12ZeroSubmodule_iff u.val).mp u.mem
  have h1 := Sobolev.norm_value_le_mul_norm_gradient_interval hab hre
  have h2 := Sobolev.norm_value_le_mul_norm_gradient_interval hab him
  have hval_sq : ‖valueL a b u‖ ^ 2 = ‖W1p.value u.val.re‖ ^ 2 + ‖W1p.value u.val.im‖ ^ 2 := by
    have h := TauCeti.W12Complex.norm_sq_eq_value_grad u.val
    have h' := TauCeti.W12Complex.norm_sq_eq u.val
    rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u.val.re,
      W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u.val.im] at h'
    rw [TauCeti.W12Complex.gradRe_def, TauCeti.W12Complex.gradIm_def] at h
    rw [valueL_apply]; linarith
  have hsq : ‖valueL a b u‖ ^ 2 ≤ ((b - a) * ‖derivL a b u‖) ^ 2 := by
    rw [hval_sq, mul_pow, derivL_apply, W12Complex.norm_derivL_sq, mul_add]
    have h1' : ‖W1p.value u.val.re‖ ^ 2 ≤ (b - a) ^ 2 * ‖W1p.gradient u.val.re‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h2' : ‖W1p.value u.val.im‖ ^ 2 ≤ (b - a) ^ 2 * ‖W1p.gradient u.val.im‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h2 2
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (sub_pos.2 hab).le (norm_nonneg _))).mp hsq

/-- **Norm equivalence on `H¹₀(a, b; ℂ)`**: `‖u‖ ≤ √(1 + (b - a)²) * ‖u'‖`. -/
theorem norm_le_mul_norm_derivL {a b : ℝ} (hab : a < b) (u : H10Complex a b) :
    ‖u‖ ≤ Real.sqrt (1 + (b - a) ^ 2) * ‖derivL a b u‖ :=
  (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <| by
    have hsq := norm_sq_eq a b u
    rw [mul_pow, Real.sq_sqrt (by positivity), hsq]
    have hp : ‖valueL a b u‖ ^ 2 ≤ (b - a) ^ 2 * ‖derivL a b u‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (norm_valueL_le hab u) 2
    nlinarith

/-- Lower norm bound on `H¹₀(a, b; ℂ)`: `‖u'‖_{L²} ≤ ‖u‖_{H¹₀}`. -/
theorem norm_derivL_le (a b : ℝ) (u : H10Complex a b) : ‖derivL a b u‖ ≤ ‖u‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    have hsq := norm_sq_eq a b u; rw [hsq]; nlinarith [sq_nonneg ‖valueL a b u‖]

/-- First-order integration by parts between two elements of `H¹₀(a, b; ℂ)`. -/
theorem inner_valueL_derivL (a b : ℝ) (u v : H10Complex a b) :
    ⟪valueL a b u, derivL a b v⟫_ℂ = -⟪derivL a b u, valueL a b v⟫_ℂ := by
  rw [valueL_apply, valueL_apply, derivL_apply, derivL_apply]
  exact W12Complex.inner_value_deriv_eq_neg_of_mem_w12Zero u.mem v.val

end H10Complex

/-! ### Section 5: Complex Hilbert Sobolev space `H²₀(a, b; ℂ)` -/

/-- The closed complex subspace `W^{2,2}_0(Ω; ℂ)` inside `Sobolev.WkpComplex Ω 2`. -/
def w22ZeroSubmodule (Omega : Opens ℝ) : Submodule ℂ (WkpComplex Omega 2) where
  carrier := {w : WkpComplex Omega 2 |
    w.re ∈ wkp0Submodule (volume : Measure ℝ) Omega 2 2 ∧
    w.im ∈ wkp0Submodule (volume : Measure ℝ) Omega 2 2}
  zero_mem' := ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  add_mem' := fun {w z} hw hz ↦
    ⟨(wkp0Submodule (volume : Measure ℝ) Omega 2 2).toSubmodule.add_mem hw.1 hz.1,
     (wkp0Submodule (volume : Measure ℝ) Omega 2 2).toSubmodule.add_mem hw.2 hz.2⟩
  smul_mem' := fun c {w} hw ↦ by
    change c.re • w.re - c.im • w.im ∈ wkp0Submodule (volume : Measure ℝ) Omega 2 2 ∧
      c.im • w.re + c.re • w.im ∈ wkp0Submodule (volume : Measure ℝ) Omega 2 2
    exact ⟨(wkp0Submodule (volume : Measure ℝ) Omega 2 2).toSubmodule.sub_mem
        ((wkp0Submodule (volume : Measure ℝ) Omega 2 2).toSubmodule.smul_mem c.re hw.1)
        ((wkp0Submodule (volume : Measure ℝ) Omega 2 2).toSubmodule.smul_mem c.im hw.2),
      (wkp0Submodule (volume : Measure ℝ) Omega 2 2).toSubmodule.add_mem
        ((wkp0Submodule (volume : Measure ℝ) Omega 2 2).toSubmodule.smul_mem c.im hw.1)
        ((wkp0Submodule (volume : Measure ℝ) Omega 2 2).toSubmodule.smul_mem c.re hw.2)⟩

@[simp, grind =]
theorem mem_w22ZeroSubmodule_iff (Omega : Opens ℝ) (w : WkpComplex Omega 2) :
    w ∈ w22ZeroSubmodule Omega ↔
      w.re ∈ wkp0Submodule (volume : Measure ℝ) Omega 2 2 ∧
      w.im ∈ wkp0Submodule (volume : Measure ℝ) Omega 2 2 := Iff.rfl

/-- `Sobolev.w22ZeroSubmodule` is a closed subspace of `Sobolev.WkpComplex Omega 2`. -/
theorem w22ZeroSubmodule_isClosed (Omega : Opens ℝ) :
    IsClosed (w22ZeroSubmodule Omega : Set (WkpComplex Omega 2)) := by
  let reL : WkpComplex Omega 2 →L[ℝ] Wkp (volume : Measure ℝ) Omega 2 2 :=
    LinearMap.mkContinuous
      { toFun := WkpComplex.re
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 fun w ↦ by
        rw [one_mul]; change ‖w.re‖ ≤ ‖w‖
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
          rw [WkpComplex.norm_sq_eq]; linarith [sq_nonneg ‖w.im‖]
  let imL : WkpComplex Omega 2 →L[ℝ] Wkp (volume : Measure ℝ) Omega 2 2 :=
    LinearMap.mkContinuous
      { toFun := WkpComplex.im
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 fun w ↦ by
        rw [one_mul]; change ‖w.im‖ ≤ ‖w‖
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
          rw [WkpComplex.norm_sq_eq]; linarith [sq_nonneg ‖w.re‖]
  have hre : ∀ w : WkpComplex Omega 2, reL w = w.re := fun _ ↦ rfl
  have him : ∀ w : WkpComplex Omega 2, imL w = w.im := fun _ ↦ rfl
  have heq : (w22ZeroSubmodule Omega : Set (WkpComplex Omega 2)) =
      (reL ⁻¹' (wkp0Submodule (volume : Measure ℝ) Omega 2 2 : Set _)) ∩
      (imL ⁻¹' (wkp0Submodule (volume : Measure ℝ) Omega 2 2 : Set _)) := by
    refine Set.ext fun w ↦ ?_
    simp only [SetLike.mem_coe, Set.mem_inter_iff, Set.mem_preimage, hre, him]
    exact mem_w22ZeroSubmodule_iff Omega w
  rw [heq]
  exact ((wkp0Submodule (volume : Measure ℝ) Omega 2 2).isClosed.preimage reL.continuous).inter
    ((wkp0Submodule (volume : Measure ℝ) Omega 2 2).isClosed.preimage imL.continuous)

/-- The canonical complex Hilbert Sobolev space `H²₀(a, b; ℂ)` on `(a, b)`, wrapping
`w22ZeroSubmodule ⟨Ioo a b, isOpen_Ioo⟩`. -/
@[ext]
structure H20Complex (a b : ℝ) : Type _ where
  /-- Underlying element of `H²(a, b; ℂ)`. -/
  val : WkpComplex ⟨Ioo a b, isOpen_Ioo⟩ 2
  /-- Zero-boundary membership in `W^{2,2}_0(a, b; ℂ)`. -/
  mem : val ∈ w22ZeroSubmodule ⟨Ioo a b, isOpen_Ioo⟩

namespace H20Complex

/-- Additive commutative group structure on `H²₀(a, b; ℂ)`. -/
instance instAddCommGroup (a b : ℝ) : AddCommGroup (H20Complex a b) :=
  let _ : Zero (H20Complex a b) := ⟨⟨0, Submodule.zero_mem _⟩⟩
  let _ : Add (H20Complex a b) := ⟨fun u v ↦ ⟨u.val + v.val, Submodule.add_mem _ u.mem v.mem⟩⟩
  let _ : Neg (H20Complex a b) := ⟨fun u ↦ ⟨-u.val, Submodule.neg_mem _ u.mem⟩⟩
  let _ : Sub (H20Complex a b) := ⟨fun u v ↦ ⟨u.val - v.val, Submodule.sub_mem _ u.mem v.mem⟩⟩
  let _ : SMul ℕ (H20Complex a b) :=
    ⟨fun n u ↦ ⟨n • u.val, Submodule.smul_of_tower_mem _ n u.mem⟩⟩
  let _ : SMul ℤ (H20Complex a b) :=
    ⟨fun n u ↦ ⟨n • u.val, Submodule.smul_of_tower_mem _ n u.mem⟩⟩
  Function.Injective.addCommGroup val (fun _ _ h ↦ H20Complex.ext h) rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Complex vector space structure on `H²₀(a, b; ℂ)`. -/
instance instModuleComplex (a b : ℝ) : Module ℂ (H20Complex a b) :=
  let _ : SMul ℂ (H20Complex a b) := ⟨fun c u ↦ ⟨c • u.val, Submodule.smul_mem _ c u.mem⟩⟩
  Function.Injective.module ℂ
    { toFun := val
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ H20Complex.ext h) (fun _ _ ↦ rfl)

/-- Real vector space structure on `H²₀(a, b; ℂ)`. -/
instance instModuleReal (a b : ℝ) : Module ℝ (H20Complex a b) :=
  let _ : SMul ℝ (H20Complex a b) := ⟨fun r u ↦ ⟨r • u.val, Submodule.smul_of_tower_mem _ r u.mem⟩⟩
  Function.Injective.module ℝ
    { toFun := val
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ H20Complex.ext h) (fun _ _ ↦ rfl)

/-- Scalar compatibility between `ℝ` and `ℂ` on `H²₀(a, b; ℂ)`. -/
instance instIsScalarTowerRealComplex (a b : ℝ) : IsScalarTower ℝ ℂ (H20Complex a b) where
  smul_assoc r c u := H20Complex.ext (smul_assoc r c u.val)

/-- Normed additive commutative group structure on `H²₀(a, b; ℂ)`, induced from
`Sobolev.WkpComplex`. -/
instance instNormedAddCommGroup (a b : ℝ) : NormedAddCommGroup (H20Complex a b) :=
  NormedAddCommGroup.induced (H20Complex a b) (WkpComplex ⟨Ioo a b, isOpen_Ioo⟩ 2)
    ({ toFun := val
       map_zero' := rfl
       map_add' := fun _ _ ↦ rfl } :
      H20Complex a b →+ WkpComplex ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (fun _ _ h ↦ H20Complex.ext h)

/-- Complex Hilbert inner product structure on `H²₀(a, b; ℂ)`. -/
instance instInnerProductSpace (a b : ℝ) : InnerProductSpace ℂ (H20Complex a b) where
  norm_smul_le c u := norm_smul_le c u.val
  inner u v := ⟪u.val, v.val⟫_ℂ
  norm_sq_eq_re_inner u := norm_sq_eq_re_inner u.val
  conj_inner_symm u v := inner_conj_symm u.val v.val
  add_left u v w := inner_add_left u.val v.val w.val
  smul_left u v c := inner_smul_left u.val v.val c

/-- Real normed space structure on `H²₀(a, b; ℂ)`. -/
instance instNormedSpaceReal (a b : ℝ) : NormedSpace ℝ (H20Complex a b) where
  norm_smul_le r u := norm_smul_le r u.val

@[simp, grind =] theorem val_zero (a b : ℝ) : (0 : H20Complex a b).val = 0 := rfl

@[simp, grind =] theorem val_add {a b : ℝ} (u v : H20Complex a b) :
    (u + v).val = u.val + v.val := rfl

@[simp, grind =] theorem val_neg {a b : ℝ} (u : H20Complex a b) : (-u).val = -u.val := rfl

@[simp, grind =] theorem val_sub {a b : ℝ} (u v : H20Complex a b) :
    (u - v).val = u.val - v.val := rfl

@[simp, grind =] theorem val_smul_real {a b : ℝ} (r : ℝ) (u : H20Complex a b) :
    (r • u).val = r • u.val := rfl

@[simp, grind =] theorem val_smul {a b : ℝ} (c : ℂ) (u : H20Complex a b) :
    (c • u).val = c • u.val := rfl

/-- The norm on `H²₀(a, b; ℂ)` coincides with the `H²(a, b; ℂ)` norm of `w.val`. -/
theorem norm_val {a b : ℝ} (w : H20Complex a b) : ‖w‖ = ‖w.val‖ := rfl

private def toSubtypeLinearIsometryEquiv (a b : ℝ) :
    H20Complex a b ≃ₗᵢ[ℂ] w22ZeroSubmodule ⟨Ioo a b, isOpen_Ioo⟩ where
  toFun w := ⟨w.val, w.mem⟩
  invFun w := ⟨w.val, w.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- `H²₀(a, b; ℂ)` is a complete complex Hilbert space. -/
instance instCompleteSpace (a b : ℝ) : CompleteSpace (H20Complex a b) :=
  let _ : CompleteSpace (w22ZeroSubmodule ⟨Ioo a b, isOpen_Ioo⟩) :=
    (w22ZeroSubmodule_isClosed ⟨Ioo a b, isOpen_Ioo⟩).completeSpace_coe
  (Equiv.toUniformEquivOfIsUniformInducing
    (toSubtypeLinearIsometryEquiv a b).toEquiv
    (toSubtypeLinearIsometryEquiv a b).isometry.isUniformInducing
    ).completeSpace_iff.mpr inferInstance

private def valL (a b : ℝ) : H20Complex a b →L[ℂ] WkpComplex ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
  (w22ZeroSubmodule ⟨Ioo a b, isOpen_Ioo⟩).subtypeL.comp
    (toSubtypeLinearIsometryEquiv a b).toLinearIsometry.toContinuousLinearMap

/-- Continuous `ℂ`-linear value embedding `H²₀(a, b; ℂ) →L[ℂ] L²(a, b; ℂ)`. -/
def valueL (a b : ℝ) : H20Complex a b →L[ℂ] Lp ℂ 2 (volume.restrict (Ioo a b)) :=
  (WkpComplex.valueL ⟨Ioo a b, isOpen_Ioo⟩ 2).comp (valL a b)

@[grind =] theorem valueL_apply (a b : ℝ) (w : H20Complex a b) :
    valueL a b w = WkpComplex.valueL ⟨Ioo a b, isOpen_Ioo⟩ 2 w.val := by
  unfold valueL valL; rfl

/-- Continuous `ℂ`-linear inclusion `H²₀(a, b; ℂ) →L[ℂ] H¹₀(a, b; ℂ)`. -/
def toH10ComplexL (a b : ℝ) : H20Complex a b →L[ℂ] H10Complex a b :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ ⟨WkpComplex.firstOrderTwoL ⟨Ioo a b, isOpen_Ioo⟩ w.val, by
        have ⟨hre, him⟩ := (mem_w22ZeroSubmodule_iff _ w.val).mp w.mem
        rw [mem_w12ZeroSubmodule_iff, WkpComplex.re_firstOrderTwoL, WkpComplex.im_firstOrderTwoL]
        have h1 : Wkp.lowerOrder 1 w.val.re ∈ wkp0Submodule (volume : Measure ℝ) _ 2 1 :=
          Wkp.lowerOrder_mem_wkp0Submodule 1 hre
        have h2 : Wkp.lowerOrder 1 w.val.im ∈ wkp0Submodule (volume : Measure ℝ) _ 2 1 :=
          Wkp.lowerOrder_mem_wkp0Submodule 1 him
        rw [wkp0Submodule_one] at h1 h2
        exact ⟨(Wkp.firstOrder_one w.val.re).symm ▸ h1, (Wkp.firstOrder_one w.val.im).symm ▸ h2⟩⟩
      map_add' := fun u v ↦ H10Complex.ext (map_add _ u.val v.val)
      map_smul' := fun c u ↦ H10Complex.ext (map_smul _ c u.val) }
    ‖WkpComplex.firstOrderTwoL ⟨Ioo a b, isOpen_Ioo⟩‖ fun w ↦ by
      change ‖WkpComplex.firstOrderTwoL ⟨Ioo a b, isOpen_Ioo⟩ w.val‖ ≤
        ‖WkpComplex.firstOrderTwoL ⟨Ioo a b, isOpen_Ioo⟩‖ * ‖w.val‖
      exact (WkpComplex.firstOrderTwoL ⟨Ioo a b, isOpen_Ioo⟩).le_opNorm w.val

/-- Underlying `W^{1,2}(a, b; ℂ)` element of `Sobolev.H20Complex.toH10ComplexL`. -/
theorem toH10ComplexL_coe (a b : ℝ) (w : H20Complex a b) :
    (toH10ComplexL a b w).val = WkpComplex.firstOrderTwoL ⟨Ioo a b, isOpen_Ioo⟩ w.val := by
  unfold toH10ComplexL; rfl

/-- The inclusion `H²₀(a, b; ℂ) → H¹₀(a, b; ℂ)` preserves `L²(a, b; ℂ)` values. -/
@[simp, grind =]
theorem valueL_toH10ComplexL (a b : ℝ) (w : H20Complex a b) :
    H10Complex.valueL a b (toH10ComplexL a b w) = valueL a b w := Lp.ext <| by
  filter_upwards [TauCeti.W12Complex.value_apply_ae (toH10ComplexL a b w).val,
    WkpComplex.valueL_apply_ae ⟨Ioo a b, isOpen_Ioo⟩ 2 w.val] with x h1 h2
  rw [H10Complex.valueL_apply, h1, valueL_apply, h2, toH10ComplexL_coe,
    WkpComplex.re_firstOrderTwoL, WkpComplex.im_firstOrderTwoL,
    Wkp.value_firstOrder, Wkp.value_firstOrder]

/-- Continuous `ℂ`-linear differentiation map `H²₀(a, b; ℂ) →L[ℂ] H¹₀(a, b; ℂ)` sending
`w ↦ w'`. -/
def derivToH10ComplexL {a b : ℝ} (hab : a < b) : H20Complex a b →L[ℂ] H10Complex a b :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ ⟨WkpComplex.iteratedDerivToW12L ⟨Ioo a b, isOpen_Ioo⟩ 0 w.val, by
        have ⟨hre, him⟩ := (mem_w22ZeroSubmodule_iff _ w.val).mp w.mem
        rw [mem_w12ZeroSubmodule_iff, WkpComplex.re_iteratedDerivToW12L,
          WkpComplex.im_iteratedDerivToW12L]
        exact ⟨((Sobolev.mem_wkp0Submodule_two_Ioo_iff hab w.val.re).mp hre).2,
          ((Sobolev.mem_wkp0Submodule_two_Ioo_iff hab w.val.im).mp him).2⟩⟩
      map_add' := fun u v ↦ H10Complex.ext (map_add _ u.val v.val)
      map_smul' := fun c u ↦ H10Complex.ext (map_smul _ c u.val) }
    ‖WkpComplex.iteratedDerivToW12L ⟨Ioo a b, isOpen_Ioo⟩ 0‖ fun w ↦ by
      change ‖WkpComplex.iteratedDerivToW12L ⟨Ioo a b, isOpen_Ioo⟩ 0 w.val‖ ≤
        ‖WkpComplex.iteratedDerivToW12L ⟨Ioo a b, isOpen_Ioo⟩ 0‖ * ‖w.val‖
      exact (WkpComplex.iteratedDerivToW12L ⟨Ioo a b, isOpen_Ioo⟩ 0).le_opNorm w.val

/-- Underlying `W^{1,2}(a, b; ℂ)` element of `Sobolev.H20Complex.derivToH10ComplexL`. -/
theorem derivToH10ComplexL_coe {a b : ℝ} (hab : a < b) (w : H20Complex a b) :
    (derivToH10ComplexL hab w).val =
      WkpComplex.iteratedDerivToW12L ⟨Ioo a b, isOpen_Ioo⟩ 0 w.val := by
  unfold derivToH10ComplexL; rfl

/-- Continuous `ℂ`-linear weak first derivative `H²₀(a, b; ℂ) →L[ℂ] L²(a, b; ℂ)`. -/
def deriv1L (a b : ℝ) : H20Complex a b →L[ℂ] Lp ℂ 2 (volume.restrict (Ioo a b)) :=
  (H10Complex.derivL a b).comp (toH10ComplexL a b)

/-- Definitional unfolding of `Sobolev.H20Complex.deriv1L`. -/
theorem deriv1L_def (a b : ℝ) :
    deriv1L a b = (H10Complex.derivL a b).comp (toH10ComplexL a b) := by
  rw [deriv1L]

@[grind =] theorem deriv1L_apply (a b : ℝ) (w : H20Complex a b) :
    deriv1L a b w = H10Complex.derivL a b (toH10ComplexL a b w) := by
  rw [deriv1L_def]; rfl

/-- Continuous `ℂ`-linear weak second derivative `H²₀(a, b; ℂ) →L[ℂ] L²(a, b; ℂ)`. -/
def deriv2L (a b : ℝ) : H20Complex a b →L[ℂ] Lp ℂ 2 (volume.restrict (Ioo a b)) :=
  (WkpComplex.derivL ⟨Ioo a b, isOpen_Ioo⟩ 1).comp (valL a b)

@[grind =] theorem deriv2L_apply (a b : ℝ) (w : H20Complex a b) :
    deriv2L a b w = WkpComplex.derivL ⟨Ioo a b, isOpen_Ioo⟩ 1 w.val := by
  unfold deriv2L valL; rfl

/-- The `L²` value of `derivToH10ComplexL hab w` is the first weak derivative `deriv1L a b w`. -/
@[simp, grind =]
theorem valueL_derivToH10ComplexL {a b : ℝ} (hab : a < b) (w : H20Complex a b) :
    H10Complex.valueL a b (derivToH10ComplexL hab w) = deriv1L a b w := Lp.ext <| by
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  filter_upwards [TauCeti.W12Complex.value_apply_ae (derivToH10ComplexL hab w).val,
    W12Complex.derivL_apply_ae Ω (toH10ComplexL a b w).val] with x h1 h2
  rw [H10Complex.valueL_apply, h1, deriv1L_apply, H10Complex.derivL_apply, h2,
    TauCeti.W12Complex.gradRe_def, TauCeti.W12Complex.gradIm_def, toH10ComplexL_coe,
    derivToH10ComplexL_coe, WkpComplex.re_firstOrderTwoL, WkpComplex.im_firstOrderTwoL,
    Wkp.firstOrder_one, Wkp.firstOrder_one,
    WkpComplex.re_iteratedDerivToW12L, WkpComplex.im_iteratedDerivToW12L,
    Sobolev.value_iteratedDerivToW1pL, Sobolev.value_iteratedDerivToW1pL,
    Sobolev.scalarDerivL_zero, Sobolev.scalarDerivL_zero]

/-- The weak derivative of `derivToH10ComplexL hab w` is the second weak derivative
`deriv2L a b w`. -/
@[simp, grind =]
theorem derivL_derivToH10ComplexL {a b : ℝ} (hab : a < b) (w : H20Complex a b) :
    H10Complex.derivL a b (derivToH10ComplexL hab w) = deriv2L a b w := Lp.ext <| by
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  filter_upwards [W12Complex.derivL_apply_ae Ω (derivToH10ComplexL hab w).val,
    WkpComplex.derivL_apply_ae Ω 1 w.val] with x h1 h2
  rw [H10Complex.derivL_apply, h1, deriv2L_apply, h2,
    TauCeti.W12Complex.gradRe_def, TauCeti.W12Complex.gradIm_def,
    derivToH10ComplexL_coe, WkpComplex.re_iteratedDerivToW12L, WkpComplex.im_iteratedDerivToW12L,
    Sobolev.gradient_iteratedDerivToW1pL, Sobolev.gradient_iteratedDerivToW1pL]

/-- The value embedding `Sobolev.H20Complex.valueL` is injective. -/
theorem valueL_injective (a b : ℝ) : Function.Injective (valueL a b) := fun u v h ↦ by
  rw [valueL_apply, valueL_apply] at h
  exact H20Complex.ext (WkpComplex.valueL_injective ⟨Ioo a b, isOpen_Ioo⟩ 2 h)

/-- `H²₀(a, b; ℂ)` embeds densely into `L²(a, b; ℂ)` via `Sobolev.H20Complex.valueL`. -/
theorem denseRange_valueL (a b : ℝ) : DenseRange (valueL a b) := by
  let Ω : Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
  change Dense (Set.range (valueL a b))
  rw [Metric.dense_iff]; intro f ε hε
  obtain ⟨_, huf, ⟨u, rfl⟩⟩ :=
    (Metric.dense_iff.mp (H10Complex.denseRange_valueL a b : Dense _)) f (ε / 2) (half_pos hε)
  have ⟨hre, him⟩ := (mem_w12ZeroSubmodule_iff u.val).mp u.mem
  have hre_cl : u.val.re ∈ closure (Set.range (W1p.ofTestFunctionₗ (volume : Measure ℝ) Ω 2)) := by
    rwa [← coe_w1p0Submodule]
  have him_cl : u.val.im ∈ closure (Set.range (W1p.ofTestFunctionₗ (volume : Measure ℝ) Ω 2)) := by
    rwa [← coe_w1p0Submodule]
  obtain ⟨_, ⟨φRe, rfl⟩, hdRe⟩ := (Metric.mem_closure_iff.mp hre_cl) (ε / 4) (by positivity)
  obtain ⟨_, ⟨φIm, rfl⟩, hdIm⟩ := (Metric.mem_closure_iff.mp him_cl) (ε / 4) (by positivity)
  let w : H20Complex a b :=
    ⟨WkpComplex.mk (Wkp.ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) 2 φRe)
      (Wkp.ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) 2 φIm),
      (mem_w22ZeroSubmodule_iff Ω _).mpr
        ⟨Wkp.ofTestFunctionₗ_mem_wkp0Submodule 2 φRe,
          Wkp.ofTestFunctionₗ_mem_wkp0Submodule 2 φIm⟩⟩
  refine ⟨valueL a b w, ?_, ⟨w, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm] at huf ⊢; rw [dist_eq_norm] at hdRe hdIm
  let u_φ : H10Complex a b := toH10ComplexL a b w
  have hre_eq : u_φ.val.re = W1p.ofTestFunctionₗ (volume : Measure ℝ) Ω 2 φRe := by
    rw [show u_φ.val = WkpComplex.firstOrderTwoL Ω w.val from toH10ComplexL_coe a b w,
      WkpComplex.re_firstOrderTwoL, WkpComplex.re_mk, Wkp.firstOrder_one,
      Wkp.lowerOrder_ofTestFunctionₗ]
    exact congrFun (congrArg DFunLike.coe
      (Wkp.ofTestFunctionₗ_one (mu := volume) (Omega := Ω) (p := 2))) φRe
  have him_eq : u_φ.val.im = W1p.ofTestFunctionₗ (volume : Measure ℝ) Ω 2 φIm := by
    rw [show u_φ.val = WkpComplex.firstOrderTwoL Ω w.val from toH10ComplexL_coe a b w,
      WkpComplex.im_firstOrderTwoL, WkpComplex.im_mk, Wkp.firstOrder_one,
      Wkp.lowerOrder_ofTestFunctionₗ]
    exact congrFun (congrArg DFunLike.coe
      (Wkp.ofTestFunctionₗ_one (mu := volume) (Omega := Ω) (p := 2))) φIm
  have hwu : ‖valueL a b w - H10Complex.valueL a b u‖ ≤
      ‖W1p.ofTestFunctionₗ (volume : Measure ℝ) Ω 2 φRe - u.val.re‖ +
        ‖W1p.ofTestFunctionₗ (volume : Measure ℝ) Ω 2 φIm - u.val.im‖ := by
    rw [← valueL_toH10ComplexL a b w, H10Complex.valueL_apply, H10Complex.valueL_apply,
      ← TauCeti.W12Complex.valueL_apply, ← TauCeti.W12Complex.valueL_apply, ← map_sub,
      TauCeti.W12Complex.valueL_apply]
    have h1 : ‖TauCeti.W12Complex.value (u_φ.val - u.val)‖ ≤ ‖u_φ.val - u.val‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [W12Complex.norm_sq_eq_value_deriv Ω]
        nlinarith [sq_nonneg ‖W12Complex.derivL Ω (u_φ.val - u.val)‖]
    have h2 : ‖u_φ.val - u.val‖ ≤ ‖(u_φ.val - u.val).re‖ + ‖(u_φ.val - u.val).im‖ :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <| by
        rw [TauCeti.W12Complex.norm_sq_eq]
        nlinarith [norm_nonneg (u_φ.val - u.val).re, norm_nonneg (u_φ.val - u.val).im]
    exact (h1.trans h2).trans_eq <| by
      rw [show (u_φ.val - u.val).re = u_φ.val.re - u.val.re from rfl,
        show (u_φ.val - u.val).im = u_φ.val.im - u.val.im from rfl, hre_eq, him_eq]
  have htri : ‖valueL a b w - f‖ ≤
      ‖valueL a b w - H10Complex.valueL a b u‖ + ‖H10Complex.valueL a b u - f‖ := by
    simpa only [sub_add_sub_cancel] using
      norm_add_le (valueL a b w - H10Complex.valueL a b u) (H10Complex.valueL a b u - f)
  rw [norm_sub_rev] at hdRe hdIm; linarith

/-- **Rellich–Kondrachov compactness of `H²₀(a, b; ℂ) → L²(a, b; ℂ)`**. -/
theorem isCompactOperator_valueL {a b : ℝ} (hab : a < b) : IsCompactOperator (valueL a b) := by
  have heq : (valueL a b : H20Complex a b → Lp ℂ 2 (volume.restrict (Ioo a b))) =
      (H10Complex.valueL a b).comp (toH10ComplexL a b) :=
    funext fun w ↦ (valueL_toH10ComplexL a b w).symm
  exact heq ▸ (H10Complex.isCompactOperator_valueL hab).comp_clm (toH10ComplexL a b)

/-- Exact squared-norm decomposition on `H²₀(a, b; ℂ)`:
`‖w‖² = ‖w‖_{L²}² + ‖w'‖_{L²}² + ‖w''‖_{L²}²`. -/
theorem norm_sq_eq (a b : ℝ) (w : H20Complex a b) :
    ‖w‖ ^ 2 = ‖valueL a b w‖ ^ 2 + ‖deriv1L a b w‖ ^ 2 + ‖deriv2L a b w‖ ^ 2 := by
  have h1 := WkpComplex.norm_sq_succ ⟨Ioo a b, isOpen_Ioo⟩ 1 w.val
  have h2 := H10Complex.norm_sq_eq a b (toH10ComplexL a b w)
  have hlo : ‖WkpComplex.lowerOrderL ⟨Ioo a b, isOpen_Ioo⟩ 1 w.val‖ = ‖toH10ComplexL a b w‖ := by
    rw [← WkpComplex.norm_firstOrderTwoL ⟨Ioo a b, isOpen_Ioo⟩ w.val, ← toH10ComplexL_coe a b w,
      H10Complex.norm_val]
  rw [norm_val, h1, hlo, h2, valueL_toH10ComplexL, ← deriv1L_apply, ← deriv2L_apply]

/-- **Second-order Poincaré inequality on `H²₀(a, b; ℂ)`**:
`‖w'‖_{L²} ≤ (b - a) * ‖w''‖_{L²}`. -/
theorem norm_deriv1L_le {a b : ℝ} (hab : a < b) (w : H20Complex a b) :
    ‖deriv1L a b w‖ ≤ (b - a) * ‖deriv2L a b w‖ := by
  simpa only [valueL_derivToH10ComplexL hab w, derivL_derivToH10ComplexL hab w] using
    H10Complex.norm_valueL_le hab (derivToH10ComplexL hab w)

/-- **Second-order Poincaré inequality on `H²₀(a, b; ℂ)`**:
`‖w‖_{L²} ≤ (b - a)² * ‖w''‖_{L²}`. -/
theorem norm_valueL_le {a b : ℝ} (hab : a < b) (w : H20Complex a b) :
    ‖valueL a b w‖ ≤ (b - a) ^ 2 * ‖deriv2L a b w‖ := by
  have h1 : ‖valueL a b w‖ ≤ (b - a) * ‖deriv1L a b w‖ := by
    have h := H10Complex.norm_valueL_le hab (toH10ComplexL a b w)
    rwa [valueL_toH10ComplexL, ← deriv1L_apply] at h
  calc ‖valueL a b w‖ ≤ (b - a) * ‖deriv1L a b w‖ := h1
    _ ≤ (b - a) * ((b - a) * ‖deriv2L a b w‖) :=
        mul_le_mul_of_nonneg_left (norm_deriv1L_le hab w) (sub_pos.2 hab).le
    _ = (b - a) ^ 2 * ‖deriv2L a b w‖ := by ring

/-- **Norm equivalence on `H²₀(a, b; ℂ)`**:
`‖w‖ ≤ √(1 + (b - a)² + (b - a)⁴) * ‖w''‖_{L²}`. -/
theorem norm_le_mul_norm_deriv2L {a b : ℝ} (hab : a < b) (w : H20Complex a b) :
    ‖w‖ ≤ Real.sqrt (1 + (b - a) ^ 2 + (b - a) ^ 4) * ‖deriv2L a b w‖ :=
  (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <| by
    have hsq := norm_sq_eq a b w
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hv : ‖valueL a b w‖ ^ 2 ≤ (b - a) ^ 4 * ‖deriv2L a b w‖ ^ 2 := by
      have h := pow_le_pow_left₀ (norm_nonneg _) (norm_valueL_le hab w) 2
      simpa only [mul_pow, ← pow_mul] using h
    have hd1 : ‖deriv1L a b w‖ ^ 2 ≤ (b - a) ^ 2 * ‖deriv2L a b w‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (norm_deriv1L_le hab w) 2
    nlinarith

/-- Lower norm bound on `H²₀(a, b; ℂ)`: `‖w''‖_{L²} ≤ ‖w‖_{H²₀}`. -/
theorem norm_deriv2L_le (a b : ℝ) (w : H20Complex a b) : ‖deriv2L a b w‖ ≤ ‖w‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    have hsq := norm_sq_eq a b w; nlinarith [sq_nonneg ‖valueL a b w‖, sq_nonneg ‖deriv1L a b w‖]

/-- Cross integration by parts between `H²₀(a, b; ℂ)` and `H¹₀(a, b; ℂ)`:
`⟪w', u⟫_{L²} = -⟪w, u'⟫_{L²}`. -/
theorem inner_deriv1L_h10 (a b : ℝ) (w : H20Complex a b) (u : H10Complex a b) :
    ⟪deriv1L a b w, H10Complex.valueL a b u⟫_ℂ =
      -⟪valueL a b w, H10Complex.derivL a b u⟫_ℂ := by
  have h := H10Complex.inner_valueL_derivL a b (toH10ComplexL a b w) u
  rw [valueL_toH10ComplexL, ← deriv1L_apply] at h
  rw [h, neg_neg]

end H20Complex

end Sobolev

end
