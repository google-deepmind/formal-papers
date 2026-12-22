/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Analysis.PDE.Regularity.HalfSpace.Basic
public import TauCeti.Analysis.PDE.Regularity.HalfSpace.HigherOrder.Basic
public import TauCeti.Analysis.PDE.Regularity.HalfSpace.HigherOrder.Estimate
public import TauCeti.Analysis.Sobolev.Trace.Extension
public import TauCeti.Analysis.Sobolev.Trace.IntegrationByParts
public import TauCeti.Analysis.Sobolev.Trace.Multiplication
public import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.InnerProductSpace.HalfSpace
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Sum
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.PDE.Ellipticity.Regularity
import TauCeti.Analysis.Sobolev.DifferenceQuotient
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.Trace.Translation
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.Symmetry
import TauCeti.Analysis.Sobolev.WeakDeriv.Symmetry
import TauCeti.Analysis.Sobolev.Wkp.LinearIsometry
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Half-Space Trace Estimates and Normal Second Derivative Recovery

This module establishes the coordinate bridge between `WithLp 2 (ℝ × E)` and
`EuclideanSpace ℝ (Fin (finrank ℝ E + 1))`, multiplicative and tangential-IBP estimates for the
$H^1$ half-space trace, and normal second derivative recovery from interior elliptic equations.

## Main declarations

* `TauCeti.eSplit`: canonical linear isometry between `WithLp 2 (ℝ × E)` and
  `EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))`.
* `TauCeti.halfSpaceD`: the open half-space `{z | 0 < z 0}` in `EuclideanSpace`.
* `TauCeti.halfSpaceTraceD`: continuous $H^1$ boundary trace on `halfSpaceD`.
* `TauCeti.norm_halfSpaceTrace_sq_le` and `TauCeti.norm_halfSpaceTraceD_sq_le`: multiplicative
  half-space trace inequality.
* `TauCeti.setIntegral_halfSpaceTrace_mul_fderiv` and
  `TauCeti.halfSpaceTrace_tangential_deriv_eq_zero`: tangential integration by parts on the trace.
* `TauCeti.setIntegral_fderiv_mul_value_add_mul_inner_gradient_halfSpaceD`: divergence/IBP identity
  on `halfSpaceD`.
* `TauCeti.halfSpaceTraceD_eq_mul_of_value_ae_eq`: trace of a smooth compactly supported multiple.
* `TauCeti.exists_hasWeakLineDerivOn_inner_gradient_normal_of_testFunction` and
  `TauCeti.exists_lowerOrder_eq_of_tangential_derivs`: normal second derivative recovery.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix NNReal Topology

namespace TauCeti

/-! ### Coordinate isometry and half-space trace -/

section CoordinateBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Canonical linear isometry `WithLp 2 (ℝ × E) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E + 1))`
placing the normal coordinate at index `0` and the `stdOrthonormalBasis ℝ E` coordinates at
`i.succ`. -/
def eSplit :
    WithLp 2 (ℝ × E) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) := by
  let bE := stdOrthonormalBasis ℝ E
  let e : WithLp 2 (ℝ × E) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) :=
    { toFun := fun x ↦ WithLp.toLp 2 (Fin.cons x.fst (bE.repr x.snd))
      map_add' := fun x y ↦ by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j; simp [map_add]
      map_smul' := fun c x ↦ by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j; simp [map_smul]
      invFun := fun z ↦ WithLp.toLp 2 (z 0, bE.repr.symm (WithLp.toLp 2 (Fin.tail z.ofLp)))
      left_inv := fun x ↦ by
        apply WithLp.ofLp_injective
        apply Prod.ext
        · simp
        · simp [Fin.tail_cons]
      right_inv := fun z ↦ by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j; simp [Fin.tail] }
  exact
    { e with
      norm_map' := fun x ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
        simp only [e, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          WithLp.ofLp_toLp, Fin.cons_zero, Fin.cons_succ, Real.norm_eq_abs, sq_abs]
        have hb : ∑ i : Fin (finrank ℝ E), (bE.repr x.snd i) ^ 2 = ‖x.snd‖ ^ 2 := by
          have h1 := EuclideanSpace.norm_sq_eq (bE.repr x.snd)
          simp only [Real.norm_eq_abs, sq_abs] at h1
          rw [← h1, LinearIsometryEquiv.norm_map]
        rw [hb, WithLp.prod_norm_sq_eq_of_L2]
        simp }

@[simp] theorem eSplit_apply_zero (x : WithLp 2 (ℝ × E)) : eSplit x 0 = x.fst := by simp [eSplit]

@[simp] theorem eSplit_apply_succ (x : WithLp 2 (ℝ × E)) (j : Fin (finrank ℝ E)) :
    eSplit x j.succ = (stdOrthonormalBasis ℝ E).repr x.snd j := by simp [eSplit]

@[simp] theorem eSplit_symm_fst (z : EuclideanSpace ℝ (Fin (finrank ℝ E + 1))) :
    (eSplit.symm z).fst = z 0 := by simpa using (eSplit_apply_zero (eSplit.symm z)).symm

@[simp] theorem eSplit_symm_snd_repr (z : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)))
    (j : Fin (finrank ℝ E)) :
    (stdOrthonormalBasis ℝ E).repr (eSplit.symm z).snd j = z j.succ := by
  simpa using (eSplit_apply_succ (eSplit.symm z) j).symm

@[simp] theorem eSplit_basis_zero :
    eSplit (WithLp.toLp 2 ((1 : ℝ), (0 : E))) =
      EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ 0 := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp [EuclideanSpace.basisFun_apply]
  · intro j; simp [EuclideanSpace.basisFun_apply]

@[simp] theorem eSplit_basis_succ (j : Fin (finrank ℝ E)) :
    eSplit (WithLp.toLp 2 ((0 : ℝ), stdOrthonormalBasis ℝ E j)) =
      EuclideanSpace.basisFun (Fin (finrank ℝ E + 1)) ℝ j.succ := by
  ext i
  refine Fin.cases ?_ ?_ i
  · simp [EuclideanSpace.basisFun_apply]
  · intro k
    simp [eSplit_apply_succ, OrthonormalBasis.repr_self, EuclideanSpace.basisFun_apply,
      EuclideanSpace.single]

/-- The open half-space `{z | 0 < z 0}` in `EuclideanSpace ℝ (Fin (finrank ℝ E + 1))`. -/
def halfSpaceD : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E + 1))) :=
  ⟨{z | 0 < z 0}, isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)⟩

omit [FiniteDimensional ℝ E] in
@[simp] theorem mem_halfSpaceD (z : EuclideanSpace ℝ (Fin (finrank ℝ E + 1))) :
    z ∈ halfSpaceD (E := E) ↔ 0 < z 0 := Iff.rfl

theorem coe_normalHalfSpace_eq_preimage_halfSpaceD :
    (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) =
      eSplit.toAffineIsometryEquiv ⁻¹' (halfSpaceD (E := E) : Set _) := by
  ext x; simp [mem_normalHalfSpace, mem_halfSpaceD]

theorem coe_halfSpaceD_eq_preimage_normalHalfSpace :
    (halfSpaceD (E := E) : Set (EuclideanSpace ℝ (Fin (finrank ℝ E + 1)))) =
      eSplit.symm.toAffineIsometryEquiv ⁻¹' (normalHalfSpace (E := E) 0 : Set _) := by
  ext z; simp [mem_normalHalfSpace, mem_halfSpaceD]

omit [FiniteDimensional ℝ E] in
theorem mapsTo_add_tangential_halfSpaceD {w : EuclideanSpace ℝ (Fin (finrank ℝ E + 1))}
    (hw : w 0 = 0) (t : ℝ) :
    MapsTo (· + t • w) (halfSpaceD (E := E)) (halfSpaceD (E := E)) := by
  intro z hz
  change 0 < (z + t • w) 0
  simp [hw, (mem_halfSpaceD z).mp hz]

variable [MeasurableSpace E] [BorelSpace E]

/-- Transport of `W^{1,2}` functions from `halfSpaceD` to `normalHalfSpace 0`. -/
def pullHalfSpaceD (u : W1p volume (halfSpaceD (E := E)) 2) :
    W1p volume (normalHalfSpace (E := E) 0) 2 :=
  W1p.compAffineIsometryEquivL (eSplit (E := E)).toAffineIsometryEquiv
    coe_normalHalfSpace_eq_preimage_halfSpaceD u

/-- Transport of `W^{1,2}` functions from `normalHalfSpace 0` to `halfSpaceD`. -/
def pushHalfSpaceD (u : W1p volume (normalHalfSpace (E := E) 0) 2) :
    W1p volume (halfSpaceD (E := E)) 2 :=
  W1p.compAffineIsometryEquivL (eSplit (E := E)).symm.toAffineIsometryEquiv
    coe_halfSpaceD_eq_preimage_normalHalfSpace u

@[simp] theorem pullHalfSpaceD_pushHalfSpaceD (u : W1p volume (normalHalfSpace (E := E) 0) 2) :
    pullHalfSpaceD (pushHalfSpaceD u) = u :=
  W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL
    (eSplit (E := E)).symm.toAffineIsometryEquiv
    coe_halfSpaceD_eq_preimage_normalHalfSpace coe_normalHalfSpace_eq_preimage_halfSpaceD u

@[simp] theorem pushHalfSpaceD_pullHalfSpaceD (u : W1p volume (halfSpaceD (E := E)) 2) :
    pushHalfSpaceD (pullHalfSpaceD u) = u :=
  W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL
    (eSplit (E := E)).toAffineIsometryEquiv
    coe_normalHalfSpace_eq_preimage_halfSpaceD coe_halfSpaceD_eq_preimage_normalHalfSpace u

@[simp] theorem pullHalfSpaceD_zero : pullHalfSpaceD (0 : W1p volume (halfSpaceD (E := E)) 2) = 0 :=
  map_zero _

theorem pullHalfSpaceD_add (u v : W1p volume (halfSpaceD (E := E)) 2) :
    pullHalfSpaceD (u + v) = pullHalfSpaceD u + pullHalfSpaceD v := map_add _ u v

theorem pullHalfSpaceD_sub (u v : W1p volume (halfSpaceD (E := E)) 2) :
    pullHalfSpaceD (u - v) = pullHalfSpaceD u - pullHalfSpaceD v := map_sub _ u v

theorem pullHalfSpaceD_smul (c : ℝ) (u : W1p volume (halfSpaceD (E := E)) 2) :
    pullHalfSpaceD (c • u) = c • pullHalfSpaceD u := map_smul _ c u

theorem continuous_pullHalfSpaceD : Continuous (pullHalfSpaceD (E := E)) :=
  (W1p.compAffineIsometryEquivL (eSplit (E := E)).toAffineIsometryEquiv
    coe_normalHalfSpace_eq_preimage_halfSpaceD).continuous

/-- The $H^1$ boundary trace on `halfSpaceD` into $L^2(E)$. -/
def halfSpaceTraceD (u : W1p volume (halfSpaceD (E := E)) 2) :
    Lp ℝ 2 (volume : Measure E) :=
  W1p.halfSpaceTrace (E := E) (p := 2) ENNReal.ofNat_ne_top 0 (pullHalfSpaceD u)

theorem measurePreserving_eSplit_halfSpaceD :
    MeasurePreserving (eSplit (E := E))
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))
      (volume.restrict (halfSpaceD (E := E) :
        Set (EuclideanSpace ℝ (Fin (finrank ℝ E + 1))))) := by
  have heq : (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) =
      (eSplit (E := E)) ⁻¹' (halfSpaceD (E := E) : Set _) :=
    coe_normalHalfSpace_eq_preimage_halfSpaceD
  simpa only [← heq] using
    (eSplit (E := E)).measurePreserving.restrict_preimage
      (halfSpaceD (E := E)).isOpen.measurableSet

theorem value_pullHalfSpaceD_ae (u : W1p volume (halfSpaceD (E := E)) 2) :
    (W1p.value (pullHalfSpaceD u) : WithLp 2 (ℝ × E) → ℝ)
      =ᵐ[volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))]
      fun x ↦ W1p.value u (eSplit x) :=
  W1p.value_compAffineIsometryEquivL_ae (eSplit (E := E)).toAffineIsometryEquiv
    coe_normalHalfSpace_eq_preimage_halfSpaceD u

theorem gradient_pullHalfSpaceD_ae (u : W1p volume (halfSpaceD (E := E)) 2) :
    (W1p.gradient (pullHalfSpaceD u) : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E))
      =ᵐ[volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))]
      fun x ↦ eSplit.symm (W1p.gradient u (eSplit x)) :=
  W1p.gradient_compAffineIsometryEquivL_ae (eSplit (E := E)).toAffineIsometryEquiv
    coe_normalHalfSpace_eq_preimage_halfSpaceD u

theorem halfSpaceTraceD_apply (u : W1p volume (halfSpaceD (E := E)) 2) :
    halfSpaceTraceD u =
      W1p.halfSpaceTrace (E := E) (p := 2) ENNReal.ofNat_ne_top 0 (pullHalfSpaceD u) := by
  rw [halfSpaceTraceD]

@[simp] theorem halfSpaceTraceD_zero :
    halfSpaceTraceD (0 : W1p volume (halfSpaceD (E := E)) 2) = 0 := by
  rw [halfSpaceTraceD_apply, pullHalfSpaceD_zero, map_zero]

theorem halfSpaceTraceD_add (u v : W1p volume (halfSpaceD (E := E)) 2) :
    halfSpaceTraceD (u + v) = halfSpaceTraceD u + halfSpaceTraceD v := by
  rw [halfSpaceTraceD_apply, pullHalfSpaceD_add, map_add]; rfl

theorem halfSpaceTraceD_sub (u v : W1p volume (halfSpaceD (E := E)) 2) :
    halfSpaceTraceD (u - v) = halfSpaceTraceD u - halfSpaceTraceD v := by
  rw [halfSpaceTraceD_apply, pullHalfSpaceD_sub, map_sub]; rfl

theorem halfSpaceTraceD_smul (c : ℝ) (u : W1p volume (halfSpaceD (E := E)) 2) :
    halfSpaceTraceD (c • u) = c • halfSpaceTraceD u := by
  rw [halfSpaceTraceD_apply, pullHalfSpaceD_smul, map_smul]; rfl

theorem continuous_halfSpaceTraceD : Continuous (halfSpaceTraceD (E := E)) :=
  (W1p.halfSpaceTrace (E := E) (p := 2) ENNReal.ofNat_ne_top 0).continuous.comp
    continuous_pullHalfSpaceD

@[simp] theorem halfSpaceTraceD_pushHalfSpaceD (u : W1p volume (normalHalfSpace (E := E) 0) 2) :
    halfSpaceTraceD (pushHalfSpaceD u) =
      W1p.halfSpaceTrace (E := E) (p := 2) ENNReal.ofNat_ne_top 0 u := by
  rw [halfSpaceTraceD_apply, pullHalfSpaceD_pushHalfSpaceD]

theorem norm_value_pullHalfSpaceD (u : W1p volume (halfSpaceD (E := E)) 2) :
    ‖W1p.value (pullHalfSpaceD u)‖ = ‖W1p.value u‖ :=
  W1p.norm_value_compAffineIsometryEquivL (eSplit (E := E)).toAffineIsometryEquiv
    coe_normalHalfSpace_eq_preimage_halfSpaceD u

theorem norm_gradient_pullHalfSpaceD (u : W1p volume (halfSpaceD (E := E)) 2) :
    ‖W1p.gradient (pullHalfSpaceD u)‖ = ‖W1p.gradient u‖ :=
  W1p.norm_gradient_compAffineIsometryEquivL (eSplit (E := E)).toAffineIsometryEquiv
    coe_normalHalfSpace_eq_preimage_halfSpaceD u

theorem norm_pullHalfSpaceD (u : W1p volume (halfSpaceD (E := E)) 2) :
    ‖pullHalfSpaceD u‖ = ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
    W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
    norm_value_pullHalfSpaceD, norm_gradient_pullHalfSpaceD]

theorem norm_halfSpaceTraceD_le_norm (u : W1p volume (halfSpaceD (E := E)) 2) :
    ‖halfSpaceTraceD u‖ ≤ ‖u‖ := by
  rw [halfSpaceTraceD_apply, ← norm_pullHalfSpaceD u]
  exact W1p.norm_halfSpaceTrace_le_norm 0 (pullHalfSpaceD u)

/-- Transfer `W^{k,2}` regularity across any linear isometry equivalence. -/
theorem exists_wkp_comp_linearIsometryEquiv {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (e : X ≃ₗᵢ[ℝ] Y) {U : Opens X} {V : Opens Y} (hUV : (U : Set X) = e ⁻¹' V)
    (k : ℕ) (w : Wkp volume V 2 k) :
    ∃ u : Wkp volume U 2 k,
      (Wkp.value k u : X → ℝ) =ᵐ[volume.restrict U] fun x ↦ Wkp.value k w (e x) :=
  ⟨Wkp.compLinearIsometryEquiv e.measurePreserving hUV k w,
    Wkp.value_compLinearIsometryEquiv_ae e.measurePreserving hUV k w⟩

end CoordinateBridge

/-! ### Multiplicative trace inequality and tangential translations -/

section HalfSpaceTraceEstimates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Multiplicative half-space trace inequality** on `normalHalfSpace 0`: for every `ε > 0`,
`‖Tr u‖_{L²(E)}² ≤ ε ‖∇u‖_{L²(H)}² + ε⁻¹ ‖u‖_{L²(H)}²`. -/
theorem norm_halfSpaceTrace_sq_le (u : W1p volume (normalHalfSpace (E := E) 0) 2)
    {ε : ℝ} (hε : 0 < ε) :
    ‖W1p.halfSpaceTrace (E := E) (p := 2) ENNReal.ofNat_ne_top 0 u‖ ^ 2 ≤
      ε * ‖W1p.gradient u‖ ^ 2 + ε⁻¹ * ‖W1p.value u‖ ^ 2 := by
  have hmain : ∀ w : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2,
      ‖W1p.hyperplaneTrace (E := E) (p := 2) ENNReal.ofNat_ne_top 0 w‖ ^ 2 ≤
        ε * ‖W1p.gradient (W1p.restrictL (le_top (a := normalHalfSpace (E := E) 0)) w)‖ ^ 2 +
        ε⁻¹ * ‖W1p.value (W1p.restrictL (le_top (a := normalHalfSpace (E := E) 0)) w)‖ ^ 2 := by
    intro w
    let R := W1p.restrictL (mu := volume) (p := 2) (le_top (a := normalHalfSpace (E := E) 0))
    have hc1 : Continuous fun z : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2 ↦
        ‖W1p.gradient (R z)‖ ^ 2 :=
      (continuous_pow 2).comp
        (((W1p.gradient (mu := volume) (Omega := normalHalfSpace (E := E) 0)
          (p := 2)).continuous.comp R.continuous).norm)
    have hc2 : Continuous fun z : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2 ↦
        ‖W1p.value (R z)‖ ^ 2 :=
      (continuous_pow 2).comp
        (((W1p.value (mu := volume) (Omega := normalHalfSpace (E := E) 0)
          (p := 2)).continuous.comp R.continuous).norm)
    refine (W1p.denseRange_ofTestFunctionₗ_top
      (mu := (volume : Measure (WithLp 2 (ℝ × E)))) (p := 2) ENNReal.ofNat_ne_top).induction_on w
        (isClosed_le ((W1p.hyperplaneTrace (p := 2) ENNReal.ofNat_ne_top 0).continuous.norm.pow 2)
          ((continuous_const.mul hc1).add (continuous_const.mul hc2))) fun φ ↦ ?_
    let v := R (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
    have hφ1 : ContDiff ℝ 1 (φ : WithLp 2 (ℝ × E) → ℝ) := φ.contDiff.of_le (by simp)
    have hv : W1p.value v =ᵐ[volume.restrict (normalHalfSpace (E := E) 0)] φ := by
      refine (W1p.value_restrictL_ae le_top _).trans ?_
      rw [W1p.value_ofTestFunctionₗ]
      have hφ := testFunctionLp_apply_ae (mu := volume) 2 φ
      simp only [Opens.coe_top, Measure.restrict_univ] at hφ
      exact hφ.filter_mono (ae_mono Measure.restrict_le_self)
    have hg : W1p.gradient v =ᵐ[volume.restrict (normalHalfSpace (E := E) 0)] ∇ φ := by
      refine (W1p.gradient_restrictL_ae le_top _).trans ?_
      rw [W1p.gradient_ofTestFunctionₗ]
      have hφ := gradientTestFunctionLp_apply_ae (mu := volume) 2 φ
      simp only [Opens.coe_top, Measure.restrict_univ] at hφ
      exact hφ.filter_mono (ae_mono Measure.restrict_le_self)
    have htr : ‖W1p.hyperplaneTrace (p := 2) ENNReal.ofNat_ne_top 0
          (W1p.ofTestFunctionₗ volume ⊤ 2 φ)‖ ^ 2 =
        ∫ y : E, (φ (WithLp.toLp 2 (0, y))) ^ 2 := by
      have h2 := Lp.integral_norm_rpow_eq_norm_rpow (f := W1p.hyperplaneTrace (p := 2)
        ENNReal.ofNat_ne_top 0 (W1p.ofTestFunctionₗ volume ⊤ 2 φ)) (by norm_num)
        ENNReal.ofNat_ne_top
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h2
      rw [← h2]
      refine integral_congr_ae ?_
      filter_upwards [W1p.hyperplaneTrace_ofTestFunction_apply_ae (p := 2)
        ENNReal.ofNat_ne_top 0 φ] with y hy
      rw [hy]
    have hval_sq : ‖W1p.value v‖ ^ 2 = ∫ x in normalHalfSpace (E := E) 0, (φ x) ^ 2 := by
      have h2 := Lp.integral_norm_rpow_eq_norm_rpow (f := W1p.value v) (by norm_num)
        ENNReal.ofNat_ne_top
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at h2
      rw [← h2]
      exact integral_congr_ae (hv.mono fun x hx ↦ by dsimp only; rw [hx])
    have hgrad_sq : ‖W1p.gradient v‖ ^ 2 = ∫ x in normalHalfSpace (E := E) 0, ‖∇ φ x‖ ^ 2 := by
      have h2 := Lp.integral_norm_rpow_eq_norm_rpow (f := W1p.gradient v) (by norm_num)
        ENNReal.ofNat_ne_top
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h2
      rw [← h2]
      exact integral_congr_ae (hg.mono fun x hx ↦ by dsimp only; rw [hx])
    have hsq_cd : ContDiff ℝ 1 (fun x ↦ (φ x) ^ 2) := hφ1.pow 2
    have hsq_cpt : HasCompactSupport (fun x ↦ (φ x) ^ 2) :=
      φ.hasCompactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num)
    let e₁ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((1 : ℝ), (0 : E))
    have he₁_norm : ‖e₁‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2]
      simp [e₁]
    have hibp := setIntegral_normalHalfSpace_fderiv_apply hsq_cd hsq_cpt 0 e₁
    simp only [e₁, WithLp.toLp_fst, one_mul] at hibp
    have hfderiv_sq : ∀ x, fderiv ℝ (fun y ↦ (φ y) ^ 2) x e₁ =
        2 * φ x * ⟪∇ φ x, e₁⟫_ℝ := fun x ↦ by
      have hd : HasFDerivAt (fun y ↦ (φ y) ^ 2) ((2 * φ x) • fderiv ℝ φ x) x := by
        simpa [pow_two, two_mul, add_smul] using
          (hφ1.differentiable one_ne_zero x).hasFDerivAt.pow 2
      rw [hd.fderiv, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, inner_gradient_left]
    have hint1 : IntegrableOn (fun x ↦ -fderiv ℝ (fun y ↦ (φ y) ^ 2) x e₁)
        (normalHalfSpace (E := E) 0) volume := by
      have hc : Continuous fun x ↦ -fderiv ℝ (fun y ↦ (φ y) ^ 2) x e₁ :=
        ((hsq_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const).neg
      exact (hc.integrable_of_hasCompactSupport
        ((hsq_cpt.fderiv_apply (𝕜 := ℝ) e₁).neg)).integrableOn
    have hint2 : IntegrableOn (fun x ↦ ε * ‖∇ φ x‖ ^ 2 + ε⁻¹ * (φ x) ^ 2)
        (normalHalfSpace (E := E) 0) volume := by
      have h1 : IntegrableOn (fun x ↦ ‖∇ φ x‖ ^ 2) (normalHalfSpace (E := E) 0) volume := by
        have hmem := (Lp.memLp (W1p.gradient v)).norm.integrable_sq
        exact hmem.congr (hg.mono fun x hx ↦ by simp [hx])
      have h2 : IntegrableOn (fun x ↦ (φ x) ^ 2) (normalHalfSpace (E := E) 0) volume := by
        have hmem := (Lp.memLp (W1p.value v)).integrable_sq
        exact hmem.congr (hv.mono fun x hx ↦ by simp [hx])
      exact (h1.const_mul ε).add (h2.const_mul ε⁻¹)
    rw [htr, hgrad_sq, hval_sq, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (by
        have hmem := (Lp.memLp (W1p.gradient v)).norm.integrable_sq
        exact (hmem.congr (hg.mono fun x hx ↦ by simp [hx])).const_mul ε) (by
        have hmem := (Lp.memLp (W1p.value v)).integrable_sq
        exact (hmem.congr (hv.mono fun x hx ↦ by simp [hx])).const_mul ε⁻¹)]
    have hneg : ∫ y : E, (φ (WithLp.toLp 2 (0, y))) ^ 2 =
        ∫ x in normalHalfSpace (E := E) 0, -fderiv ℝ (fun y ↦ (φ y) ^ 2) x e₁ := by
      rw [integral_neg, hibp, neg_neg]
    rw [hneg]
    refine setIntegral_mono_on hint1 hint2 (normalHalfSpace (E := E) 0).isOpen.measurableSet
      fun x _ ↦ ?_
    rw [hfderiv_sq x]
    have hcs : |⟪∇ φ x, e₁⟫_ℝ| ≤ ‖∇ φ x‖ := by
      simpa [he₁_norm] using abs_real_inner_le_norm (∇ φ x) e₁
    have hab : -(2 * φ x * ⟪∇ φ x, e₁⟫_ℝ) ≤ 2 * |φ x| * ‖∇ φ x‖ := by
      calc -(2 * φ x * ⟪∇ φ x, e₁⟫_ℝ) ≤ |2 * φ x * ⟪∇ φ x, e₁⟫_ℝ| := neg_le_abs _
        _ = 2 * |φ x| * |⟪∇ φ x, e₁⟫_ℝ| := by rw [abs_mul, abs_mul, abs_of_pos two_pos]
        _ ≤ 2 * |φ x| * ‖∇ φ x‖ := by gcongr
    have hsq : 0 ≤ (Real.sqrt ε * ‖∇ φ x‖ - (Real.sqrt ε)⁻¹ * |φ x|) ^ 2 := sq_nonneg _
    have hmul : Real.sqrt ε * (Real.sqrt ε)⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hε)
    have hsq_exp : (Real.sqrt ε * ‖∇ φ x‖ - (Real.sqrt ε)⁻¹ * |φ x|) ^ 2 =
        ε * ‖∇ φ x‖ ^ 2 - 2 * |φ x| * ‖∇ φ x‖ + ε⁻¹ * (φ x) ^ 2 := by
      ring_nf
      rw [Real.sq_sqrt hε.le, inv_pow, Real.sq_sqrt hε.le, sq_abs]
      have : Real.sqrt ε * (Real.sqrt ε)⁻¹ = 1 := hmul
      linear_combination -(2 * |φ x| * ‖∇ φ x‖) * this
    linarith
  simpa only [W1p.restrictL_extendByReflectionL, ← W1p.halfSpaceTrace_apply] using
    hmain (W1p.extendByReflectionL 0 u)

/-- Multiplicative half-space trace inequality on `halfSpaceD`. -/
theorem norm_halfSpaceTraceD_sq_le (u : W1p volume (halfSpaceD (E := E)) 2)
    {ε : ℝ} (hε : 0 < ε) :
    ‖halfSpaceTraceD u‖ ^ 2 ≤ ε * ‖W1p.gradient u‖ ^ 2 + ε⁻¹ * ‖W1p.value u‖ ^ 2 := by
  rw [halfSpaceTraceD_apply, ← norm_gradient_pullHalfSpaceD u, ← norm_value_pullHalfSpaceD u]
  exact norm_halfSpaceTrace_sq_le (pullHalfSpaceD u) hε

/-- Tangential translation commutes with `W1p.halfSpaceTrace` on `normalHalfSpace 0`. -/
theorem halfSpaceTrace_translate_tangential_ae (τ : E)
    (hmaps : MapsTo (· + WithLp.toLp 2 ((0 : ℝ), τ))
      (normalHalfSpace (E := E) 0) (normalHalfSpace (E := E) 0))
    (u : W1p volume (normalHalfSpace (E := E) 0) 2) :
    (W1p.halfSpaceTrace (E := E) (p := 2) ENNReal.ofNat_ne_top 0 (W1p.translate hmaps u) :
      E → ℝ) =ᵐ[volume]
      fun y ↦ W1p.halfSpaceTrace (E := E) (p := 2) ENNReal.ofNat_ne_top 0 u (y + τ) := by
  let v₀ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((0 : ℝ), τ)
  have htop : MapsTo (· + v₀) ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set _)
      ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set _) := mapsTo_univ _ _
  let W := W1p.extendByReflectionL 0 u
  have htr_ext : W1p.halfSpaceTrace (E := E) (p := 2) ENNReal.ofNat_ne_top 0
      (W1p.translate hmaps u) =
      W1p.hyperplaneTrace (E := E) (p := 2) ENNReal.ofNat_ne_top 0 (W1p.translate htop W) := by
    rw [W1p.halfSpaceTrace_apply]
    refine W1p.hyperplaneTrace_eq_of_value_ae_eq ENNReal.ofNat_ne_top 0 ?_
    have hmpH : MeasurePreserving (· + v₀)
        (volume.restrict (normalHalfSpace (E := E) 0))
        (volume.restrict (normalHalfSpace (E := E) 0)) := by
      have heq : (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) =
          (· + v₀) ⁻¹' normalHalfSpace (E := E) 0 := by
        ext x; simp [v₀, mem_normalHalfSpace]
      simpa only [← heq] using (measurePreserving_add_right volume v₀).restrict_preimage
        (normalHalfSpace (E := E) 0).isOpen.measurableSet
    have hWval : W1p.value W =ᵐ[volume.restrict (normalHalfSpace (E := E) 0)] W1p.value u := by
      have h := W1p.value_restrictL_ae (le_top (a := normalHalfSpace (E := E) 0)) W
      rw [W1p.restrictL_extendByReflectionL] at h
      exact h.symm
    have hWt := W1p.value_translate_ae htop W
    simp only [Opens.coe_top, Measure.restrict_univ] at hWt
    filter_upwards [ae_restrict_of_ae (W1p.value_extendByReflectionL_ae 0 (W1p.translate hmaps u)),
      W1p.value_translate_ae hmaps u,
      ae_restrict_of_ae hWt,
      hmpH.quasiMeasurePreserving.ae_eq_comp hWval,
      ae_restrict_mem (normalHalfSpace (E := E) 0).isOpen.measurableSet] with x h1 h2 h3 h4 hx
    simp only [Function.comp_apply] at h4
    have hρx : normalReflection E 0 x ∉ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) := by
      rw [SetLike.mem_coe, normalReflection_mem_normalHalfSpace_iff, not_lt]
      exact ((mem_normalHalfSpace 0 x).1 hx).le
    rw [h1, indicator_of_mem hx, indicator_of_notMem hρx, add_zero, h2, h3, h4]
  have htr_all : W1p.halfSpaceTrace (E := E) (p := 2) ENNReal.ofNat_ne_top 0
      (W1p.translate hmaps u) =
      volume.translateLp 2 τ
        (W1p.halfSpaceTrace (E := E) (p := 2) ENNReal.ofNat_ne_top 0 u) := by
    rw [htr_ext, W1p.hyperplaneTrace_translate ENNReal.ofNat_ne_top 0 τ W,
      ← W1p.halfSpaceTrace_apply]
  rw [htr_all]
  exact Measure.coeFn_translateLp τ _

/-- Tangential translation commutes with `halfSpaceTraceD` on `halfSpaceD`. -/
theorem halfSpaceTraceD_translate_tangential_ae (τ : E)
    (hmaps : MapsTo (· + eSplit (WithLp.toLp 2 ((0 : ℝ), τ)))
      (halfSpaceD (E := E)) (halfSpaceD (E := E)))
    (u : W1p volume (halfSpaceD (E := E)) 2) :
    (halfSpaceTraceD (W1p.translate hmaps u) : E → ℝ) =ᵐ[volume]
      fun y ↦ halfSpaceTraceD u (y + τ) := by
  have hmaps0 : MapsTo (· + WithLp.toLp 2 ((0 : ℝ), τ))
      (normalHalfSpace (E := E) 0) (normalHalfSpace (E := E) 0) := by
    intro x hx
    simp only [SetLike.mem_coe, mem_normalHalfSpace] at hx ⊢
    simpa using hx
  have hpull : pullHalfSpaceD (W1p.translate hmaps u) =
      W1p.translate hmaps0 (pullHalfSpaceD u) := by
    refine W1p.ext_value (Lp.ext ?_)
    have hmpE := measurePreserving_eSplit_halfSpaceD (E := E)
    have hmpT : MeasurePreserving (· + WithLp.toLp 2 ((0 : ℝ), τ))
        (volume.restrict (normalHalfSpace (E := E) 0))
        (volume.restrict (normalHalfSpace (E := E) 0)) := by
      have heq : (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) =
          (· + WithLp.toLp 2 ((0 : ℝ), τ)) ⁻¹' normalHalfSpace (E := E) 0 := by
        ext x; simp [mem_normalHalfSpace]
      simpa only [← heq] using
        (measurePreserving_add_right volume (WithLp.toLp 2 ((0 : ℝ), τ))).restrict_preimage
          (normalHalfSpace (E := E) 0).isOpen.measurableSet
    filter_upwards [value_pullHalfSpaceD_ae (W1p.translate hmaps u),
      hmpE.quasiMeasurePreserving.ae_eq_comp (W1p.value_translate_ae hmaps u),
      W1p.value_translate_ae hmaps0 (pullHalfSpaceD u),
      hmpT.quasiMeasurePreserving.ae_eq_comp (value_pullHalfSpaceD_ae u)] with x h1 h2 h3 h4
    simp only [Function.comp_apply] at h2 h4
    rw [h1, h3, h4, h2, map_add]
  have htr : halfSpaceTraceD (W1p.translate hmaps u) =
      W1p.halfSpaceTrace (E := E) (p := 2) ENNReal.ofNat_ne_top 0
        (W1p.translate hmaps0 (pullHalfSpaceD u)) := by
    rw [halfSpaceTraceD_apply, hpull]
  rw [htr]
  exact (halfSpaceTrace_translate_tangential_ae τ hmaps0 (pullHalfSpaceD u)).trans
    (.of_forall fun y ↦ by rw [halfSpaceTraceD_apply])

/-- Tangential difference quotients commute with `halfSpaceTraceD`. -/
theorem halfSpaceTraceD_differenceQuotient_tangential_ae (τ : E) (t : ℝ)
    (hmaps : MapsTo (· + t • eSplit (WithLp.toLp 2 ((0 : ℝ), τ)))
      (halfSpaceD (E := E)) (halfSpaceD (E := E)))
    (u : W1p volume (halfSpaceD (E := E)) 2) :
    (halfSpaceTraceD (W1p.differenceQuotient le_rfl
        (eSplit (WithLp.toLp 2 ((0 : ℝ), τ))) t hmaps u) : E → ℝ) =ᵐ[volume]
      fun y ↦ t⁻¹ * (halfSpaceTraceD u (y + t • τ) - halfSpaceTraceD u y) := by
  have htr : t • eSplit (WithLp.toLp 2 ((0 : ℝ), τ)) =
      eSplit (WithLp.toLp 2 ((0 : ℝ), t • τ)) := by
    rw [← map_smul]; congr 1; apply WithLp.ofLp_injective; apply Prod.ext <;> simp
  have hmaps' : MapsTo (· + eSplit (WithLp.toLp 2 ((0 : ℝ), t • τ)))
      (halfSpaceD (E := E)) (halfSpaceD (E := E)) := by
    simpa only [← htr] using hmaps
  have hteq : W1p.translate hmaps u = W1p.translate hmaps' u := by
    refine W1p.ext_value (Lp.ext ?_)
    filter_upwards [W1p.value_translate_ae hmaps u, W1p.value_translate_ae hmaps' u] with x h1 h2
    rw [h1, h2, htr]
  have htr_dq : halfSpaceTraceD (W1p.differenceQuotient le_rfl
        (eSplit (WithLp.toLp 2 ((0 : ℝ), τ))) t hmaps u) =
      t⁻¹ • (halfSpaceTraceD (W1p.translate hmaps' u) - halfSpaceTraceD u) := by
    rw [W1p.differenceQuotient_def, W1p.restrictL_self, hteq, halfSpaceTraceD_smul,
      halfSpaceTraceD_sub]
  rw [htr_dq]
  filter_upwards [Lp.coeFn_smul t⁻¹ (halfSpaceTraceD (W1p.translate hmaps' u) - halfSpaceTraceD u),
    Lp.coeFn_sub (halfSpaceTraceD (W1p.translate hmaps' u)) (halfSpaceTraceD u),
    halfSpaceTraceD_translate_tangential_ae (t • τ) hmaps' u] with y h1 h2 h3
  rw [h1, Pi.smul_apply, h2, Pi.sub_apply, h3, smul_eq_mul]

/-- Bound on `‖W1p.gradient (W1p.extendByReflectionL 0 u)‖ ≤ 2 * ‖W1p.gradient u‖`. -/
theorem norm_gradient_extendByReflectionL_le (u : W1p volume (normalHalfSpace (E := E) 0) 2) :
    ‖W1p.gradient (W1p.extendByReflectionL 0 u)‖ ≤ 2 * ‖W1p.gradient u‖ := by
  have hH : MeasurableSet (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) :=
    (normalHalfSpace (E := E) 0).isOpen.measurableSet
  set g : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) :=
    (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))).indicator (W1p.gradient u)
  have hg_meas : AEStronglyMeasurable g volume :=
    (aestronglyMeasurable_indicator_iff hH).2 (Lp.aestronglyMeasurable (W1p.gradient u))
  have hg_norm : eLpNorm g 2 volume = eLpNorm (W1p.gradient u) 2
      (volume.restrict (normalHalfSpace (E := E) 0)) :=
    eLpNorm_indicator_eq_eLpNorm_restrict hH.nullMeasurableSet
  have hρ : MeasurePreserving (normalReflection E 0) volume volume :=
    measurePreserving_normalReflection (E := E) 0
  have hρg_meas : AEStronglyMeasurable (fun x ↦ g (normalReflection E 0 x)) volume :=
    hg_meas.comp_measurePreserving hρ
  have hρg_norm : eLpNorm (fun x ↦ normalLinearReflection E (g (normalReflection E 0 x))) 2 volume =
      eLpNorm g 2 volume := by
    have h1 : eLpNorm (fun x ↦ normalLinearReflection E (g (normalReflection E 0 x))) 2 volume =
        eLpNorm (fun x ↦ g (normalReflection E 0 x)) 2 volume :=
      eLpNorm_congr_norm_ae
        ((normalLinearReflection E).continuous.comp_aestronglyMeasurable hρg_meas)
        hρg_meas (.of_forall fun x ↦ (normalLinearReflection E).norm_map _)
    rw [h1]
    exact eLpNorm_comp_measurePreserving hg_meas hρ
  have hle : eLpNorm (W1p.gradient (W1p.extendByReflectionL 0 u)) 2 volume ≤
      2 * eLpNorm (W1p.gradient u) 2 (volume.restrict (normalHalfSpace (E := E) 0)) := by
    have hae := W1p.gradient_extendByReflectionL_ae 0 u
    rw [eLpNorm_congr_ae hae]
    calc eLpNorm (fun x ↦ g x + normalLinearReflection E (g (normalReflection E 0 x))) 2 volume
        ≤ eLpNorm g 2 volume +
          eLpNorm (fun x ↦ normalLinearReflection E (g (normalReflection E 0 x))) 2 volume :=
          eLpNorm_add_le (by norm_num)
      _ = 2 * eLpNorm (W1p.gradient u) 2 (volume.restrict (normalHalfSpace (E := E) 0)) := by
          rw [hρg_norm, hg_norm, two_mul]
  rw [Lp.norm_def, Lp.norm_def]
  simp only [Opens.coe_top, Measure.restrict_univ]
  have hfin : 2 * eLpNorm (W1p.gradient u) 2 (volume.restrict (normalHalfSpace (E := E) 0)) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (Lp.eLpNorm_ne_top _)
  have := ENNReal.toReal_mono hfin hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at this

/-- Uniform $L^2$ difference-quotient bound on `halfSpaceD` in tangential directions, proved
without zero boundary values by extending via reflection across the boundary hyperplane. -/
theorem norm_value_differenceQuotient_halfSpaceD_le
    {w : EuclideanSpace ℝ (Fin (finrank ℝ E + 1))} (hw : w 0 = 0) (t : ℝ)
    (hmaps : MapsTo (· + t • w) (halfSpaceD (E := E)) (halfSpaceD (E := E)))
    (u : W1p volume (halfSpaceD (E := E)) 2) :
    ‖W1p.value (W1p.differenceQuotient le_rfl w t hmaps u)‖ ≤
      2 * ‖w‖ * ‖W1p.gradient u‖ := by
  let v : WithLp 2 (ℝ × E) := eSplit.symm w
  have hv_fst : v.fst = 0 := by simp [v, hw]
  have hv_norm : ‖v‖ = ‖w‖ := eSplit.symm.norm_map w
  have hmaps0 : MapsTo (· + t • v) (normalHalfSpace (E := E) 0) (normalHalfSpace (E := E) 0) := by
    intro x hx
    simp only [SetLike.mem_coe, mem_normalHalfSpace] at hx ⊢
    simpa [hv_fst] using hx
  let u₀ := pullHalfSpaceD u
  let U : W1p volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2 := W1p.extendByReflectionL 0 u₀
  have htop : MapsTo (· + t • v) (⊤ : Opens (WithLp 2 (ℝ × E))) ⊤ := mapsTo_univ _ _
  have hpull_dq : pullHalfSpaceD (W1p.differenceQuotient le_rfl w t hmaps u) =
      W1p.restrictL (le_top (a := normalHalfSpace (E := E) 0))
        (W1p.differenceQuotient le_rfl v t htop U) := by
    refine W1p.ext_value (Lp.ext ?_)
    have hmpE := measurePreserving_eSplit_halfSpaceD (E := E)
    have hmpT : MeasurePreserving (· + t • v)
        (volume.restrict (normalHalfSpace (E := E) 0))
        (volume.restrict (normalHalfSpace (E := E) 0)) := by
      have heq : (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) =
          (· + t • v) ⁻¹' normalHalfSpace (E := E) 0 := by
        ext x; simp [mem_normalHalfSpace, hv_fst]
      simpa only [← heq] using (measurePreserving_add_right volume (t • v)).restrict_preimage
        (normalHalfSpace (E := E) 0).isOpen.measurableSet
    have hUval : W1p.value U =ᵐ[volume.restrict (normalHalfSpace (E := E) 0)] W1p.value u₀ := by
      have h := W1p.value_restrictL_ae (le_top (a := normalHalfSpace (E := E) 0)) U
      rw [W1p.restrictL_extendByReflectionL] at h
      exact h.symm
    have hdq_top := W1p.value_differenceQuotient_ae le_rfl v t htop U
    simp only [Opens.coe_top, Measure.restrict_univ] at hdq_top
    filter_upwards [value_pullHalfSpaceD_ae (W1p.differenceQuotient le_rfl w t hmaps u),
      hmpE.quasiMeasurePreserving.ae_eq_comp (W1p.value_differenceQuotient_ae le_rfl w t hmaps u),
      W1p.value_restrictL_ae (le_top (a := normalHalfSpace (E := E) 0))
        (W1p.differenceQuotient le_rfl v t htop U),
      ae_restrict_of_ae hdq_top,
      hUval, hmpT.quasiMeasurePreserving.ae_eq_comp hUval,
      value_pullHalfSpaceD_ae u,
      hmpT.quasiMeasurePreserving.ae_eq_comp (value_pullHalfSpaceD_ae u)]
      with x h1 h2 h3 h4 h5 h6 h7 h8
    simp only [Function.comp_apply] at h2 h6 h8
    rw [h1, h3, h4, h5, h6, h2, h7, h8]
    have hx : eSplit (x + t • v) = eSplit x + t • w := by
      rw [map_add, map_smul, eSplit.apply_symm_apply]
    rw [hx]
  calc ‖W1p.value (W1p.differenceQuotient le_rfl w t hmaps u)‖
      = ‖W1p.value (pullHalfSpaceD (W1p.differenceQuotient le_rfl w t hmaps u))‖ :=
        (norm_value_pullHalfSpaceD _).symm
    _ = ‖W1p.value (W1p.restrictL (le_top (a := normalHalfSpace (E := E) 0))
          (W1p.differenceQuotient le_rfl v t htop U))‖ := by rw [hpull_dq]
    _ ≤ ‖W1p.value (W1p.differenceQuotient le_rfl v t htop U)‖ := by
        rw [Lp.norm_def, Lp.norm_def]
        refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
        rw [eLpNorm_congr_ae (W1p.value_restrictL_ae le_top _)]
        exact eLpNorm_mono_measure _ (Measure.restrict_mono (subset_univ _) le_rfl)
    _ ≤ ‖v‖ * ‖W1p.gradient U‖ :=
        W1p.norm_value_differenceQuotient_le ENNReal.ofNat_ne_top v t U
    _ ≤ ‖w‖ * (2 * ‖W1p.gradient u₀‖) := by
        rw [hv_norm]
        exact mul_le_mul_of_nonneg_left (norm_gradient_extendByReflectionL_le u₀) (norm_nonneg w)
    _ = 2 * ‖w‖ * ‖W1p.gradient u‖ := by
        rw [norm_gradient_pullHalfSpaceD u]; ring

/-- Tangential integration by parts on the boundary hyperplane for the trace of a `W^{2,2}`
function on `normalHalfSpace 0`. -/
theorem setIntegral_halfSpaceTrace_mul_fderiv
    (u d : W1p volume (normalHalfSpace (E := E) 0) 2) (τ : E)
    (hd : HasWeakLineDerivOn volume (normalHalfSpace (E := E) 0)
      (W1p.value u) (W1p.value d) (WithLp.toLp 2 ((0 : ℝ), τ)))
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 d y * φ y =
      -∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 u y * fderiv ℝ φ y τ := by
  let H := normalHalfSpace (E := E) 0
  let e₁ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((1 : ℝ), (0 : E))
  let v₀ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((0 : ℝ), τ)
  obtain ⟨η, hη_cd, -, hη1, hηc, -⟩ :=
    (isCompact_singleton (x := (0 : ℝ))).exists_contDiff_cutoff isOpen_univ (subset_univ _)
  have hη0 : η 0 = 1 := mem_of_mem_nhds (mem_interior_iff_mem_nhds.1 (hη1 rfl))
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball (0 : ℝ)).1 hηc.isCompact.isBounded
  have hR_pos : 0 < R := by
    have h0 : (0 : ℝ) ∈ tsupport η :=
      subset_tsupport η (by rw [Function.mem_support, hη0]; exact one_ne_zero)
    have := hR h0
    simpa [Metric.mem_ball] using this
  let φ' : E → ℝ := fun y ↦ fderiv ℝ φ y τ
  have hφ'_cd : ContDiff ℝ ∞ φ' := (hφ.fderiv_right le_rfl).clm_apply contDiff_const
  have hφ'_cpt : HasCompactSupport φ' := hφc.fderiv_apply (𝕜 := ℝ) τ
  have hfst : ContDiff ℝ ∞ (fun x : WithLp 2 (ℝ × E) ↦ x.fst) :=
    ((ContinuousLinearMap.fst ℝ ℝ E).comp
      (WithLp.linearEquiv 2 ℝ (ℝ × E)).toContinuousLinearEquiv.toContinuousLinearMap).contDiff
  have hsnd : ContDiff ℝ ∞ (fun x : WithLp 2 (ℝ × E) ↦ x.snd) :=
    ((ContinuousLinearMap.snd ℝ ℝ E).comp
      (WithLp.linearEquiv 2 ℝ (ℝ × E)).toContinuousLinearEquiv.toContinuousLinearMap).contDiff
  have hη'_cd : ContDiff ℝ ∞ (deriv η) :=
    (hη_cd.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := (1 : ℝ)))
  let χ : WithLp 2 (ℝ × E) → ℝ := fun x ↦ η x.fst * φ x.snd
  let χ_t : WithLp 2 (ℝ × E) → ℝ := fun x ↦ deriv η x.fst * φ x.snd
  let χ_τ : WithLp 2 (ℝ × E) → ℝ := fun x ↦ η x.fst * φ' x.snd
  have hχ_cd : ContDiff ℝ ∞ χ := (hη_cd.comp hfst).mul (hφ.comp hsnd)
  have hχ_t_cd : ContDiff ℝ ∞ χ_t := (hη'_cd.comp hfst).mul (hφ.comp hsnd)
  have hχ_τ_cd : ContDiff ℝ ∞ χ_τ := (hη_cd.comp hfst).mul (hφ'_cd.comp hsnd)
  have hprod_cpt : ∀ {α : ℝ → ℝ} {β : E → ℝ}, HasCompactSupport α → HasCompactSupport β →
      HasCompactSupport (fun x : WithLp 2 (ℝ × E) ↦ α x.fst * β x.snd) := by
    intro α β hα hβ
    have hK : IsCompact ((WithLp.homeomorphProd 2 ℝ E).symm '' (tsupport α ×ˢ tsupport β)) :=
      (hα.isCompact.prod hβ.isCompact).image (WithLp.homeomorphProd 2 ℝ E).symm.continuous
    refine HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    refine ⟨(x.fst, x.snd), ⟨subset_tsupport α (left_ne_zero_of_mul hx),
      subset_tsupport β (right_ne_zero_of_mul hx)⟩, ?_⟩
    apply WithLp.ofLp_injective
    rfl
  have hχ_cpt : HasCompactSupport χ := hprod_cpt hηc hφc
  have hχ_t_cpt : HasCompactSupport χ_t := hprod_cpt (hηc.deriv) hφc
  have hχ_τ_cpt : HasCompactSupport χ_τ := hprod_cpt hηc hφ'_cpt
  have hfderiv_prod : ∀ {α : ℝ → ℝ} {β : E → ℝ} (_ : Differentiable ℝ α) (_ : Differentiable ℝ β)
      (x v : WithLp 2 (ℝ × E)),
      fderiv ℝ (fun z : WithLp 2 (ℝ × E) ↦ α z.fst * β z.snd) x v =
        deriv α x.fst * v.fst * β x.snd + α x.fst * fderiv ℝ β x.snd v.snd := by
    intro α β hα hβ x v
    let p₁ : WithLp 2 (ℝ × E) →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ E).comp
        (WithLp.linearEquiv 2 ℝ (ℝ × E)).toContinuousLinearEquiv.toContinuousLinearMap
    let p₂ : WithLp 2 (ℝ × E) →L[ℝ] E :=
      (ContinuousLinearMap.snd ℝ ℝ E).comp
        (WithLp.linearEquiv 2 ℝ (ℝ × E)).toContinuousLinearEquiv.toContinuousLinearMap
    have h1 : HasFDerivAt (fun z ↦ α (p₁ z)) ((fderiv ℝ α x.fst).comp p₁) x :=
      (hα x.fst).hasFDerivAt.comp x p₁.hasFDerivAt
    have h2 : HasFDerivAt (fun z ↦ β (p₂ z)) ((fderiv ℝ β x.snd).comp p₂) x :=
      (hβ x.snd).hasFDerivAt.comp x p₂.hasFDerivAt
    have hmul := h1.mul h2
    change fderiv ℝ ((fun z ↦ α (p₁ z)) * fun z ↦ β (p₂ z)) x v = _
    rw [hmul.fderiv]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      (hα x.fst).hasDerivAt.hasFDerivAt.fderiv]
    change α x.fst * fderiv ℝ β x.snd v.snd + β x.snd * (v.fst * deriv α x.fst) = _
    ring
  -- Step 1: Normal IBP on `d` with `χ`, and on `u` with `χ_τ`.
  have hibp_d := W1p.setIntegral_fderiv_mul_value_add_mul_inner_gradient ENNReal.ofNat_ne_top 0 d
    (hχ_cd.of_le (by simp)) hχ_cpt e₁
  have hibp_u := W1p.setIntegral_fderiv_mul_value_add_mul_inner_gradient ENNReal.ofNat_ne_top 0 u
    (hχ_τ_cd.of_le (by simp)) hχ_τ_cpt e₁
  have htr_d : ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 d y * φ y =
      -(∫ x in H, (χ_t x * W1p.value d x + χ x * ⟪e₁, W1p.gradient d x⟫_ℝ)) := by
    have h1 : ∀ x, fderiv ℝ χ x e₁ = χ_t x := fun x ↦ by
      rw [hfderiv_prod (hη_cd.differentiable (by simp)) (hφ.differentiable (by simp))]
      simp [e₁, χ_t]
    have h2 : ∀ y : E, χ (WithLp.toLp 2 ((0 : ℝ), y)) = φ y := fun y ↦ by simp [χ, hη0]
    simp_rw [h1, h2] at hibp_d
    have he₁ : e₁.fst = 1 := rfl
    rw [he₁, one_mul] at hibp_d
    linarith
  have htr_u : -∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 u y * φ' y =
      ∫ x in H, (deriv η x.fst * φ' x.snd * W1p.value u x +
        χ_τ x * ⟪e₁, W1p.gradient u x⟫_ℝ) := by
    have h1 : ∀ x, fderiv ℝ χ_τ x e₁ = deriv η x.fst * φ' x.snd := fun x ↦ by
      rw [hfderiv_prod (hη_cd.differentiable (by simp)) (hφ'_cd.differentiable (by simp))]
      simp [e₁]
    have h2 : ∀ y : E, χ_τ (WithLp.toLp 2 ((0 : ℝ), y)) = φ' y := fun y ↦ by simp [χ_τ, hη0]
    simp_rw [h1, h2] at hibp_u
    have he₁ : e₁.fst = 1 := rfl
    rw [he₁, one_mul] at hibp_u
    linarith
  -- Step 2: Tangential IBP on `u` with `χ_t` and direction `v₀ = (0, τ)` (zero boundary term!).
  have hstep2 :
      ∫ x in H, (deriv η x.fst * φ' x.snd * W1p.value u x + χ_t x * W1p.value d x) = 0 := by
    have hibp_t := W1p.setIntegral_fderiv_mul_value_add_mul_inner_gradient ENNReal.ofNat_ne_top 0 u
      (hχ_t_cd.of_le (by simp)) hχ_t_cpt v₀
    have hv₀ : v₀.fst = 0 := rfl
    rw [hv₀, zero_mul, neg_zero] at hibp_t
    have h1 : ∀ x, fderiv ℝ χ_t x v₀ = deriv η x.fst * φ' x.snd := fun x ↦ by
      rw [hfderiv_prod (hη'_cd.differentiable (by simp)) (hφ.differentiable (by simp))]
      simp [v₀, φ']
    have hae_d : W1p.value d =ᵐ[volume.restrict H] fun x ↦ ⟪v₀, W1p.gradient u x⟫_ℝ := by
      have h2 := ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn v₀).ae_eq hd
      exact h2.symm.mono fun x hx ↦ by
        simpa only [innerSL_apply_apply, real_inner_comm] using hx
    refine Eq.trans ?_ hibp_t
    refine integral_congr_ae ?_
    filter_upwards [hae_d] with x hx
    rw [h1 x, hx]
  -- Step 3: `∫_H (χ_τ * ⟪e₁, ∇u⟫ + χ * ⟪e₁, ∇d⟫) = 0` via interior cutoffs `ζ_n` + DCT!
  have hcomm : HasWeakLineDerivOn volume H
      (fun x ↦ ⟪W1p.gradient u x, e₁⟫_ℝ) (fun x ↦ ⟪W1p.gradient d x, e₁⟫_ℝ) v₀ := by
    have hdu := (W1p.hasWeakFDerivOn u).hasWeakLineDerivOn e₁
    have hdd := (W1p.hasWeakFDerivOn d).hasWeakLineDerivOn e₁
    simpa only [innerSL_apply_apply] using hd.comm hdd hdu
  have hstep3 :
      ∫ x in H, (χ_τ x * ⟪e₁, W1p.gradient u x⟫_ℝ + χ x * ⟪e₁, W1p.gradient d x⟫_ℝ) = 0 := by
    let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
    have hδ_pos : ∀ n, 0 < δ n := fun n ↦ by positivity
    choose ζ hζ_cd hζ01 hζ1 hζc hζs using fun n : ℕ ↦
      (isCompact_Icc (a := δ n) (b := R + 1)).exists_contDiff_cutoff
        (isOpen_Ioo (a := δ n / 2) (b := R + 2))
        (fun t ht ↦ ⟨by linarith [ht.1, hδ_pos n], by linarith [ht.2]⟩)
    have hseq : ∀ n : ℕ,
        ∫ x in H, ζ n x.fst * (χ_τ x * ⟪e₁, W1p.gradient u x⟫_ℝ +
          χ x * ⟪e₁, W1p.gradient d x⟫_ℝ) = 0 := by
      intro n
      let ψ_n : WithLp 2 (ℝ × E) → ℝ := fun x ↦ (ζ n x.fst * η x.fst) * φ x.snd
      have hψ_cd : ContDiff ℝ ∞ ψ_n :=
        (((hζ_cd n).comp hfst).mul (hη_cd.comp hfst)).mul (hφ.comp hsnd)
      have hψ_cpt : HasCompactSupport ψ_n :=
        hprod_cpt ((hζc n).mul_right) hφc
      have hψ_sub : tsupport ψ_n ⊆ (H : Set (WithLp 2 (ℝ × E))) := by
        intro x hx
        have hxζ : x.fst ∈ tsupport (ζ n) := by
          by_contra hnot
          have hev : ∀ᶠ z in 𝓝 x, ψ_n z = 0 := by
            have h1 : ∀ᶠ t in 𝓝 x.fst, ζ n t = 0 := notMem_tsupport_iff_eventuallyEq.1 hnot
            exact (hfst.continuous.continuousAt.eventually h1).mono fun z hz ↦ by
              simp [ψ_n, hz]
          exact (notMem_tsupport_iff_eventuallyEq.2 hev) hx
        have hmem := hζs n hxζ
        rw [SetLike.mem_coe, mem_normalHalfSpace]
        linarith [hmem.1, hδ_pos n]
      let Φ_n : 𝓓(H, ℝ) :=
        { toFun := ψ_n
          contDiff' := hψ_cd
          hasCompactSupport' := hψ_cpt
          tsupport_subset' := hψ_sub }
      have hweak := hcomm.integral_lineDeriv_smul_eq_neg_integral_smul Φ_n
      have hld : ∀ x,
          lineDeriv ℝ (Φ_n : WithLp 2 (ℝ × E) → ℝ) x v₀ = ζ n x.fst * χ_τ x := fun x ↦ by
        change lineDeriv ℝ ψ_n x v₀ = _
        rw [(hψ_cd.differentiable (by simp) x).lineDeriv_eq_fderiv]
        have h1 := hfderiv_prod (((hζ_cd n).mul hη_cd).differentiable (by simp))
          (hφ.differentiable (by simp)) x v₀
        simpa [ψ_n, v₀, χ_τ, φ', mul_assoc] using h1
      have hint_L : Integrable (fun x ↦ (ζ n x.fst * χ_τ x) * ⟪e₁, W1p.gradient u x⟫_ℝ)
          (volume.restrict H) := by
        have hc : Continuous fun x ↦ ζ n x.fst * χ_τ x :=
          ((hζ_cd n).continuous.comp hfst.continuous).mul hχ_τ_cd.continuous
        have hmem : MemLp (fun x ↦ ζ n x.fst * χ_τ x) 2 (volume.restrict H) :=
          (hc.memLp_of_hasCompactSupport (hχ_τ_cpt.mul_left)).restrict _
        exact hmem.integrable_mul ((Lp.memLp (W1p.gradient u)).const_inner e₁)
      have hint_R : Integrable (fun x ↦ (ζ n x.fst * χ x) * ⟪e₁, W1p.gradient d x⟫_ℝ)
          (volume.restrict H) := by
        have hc : Continuous fun x ↦ ζ n x.fst * χ x :=
          ((hζ_cd n).continuous.comp hfst.continuous).mul hχ_cd.continuous
        have hmem : MemLp (fun x ↦ ζ n x.fst * χ x) 2 (volume.restrict H) :=
          (hc.memLp_of_hasCompactSupport (hχ_cpt.mul_left)).restrict _
        exact hmem.integrable_mul ((Lp.memLp (W1p.gradient d)).const_inner e₁)
      have hvan_L : ∀ x ∉ (H : Set (WithLp 2 (ℝ × E))),
          lineDeriv ℝ (Φ_n : WithLp 2 (ℝ × E) → ℝ) x v₀ • ⟪W1p.gradient u x, e₁⟫_ℝ = 0 := by
        intro x hx
        have h0 : lineDeriv ℝ (Φ_n : WithLp 2 (ℝ × E) → ℝ) x v₀ = 0 := by
          have : Φ_n =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hx (hψ_sub h)
          rw [this.lineDeriv_eq]
          simp
        rw [h0, zero_smul]
      have hvan_R : ∀ x ∉ (H : Set (WithLp 2 (ℝ × E))),
          (Φ_n : WithLp 2 (ℝ × E) → ℝ) x • ⟪W1p.gradient d x, e₁⟫_ℝ = 0 := by
        intro x hx
        have h0 : (Φ_n : WithLp 2 (ℝ × E) → ℝ) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦ hx (hψ_sub h)
        rw [h0, zero_smul]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hvan_L,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero hvan_R] at hweak
      have hsum : ∫ x in H, ζ n x.fst * (χ_τ x * ⟪e₁, W1p.gradient u x⟫_ℝ +
            χ x * ⟪e₁, W1p.gradient d x⟫_ℝ) =
          (∫ x in H, (ζ n x.fst * χ_τ x) * ⟪e₁, W1p.gradient u x⟫_ℝ) +
          (∫ x in H, (ζ n x.fst * χ x) * ⟪e₁, W1p.gradient d x⟫_ℝ) := by
        rw [← integral_add hint_L hint_R]
        refine integral_congr_ae (.of_forall fun x ↦ by ring)
      rw [hsum]
      have hL : ∫ x in H, (ζ n x.fst * χ_τ x) * ⟪e₁, W1p.gradient u x⟫_ℝ =
          ∫ x in H, lineDeriv ℝ (Φ_n : WithLp 2 (ℝ × E) → ℝ) x v₀ •
            ⟪W1p.gradient u x, e₁⟫_ℝ :=
        integral_congr_ae (.of_forall fun x ↦ by
          dsimp only
          rw [hld x, smul_eq_mul, real_inner_comm])
      have hR : ∫ x in H, (ζ n x.fst * χ x) * ⟪e₁, W1p.gradient d x⟫_ℝ =
          ∫ x in H, (Φ_n : WithLp 2 (ℝ × E) → ℝ) x • ⟪W1p.gradient d x, e₁⟫_ℝ :=
        integral_congr_ae (.of_forall fun x ↦ by
          change ζ n x.fst * (η x.fst * φ x.snd) * ⟪e₁, W1p.gradient d x⟫_ℝ =
            (ζ n x.fst * η x.fst * φ x.snd) • ⟪W1p.gradient d x, e₁⟫_ℝ
          rw [smul_eq_mul, real_inner_comm]; ring)
      rw [hL, hR, hweak, neg_add_cancel]
    have hdom_int : Integrable
        (fun x ↦ |χ_τ x * ⟪e₁, W1p.gradient u x⟫_ℝ + χ x * ⟪e₁, W1p.gradient d x⟫_ℝ|)
        (volume.restrict H) := by
      have h1 : Integrable (fun x ↦ χ_τ x * ⟪e₁, W1p.gradient u x⟫_ℝ) (volume.restrict H) :=
        ((hχ_τ_cd.continuous.memLp_of_hasCompactSupport (p := 2) hχ_τ_cpt).restrict
          _).integrable_mul ((Lp.memLp (W1p.gradient u)).const_inner e₁)
      have h2 : Integrable (fun x ↦ χ x * ⟪e₁, W1p.gradient d x⟫_ℝ) (volume.restrict H) :=
        ((hχ_cd.continuous.memLp_of_hasCompactSupport (p := 2) hχ_cpt).restrict
          _).integrable_mul ((Lp.memLp (W1p.gradient d)).const_inner e₁)
      exact (h1.add h2).abs
    have htend : Tendsto (fun n : ℕ ↦
        ∫ x in H, ζ n x.fst * (χ_τ x * ⟪e₁, W1p.gradient u x⟫_ℝ +
          χ x * ⟪e₁, W1p.gradient d x⟫_ℝ)) atTop
        (𝓝 (∫ x in H, (χ_τ x * ⟪e₁, W1p.gradient u x⟫_ℝ +
          χ x * ⟪e₁, W1p.gradient d x⟫_ℝ))) := by
      refine tendsto_integral_of_dominated_convergence
        (fun x ↦ |χ_τ x * ⟪e₁, W1p.gradient u x⟫_ℝ + χ x * ⟪e₁, W1p.gradient d x⟫_ℝ|)
        (fun n ↦ ?_) hdom_int (fun n ↦ ?_) ?_
      · exact (((hζ_cd n).continuous.comp hfst.continuous).aestronglyMeasurable).mul
          ((hχ_τ_cd.continuous.aestronglyMeasurable.mul
            ((Lp.aestronglyMeasurable (W1p.gradient u)).const_inner)).add
          (hχ_cd.continuous.aestronglyMeasurable.mul
            ((Lp.aestronglyMeasurable (W1p.gradient d)).const_inner)))
      · refine .of_forall fun x ↦ ?_
        have h01 := hζ01 n (mem_range_self x.fst)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h01.1]
        exact mul_le_of_le_one_left (abs_nonneg _) h01.2
      · filter_upwards [ae_restrict_mem H.isOpen.measurableSet] with x hx
        have hxt : 0 < x.fst := (mem_normalHalfSpace 0 x).1 hx
        by_cases hxR : x.fst ≤ R + 1
        · obtain ⟨N, hN⟩ := exists_nat_one_div_lt hxt
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
          have hδ_le : δ n ≤ x.fst := by
            have h1 : (N : ℝ) + 1 ≤ (n : ℝ) + 2 := by
              exact_mod_cast (show N + 1 ≤ n + 2 by omega)
            calc δ n = 1 / ((n : ℝ) + 2) := rfl
              _ ≤ 1 / ((N : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) h1
              _ ≤ x.fst := hN.le
          have hζ_one : ζ n x.fst = 1 :=
            mem_of_mem_nhds (mem_interior_iff_mem_nhds.1 (hζ1 n ⟨hδ_le, hxR⟩))
          rw [hζ_one, one_mul]
        · have hη_zero : η x.fst = 0 := by
            refine image_eq_zero_of_notMem_tsupport fun hm ↦ ?_
            have := hR hm
            rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hxt] at this
            linarith
          simp [χ, χ_τ, hη_zero]
    simp_rw [hseq] at htend
    exact (tendsto_const_nhds_iff.mp htend).symm
  -- Combine Steps 1, 2, and 3!
  have hint_u1 : Integrable (fun x ↦ deriv η x.fst * φ' x.snd * W1p.value u x)
      (volume.restrict H) :=
    ((((hη'_cd.continuous.comp hfst.continuous).mul
      (hφ'_cd.continuous.comp hsnd.continuous)).memLp_of_hasCompactSupport (p := 2)
        (hprod_cpt hηc.deriv hφ'_cpt)).restrict _).integrable_mul (Lp.memLp (W1p.value u))
  have hint_d1 : Integrable (fun x ↦ χ_t x * W1p.value d x) (volume.restrict H) :=
    ((hχ_t_cd.continuous.memLp_of_hasCompactSupport (p := 2) hχ_t_cpt).restrict
      _).integrable_mul (Lp.memLp (W1p.value d))
  have hint_u2 : Integrable (fun x ↦ χ_τ x * ⟪e₁, W1p.gradient u x⟫_ℝ) (volume.restrict H) :=
    ((hχ_τ_cd.continuous.memLp_of_hasCompactSupport (p := 2) hχ_τ_cpt).restrict
      _).integrable_mul ((Lp.memLp (W1p.gradient u)).const_inner e₁)
  have hint_d2 : Integrable (fun x ↦ χ x * ⟪e₁, W1p.gradient d x⟫_ℝ) (volume.restrict H) :=
    ((hχ_cd.continuous.memLp_of_hasCompactSupport (p := 2) hχ_cpt).restrict
      _).integrable_mul ((Lp.memLp (W1p.gradient d)).const_inner e₁)
  rw [integral_add hint_d1 hint_d2] at htr_d
  rw [integral_add hint_u1 hint_u2] at htr_u
  rw [integral_add hint_u1 hint_d1] at hstep2
  rw [integral_add hint_u2 hint_d2] at hstep3
  change ∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 d y * φ y =
    -∫ y : E, W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 u y * φ' y
  linarith

/-- If `u, d ∈ W^{1,2}(H)` with `d = ∂_{(0, τ)} u` and `Tr u = 0`, then `Tr d = 0`. -/
theorem halfSpaceTrace_tangential_deriv_eq_zero
    (u d : W1p volume (normalHalfSpace (E := E) 0) 2) (τ : E)
    (hd : HasWeakLineDerivOn volume (normalHalfSpace (E := E) 0)
      (W1p.value u) (W1p.value d) (WithLp.toLp 2 ((0 : ℝ), τ)))
    (hu0 : W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 u = 0) :
    W1p.halfSpaceTrace ENNReal.ofNat_ne_top 0 d = 0 := by
  have hzero : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ y : E, φ y • W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0 d y = 0 := by
    intro φ hφ hφc
    have h := setIntegral_halfSpaceTrace_mul_fderiv u d τ hd hφ hφc
    rw [hu0] at h
    have h0 : ∫ y : E, (0 : Lp ℝ 2 (volume : Measure E)) y * fderiv ℝ φ y τ = 0 := by
      refine (integral_congr_ae ?_).trans (integral_zero _ _)
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure E)] with y hy
      rw [hy, Pi.zero_apply, zero_mul]
    rw [h0, neg_zero] at h
    refine (integral_congr_ae (.of_forall fun y ↦ ?_)).trans h
    rw [smul_eq_mul, mul_comm]
  have hloc : LocallyIntegrable (W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0 d : E → ℝ)
      volume :=
    (Lp.memLp _).locallyIntegrable one_le_two
  apply Lp.ext
  filter_upwards [ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc hzero,
    Lp.coeFn_zero ℝ 2 (volume : Measure E)] with y hy h0
  rw [hy, h0, Pi.zero_apply]

end HalfSpaceTraceEstimates

/-! ### Normal second derivative recovery without Dirichlet boundary values -/

section NormalSecondDeriv

open PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ} {K : ℝ≥0} {ν : EuclideanSpace ℝ ι}

omit [DecidableEq ι] in
private theorem setIntegral_energyFormH1_split_aux
    {P : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hP : ∀ z, P z = z - (⟪z, ν⟫_ℝ / ‖ν‖ ^ 2) • ν)
    {U : W1p mu Omega 2} {f : Lp ℝ 2 (mu.restrict Omega)}
    (hloc : ∀ p j, LocallyIntegrableOn (fun x ↦ matrixBilinearForm (a x) p
      (EuclideanSpace.basisFun ι ℝ j) •
        ⟪W1p.gradient U x, EuclideanSpace.basisFun ι ℝ j⟫_ℝ) Omega mu)
    (hU : ∀ φ : 𝓓(Omega, ℝ), PDE.energyFormH1 a 0 0 U (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ x in Omega, f x * φ x ∂mu)
    (φ : 𝓓(Omega, ℝ)) :
    ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x ν •
      ∑ j, matrixBilinearForm (a x) ((‖ν‖ ^ 2)⁻¹ • ν) (EuclideanSpace.basisFun ι ℝ j) •
        ⟪W1p.gradient U x, EuclideanSpace.basisFun ι ℝ j⟫_ℝ ∂mu +
      ∑ i, ∑ j, ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x
        (P (EuclideanSpace.basisFun ι ℝ i)) •
        (matrixBilinearForm (a x) (EuclideanSpace.basisFun ι ℝ i)
          (EuclideanSpace.basisFun ι ℝ j) •
          ⟪W1p.gradient U x, EuclideanSpace.basisFun ι ℝ j⟫_ℝ) ∂mu =
      ∫ x in Omega, f x * φ x ∂mu := by
  set b := EuclideanSpace.basisFun ι ℝ
  set ν' : EuclideanSpace ℝ ι := (‖ν‖ ^ 2)⁻¹ • ν
  have hφ : Differentiable ℝ (φ : EuclideanSpace ℝ ι → ℝ) := φ.contDiff.differentiable (by simp)
  have hW := locallyIntegrableOn_finsetSum Finset.univ fun j _ ↦ hloc ν' j
  have hI : ∀ (v p : EuclideanSpace ℝ ι) j, Integrable (fun x ↦
      lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x v •
        (matrixBilinearForm (a x) p (b j) • ⟪W1p.gradient U x, b j⟫_ℝ)) mu :=
    fun v p j ↦ integrable_lineDeriv_smul_of_locallyIntegrableOn (hloc p j) φ v
  have hIW : Integrable (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x ν •
      ∑ j, matrixBilinearForm (a x) ν' (b j) • ⟪W1p.gradient U x, b j⟫_ℝ) mu :=
    integrable_lineDeriv_smul_of_locallyIntegrableOn hW φ ν
  have hpt : ∫ x in Omega, matrixBilinearForm (a x)
        (W1p.gradient (W1p.ofTestFunctionₗ mu Omega 2 φ) x) (W1p.gradient U x) ∂mu =
      ∫ x in Omega, (lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x ν •
        ∑ j, matrixBilinearForm (a x) ν' (b j) • ⟪W1p.gradient U x, b j⟫_ℝ +
        ∑ i, ∑ j, lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x (P (b i)) •
          (matrixBilinearForm (a x) (b i) (b j) • ⟪W1p.gradient U x, b j⟫_ℝ)) ∂mu := by
    refine integral_congr_ae ?_
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := mu) 2 φ] with x hx
    rw [W1p.gradient_ofTestFunctionₗ, hx]
    have hsplit := b.bilin_eq_inner_mul_sum_add_sum_sum_inner_starProjection b
      (matrixBilinearForm (a x)).toLinearMap₁₂ ν (∇ (⇑φ) x) (W1p.gradient U x)
    simp only [ContinuousLinearMap.toLinearMap₁₂_apply, LinearMap.comp_apply,
      ContinuousLinearMap.coeLMₛₗ_apply, ContinuousLinearMap.coe_coe,
      Submodule.starProjection_orthogonal, sub_apply, ContinuousLinearMap.coe_id', id_eq,
      RCLike.ofReal_real_eq_id, Submodule.starProjection_singleton,
      real_inner_comm (∇ (⇑φ) x), real_inner_comm (W1p.gradient U x),
      inner_gradient_left] at hsplit
    simpa only [(hφ x).lineDeriv_eq_fderiv, smul_eq_mul, Finset.mul_sum, hP, ν',
      real_inner_comm (b _) ν] using hsplit
  rw [← hU φ, PDE.energyFormH1_zero_zero_eq_setIntegral, hpt,
    integral_add hIW.integrableOn (integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hI (P (b i)) (b i) j).integrableOn),
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (hI (P (b i)) (b i) j).integrableOn,
    setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ ν]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (hI (P (b i)) (b i) j).integrableOn]
  exact Finset.sum_congr rfl fun j _ ↦
    (setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ (P (b i))).symm

omit [DecidableEq ι] in
private theorem hasWeakLineDerivOn_sum_smul_inner_gradient_aux
    (ha : ∀ p q, ContinuousOn (fun x ↦ matrixBilinearForm (a x) p q) Omega)
    {f : Lp ℝ 2 (mu.restrict Omega)} {U : W1p mu Omega 2}
    (hU : ∀ φ : 𝓓(Omega, ℝ), PDE.energyFormH1 a 0 0 U (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ x in Omega, f x * φ x ∂mu)
    {G : ι → ι → EuclideanSpace ℝ ι → ℝ}
    (hG : ∀ i j, HasWeakLineDerivOn mu Omega
      (fun x ↦ matrixBilinearForm (a x) (EuclideanSpace.basisFun ι ℝ i)
          (EuclideanSpace.basisFun ι ℝ j) • ⟪W1p.gradient U x, EuclideanSpace.basisFun ι ℝ j⟫_ℝ)
      (G i j) (EuclideanSpace.basisFun ι ℝ i -
        (⟪EuclideanSpace.basisFun ι ℝ i, ν⟫_ℝ / ‖ν‖ ^ 2) • ν)) :
    HasWeakLineDerivOn mu Omega (fun x ↦ ∑ j, matrixBilinearForm (a x) ((‖ν‖ ^ 2)⁻¹ • ν)
        (EuclideanSpace.basisFun ι ℝ j) • ⟪W1p.gradient U x, EuclideanSpace.basisFun ι ℝ j⟫_ℝ)
      (fun x ↦ -(f x + ∑ i, ∑ j, G i j x)) ν := by
  set b := EuclideanSpace.basisFun ι ℝ
  set ν' : EuclideanSpace ℝ ι := (‖ν‖ ^ 2)⁻¹ • ν
  set P : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun z ↦ z - (⟪z, ν⟫_ℝ / ‖ν‖ ^ 2) • ν
  have hΩ : IsLocallyClosed (Omega : Set (EuclideanSpace ℝ ι)) := Omega.isOpen.isLocallyClosed
  have hloc : ∀ p j, LocallyIntegrableOn (fun x ↦ matrixBilinearForm (a x) p (b j) •
      ⟪W1p.gradient U x, b j⟫_ℝ) Omega mu := fun p j ↦ by
    have h := ((W1p.hasWeakFDerivOn U).hasWeakLineDerivOn (b j)).locallyIntegrableOn_deriv
    simp only [innerSL_apply_apply] at h
    exact h.continuousOn_smul hΩ (ha p (b j))
  have hW := locallyIntegrableOn_finsetSum Finset.univ fun j _ ↦ hloc ν' j
  have hGloc : LocallyIntegrableOn (fun x ↦ ∑ i, ∑ j, G i j x) Omega mu :=
    locallyIntegrableOn_finsetSum Finset.univ fun i _ ↦
      locallyIntegrableOn_finsetSum Finset.univ fun j _ ↦ (hG i j).locallyIntegrableOn_deriv
  have hfloc : LocallyIntegrableOn (f : EuclideanSpace ℝ ι → ℝ) Omega mu :=
    Lp.locallyIntegrableOn f (by norm_num)
  refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance, hW, (hfloc.add hGloc).neg,
    fun φ ↦ ?_⟩
  have heq := setIntegral_energyFormH1_split_aux (P := P) (fun _ ↦ rfl) hloc hU φ
  have htan : ∀ i j, ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ ι → ℝ) x (P (b i)) •
      (matrixBilinearForm (a x) (b i) (b j) • ⟪W1p.gradient U x, b j⟫_ℝ) ∂mu =
        -∫ x, (φ : EuclideanSpace ℝ ι → ℝ) x • G i j x ∂mu := fun i j ↦
    (hG i j).integral_lineDeriv_smul_eq_neg_integral_smul φ
  have hIG : ∀ i j, Integrable (fun x ↦ (φ : EuclideanSpace ℝ ι → ℝ) x • G i j x) mu :=
    fun i j ↦ φ.integrable_smul (hG i j).locallyIntegrableOn_deriv
  have hR : -∫ x, (φ : EuclideanSpace ℝ ι → ℝ) x • -(f x + ∑ i, ∑ j, G i j x) ∂mu =
      (∫ x in Omega, f x * φ x ∂mu) +
        ∑ i, ∑ j, ∫ x, (φ : EuclideanSpace ℝ ι → ℝ) x • G i j x ∂mu := by
    simp only [smul_neg, integral_neg, neg_neg, smul_add]
    rw [integral_add (φ.integrable_smul hfloc) (φ.integrable_smul hGloc),
      ← setIntegral_smul_eq_integral_smul φ]
    refine congrArg₂ (· + ·) (by simp only [smul_eq_mul, mul_comm]) ?_
    simp only [Finset.smul_sum]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hIG i j]
    exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hIG i j
  rw [hR, ← heq]
  simp only [b] at htan ⊢
  simp only [htan, Finset.sum_neg_distrib]
  ring

/-- **Normal second derivative recovery** for any `U ∈ W^{1,2}(Ω)` solving the interior weak
equation `-div(a ∇U) = f` against test functions, with no Dirichlet boundary condition assumed. -/
theorem exists_hasWeakLineDerivOn_inner_gradient_normal_of_testFunction (hν : ν ≠ 0)
    (ha : PDE.UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hK : LipschitzOnWith K (fun x ↦ matrixBilinearForm (a x)) Omega)
    {f : Lp ℝ 2 (mu.restrict Omega)} {U : W1p mu Omega 2}
    (hU : ∀ φ : 𝓓(Omega, ℝ), PDE.energyFormH1 a 0 0 U (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ x in Omega, f x * φ x ∂mu)
    (htan : ∀ y τ, ⟪τ, ν⟫_ℝ = 0 → ∃ G : Lp ℝ 2 (mu.restrict Omega),
      HasWeakLineDerivOn mu Omega (fun x ↦ ⟪W1p.gradient U x, y⟫_ℝ) G τ) :
    ∃ G : Lp ℝ 2 (mu.restrict Omega),
      HasWeakLineDerivOn mu Omega (fun x ↦ ⟪W1p.gradient U x, ν⟫_ℝ) G ν := by
  set b := EuclideanSpace.basisFun ι ℝ
  set ν' : EuclideanSpace ℝ ι := (‖ν‖ ^ 2)⁻¹ • ν
  set P : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun z ↦ z - (⟪z, ν⟫_ℝ / ‖ν‖ ^ 2) • ν
  have hN : 0 < ‖ν‖ ^ 2 := pow_pos (norm_pos_iff.2 hν) 2
  have hΩm : MeasurableSet (Omega : Set (EuclideanSpace ℝ ι)) := Omega.isOpen.measurableSet
  have hP : ∀ z, ⟪P z, ν⟫_ℝ = 0 := fun z ↦ by
    simpa only [P, real_inner_comm z ν, RCLike.ofReal_real_eq_id, id_eq] using
      inner_sub_div_norm_sq_smul_self_eq_zero (𝕜 := ℝ) z ν
  have hswap : ∀ τ, ⟪τ, ν⟫_ℝ = 0 → ∃ G : Lp ℝ 2 (mu.restrict Omega),
      HasWeakLineDerivOn mu Omega (fun x ↦ ⟪W1p.gradient U x, τ⟫_ℝ) G ν := fun τ hτ ↦ by
    obtain ⟨G, hG⟩ := htan ν τ hτ
    exact ⟨G, W1p.hasWeakLineDerivOn_inner_gradient_comm hG⟩
  set β : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ :=
    fun p q x ↦ matrixBilinearForm (a x) p q
  have hβL := lipschitzOnWith_matrixBilinearForm_apply_apply hK
  have hgrad : ∀ z, MemLp (fun x ↦ ⟪W1p.gradient U x, z⟫_ℝ) 2 (mu.restrict Omega) := fun z ↦
    (Lp.memLp (W1p.gradient U)).inner_const z
  have hprod : ∀ p q z v, (∃ G₀ : Lp ℝ 2 (mu.restrict Omega),
      HasWeakLineDerivOn mu Omega (fun x ↦ ⟪W1p.gradient U x, z⟫_ℝ) G₀ v) →
      ∃ G : Lp ℝ 2 (mu.restrict Omega),
        HasWeakLineDerivOn mu Omega (fun x ↦ β p q x • ⟪W1p.gradient U x, z⟫_ℝ) G v := by
    rintro p q z v ⟨G₀, hG₀⟩
    exact (hG₀.exists_norm_le_lipschitzOnWith_smul (hβL p q)
      (fun _ hx ↦ ha.norm_point_matrixBilinearForm_le hx p q) (hgrad z) (Lp.memLp G₀)).imp
      fun _ h ↦ h.2
  choose G hG using fun i j ↦ hprod (b i) (b j) (b j) (P (b i)) (htan (b j) (P (b i)) (hP (b i)))
  have hW := hasWeakLineDerivOn_sum_smul_inner_gradient_aux (fun p q ↦ (hβL p q).continuousOn)
    hU (G := fun i j ↦ G i j) hG
  choose T hT using fun j ↦ hprod ν' (b j) (P (b j)) ν (hswap (P (b j)) (hP (b j)))
  have hR := hW.sub (HasWeakLineDerivOn.sum Finset.univ fun j _ ↦ hT j)
  have hRc : ∀ x, (∑ j, β ν' (b j) x • ⟪W1p.gradient U x, b j⟫_ℝ) -
      ∑ j, β ν' (b j) x • ⟪W1p.gradient U x, P (b j)⟫_ℝ =
        β ν' ν' x * ⟪W1p.gradient U x, ν⟫_ℝ := fun x ↦ by
    have hsum := b.sum_apply_mul_inner_sub_sum_apply_mul_inner_starProjection
      (matrixBilinearForm (a x) ν') ν (W1p.gradient U x)
    simp only [Submodule.starProjection_orthogonal, sub_apply, ContinuousLinearMap.coe_id',
      id_eq, RCLike.ofReal_real_eq_id, Submodule.starProjection_singleton,
      real_inner_comm (W1p.gradient U x)] at hsum
    simpa only [β, ν', P, smul_eq_mul, real_inner_comm ν (W1p.gradient U x),
      real_inner_comm ν (b _)] using hsum
  have hν' : ν' ≠ 0 := smul_ne_zero (inv_ne_zero hN.ne') hν
  have hne : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), β ν' ν' x ≠ 0 := fun x hx ↦
    ((mul_pos ha.pos (pow_pos (norm_pos_iff.2 hν') 2)).trans_le
      ((ha.lower_bound hx ν').trans_eq (PDE.matrixBilinearForm_self (a x) ν').symm)).ne'
  have hRm : MemLp (fun x ↦ (∑ j, β ν' (b j) x • ⟪W1p.gradient U x, b j⟫_ℝ) -
      ∑ j, β ν' (b j) x • ⟪W1p.gradient U x, P (b j)⟫_ℝ) 2 (mu.restrict Omega) := by
    simp only [hRc]
    exact (memLp_top_of_bound ((hβL ν' ν').continuousOn.aestronglyMeasurable hΩm)
      (Lam * ‖ν'‖ * ‖ν'‖) ((ae_restrict_mem hΩm).mono fun x hx ↦
        ha.norm_point_matrixBilinearForm_le hx ν' ν')).mul (hgrad ν)
  have hR'm : MemLp (fun x ↦ -(f x + ∑ i, ∑ j, G i j x) - ∑ j, T j x) 2
      (mu.restrict Omega) :=
    ((Lp.memLp f).add (memLp_finsetSum _ fun i _ ↦ memLp_finsetSum _ fun j _ ↦
      Lp.memLp (G i j))).neg.sub (memLp_finsetSum _ fun j _ ↦ Lp.memLp (T j))
  obtain ⟨G', _, hG'⟩ := hR.exists_norm_le_lipschitzOnWith_smul
    (PDE.lipschitzOnWith_inv_matrixBilinearForm_self ha hK hν')
    (fun x hx ↦ PDE.norm_inv_matrixBilinearForm_self_le ha hx ν') hRm hR'm
  refine ⟨G', hG'.congr_ae ?_⟩
  filter_upwards [ae_restrict_mem hΩm] with x hx
  refine (congrArg (fun t ↦ (β ν' ν' x)⁻¹ • t) (hRc x)).trans ?_
  rw [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (hne x hx), one_mul]

/-- Assemble `W^{2,2}(Ω)` from an interior weak PDE and tangential $L^2$ second derivatives. -/
theorem exists_lowerOrder_eq_of_tangential_derivs (hν : ν ≠ 0)
    (ha : PDE.UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hK : LipschitzOnWith K (fun x ↦ matrixBilinearForm (a x)) Omega)
    {f : Lp ℝ 2 (mu.restrict Omega)} {U : W1p mu Omega 2}
    (hU : ∀ φ : 𝓓(Omega, ℝ), PDE.energyFormH1 a 0 0 U (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ x in Omega, f x * φ x ∂mu)
    (htan : ∀ y τ, ⟪τ, ν⟫_ℝ = 0 → ∃ G : Lp ℝ 2 (mu.restrict Omega),
      HasWeakLineDerivOn mu Omega (fun x ↦ ⟪W1p.gradient U x, y⟫_ℝ) G τ) :
    ∃ W : Wkp mu Omega 2 2, Wkp.lowerOrder 1 W = U := by
  let D : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → Prop := fun y w ↦
    ∃ G : Lp ℝ 2 (mu.restrict Omega),
      HasWeakLineDerivOn mu Omega (fun x ↦ ⟪W1p.gradient U x, y⟫_ℝ) G w
  have hadd_dir : ∀ {y w₁ w₂}, D y w₁ → D y w₂ → D y (w₁ + w₂) := by
    rintro y w₁ w₂ ⟨G₁, h₁⟩ ⟨G₂, h₂⟩
    exact ⟨G₁ + G₂, (h₁.add_direction h₂).congr_ae_deriv (Lp.coeFn_add G₁ G₂).symm⟩
  have hsmul_dir : ∀ {y w} (r : ℝ), D y w → D y (r • w) := by
    rintro y w r ⟨G, h⟩
    exact ⟨r • G, (h.smul_direction r).congr_ae_deriv (Lp.coeFn_smul r G).symm⟩
  have hadd : ∀ {y₁ y₂ w}, D y₁ w → D y₂ w → D (y₁ + y₂) w := by
    rintro y₁ y₂ w ⟨G₁, h₁⟩ ⟨G₂, h₂⟩
    refine ⟨G₁ + G₂, ((h₁.add h₂).congr_ae (.of_forall fun x ↦ ?_))
      |>.congr_ae_deriv (Lp.coeFn_add G₁ G₂).symm⟩
    simp [inner_add_right]
  have hsmul : ∀ {y w} (r : ℝ), D y w → D (r • y) w := by
    rintro y w r ⟨G, h⟩
    refine ⟨r • G, ((h.const_smul r).congr_ae (.of_forall fun x ↦ ?_))
      |>.congr_ae_deriv (Lp.coeFn_smul r G).symm⟩
    simp [real_inner_smul_right]
  have hsymm : ∀ {y w}, D y w → D w y := fun ⟨G, hG⟩ ↦
    ⟨G, W1p.hasWeakLineDerivOn_inner_gradient_comm hG⟩
  set P : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun z ↦ z - (⟪z, ν⟫_ℝ / ‖ν‖ ^ 2) • ν
  have hP : ∀ z, ⟪P z, ν⟫_ℝ = 0 := fun z ↦ by
    simpa only [P, real_inner_comm z ν, RCLike.ofReal_real_eq_id, id_eq] using
      inner_sub_div_norm_sq_smul_self_eq_zero (𝕜 := ℝ) z ν
  have hνν : D ν ν :=
    exists_hasWeakLineDerivOn_inner_gradient_normal_of_testFunction hν ha hK hU htan
  have hyν : ∀ y, D y ν := fun y ↦ by
    have h := hadd (hsmul (⟪y, ν⟫_ℝ / ‖ν‖ ^ 2) hνν) (hsymm (htan ν (P y) (hP y)))
    simpa only [P, add_sub_cancel] using h
  refine W1p.exists_lowerOrder_eq_of_forall_hasWeakLineDerivOn U (EuclideanSpace.basisFun ι ℝ)
    fun i j ↦ ?_
  have h := hadd_dir (hsmul_dir (⟪EuclideanSpace.basisFun ι ℝ i, ν⟫_ℝ / ‖ν‖ ^ 2)
    (hyν (EuclideanSpace.basisFun ι ℝ j)))
    (htan (EuclideanSpace.basisFun ι ℝ j) (P (EuclideanSpace.basisFun ι ℝ i)) (hP _))
  simpa only [P, add_sub_cancel] using h

end NormalSecondDeriv

section HalfSpaceTraceHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Half-space integration by parts on `halfSpaceD` against a compactly supported `C¹` weight. -/
theorem setIntegral_fderiv_mul_value_add_mul_inner_gradient_halfSpaceD
    (w : W1p volume (halfSpaceD (E := E)) 2)
    (χ : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ)
    (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    (v : EuclideanSpace ℝ (Fin (finrank ℝ E + 1))) :
    ∫ x in (halfSpaceD (E := E) : Set _),
      (fderiv ℝ χ x v * W1p.value w x + χ x * ⟪v, W1p.gradient w x⟫_ℝ) =
    -(v 0 * ∫ y : E, halfSpaceTraceD w y * χ (eSplit (WithLp.toLp 2 ((0 : ℝ), y)))) := by
  have hmp := measurePreserving_eSplit_halfSpaceD (E := E)
  have hcomp_cd : ContDiff ℝ 1 (χ ∘ eSplit) :=
    hχ.comp (eSplit (E := E)).toContinuousLinearEquiv.contDiff
  have hcomp_cpt : HasCompactSupport (χ ∘ eSplit) :=
    hχc.comp_homeomorph eSplit.toHomeomorph
  have hibp := W1p.setIntegral_fderiv_mul_value_add_mul_inner_gradient ENNReal.ofNat_ne_top 0
    (pullHalfSpaceD w) hcomp_cd hcomp_cpt (eSplit.symm v)
  simp only [eSplit_symm_fst, Function.comp_apply, ← halfSpaceTraceD_apply] at hibp
  rw [← hibp, ← hmp.integral_comp (eSplit (E := E)).toHomeomorph.measurableEmbedding (fun x ↦
    fderiv ℝ χ x v * W1p.value w x + χ x * ⟪v, W1p.gradient w x⟫_ℝ)]
  refine integral_congr_ae ?_
  filter_upwards [value_pullHalfSpaceD_ae w, gradient_pullHalfSpaceD_ae w] with x h1 h2
  have hfd : fderiv ℝ (χ ∘ eSplit) x (eSplit.symm v) = fderiv ℝ χ (eSplit x) v := by
    have hc := (hχ.differentiable one_ne_zero (eSplit x)).hasFDerivAt.comp x
      eSplit.toContinuousLinearMap.hasFDerivAt
    rw [hc.fderiv, ContinuousLinearMap.comp_apply]
    change fderiv ℝ χ (eSplit x) (eSplit (eSplit.symm v)) = _
    rw [eSplit.apply_symm_apply]
  change fderiv ℝ χ (eSplit x) v * W1p.value w (eSplit x) +
      χ (eSplit x) * ⟪v, W1p.gradient w (eSplit x)⟫_ℝ =
    fderiv ℝ (χ ∘ eSplit) x (eSplit.symm v) * W1p.value (pullHalfSpaceD w) x +
      χ (eSplit x) * ⟪eSplit.symm v, W1p.gradient (pullHalfSpaceD w) x⟫_ℝ
  rw [hfd, h1, h2]
  congr 2
  exact (eSplit.symm.inner_map_map v (W1p.gradient w (eSplit x))).symm

/-- Trace of a `W^{1,2}(halfSpaceD)` function agreeing a.e. with a `C^∞_c` multiple `ψ • u`. -/
theorem halfSpaceTraceD_eq_mul_of_value_ae_eq
    {ψ : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    {u g : W1p volume (halfSpaceD (E := E)) 2}
    (hg : (W1p.value g : EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) → ℝ)
      =ᵐ[volume.restrict (halfSpaceD (E := E) :
        Set (EuclideanSpace ℝ (Fin (finrank ℝ E + 1))))] fun x ↦ ψ x * W1p.value u x) :
    (halfSpaceTraceD g : E → ℝ) =ᵐ[volume]
      fun y ↦ ψ (eSplit (WithLp.toLp 2 ((0 : ℝ), y))) * halfSpaceTraceD u y := by
  obtain ⟨M, -, hψM, hgradM⟩ := (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hψc
  have hcomp_cd : ContDiff ℝ ∞ (ψ ∘ (eSplit (E := E))) :=
    hψ.comp (eSplit (E := E)).toContinuousLinearEquiv.contDiff
  have hgrad_comp : ∀ x, ‖∇ (ψ ∘ (eSplit (E := E))) x‖ ≤ M := fun x ↦ by
    have hfd := ((hψ.differentiable (by simp) (eSplit x)).hasFDerivAt.comp x
      (eSplit (E := E)).toContinuousLinearMap.hasFDerivAt).fderiv
    have hgx : ∇ (ψ ∘ (eSplit (E := E))) x = eSplit.symm (∇ ψ (eSplit x)) := by
      apply ext_inner_right ℝ
      intro v
      rw [inner_gradient_left, hfd, ContinuousLinearMap.comp_apply]
      change fderiv ℝ ψ (eSplit x) (eSplit v) = _
      rw [← eSplit.inner_map_map, eSplit.apply_symm_apply, inner_gradient_left]
    rw [hgx, eSplit.symm.norm_map]
    exact hgradM (eSplit x)
  have hpull_eq : pullHalfSpaceD g =
      W1p.contDiffSMul (ψ ∘ (eSplit (E := E))) hcomp_cd ((abs_nonneg _).trans (hψM (eSplit 0)))
        (fun x _ ↦ hψM (eSplit x)) (fun x _ ↦ hgrad_comp x) (pullHalfSpaceD u) := by
    refine W1p.ext_value (Lp.ext ?_)
    have hmp := measurePreserving_eSplit_halfSpaceD (E := E)
    filter_upwards [value_pullHalfSpaceD_ae g,
      W1p.value_contDiffSMul_ae hcomp_cd _ _ _ (pullHalfSpaceD u),
      value_pullHalfSpaceD_ae u,
      hmp.quasiMeasurePreserving.ae_eq_comp hg] with x h1 h2 h3 h4
    simp only [Function.comp_apply] at h4
    rw [h1, h2, h3, h4]
    rfl
  have htr_g : halfSpaceTraceD g =
      W1p.halfSpaceTrace (E := E) (p := 2) ENNReal.ofNat_ne_top 0
        (W1p.contDiffSMul (ψ ∘ (eSplit (E := E))) hcomp_cd ((abs_nonneg _).trans (hψM (eSplit 0)))
          (fun x _ ↦ hψM (eSplit x)) (fun x _ ↦ hgrad_comp x) (pullHalfSpaceD u)) := by
    rw [halfSpaceTraceD_apply, hpull_eq]
  rw [htr_g]
  exact (W1p.halfSpaceTrace_contDiffSMul_ae ENNReal.ofNat_ne_top 0 hcomp_cd
    (fun x ↦ hψM (eSplit x)) hgrad_comp (pullHalfSpaceD u)).mono fun y hy ↦ by
      simpa only [halfSpaceTraceD_apply, Function.comp_apply] using hy

/-- The half-space trace of a global test function restricted to `halfSpaceD`. -/
theorem halfSpaceTraceD_ofTestFunction_restrictL_ae
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E + 1)))), ℝ)) :
    (halfSpaceTraceD (W1p.restrictL (le_top (a := halfSpaceD (E := E)))
      (W1p.ofTestFunctionₗ volume ⊤ 2 φ)) : E → ℝ) =ᵐ[volume]
      fun y ↦ φ (eSplit (WithLp.toLp 2 ((0 : ℝ), y))) := by
  let φ0 : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ) :=
    { toFun := fun x ↦ φ (eSplit x)
      contDiff' := φ.contDiff.comp (eSplit (E := E)).toContinuousLinearEquiv.contDiff
      hasCompactSupport' := φ.hasCompactSupport.comp_homeomorph (eSplit (E := E)).toHomeomorph
      tsupport_subset' := subset_univ _ }
  let uφ : W1p volume (halfSpaceD (E := E)) 2 :=
    W1p.restrictL (le_top (a := halfSpaceD (E := E))) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
  have hpull : pullHalfSpaceD uφ =
      W1p.restrictL (le_top (a := normalHalfSpace (E := E) 0))
        (W1p.ofTestFunctionₗ volume ⊤ 2 φ0) := by
    refine W1p.ext_value (Lp.ext ?_)
    have hmp := measurePreserving_eSplit_halfSpaceD (E := E)
    have htf := testFunctionLp_apply_ae (mu := volume) (Omega := ⊤) 2 φ
    simp only [Opens.coe_top, Measure.restrict_univ] at htf
    have htf0 := testFunctionLp_apply_ae (mu := volume) (Omega := ⊤) 2 φ0
    simp only [Opens.coe_top, Measure.restrict_univ] at htf0
    have hv : W1p.value uφ =ᵐ[volume.restrict (halfSpaceD (E := E) :
        Set (EuclideanSpace ℝ (Fin (finrank ℝ E + 1))))] φ := by
      refine (W1p.value_restrictL_ae le_top _).trans ?_
      rw [W1p.value_ofTestFunctionₗ]; exact htf.filter_mono (ae_mono Measure.restrict_le_self)
    have hv0 : W1p.value (W1p.restrictL (le_top (a := normalHalfSpace (E := E) 0))
        (W1p.ofTestFunctionₗ volume ⊤ 2 φ0))
          =ᵐ[volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))] φ0 := by
      refine (W1p.value_restrictL_ae le_top _).trans ?_
      rw [W1p.value_ofTestFunctionₗ]; exact htf0.filter_mono (ae_mono Measure.restrict_le_self)
    filter_upwards [value_pullHalfSpaceD_ae uφ,
      hmp.quasiMeasurePreserving.ae_eq_comp hv, hv0] with x h1 h2 h3
    exact (h1.trans h2).trans h3.symm
  have htr : halfSpaceTraceD uφ =
      W1p.hyperplaneTrace (E := E) (p := 2) ENNReal.ofNat_ne_top 0
        (W1p.ofTestFunctionₗ volume ⊤ 2 φ0) := by
    rw [halfSpaceTraceD_apply, hpull, W1p.halfSpaceTrace_restrictL (p := 2) ENNReal.ofNat_ne_top 0]
  change (halfSpaceTraceD uφ : E → ℝ) =ᵐ[volume] _; rw [htr]
  exact W1p.hyperplaneTrace_ofTestFunction_apply_ae (p := 2) ENNReal.ofNat_ne_top 0 φ0

/-- Test functions compactly supported inside `halfSpaceD` have zero boundary trace. -/
theorem halfSpaceTraceD_ofTestFunction_eq_zero (φ : 𝓓(halfSpaceD (E := E), ℝ)) :
    halfSpaceTraceD (W1p.ofTestFunctionₗ volume (halfSpaceD (E := E)) 2 φ) = 0 := by
  rw [halfSpaceTraceD_apply, pullHalfSpaceD]
  have hmem := W1p.compAffineIsometryEquivL_mem_w1p0Submodule (p := 2)
    (eSplit (E := E)).toAffineIsometryEquiv coe_normalHalfSpace_eq_preimage_halfSpaceD
    (W1p.ofTestFunctionₗ_mem_w1p0Submodule (p := 2) φ)
  exact W1p.halfSpaceTrace_eq_zero_of_w1p0 (p := 2) ENNReal.ofNat_ne_top 0 ⟨_, hmem⟩

end HalfSpaceTraceHelpers
end TauCeti
