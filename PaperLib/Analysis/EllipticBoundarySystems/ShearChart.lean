/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.BoundaryTrace
public import PaperLib.Analysis.EllipticBoundarySystems.ElasticityInvariance
public import PaperLib.Analysis.EllipticBoundarySystems.LameRegularity
public import TauCeti.Analysis.Calculus.GraphFlattening.Basic
public import TauCeti.Analysis.Calculus.GraphFlattening.Direction
public import TauCeti.Analysis.Calculus.GraphFlattening.Extension
public import TauCeti.Analysis.Calculus.GraphFlattening.Mollification
public import TauCeti.Analysis.Calculus.GraphFlattening.Volume
public import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier
import TauCeti.Analysis.Sobolev.W1p.Locality
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Boundary-Flattening Shear Charts and Interior / Dirichlet Local Lamé Regularity

Constructs the boundary-flattening shear diffeomorphisms `TauCeti.PDE.shearFwd` and
`TauCeti.PDE.shearInv`, proves `TauCeti.Wkp.IsChangeOfVariables` for ambient affine isometries and
shears, transfers `isotropicElasticBilin` to the sheared coefficient tensor `lameShearCoeff`,
and provides chart neighborhood geometry and higher-order back-lifting (`chart_lame_back_lift`).
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal
open PaperLib.Analysis.PDE (shearProfileDeriv shearProfileDeriv_def shearJacEntry
  shearJacEntry_def lameShearForm lameShearForm_def lameShearCoeff lameShearForm_eq_sum_coeff)

namespace TauCeti.PDE

/-! ### Section 1: Affine Isometry and Shear Changes of Variables -/

section ShearGeometry

variable {d : ℕ}

/-- Affine isometry `y ↦ C.center + C.rotation.symm y` associated with a boundary graph chart. -/
def chartAffineIsometry (C : BoundaryGraphChart d) :
    EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d) :=
  C.rotation.symm.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ _ C.center)

@[simp] theorem chartAffineIsometry_apply (C : BoundaryGraphChart d)
    (y : EuclideanSpace ℝ (Fin d)) : chartAffineIsometry C y = C.fromCoord y := by
  simp [chartAffineIsometry, BoundaryGraphChart.fromCoord_apply, vadd_eq_add]

@[simp] theorem chartAffineIsometry_symm_apply (C : BoundaryGraphChart d)
    (x : EuclideanSpace ℝ (Fin d)) : (chartAffineIsometry C).symm x = C.toCoord x := by
  refine (chartAffineIsometry C).symm_apply_eq.mpr ?_
  rw [chartAffineIsometry_apply, BoundaryGraphChart.fromCoord_toCoord]

theorem chartAffineIsometry_zero (C : BoundaryGraphChart d) :
    chartAffineIsometry C 0 = C.center := by
  simp [chartAffineIsometry_apply, BoundaryGraphChart.fromCoord_apply]

theorem chartAffineIsometry_symm_center (C : BoundaryGraphChart d) :
    (chartAffineIsometry C).symm C.center = 0 := by
  simp [chartAffineIsometry_symm_apply, BoundaryGraphChart.toCoord_apply]

/-- Every ambient affine isometry is a `Wkp.IsChangeOfVariables` of every order `k`. -/
theorem isChangeOfVariables_affineIsometryEquiv (k : ℕ)
    {U V : Opens (EuclideanSpace ℝ (Fin d))}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (hmaps : MapsTo g U V) :
    Wkp.IsChangeOfVariables k U V g 1
      |(g.linearIsometryEquiv.toContinuousLinearEquiv :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).det| := by
  have hdet : |(g.linearIsometryEquiv.toContinuousLinearEquiv :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).det| = 1 := by
    rw [ContinuousLinearMap.det, ← LinearMap.normDet_eq_abs_det]
    exact g.linearIsometryEquiv.toLinearIsometry.normDet_eq_one
  rw [hdet]
  exact (Wkp.IsChangeOfVariables.id k U).affineIsometryEquiv_comp g hmaps

/-- Pointwise a.e. value formula for `pullVecAffineL`. -/
theorem pullVecAffineL_value_ae {U V : Opens (EuclideanSpace ℝ (Fin d))}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (hUV : (U : Set (EuclideanSpace ℝ (Fin d))) = g ⁻¹' V)
    (u : SobolevH1Vec V) (a : Fin d) :
    (W1p.value (pullVecAffineL g hUV u a) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))]
        fun y ↦ ∑ b : Fin d,
          g.linearIsometryEquiv (EuclideanSpace.single a (1 : ℝ)) b * W1p.value (u b) (g y) := by
  rw [pullVecAffineL_apply]
  have hsum : W1p.value (∑ b : Fin d,
        (g.linearIsometryEquiv (EuclideanSpace.single a (1 : ℝ)) b) •
          W1p.compAffineIsometryEquivL g hUV (u b)) =
      ∑ b : Fin d, (g.linearIsometryEquiv (EuclideanSpace.single a (1 : ℝ)) b) •
        W1p.value (W1p.compAffineIsometryEquivL g hUV (u b)) := by
    simp only [map_sum, map_smul]
  rw [hsum]
  have hterms : ∀ b : Fin d,
      (((g.linearIsometryEquiv (EuclideanSpace.single a (1 : ℝ)) b) •
          W1p.value (W1p.compAffineIsometryEquivL g hUV (u b)) :
          Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))) :
        EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))]
          fun y ↦ g.linearIsometryEquiv (EuclideanSpace.single a (1 : ℝ)) b *
            W1p.value (u b) (g y) := fun b ↦ by
    filter_upwards [Lp.coeFn_smul (g.linearIsometryEquiv (EuclideanSpace.single a 1) b)
        (W1p.value (W1p.compAffineIsometryEquivL g hUV (u b))),
      W1p.value_compAffineIsometryEquivL_ae g hUV (u b)] with y h1 h2
    simp only [h1, Pi.smul_apply, smul_eq_mul, h2]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun b : Fin d ↦
      (g.linearIsometryEquiv (EuclideanSpace.single a 1) b) •
        W1p.value (W1p.compAffineIsometryEquivL g hUV (u b))),
    ae_all_iff.mpr hterms] with y h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun b _ ↦ h2 b

/-- Inverse identity for covariant affine vector pullback on `SobolevH1Vec`. -/
theorem pullVecAffineL_symm_comp {U V : Opens (EuclideanSpace ℝ (Fin d))}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (hUV : (U : Set (EuclideanSpace ℝ (Fin d))) = g ⁻¹' V)
    (hVU : (V : Set (EuclideanSpace ℝ (Fin d))) = g.symm ⁻¹' U)
    (u : SobolevH1Vec U) :
    pullVecAffineL g hUV (pullVecAffineL g.symm hVU u) = u := by
  let Q := g.linearIsometryEquiv
  have hQ_ortho : ∀ a c : Fin d,
      (∑ b : Fin d, Q (EuclideanSpace.single a 1) b *
        Q.symm (EuclideanSpace.single b 1) c) = if a = c then 1 else 0 := fun a c ↦ by
    have hcoord : ∀ b : Fin d,
        Q.symm (EuclideanSpace.single b 1) c = Q (EuclideanSpace.single c 1) b := fun b ↦ by
      have h1 : Q.symm (EuclideanSpace.single b 1) c =
          ⟪EuclideanSpace.single c 1, Q.symm (EuclideanSpace.single b 1)⟫_ℝ := by
        simp [EuclideanSpace.inner_single_left]
      have h2 := Q.inner_map_map (EuclideanSpace.single c 1) (Q.symm (EuclideanSpace.single b 1))
      simp only [Q.apply_symm_apply, EuclideanSpace.inner_single_right, conj_trivial, one_mul] at h2
      exact h1.trans h2.symm
    simp_rw [hcoord]
    have h := Q.inner_map_map (EuclideanSpace.single a 1) (EuclideanSpace.single c 1)
    rw [PiLp.inner_apply, EuclideanSpace.inner_single_left] at h
    simp only [RCLike.inner_apply, conj_trivial, map_one, one_mul, PiLp.single_apply] at h
    simpa only [mul_comm, eq_comm] using h
  refine PiLp.ext fun a ↦ ?_
  rw [pullVecAffineL_apply]
  have hcomp : ∀ c : Fin d,
      W1p.compAffineIsometryEquivL g hUV (W1p.compAffineIsometryEquivL g.symm hVU (u c)) = u c :=
    fun c ↦ W1p.compAffineIsometryEquivL_symm_compAffineIsometryEquivL g.symm hVU hUV (u c)
  simp_rw [pullVecAffineL_apply, map_sum, map_smul, hcomp, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hinner : ∀ c : Fin d,
      (∑ b : Fin d, (Q (EuclideanSpace.single a 1) b *
        Q.symm (EuclideanSpace.single b 1) c) • u c) =
      (if a = c then (1 : ℝ) else 0) • u c := fun c ↦ by
    rw [← Finset.sum_smul, hQ_ortho a c]
  have hsum_eq : (∑ c : Fin d, ∑ b : Fin d,
      (g.linearIsometryEquiv (EuclideanSpace.single a 1) b *
        g.symm.linearIsometryEquiv (EuclideanSpace.single b 1) c) • u c) =
      ∑ c : Fin d, (if a = c then (1 : ℝ) else 0) • u c :=
    Finset.sum_congr rfl fun c _ ↦ hinner c
  rw [hsum_eq]
  simp [ite_smul]

/-- `pullVecAffineL` preserves `W^{1,2}_0` componentwise. -/
theorem pullVecAffineL_mem_w1p0 {U V : Opens (EuclideanSpace ℝ (Fin d))}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (hUV : (U : Set (EuclideanSpace ℝ (Fin d))) = g ⁻¹' V)
    {u : SobolevH1Vec V} (hu : ∀ b : Fin d, u b ∈ w1p0Submodule volume V 2) (a : Fin d) :
    pullVecAffineL g hUV u a ∈ w1p0Submodule volume U 2 := by
  rw [pullVecAffineL_apply]
  exact Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ _
    (W1p.compAffineIsometryEquivL_mem_w1p0Submodule g hUV (hu b))

/-- Covariant orthogonal vector pullback on `SobolevHkVec` along an affine isometry. -/
def pullVecAffineWkp (k : ℕ) {U V : Opens (EuclideanSpace ℝ (Fin d))}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (hmaps : MapsTo g U V) (u : SobolevHkVec V k) : SobolevHkVec U k :=
  WithLp.toLp 2 fun a : Fin d ↦
    ∑ b : Fin d, (g.linearIsometryEquiv (EuclideanSpace.single a (1 : ℝ)) b) •
      Wkp.compL (isChangeOfVariables_affineIsometryEquiv k g hmaps) (u b)

@[simp] theorem pullVecAffineWkp_apply (k : ℕ) {U V : Opens (EuclideanSpace ℝ (Fin d))}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (hmaps : MapsTo g U V) (u : SobolevHkVec V k) (a : Fin d) :
    pullVecAffineWkp k g hmaps u a =
      ∑ b : Fin d, (g.linearIsometryEquiv (EuclideanSpace.single a (1 : ℝ)) b) •
        Wkp.compL (isChangeOfVariables_affineIsometryEquiv k g hmaps) (u b) := by rfl

/-- Pointwise a.e. value formula for `pullVecAffineWkp`. -/
theorem pullVecAffineWkp_value_ae (k : ℕ) {U V : Opens (EuclideanSpace ℝ (Fin d))}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (hmaps : MapsTo g U V) (u : SobolevHkVec V k) (a : Fin d) :
    (Wkp.value k (pullVecAffineWkp k g hmaps u a) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))]
        fun y ↦ ∑ b : Fin d,
          g.linearIsometryEquiv (EuclideanSpace.single a (1 : ℝ)) b *
            Wkp.value k (u b) (g y) := by
  rw [pullVecAffineWkp_apply]
  have hsum : Wkp.value k (∑ b : Fin d,
        (g.linearIsometryEquiv (EuclideanSpace.single a (1 : ℝ)) b) •
          Wkp.compL (isChangeOfVariables_affineIsometryEquiv k g hmaps) (u b)) =
      ∑ b : Fin d, (g.linearIsometryEquiv (EuclideanSpace.single a (1 : ℝ)) b) •
        Wkp.value k
          (Wkp.compL (isChangeOfVariables_affineIsometryEquiv k g hmaps) (u b)) := by
    simp only [← Wkp.valueL_apply, map_sum, map_smul]
  rw [hsum]
  have hterms : ∀ b : Fin d,
      (((g.linearIsometryEquiv (EuclideanSpace.single a (1 : ℝ)) b) •
          Wkp.value k
            (Wkp.compL (isChangeOfVariables_affineIsometryEquiv k g hmaps) (u b)) :
          Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin d))))) :
        EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))]
          fun y ↦ g.linearIsometryEquiv (EuclideanSpace.single a (1 : ℝ)) b *
            Wkp.value k (u b) (g y) := fun b ↦ by
    filter_upwards [Lp.coeFn_smul (g.linearIsometryEquiv (EuclideanSpace.single a 1) b)
        (Wkp.value k
          (Wkp.compL (isChangeOfVariables_affineIsometryEquiv k g hmaps) (u b))),
      Wkp.value_compL_ae (isChangeOfVariables_affineIsometryEquiv k g hmaps) (u b)]
      with y h1 h2
    simp only [h1, Pi.smul_apply, smul_eq_mul, h2]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun b : Fin d ↦
      (g.linearIsometryEquiv (EuclideanSpace.single a 1) b) •
        Wkp.value k
          (Wkp.compL (isChangeOfVariables_affineIsometryEquiv k g hmaps) (u b))),
    ae_all_iff.mpr hterms] with y h1 h2
  rw [h1]
  exact Finset.sum_congr rfl fun b _ ↦ h2 b

/-- Compatibility of `pullVecAffineWkp` with `sobolevHkVecCastLEL` down to `H¹`. -/
theorem sobolevHkVecCastLEL_pullVecAffineWkp {k : ℕ} (hk : 1 ≤ k)
    {U V : Opens (EuclideanSpace ℝ (Fin d))}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (hUV : (U : Set (EuclideanSpace ℝ (Fin d))) = g ⁻¹' V)
    (u : SobolevHkVec V k) :
    sobolevHkVecCastLEL hk (pullVecAffineWkp k g (hUV ▸ mapsTo_preimage g V) u) =
      pullVecAffineL g hUV (sobolevHkVecCastLEL hk u) := by
  have hmaps : MapsTo g U V := hUV ▸ mapsTo_preimage g V
  have hcov := isChangeOfVariables_affineIsometryEquiv k g hmaps
  refine PiLp.ext fun a ↦ W1p.ext_value (Lp.ext ?_)
  rw [sobolevHkVecCastLEL_apply]
  have hvalL : W1p.value (wkpCastLEL hk (pullVecAffineWkp k g hmaps u a) : W1p volume U 2) =
      Wkp.value k (pullVecAffineWkp k g hmaps u a) := by
    have hv := value_wkpCastLEL hk (pullVecAffineWkp k g hmaps u a)
    rwa [Wkp.value_one] at hv
  rw [hvalL]
  have hvalR : ∀ b : Fin d,
      W1p.value (sobolevHkVecCastLEL hk u b) = Wkp.value k (u b) := fun b ↦ by
    rw [sobolevHkVecCastLEL_apply]
    have hv := value_wkpCastLEL hk (u b)
    rwa [Wkp.value_one] at hv
  filter_upwards [pullVecAffineWkp_value_ae k g hmaps u a,
    pullVecAffineL_value_ae g hUV (sobolevHkVecCastLEL hk u) a] with y h1 h2
  rw [h1, h2]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [hvalR b]

/-- Forward boundary-unflattening shear `Φ_ψ(z) = (z', z_d + ψ(z'))`. -/
def shearFwd (ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  euclideanSplitJoin (tangentialCoord z) (verticalCoord z + ψ (tangentialCoord z))

/-- Inverse boundary-flattening shear `Φ_ψ⁻¹(y) = (y', y_d - ψ(y'))`. -/
def shearInv (ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  euclideanSplitJoin (tangentialCoord y) (verticalCoord y - ψ (tangentialCoord y))

@[simp] theorem shearFwd_zero_profile (z : EuclideanSpace ℝ (Fin d)) :
    shearFwd (fun _ ↦ (0 : ℝ)) z = z := by
  simp [shearFwd]

theorem shearInv_eq_shearFwd_neg (ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    shearInv ψ y = shearFwd (-ψ) y := by
  simp [shearInv, shearFwd, sub_eq_add_neg]

@[simp] theorem tangentialCoord_shearFwd (ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    tangentialCoord (shearFwd ψ z) = tangentialCoord z := by
  simp [shearFwd]

theorem verticalCoord_shearFwd (hd : 0 < d)
    (ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    verticalCoord (shearFwd ψ z) = verticalCoord z + ψ (tangentialCoord z) := by
  simp [shearFwd, hd]

@[simp] theorem tangentialCoord_shearInv (ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    tangentialCoord (shearInv ψ y) = tangentialCoord y := by
  simp [shearInv]

theorem verticalCoord_shearInv (hd : 0 < d)
    (ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    verticalCoord (shearInv ψ y) = verticalCoord y - ψ (tangentialCoord y) := by
  simp [shearInv, hd]

@[simp] theorem shearFwd_shearInv (hd : 0 < d)
    (ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    shearFwd ψ (shearInv ψ y) = y := by
  rw [shearFwd, tangentialCoord_shearInv, verticalCoord_shearInv hd, sub_add_cancel,
    euclideanSplitJoin_tangentialCoord_verticalCoord]

@[simp] theorem shearInv_shearFwd (hd : 0 < d)
    (ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    shearInv ψ (shearFwd ψ z) = z := by
  rw [shearInv, tangentialCoord_shearFwd, verticalCoord_shearFwd hd, add_sub_cancel_right,
    euclideanSplitJoin_tangentialCoord_verticalCoord]

/-- Additive decomposition `shearFwd ψ z = z + ψ(z') • e_{d-1}`. -/
theorem shearFwd_eq_add_smul (hd : 0 < d)
    (ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    shearFwd ψ z =
      z + ψ (tangentialCoord z) •
        EuclideanSpace.single ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ (1 : ℝ) := by
  ext i
  simp only [shearFwd, euclideanSplitJoin_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.single_apply]
  by_cases hi : i.val < d - 1
  · have hne : i ≠ ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    simp [hi, hne]
  · have heq : i = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := by ext; have := i.isLt; simp; omega
    subst heq
    simp [verticalCoord_apply_of_pos hd]

/-- Conjugation identity identifying `shearFwd` with `(TauCeti.graphFlattening ψ hψ).symm`. -/
theorem shearFwd_eq_conj_graphFlattening (hd : 0 < d)
    {ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} (hψ : Continuous ψ)
    (z : EuclideanSpace ℝ (Fin d)) :
    shearFwd ψ z =
      (euclideanSplitEquiv hd).symm
        ((graphFlattening ψ hψ).symm (euclideanSplitEquiv hd z)) := by
  simp [shearFwd, graphFlattening_symm_apply]

/-- Homeomorphism bundled from `shearFwd` and `shearInv`. -/
def shearFwdHomeomorph (hd : 0 < d) {ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ}
    (hψ : Continuous ψ) :
    EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
  ((euclideanSplitEquiv hd).toHomeomorph.trans (graphFlattening ψ hψ).symm).trans
    (euclideanSplitEquiv hd).toHomeomorph.symm

@[simp] theorem shearFwdHomeomorph_apply (hd : 0 < d)
    {ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} (hψ : Continuous ψ)
    (z : EuclideanSpace ℝ (Fin d)) :
    shearFwdHomeomorph hd hψ z = shearFwd ψ z := by
  exact (shearFwd_eq_conj_graphFlattening hd hψ z).symm

@[simp] theorem shearFwdHomeomorph_symm_apply (hd : 0 < d)
    {ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} (hψ : Continuous ψ)
    (y : EuclideanSpace ℝ (Fin d)) :
    (shearFwdHomeomorph hd hψ).symm y = shearInv ψ y := by
  change (euclideanSplitEquiv hd).symm (graphFlattening ψ hψ (euclideanSplitEquiv hd y)) = _
  simp [shearInv, graphFlattening_apply]

/-- `shearFwd ψ` is a proper map when `ψ` is continuous. -/
theorem isProperMap_shearFwd (hd : 0 < d)
    {ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} (hψ : Continuous ψ) :
    IsProperMap (shearFwd ψ) := by
  have heq : shearFwd ψ = ⇑(shearFwdHomeomorph hd hψ) := funext fun z ↦ by simp
  rw [heq]
  exact (shearFwdHomeomorph hd hψ).isProperMap

/-- `shearInv ψ` is a proper map when `ψ` is continuous. -/
theorem isProperMap_shearInv (hd : 0 < d)
    {ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} (hψ : Continuous ψ) :
    IsProperMap (shearInv ψ) := by
  have heq : shearInv ψ = shearFwd (-ψ) := funext fun y ↦ shearInv_eq_shearFwd_neg ψ y
  rw [heq]
  exact isProperMap_shearFwd hd hψ.neg

/-- `shearFwd ψ` preserves Lebesgue volume when `ψ` is continuous. -/
theorem measurePreserving_shearFwd (hd : 0 < d)
    {ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} (hψ : Continuous ψ) :
    MeasurePreserving (shearFwd ψ) volume volume := by
  have h1 : MeasurePreserving (shearFwdHomeomorph hd hψ) volume volume :=
    (euclideanSplitEquiv hd).symm.measurePreserving.comp
      ((measurePreserving_graphFlattening_symm ψ hψ).comp
        (euclideanSplitEquiv hd).measurePreserving)
  convert h1 using 1
  funext z; exact (shearFwdHomeomorph_apply hd hψ z).symm

/-- `shearInv ψ` preserves Lebesgue volume when `ψ` is continuous. -/
theorem measurePreserving_shearInv (hd : 0 < d)
    {ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} (hψ : Continuous ψ) :
    MeasurePreserving (shearInv ψ) volume volume := by
  have heq : shearInv ψ = shearFwd (-ψ) := funext fun y ↦ shearInv_eq_shearFwd_neg ψ y
  rw [heq]
  exact measurePreserving_shearFwd hd hψ.neg

/-- Fréchet derivative of `shearFwd ψ` via conjugation with `graphFlatteningL`. -/
theorem hasFDerivAt_shearFwd (hd : 0 < d)
    {ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} (hψ : Continuous ψ)
    {z : EuclideanSpace ℝ (Fin d)} (hz : DifferentiableAt ℝ ψ (tangentialCoord z)) :
    HasFDerivAt (shearFwd ψ)
      ((euclideanSplitEquiv hd).symm.toContinuousLinearMap.comp
        ((graphFlatteningL (-fderiv ℝ ψ (tangentialCoord z))).toContinuousLinearMap.comp
          (euclideanSplitEquiv hd).toContinuousLinearMap)) z := by
  have hfun : shearFwd ψ =
      fun x ↦ (euclideanSplitEquiv hd).symm
        (graphFlattening (-ψ) hψ.neg (euclideanSplitEquiv hd x)) := by
    funext x
    rw [shearFwd_eq_conj_graphFlattening hd hψ x, graphFlattening_symm]
  rw [hfun]
  have h1 := (euclideanSplitEquiv hd).symm.toContinuousLinearMap.hasFDerivAt
    (x := graphFlattening (-ψ) hψ.neg (euclideanSplitEquiv hd z))
  have hz' : HasFDerivAt (-ψ) (-fderiv ℝ ψ (tangentialCoord z))
      (euclideanSplitEquiv hd z).snd := by
    rw [snd_euclideanSplitEquiv hd z]
    exact hz.hasFDerivAt.neg
  have h2 := hasFDerivAt_graphFlattening hψ.neg hz'
  have h3 := (euclideanSplitEquiv hd).toContinuousLinearMap.hasFDerivAt (x := z)
  exact h1.comp z (h2.comp z h3)

/-- Explicit action of `fderiv ℝ (shearFwd ψ) z` on a vector `v`. -/
theorem fderiv_shearFwd_apply (hd : 0 < d)
    {ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} (hψ : Continuous ψ)
    {z : EuclideanSpace ℝ (Fin d)} (hz : DifferentiableAt ℝ ψ (tangentialCoord z))
    (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (shearFwd ψ) z v =
      v + fderiv ℝ ψ (tangentialCoord z) (tangentialCoord v) •
        EuclideanSpace.single ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ (1 : ℝ) := by
  rw [(hasFDerivAt_shearFwd hd hψ hz).fderiv]
  change (euclideanSplitEquiv hd).symm
      (graphFlatteningL (-fderiv ℝ ψ (tangentialCoord z)) (euclideanSplitEquiv hd v)) = _
  simp only [graphFlatteningL_apply, neg_apply, sub_neg_eq_add, fst_euclideanSplitEquiv,
    snd_euclideanSplitEquiv, euclideanSplitEquiv_symm_apply]
  ext i
  simp only [euclideanSplitJoin_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.single_apply]
  by_cases hi : i.val < d - 1
  · have hne : i ≠ ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    simp [hi, hne]
  · have heq : i = ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := by ext; have := i.isLt; simp; omega
    subst heq
    simp [verticalCoord_apply_of_pos hd]

/-- The Jacobian determinant of `shearFwd ψ` is identically `1`. -/
theorem det_fderiv_shearFwd (hd : 0 < d)
    {ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} (hψ : Continuous ψ)
    {z : EuclideanSpace ℝ (Fin d)} (hz : DifferentiableAt ℝ ψ (tangentialCoord z)) :
    (fderiv ℝ (shearFwd ψ) z).det = 1 := by
  rw [(hasFDerivAt_shearFwd hd hψ hz).fderiv]
  let e := (euclideanSplitEquiv hd).toLinearEquiv
  let G := (graphFlatteningL (-fderiv ℝ ψ (tangentialCoord z))).toLinearEquiv
  have hconj : ((euclideanSplitEquiv hd).symm.toContinuousLinearMap.comp
      ((graphFlatteningL (-fderiv ℝ ψ (tangentialCoord z))).toContinuousLinearMap.comp
        (euclideanSplitEquiv hd).toContinuousLinearMap)).toLinearMap =
      ((e.trans G).trans e.symm).toLinearMap := by
    ext x; rfl
  change LinearMap.det _ = 1
  rw [hconj, ← LinearEquiv.coe_det]
  have hdet := congrArg Units.val (LinearEquiv.det_conj G e.symm)
  simp only [LinearEquiv.symm_symm] at hdet
  rw [hdet, LinearEquiv.coe_det]
  exact det_graphFlatteningL _

/-- Every `C^n` shear (`n ≥ 1`) with bounded derivatives `≤ M` is a `Wkp.IsChangeOfVariables`. -/
theorem isChangeOfVariables_shearFwd (hd : 0 < d) {n : ℕ} (hn : 1 ≤ n)
    {U V : Opens (EuclideanSpace ℝ (Fin d))} {M : ℝ} (_hM0 : 0 ≤ M)
    {ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} (hψ : ContDiff ℝ n ψ)
    (hM : ∀ i, 1 ≤ i → i ≤ n →
      ∀ y' : EuclideanSpace ℝ (Fin (d - 1)), ‖iteratedFDeriv ℝ i ψ y'‖ ≤ M)
    (hmaps : MapsTo (shearFwd ψ) U V) :
    Wkp.IsChangeOfVariables n U V (shearFwd ψ) (1 + M) 1 := by
  let eLast : EuclideanSpace ℝ (Fin d) :=
    EuclideanSpace.single ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ (1 : ℝ)
  let π : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d - 1)) :=
    (WithLp.sndL 2 ℝ ℝ _).comp (euclideanSplitEquiv hd).toContinuousLinearMap
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight eLast
  have hπ_apply : ∀ z, π z = tangentialCoord z := fun z ↦ by
    change (euclideanSplitEquiv hd z).snd = tangentialCoord z
    exact snd_euclideanSplitEquiv hd z
  have hπ_norm : ‖π‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
    simpa [hπ_apply] using norm_tangentialCoord_le z
  have hL_norm : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t ↦ by
    have he : ‖eLast‖ = 1 := by simp [eLast]
    simp [L, norm_smul, he]
  have hdecomp : shearFwd ψ = (fun z ↦ z) + (L ∘ (ψ ∘ π)) := by
    funext z
    simp [shearFwd_eq_add_smul hd ψ z, L, hπ_apply, eLast]
  have hcd_ψπ : ContDiff ℝ n (ψ ∘ π) := hψ.comp π.contDiff
  have hcd_all : ContDiff ℝ n (shearFwd ψ) := by
    rw [hdecomp]
    exact contDiff_id.add (L.contDiff.comp hcd_ψπ)
  have hdiff : Differentiable ℝ ψ :=
    (hψ.of_le (by exact_mod_cast hn)).differentiable one_ne_zero
  have hinj : Function.Injective (shearFwd ψ) :=
    Function.LeftInverse.injective (shearInv_shearFwd hd ψ)
  exact
    { contDiffOn := hcd_all.contDiffOn
      differentiableOn := (hcd_all.of_le (by exact_mod_cast hn)).differentiable
        one_ne_zero |>.differentiableOn
      injOn := hinj.injOn
      mapsTo := hmaps
      norm_iteratedFDeriv_le := fun i hi hin x _ ↦ by
        have h1 : iteratedFDeriv ℝ i (shearFwd ψ) x =
            iteratedFDeriv ℝ i (fun z : EuclideanSpace ℝ (Fin d) ↦ z) x +
              iteratedFDeriv ℝ i (L ∘ (ψ ∘ π)) x := by
          rw [hdecomp]
          exact iteratedFDeriv_add_apply (i := i) contDiff_id.contDiffAt
            ((L.contDiff.comp hcd_ψπ).of_le (by exact_mod_cast hin)).contDiffAt
        have hid : ‖iteratedFDeriv ℝ i (fun z : EuclideanSpace ℝ (Fin d) ↦ z) x‖ ≤ 1 := by
          obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
          rw [← norm_iteratedFDeriv_fderiv]
          have hfd_id : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ z) =
              fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) :=
            funext fun _ ↦ fderiv_fun_id
          rcases j with _ | j
          · simpa [hfd_id] using ContinuousLinearMap.norm_id_le
          · rw [hfd_id, iteratedFDeriv_const_of_ne j.succ_ne_zero]; simp
        have hcomp : ‖iteratedFDeriv ℝ i (L ∘ (ψ ∘ π)) x‖ ≤ M := by
          have hL1 := L.norm_iteratedFDeriv_comp_left (f := ψ ∘ π) (x := x)
            (N := (n : ℕ∞ω)) (n := i) hcd_ψπ.contDiffAt (by exact_mod_cast hin)
          have hπ1 := π.iteratedFDeriv_comp_right hψ x (i := i) (by exact_mod_cast hin)
          have hπ2 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
            (iteratedFDeriv ℝ i ψ (π x)) (fun _ : Fin i ↦ π)
          have hprod : ∏ _ : Fin i, ‖π‖ ≤ (1 : ℝ) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            exact pow_le_one₀ (norm_nonneg _) hπ_norm
          have hψM : ‖iteratedFDeriv ℝ i ψ (π x)‖ ≤ M := hM i hi hin (π x)
          have h2 : ‖iteratedFDeriv ℝ i (ψ ∘ π) x‖ ≤ M := by
            rw [hπ1]
            exact hπ2.trans ((mul_le_mul_of_nonneg_left hprod (norm_nonneg _)).trans_eq
              (mul_one _) |>.trans hψM)
          exact hL1.trans ((mul_le_mul hL_norm h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul M))
        rw [h1]
        exact (norm_add_le _ _).trans (add_le_add hid hcomp)
      pos := one_pos
      le_abs_det := fun x _ ↦ by
        rw [det_fderiv_shearFwd hd hψ.continuous (hdiff (tangentialCoord x)), abs_one] }

/-- Inverse shear `shearInv ψ` is also a `Wkp.IsChangeOfVariables`. -/
theorem isChangeOfVariables_shearInv (hd : 0 < d) {n : ℕ} (hn : 1 ≤ n)
    {U V : Opens (EuclideanSpace ℝ (Fin d))} {M : ℝ} (hM0 : 0 ≤ M)
    {ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} (hψ : ContDiff ℝ n ψ)
    (hM : ∀ i, 1 ≤ i → i ≤ n →
      ∀ y' : EuclideanSpace ℝ (Fin (d - 1)), ‖iteratedFDeriv ℝ i ψ y'‖ ≤ M)
    (hmaps : MapsTo (shearInv ψ) U V) :
    Wkp.IsChangeOfVariables n U V (shearInv ψ) (1 + M) 1 := by
  have heq : shearInv ψ = shearFwd (-ψ) := funext fun y ↦ shearInv_eq_shearFwd_neg ψ y
  rw [heq] at hmaps ⊢
  refine isChangeOfVariables_shearFwd hd hn hM0 hψ.neg (fun i hi hin y' ↦ ?_) hmaps
  rw [iteratedFDeriv_neg_apply, norm_neg]
  exact hM i hi hin y'

/-- Componentwise pullback of `SobolevH1Vec` along a `C^1` shear `shearFwd ψ`. -/
def pullVecShearW1p (hd : 0 < d) {U V : Opens (EuclideanSpace ℝ (Fin d))}
    {M : ℝ} (hM0 : 0 ≤ M) {ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ}
    (hψ : ContDiff ℝ (1 : ℕ) ψ)
    (hM : ∀ y' : EuclideanSpace ℝ (Fin (d - 1)), ‖iteratedFDeriv ℝ 1 ψ y'‖ ≤ M)
    (hmaps : MapsTo (shearFwd ψ) U V) (u : SobolevH1Vec V) : SobolevH1Vec U :=
  let hcov := isChangeOfVariables_shearFwd hd le_rfl hM0 hψ
    (fun i hi hin y' ↦ by obtain rfl : i = 1 := (by omega); exact hM y') hmaps
  WithLp.toLp 2 fun a : Fin d ↦
    W1p.compL (shearFwd ψ) (by simp) hcov.differentiableOn hcov.injOn hcov.mapsTo
      (fun x hx ↦ hcov.norm_fderiv_le x hx) hcov.pos hcov.le_abs_det (u a)

@[simp] theorem pullVecShearW1p_apply (hd : 0 < d) {U V : Opens (EuclideanSpace ℝ (Fin d))}
    {M : ℝ} (hM0 : 0 ≤ M) {ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ}
    (hψ : ContDiff ℝ (1 : ℕ) ψ)
    (hM : ∀ y' : EuclideanSpace ℝ (Fin (d - 1)), ‖iteratedFDeriv ℝ 1 ψ y'‖ ≤ M)
    (hmaps : MapsTo (shearFwd ψ) U V) (u : SobolevH1Vec V) (a : Fin d) :
    pullVecShearW1p hd hM0 hψ hM hmaps u a =
      let hcov := isChangeOfVariables_shearFwd hd le_rfl hM0 hψ
        (fun i hi hin y' ↦ by obtain rfl : i = 1 := (by omega); exact hM y') hmaps
      W1p.compL (shearFwd ψ) (by simp) hcov.differentiableOn hcov.injOn hcov.mapsTo
        (fun x hx ↦ hcov.norm_fderiv_le x hx) hcov.pos hcov.le_abs_det (u a) := by rfl

/-- Componentwise pullback of `SobolevHkVec` along a `Wkp.IsChangeOfVariables` map. -/
def pullVecWkp (k : ℕ) {U V : Opens (EuclideanSpace ℝ (Fin d))} {Φ : EuclideanSpace ℝ (Fin d) →
    EuclideanSpace ℝ (Fin d)} {L c : ℝ}
    (hΦ : Wkp.IsChangeOfVariables k U V Φ L c) (u : SobolevHkVec V k) : SobolevHkVec U k :=
  WithLp.toLp 2 fun a : Fin d ↦ Wkp.compL hΦ (u a)

@[simp] theorem pullVecWkp_apply (k : ℕ) {U V : Opens (EuclideanSpace ℝ (Fin d))}
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L c : ℝ}
    (hΦ : Wkp.IsChangeOfVariables k U V Φ L c) (u : SobolevHkVec V k) (a : Fin d) :
    pullVecWkp k hΦ u a = Wkp.compL hΦ (u a) := by rfl

/-- Compatibility of `pullVecWkp` with `sobolevHkVecCastLEL` down to `H¹`. -/
theorem sobolevHkVecCastLEL_pullVecWkp {k : ℕ} (hk : 1 ≤ k)
    {U V : Opens (EuclideanSpace ℝ (Fin d))}
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L c : ℝ}
    (hΦ : Wkp.IsChangeOfVariables k U V Φ L c) (u : SobolevHkVec V k) :
    sobolevHkVecCastLEL hk (pullVecWkp k hΦ u) =
      WithLp.toLp 2 fun a : Fin d ↦
        W1p.compL (L := L) Φ (by simp) hΦ.differentiableOn hΦ.injOn hΦ.mapsTo
          (fun x hx ↦ by
            simpa only [norm_iteratedFDeriv_one] using hΦ.norm_iteratedFDeriv_le 1 le_rfl hk x hx)
          hΦ.pos hΦ.le_abs_det (sobolevHkVecCastLEL hk u a : W1p volume V 2) := by
  refine PiLp.ext fun a ↦ W1p.ext_value (Lp.ext ?_)
  let ua : W1p volume V 2 := sobolevHkVecCastLEL hk u a
  have hvalL : W1p.value (sobolevHkVecCastLEL hk (pullVecWkp k hΦ u) a : W1p volume U 2) =
      Wkp.value k (Wkp.compL hΦ (u a)) := by
    rw [sobolevHkVecCastLEL_apply, pullVecWkp_apply]
    have hv := value_wkpCastLEL hk (Wkp.compL hΦ (u a))
    rwa [Wkp.value_one] at hv
  have hvalR : W1p.value ua = Wkp.value k (u a) := by
    have hua : ua = (wkpCastLEL hk (u a) : W1p volume V 2) := sobolevHkVecCastLEL_apply hk u a
    rw [hua]
    have hv := value_wkpCastLEL hk (u a)
    rwa [Wkp.value_one] at hv
  have hL : (W1p.value (sobolevHkVecCastLEL hk (pullVecWkp k hΦ u) a : W1p volume U 2) :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (U : Set _)]
      fun x ↦ Wkp.value k (u a) (Φ x) := by
    rw [hvalL]
    exact Wkp.value_compL_ae hΦ (u a)
  have hR : (W1p.value (W1p.compL (L := L) Φ (by simp) hΦ.differentiableOn hΦ.injOn hΦ.mapsTo
        (fun x hx ↦ by
          simpa only [norm_iteratedFDeriv_one] using hΦ.norm_iteratedFDeriv_le 1 le_rfl hk x hx)
        hΦ.pos hΦ.le_abs_det ua) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (U : Set _)] fun x ↦ Wkp.value k (u a) (Φ x) := by
    filter_upwards [W1p.value_compL_ae (L := L) Φ (by simp) hΦ.differentiableOn hΦ.injOn hΦ.mapsTo
      (fun x hx ↦ by
        simpa only [norm_iteratedFDeriv_one] using hΦ.norm_iteratedFDeriv_le 1 le_rfl hk x hx)
      hΦ.pos hΦ.le_abs_det ua] with x hx
    rw [hx, hvalR]
  exact hL.trans hR.symm

end ShearGeometry

/-! ### Section 2: Elasticity Bilinear Form Transfer and Chart Neighborhoods -/

section ShearElasticity

variable {d : ℕ}

/-- Componentwise restriction of `SobolevH1Vec` to an open subset `Ω₀ ≤ Ω`. -/
def restrictVecH1 {Ω₀ Ω : Opens (EuclideanSpace ℝ (Fin d))} (hsub : Ω₀ ≤ Ω)
    (u : SobolevH1Vec Ω) : SobolevH1Vec Ω₀ :=
  WithLp.toLp 2 fun a : Fin d ↦ W1p.restrictL hsub (u a)

@[simp] theorem restrictVecH1_apply {Ω₀ Ω : Opens (EuclideanSpace ℝ (Fin d))} (hsub : Ω₀ ≤ Ω)
    (u : SobolevH1Vec Ω) (a : Fin d) :
    restrictVecH1 hsub u a = W1p.restrictL hsub (u a) := by rfl

/-- Componentwise restriction of `SobolevHkVec` to an open subset `Ω₀ ≤ Ω`. -/
def restrictVecHk (k : ℕ) {Ω₀ Ω : Opens (EuclideanSpace ℝ (Fin d))} (hsub : Ω₀ ≤ Ω)
    (u : SobolevHkVec Ω k) : SobolevHkVec Ω₀ k :=
  WithLp.toLp 2 fun a : Fin d ↦ Wkp.restrictL hsub k (u a)

@[simp] theorem restrictVecHk_apply (k : ℕ) {Ω₀ Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hsub : Ω₀ ≤ Ω) (u : SobolevHkVec Ω k) (a : Fin d) :
    restrictVecHk k hsub u a = Wkp.restrictL hsub k (u a) := by rfl

/-- `restrictVecHk` commutes with `sobolevHkVecCastLEL`. -/
theorem sobolevHkVecCastLEL_restrictVecHk {k : ℕ} (hk : 1 ≤ k)
    {Ω₀ Ω : Opens (EuclideanSpace ℝ (Fin d))} (hsub : Ω₀ ≤ Ω)
    (u : SobolevHkVec Ω k) :
    sobolevHkVecCastLEL hk (restrictVecHk k hsub u) =
      restrictVecH1 hsub (sobolevHkVecCastLEL hk u) := by
  refine PiLp.ext fun a ↦ W1p.ext_value (Lp.ext ?_)
  have hL : W1p.value (sobolevHkVecCastLEL hk (restrictVecHk k hsub u) a) =
      Wkp.value k (Wkp.restrictL hsub k (u a)) := by
    rw [sobolevHkVecCastLEL_apply, restrictVecHk_apply]
    have hv := value_wkpCastLEL hk (Wkp.restrictL hsub k (u a))
    rwa [Wkp.value_one] at hv
  have hR1 : W1p.value (restrictVecH1 hsub (sobolevHkVecCastLEL hk u) a) =
      W1p.value (W1p.restrictL hsub (sobolevHkVecCastLEL hk u a)) := rfl
  have hR : W1p.value (sobolevHkVecCastLEL hk u a) = Wkp.value k (u a) := by
    rw [sobolevHkVecCastLEL_apply]
    have hv := value_wkpCastLEL hk (u a)
    rwa [Wkp.value_one] at hv
  rw [hL, hR1]
  filter_upwards [Wkp.value_restrictL_ae hsub k (u a),
    W1p.value_restrictL_ae hsub (sobolevHkVecCastLEL hk u a)] with x h1 h2
  rw [h1, h2, hR]

private lemma setIntegral_eq_of_ae_zero_outside {Ω₀ Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hsub : Ω₀ ≤ Ω) {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      x ∉ (Ω₀ : Set (EuclideanSpace ℝ (Fin d))) → F x = 0) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), F x =
      ∫ x in (Ω₀ : Set (EuclideanSpace ℝ (Fin d))), F x := by
  have hsplit : (Ω₀ : Set (EuclideanSpace ℝ (Fin d))) =
      (Ω₀ : Set (EuclideanSpace ℝ (Fin d))) ∩ (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    (Set.inter_eq_left.mpr (SetLike.coe_subset_coe.mpr hsub)).symm
  rw [hsplit, ← Measure.restrict_restrict Ω₀.isOpen.measurableSet,
    ← integral_indicator Ω₀.isOpen.measurableSet]
  refine integral_congr_ae ?_
  filter_upwards [hF] with x hx
  by_cases hx₀ : x ∈ (Ω₀ : Set (EuclideanSpace ℝ (Fin d)))
  · rw [indicator_of_mem hx₀]
  · rw [indicator_of_notMem hx₀, hx hx₀]

private lemma inner_L2_real {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : Lp ℝ 2 μ) : ⟪f, g⟫_ℝ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])

private lemma elastic_comb_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (c₁ c₂ : ℝ)
    (A B : PiLp 2 fun _ : Fin d ↦ PiLp 2 fun _ : Fin d ↦ Lp ℝ 2 μ)
    (D₁ D₂ : Lp ℝ 2 μ)
    (F G : Fin d → Fin d → α → ℝ) (P Q : α → ℝ)
    (hA : ∀ a j, (A a j : α → ℝ) =ᵐ[μ] F a j)
    (hB : ∀ a j, (B a j : α → ℝ) =ᵐ[μ] G a j)
    (hD₁ : (D₁ : α → ℝ) =ᵐ[μ] P) (hD₂ : (D₂ : α → ℝ) =ᵐ[μ] Q) :
    c₁ * ⟪A, B⟫_ℝ + c₂ * ⟪D₁, D₂⟫_ℝ =
      ∫ x, (c₁ * (∑ a : Fin d, ∑ j : Fin d, F a j x * G a j x) + c₂ * P x * Q x) ∂μ := by
  have hint : ∀ a j : Fin d, Integrable (fun x ↦ A a j x * B a j x) μ := fun a j ↦
    (Lp.memLp (A a j)).integrable_mul (Lp.memLp (B a j))
  have hS_int : Integrable (fun x ↦ ∑ a : Fin d, ∑ j : Fin d, A a j x * B a j x) μ :=
    integrable_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hint a j
  have hD_int : Integrable (fun x ↦ D₁ x * D₂ x) μ := (Lp.memLp D₁).integrable_mul (Lp.memLp D₂)
  have hAB : ⟪A, B⟫_ℝ = ∫ x, (∑ a : Fin d, ∑ j : Fin d, A a j x * B a j x) ∂μ := by
    rw [integral_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hint a j,
      PiLp.inner_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint a j, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ ↦ inner_L2_real (A a j) (B a j)
  rw [hAB, inner_L2_real D₁ D₂, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hS_int.const_mul c₁) (hD_int.const_mul c₂)]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.mpr fun a ↦ ae_all_iff.mpr (hA a),
    ae_all_iff.mpr fun a ↦ ae_all_iff.mpr (hB a), hD₁, hD₂] with x h1 h2 h3 h4
  refine congrArg₂ (· + ·) ?_ (by rw [h3, h4, ← mul_assoc])
  exact congrArg (c₁ * ·) (Finset.sum_congr rfl fun a _ ↦
    Finset.sum_congr rfl fun j _ ↦ by rw [h1 a j, h2 a j])

private lemma sobolevSymmStrainL_ae {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : SobolevH1Vec Ω) (a j : Fin d) :
    (sobolevSymmStrainL u a j : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ (1 / 2 : ℝ) * (w1pPartialDerivL j (u a) x + w1pPartialDerivL a (u j) x) := by
  rw [sobolevSymmStrainL_apply]
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ)
      (w1pPartialDerivL j (u a) + w1pPartialDerivL a (u j)),
    Lp.coeFn_add (w1pPartialDerivL j (u a)) (w1pPartialDerivL a (u j))] with x h1 h2
  simp only [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.add_apply]

/-- Pointwise integral expansion of `isotropicElasticBilin` in terms of `w1pPartialDerivL`. -/
theorem isotropicElasticBilin_eq_integral {Ω : Opens (EuclideanSpace ℝ (Fin d))} (μ lam : ℝ)
    (u v : SobolevH1Vec Ω) :
    isotropicElasticBilin μ lam u v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (2 * μ * (∑ a : Fin d, ∑ j : Fin d,
          ((1 / 2 : ℝ) * (w1pPartialDerivL j (u a) x + w1pPartialDerivL a (u j) x)) *
          ((1 / 2 : ℝ) * (w1pPartialDerivL j (v a) x + w1pPartialDerivL a (v j) x))) +
        lam * (∑ a : Fin d, w1pPartialDerivL a (u a) x) *
          (∑ a : Fin d, w1pPartialDerivL a (v a) x)) := by
  rw [isotropicElasticBilin_apply]
  exact elastic_comb_integral (2 * μ) lam (sobolevSymmStrainL u) (sobolevSymmStrainL v)
    (sobolevDivL u) (sobolevDivL v) _ _ _ _
    (sobolevSymmStrainL_ae u) (sobolevSymmStrainL_ae v)
    (by rw [sobolevDivL_apply]; exact Lp.coeFn_fun_finsetSum Finset.univ _)
    (by rw [sobolevDivL_apply]; exact Lp.coeFn_fun_finsetSum Finset.univ _)

/-- If `∇v = 0` a.e. outside `Ω₀ ≤ Ω`, then `isotropicElasticBilin` localizes to `Ω₀`. -/
theorem isotropicElasticBilin_eq_restrict {Ω₀ Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hsub : Ω₀ ≤ Ω) (μ lam : ℝ) (u v : SobolevH1Vec Ω)
    (hv0 : ∀ a : Fin d, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      x ∉ (Ω₀ : Set (EuclideanSpace ℝ (Fin d))) → W1p.gradient (v a) x = 0) :
    isotropicElasticBilin μ lam u v =
      isotropicElasticBilin μ lam (restrictVecH1 hsub u) (restrictVecH1 hsub v) := by
  rw [isotropicElasticBilin_eq_integral, isotropicElasticBilin_eq_integral]
  have hzero : ∀ᵐ x ∂volume.restrict (Ω : Set _), x ∉ (Ω₀ : Set _) →
      (2 * μ * (∑ a : Fin d, ∑ j : Fin d,
          ((1 / 2 : ℝ) * (w1pPartialDerivL j (u a) x + w1pPartialDerivL a (u j) x)) *
          ((1 / 2 : ℝ) * (w1pPartialDerivL j (v a) x + w1pPartialDerivL a (v j) x))) +
        lam * (∑ a : Fin d, w1pPartialDerivL a (u a) x) *
          (∑ a : Fin d, w1pPartialDerivL a (v a) x)) = 0 := by
    filter_upwards [ae_all_iff.mpr hv0,
      ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun j ↦ w1pPartialDerivL_apply_ae j (v a)]
      with x hx0 hdv hxnot
    have hvd : ∀ a j, w1pPartialDerivL j (v a) x = 0 := fun a j ↦ by
      rw [hdv a j, hx0 a hxnot, inner_zero_left]
    simp [hvd]
  rw [setIntegral_eq_of_ae_zero_outside hsub hzero]
  refine integral_congr_ae ?_
  have hdu : ∀ a j : Fin d,
      (w1pPartialDerivL j (u a) : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict (Ω₀ : Set _)]
          w1pPartialDerivL j (restrictVecH1 hsub u a) := fun a j ↦ by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hsub)
        (w1pPartialDerivL_apply_ae j (u a)),
      w1pPartialDerivL_apply_ae j (restrictVecH1 hsub u a),
      W1p.gradient_restrictL_ae hsub (u a)] with x h1 h2 h3
    rw [h1, h2, restrictVecH1_apply, h3]
  have hdv : ∀ a j : Fin d,
      (w1pPartialDerivL j (v a) : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict (Ω₀ : Set _)]
          w1pPartialDerivL j (restrictVecH1 hsub v a) := fun a j ↦ by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hsub)
        (w1pPartialDerivL_apply_ae j (v a)),
      w1pPartialDerivL_apply_ae j (restrictVecH1 hsub v a),
      W1p.gradient_restrictL_ae hsub (v a)] with x h1 h2 h3
    rw [h1, h2, restrictVecH1_apply, h3]
  filter_upwards [ae_all_iff.mpr fun a ↦ ae_all_iff.mpr (hdu a),
    ae_all_iff.mpr fun a ↦ ae_all_iff.mpr (hdv a)] with x hu hv
  simp only [hu, hv]

/-- If `v = 0` a.e. outside `Ω₀ ≤ Ω`, then `⟪f, sobolevH1VecValueL v⟫` localizes to `Ω₀`. -/
theorem inner_sobolevH1VecValueL_eq_restrict {Ω₀ Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hsub : Ω₀ ≤ Ω) (f : SobolevHkVec Ω 0) (v : SobolevH1Vec Ω)
    (hv0 : ∀ a : Fin d, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      x ∉ (Ω₀ : Set (EuclideanSpace ℝ (Fin d))) → W1p.value (v a) x = 0) :
    ⟪f, sobolevH1VecValueL v⟫_ℝ =
      ∫ x in (Ω₀ : Set (EuclideanSpace ℝ (Fin d))),
        ∑ a : Fin d, Wkp.value 0 (f a) x * W1p.value (restrictVecH1 hsub v a) x := by
  have hint_fv : ∀ a : Fin d, Integrable
      (fun x ↦ Wkp.value 0 (f a) x * W1p.value (v a) x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := fun a ↦
    (Lp.memLp (Wkp.value 0 (f a))).integrable_mul (Lp.memLp (W1p.value (v a)))
  have hval : ⟪f, sobolevH1VecValueL v⟫_ℝ =
      ∫ x in (Ω : Set _), ∑ a : Fin d, Wkp.value 0 (f a) x * W1p.value (v a) x := by
    rw [PiLp.inner_apply]
    simp_rw [sobolevH1VecValueL_apply, L2.inner_def, RCLike.inner_apply, conj_trivial]
    rw [integral_finsetSum Finset.univ fun a _ ↦ hint_fv a]
    refine Finset.sum_congr rfl fun a _ ↦ integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Wkp.value_zero, mul_comm]
  rw [hval, setIntegral_eq_of_ae_zero_outside hsub (by
    filter_upwards [ae_all_iff.mpr hv0] with x hx hx₀
    exact Finset.sum_eq_zero fun a _ ↦ by rw [hx a hx₀, mul_zero])]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.mpr fun a ↦ W1p.value_restrictL_ae hsub (v a)] with x hx
  exact Finset.sum_congr rfl fun a _ ↦ by rw [restrictVecH1_apply, hx a]

/-- Covariant orthogonal change-of-variables identity for `L²` vector inner products. -/
theorem integral_dot_pullVecAffine {U V : Opens (EuclideanSpace ℝ (Fin d))}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (hUV : (U : Set (EuclideanSpace ℝ (Fin d))) = g ⁻¹' V)
    (f : Fin d → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : SobolevH1Vec V) :
    (∫ x in (V : Set (EuclideanSpace ℝ (Fin d))), ∑ a : Fin d, f a x * W1p.value (v a) x) =
      ∫ y in (U : Set (EuclideanSpace ℝ (Fin d))),
        ∑ a : Fin d,
          (∑ b : Fin d, g.linearIsometryEquiv (EuclideanSpace.single a (1 : ℝ)) b * f b (g y)) *
            W1p.value (pullVecAffineL g hUV v a) y := by
  have hcov := g.measurePreserving.setIntegral_preimage_emb g.toHomeomorph.measurableEmbedding
    (fun x ↦ ∑ a : Fin d, f a x * W1p.value (v a) x) (V : Set (EuclideanSpace ℝ (Fin d)))
  rw [← hUV] at hcov
  rw [← hcov]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.mpr fun a ↦ pullVecAffineL_value_ae g hUV v a] with y hv
  let Q := g.linearIsometryEquiv
  have hcol : ∀ b c : Fin d,
      (∑ a : Fin d, Q (EuclideanSpace.single a 1) b * Q (EuclideanSpace.single a 1) c) =
        if b = c then 1 else 0 := fun b c ↦ by
    have hcoord : ∀ a k : Fin d,
        Q (EuclideanSpace.single a 1) k = Q.symm (EuclideanSpace.single k 1) a := fun a k ↦ by
      have h1 : Q (EuclideanSpace.single a 1) k =
          ⟪Q (EuclideanSpace.single a 1), EuclideanSpace.single k 1⟫_ℝ := by
        simp [EuclideanSpace.inner_single_right]
      have h2 := Q.inner_map_map (EuclideanSpace.single a 1) (Q.symm (EuclideanSpace.single k 1))
      rw [Q.apply_symm_apply, EuclideanSpace.inner_single_left, map_one, one_mul] at h2
      exact h1.trans h2
    simp_rw [hcoord]
    have h := Q.symm.inner_map_map (EuclideanSpace.single b 1) (EuclideanSpace.single c 1)
    rw [PiLp.inner_apply, EuclideanSpace.inner_single_left] at h
    simp only [RCLike.inner_apply, conj_trivial, map_one, one_mul, PiLp.single_apply] at h
    simpa only [mul_comm, eq_comm] using h
  simp_rw [hv, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs =>
    arg 2; ext b
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hterm : ∀ c : Fin d,
      (∑ a : Fin d, Q (EuclideanSpace.single a 1) b * f b (g y) *
          (Q (EuclideanSpace.single a 1) c * W1p.value (v c) (g y))) =
        (if b = c then (1 : ℝ) else 0) * (f b (g y) * W1p.value (v c) (g y)) := fun c ↦ by
    rw [← hcol b c, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  have hsum_eq : (∑ c : Fin d, ∑ a : Fin d,
      g.linearIsometryEquiv (EuclideanSpace.single a 1) b * f b (g y) *
        (g.linearIsometryEquiv (EuclideanSpace.single a 1) c * W1p.value (v c) (g y))) =
      ∑ c : Fin d, (if b = c then (1 : ℝ) else 0) * (f b (g y) * W1p.value (v c) (g y)) :=
    Finset.sum_congr rfl fun c _ ↦ hterm c
  rw [hsum_eq]
  simp [ite_mul]

/-- Chain rule for `∂_j u (shearFwd ψ z)` via `shearJacEntry` and `∂_m (u ∘ shearFwd ψ) z`. -/
theorem w1pPartialDerivL_comp_shearFwd_ae (hd : 0 < d)
    {U V : Opens (EuclideanSpace ℝ (Fin d))} {M : ℝ} (hM0 : 0 ≤ M)
    {ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} (hψ : ContDiff ℝ (1 : ℕ) ψ)
    (hM : ∀ y' : EuclideanSpace ℝ (Fin (d - 1)), ‖iteratedFDeriv ℝ 1 ψ y'‖ ≤ M)
    (hmaps : MapsTo (shearFwd ψ) U V) (u : W1p volume V 2) (j : Fin d) :
    let hcov := isChangeOfVariables_shearFwd hd le_rfl hM0 hψ
      (fun i hi hin y' ↦ by obtain rfl : i = 1 := (by omega); exact hM y') hmaps
    let uf := W1p.compL (shearFwd ψ) (by simp) hcov.differentiableOn hcov.injOn hcov.mapsTo
      (fun x hx ↦ hcov.norm_fderiv_le x hx) hcov.pos hcov.le_abs_det u
    (fun z ↦ w1pPartialDerivL j u (shearFwd ψ z))
      =ᵐ[volume.restrict (U : Set (EuclideanSpace ℝ (Fin d)))]
        fun z ↦ ∑ m : Fin d, shearJacEntry hd ψ z j m * w1pPartialDerivL m uf z := by
  intro hcov uf
  have hdiff : Differentiable ℝ ψ := hψ.differentiable one_ne_zero
  have hpd_u : ∀ᵐ z ∂volume.restrict (U : Set _),
      w1pPartialDerivL j u (shearFwd ψ z) =
        ⟪W1p.gradient u (shearFwd ψ z), EuclideanSpace.single j (1 : ℝ)⟫_ℝ :=
    hcov.ae_comp (w1pPartialDerivL_apply_ae j u)
  have hgrad := W1p.gradient_compL_ae (shearFwd ψ) (by simp) hcov.differentiableOn hcov.injOn
    hcov.mapsTo (fun x hx ↦ hcov.norm_fderiv_le x hx) hcov.pos hcov.le_abs_det u
  filter_upwards [hpd_u, hgrad,
    ae_all_iff.mpr fun m ↦ w1pPartialDerivL_apply_ae m uf] with z h1 h2 h3
  let eLast : EuclideanSpace ℝ (Fin d) :=
    EuclideanSpace.single ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ (1 : ℝ)
  let w : EuclideanSpace ℝ (Fin d) :=
    EuclideanSpace.single j (1 : ℝ) - shearProfileDeriv ψ z j • eLast
  have htang_single :
      fderiv ℝ ψ (tangentialCoord z) (tangentialCoord (EuclideanSpace.single j (1 : ℝ))) =
        shearProfileDeriv ψ z j := by
    rw [shearProfileDeriv_def]
    split_ifs with hj
    · congr 1
      ext i
      simp only [tangentialCoord_apply, PiLp.single_apply, Fin.ext_iff]
    · have hzero : tangentialCoord (EuclideanSpace.single j (1 : ℝ)) = 0 := by
        ext i
        simp only [tangentialCoord_apply, PiLp.single_apply, PiLp.zero_apply]
        split_ifs with heq
        · exfalso; have := congrArg Fin.val heq; simp at this; omega
        · rfl
      rw [hzero, map_zero]
  have hDw : fderiv ℝ (shearFwd ψ) z w = EuclideanSpace.single j (1 : ℝ) := by
    rw [fderiv_shearFwd_apply hd hψ.continuous (hdiff (tangentialCoord z)) w]
    have htw : tangentialCoord w = tangentialCoord (EuclideanSpace.single j (1 : ℝ)) := by
      ext i
      have hne : (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le d 1)⟩ : Fin d) ≠
          ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp only [w, eLast, tangentialCoord_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.single_apply, hne, ↓reduceIte, mul_zero, sub_zero]
    rw [htw, htang_single]
    simp [w, eLast]
  have hinner : ⟪W1p.gradient u (shearFwd ψ z), EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
      ⟪W1p.gradient uf z, w⟫_ℝ := by
    rw [← hDw, h2, ContinuousLinearMap.adjoint_inner_left]
  rw [h1, hinner, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [h3 m, RCLike.inner_apply, conj_trivial, EuclideanSpace.inner_single_right, conj_trivial,
    one_mul]
  have hwm : w m = shearJacEntry hd ψ z j m := by
    rw [shearJacEntry_def]
    simp only [w, eLast, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
      mul_ite, mul_one, mul_zero, eq_comm (a := m) (b := j)]
  rw [hwm, mul_comm]

/-- Transfer of `isotropicElasticBilin` under `shearFwd ψ` to `lameShearCoeff`. -/
theorem isotropicElasticBilin_eq_lameShearCoeff (hd : 0 < d) (μ lam : ℝ)
    {U V : Opens (EuclideanSpace ℝ (Fin d))} {M : ℝ} (hM0 : 0 ≤ M)
    {ψ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} (hψ : ContDiff ℝ (1 : ℕ) ψ)
    (hM : ∀ y' : EuclideanSpace ℝ (Fin (d - 1)), ‖iteratedFDeriv ℝ 1 ψ y'‖ ≤ M)
    (hUV : (U : Set (EuclideanSpace ℝ (Fin d))) = shearFwd ψ ⁻¹' V)
    (u v : SobolevH1Vec V) :
    let hmaps : MapsTo (shearFwd ψ) U V := hUV ▸ mapsTo_preimage (shearFwd ψ) V
    let uf := pullVecShearW1p hd hM0 hψ hM hmaps u
    let vf := pullVecShearW1p hd hM0 hψ hM hmaps v
    isotropicElasticBilin μ lam u v =
      ∫ z in (U : Set (EuclideanSpace ℝ (Fin d))),
        ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
          lameShearCoeff hd μ lam ψ z a α b β *
            w1pPartialDerivL α (vf a) z * w1pPartialDerivL β (uf b) z := by
  intro hmaps uf vf
  rw [isotropicElasticBilin_symm, isotropicElasticBilin_eq_integral]
  have hmp_emb : MeasurableEmbedding (shearFwd ψ) := by
    have heq : shearFwd ψ = ⇑(shearFwdHomeomorph hd hψ.continuous) :=
      funext fun z ↦ (shearFwdHomeomorph_apply hd hψ.continuous z).symm
    rw [heq]
    exact (shearFwdHomeomorph hd hψ.continuous).measurableEmbedding
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    2 * μ * (∑ a : Fin d, ∑ j : Fin d,
      ((1 / 2 : ℝ) * (w1pPartialDerivL j (v a) x + w1pPartialDerivL a (v j) x)) *
      ((1 / 2 : ℝ) * (w1pPartialDerivL j (u a) x + w1pPartialDerivL a (u j) x))) +
    lam * (∑ a : Fin d, w1pPartialDerivL a (v a) x) *
      (∑ a : Fin d, w1pPartialDerivL a (u a) x)
  have hcov : (∫ z in (U : Set _), F (shearFwd ψ z)) = ∫ x in (V : Set _), F x := by
    have h1 := (measurePreserving_shearFwd hd hψ.continuous).setIntegral_preimage_emb hmp_emb F
      (V : Set (EuclideanSpace ℝ (Fin d)))
    rwa [← hUV] at h1
  change (∫ x in (V : Set _), F x) = _
  rw [← hcov]
  have hu_ae : ∀ a j : Fin d, (fun z ↦ w1pPartialDerivL j (u a) (shearFwd ψ z))
      =ᵐ[volume.restrict (U : Set _)]
        fun z ↦ ∑ m : Fin d, shearJacEntry hd ψ z j m * w1pPartialDerivL m (uf a) z :=
    fun a j ↦ by
      simpa only [uf, pullVecShearW1p_apply] using
        w1pPartialDerivL_comp_shearFwd_ae hd hM0 hψ hM hmaps (u a) j
  have hv_ae : ∀ a j : Fin d, (fun z ↦ w1pPartialDerivL j (v a) (shearFwd ψ z))
      =ᵐ[volume.restrict (U : Set _)]
        fun z ↦ ∑ m : Fin d, shearJacEntry hd ψ z j m * w1pPartialDerivL m (vf a) z :=
    fun a j ↦ by
      simpa only [vf, pullVecShearW1p_apply] using
        w1pPartialDerivL_comp_shearFwd_ae hd hM0 hψ hM hmaps (v a) j
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.mpr fun a ↦ ae_all_iff.mpr (hu_ae a),
    ae_all_iff.mpr fun a ↦ ae_all_iff.mpr (hv_ae a)] with z hu hv
  have hform : lameShearForm hd μ lam ψ z
        (fun a m ↦ w1pPartialDerivL m (vf a) z)
        (fun a m ↦ w1pPartialDerivL m (uf a) z) = F (shearFwd ψ z) := by
    rw [lameShearForm_def]
    dsimp only [F]
    simp only [hu, hv]
  rw [← hform]
  exact lameShearForm_eq_sum_coeff hd μ lam ψ z _ _

/-- Zero-profile specialization of `isotropicElasticBilin_eq_lameShearCoeff`. -/
theorem isotropicElasticBilin_eq_lameShearCoeff_zero (hd : 0 < d) (μ lam : ℝ)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u v : SobolevH1Vec Ω) :
    isotropicElasticBilin μ lam u v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ∑ a : Fin d, ∑ α : Fin d, ∑ b : Fin d, ∑ β : Fin d,
          lameShearCoeff hd μ lam (fun _ ↦ 0) x a α b β *
            w1pPartialDerivL α (v a) x * w1pPartialDerivL β (u b) x := by
  have hUV : (Ω : Set (EuclideanSpace ℝ (Fin d))) = shearFwd (fun _ ↦ (0 : ℝ)) ⁻¹' Ω := by
    ext x; simp
  have hM : ∀ y' : EuclideanSpace ℝ (Fin (d - 1)),
      ‖iteratedFDeriv ℝ 1 (fun _ : EuclideanSpace ℝ (Fin (d - 1)) ↦ (0 : ℝ)) y'‖ ≤ 0 := fun y' ↦ by
    rw [norm_iteratedFDeriv_one, fderiv_const_apply, norm_zero]
  have hmaps : MapsTo (shearFwd (fun _ : EuclideanSpace ℝ (Fin (d - 1)) ↦ (0 : ℝ)))
      (Ω : Set (EuclideanSpace ℝ (Fin d))) (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    fun x hx ↦ by simpa using hx
  have hres := isotropicElasticBilin_eq_lameShearCoeff hd μ lam le_rfl
    (contDiff_const : ContDiff ℝ (1 : ℕ) (fun _ : EuclideanSpace ℝ (Fin (d - 1)) ↦ (0 : ℝ)))
    hM hUV u v
  have hself : ∀ w : SobolevH1Vec Ω,
      pullVecShearW1p hd le_rfl
        (contDiff_const : ContDiff ℝ (1 : ℕ) (fun _ : EuclideanSpace ℝ (Fin (d - 1)) ↦ (0 : ℝ)))
        hM hmaps w = w := fun w ↦ by
    refine PiLp.ext fun a ↦ W1p.ext_value (Lp.ext ?_)
    rw [pullVecShearW1p_apply]
    filter_upwards [W1p.value_compL_ae (shearFwd (fun _ ↦ (0 : ℝ))) (by simp) _ _ _ _ _ _ (w a)]
      with x hx
    simpa [shearFwd_zero_profile] using hx
  simpa only [hself] using hres

/-- Bounded linear extension operator `W^{1,2}(Ω) →L[ℝ] W^{1,2}(ℝ^d)` on a bounded Lipschitz
domain. -/
theorem exists_extensionL_euclid (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ T : W1p volume Ω 2 →L[ℝ] W1p volume ⊤ 2,
      (W1p.restrictL (le_top : Ω ≤ ⊤)).comp T = ContinuousLinearMap.id ℝ _ := by
  let e := (euclideanSplitEquiv hd).toAffineIsometryEquiv
  let Ω' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
    ⟨euclideanSplitEquiv hd '' (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (euclideanSplitEquiv hd).toHomeomorph.isOpenMap _ Ω.isOpen⟩
  have hΩ'pre : (Ω' : Set _) = e.symm ⁻¹' (Ω : Set _) :=
    (euclideanSplitEquiv hd).toEquiv.image_eq_preimage_symm _
  have htop_pre : ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set _) =
      e ⁻¹' ((⊤ : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) : Set _) := by
    ext x; simp
  have hLD := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  obtain ⟨T', hT', _⟩ := W1p.exists_extensionL_of_isLipschitzDomainWith (Ω := Ω') (p := 2)
    hLD.choose_spec.1 hLD.choose_spec.2
  let T : W1p volume Ω 2 →L[ℝ] W1p volume ⊤ 2 :=
    (W1p.compAffineIsometryEquivL e htop_pre).comp
      (T'.comp (W1p.compAffineIsometryEquivL e.symm hΩ'pre))
  refine ⟨T, ContinuousLinearMap.ext fun u ↦ W1p.ext_value (Lp.ext ?_)⟩
  have hres_eq : W1p.restrictL (le_top : Ω' ≤ ⊤)
      (T' (W1p.compAffineIsometryEquivL e.symm hΩ'pre u)) =
      W1p.compAffineIsometryEquivL e.symm hΩ'pre u := by
    simpa using congrArg (· (W1p.compAffineIsometryEquivL e.symm hΩ'pre u)) hT'
  have hmp_e : MeasurePreserving e
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
      (volume.restrict (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))))) := by
    have h1 := e.measurePreserving.restrict_preimage Ω'.isOpen.measurableSet
    have hpre : e ⁻¹' (Ω' : Set _) = (Ω : Set _) := by
      rw [hΩ'pre]; ext x; simp
    rwa [hpre] at h1
  have hval1 : W1p.value (W1p.restrictL le_top (T u)) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ W1p.value (T' (W1p.compAffineIsometryEquivL e.symm hΩ'pre u)) (e x) :=
    (W1p.value_restrictL_ae le_top (T u)).trans
      (ae_restrict_of_ae_restrict_of_subset (Set.subset_univ _)
        (W1p.value_compAffineIsometryEquivL_ae e htop_pre _))
  have hval2 : (fun x ↦ W1p.value (T' (W1p.compAffineIsometryEquivL e.symm hΩ'pre u)) (e x))
      =ᵐ[volume.restrict (Ω : Set _)]
        fun x ↦ W1p.value (W1p.compAffineIsometryEquivL e.symm hΩ'pre u) (e x) := by
    have hval_eq : W1p.value (W1p.restrictL (le_top : Ω' ≤ ⊤)
          (T' (W1p.compAffineIsometryEquivL e.symm hΩ'pre u))) =
        W1p.value (W1p.compAffineIsometryEquivL e.symm hΩ'pre u) :=
      congrArg W1p.value hres_eq
    have h2 : (W1p.value (T' (W1p.compAffineIsometryEquivL e.symm hΩ'pre u)) :
          WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) → ℝ)
        =ᵐ[volume.restrict (Ω' : Set _)]
          W1p.value (W1p.compAffineIsometryEquivL e.symm hΩ'pre u) :=
      (W1p.value_restrictL_ae (le_top : Ω' ≤ ⊤)
        (T' (W1p.compAffineIsometryEquivL e.symm hΩ'pre u))).symm.trans
        (EventuallyEq.of_eq (congrArg (fun f : Lp ℝ 2 _ ↦ (f : _ → ℝ)) hval_eq))
    exact hmp_e.quasiMeasurePreserving.ae h2
  have hval3 : (fun x ↦ W1p.value (W1p.compAffineIsometryEquivL e.symm hΩ'pre u) (e x))
      =ᵐ[volume.restrict (Ω : Set _)] W1p.value u := by
    filter_upwards [hmp_e.quasiMeasurePreserving.ae
        (W1p.value_compAffineIsometryEquivL_ae e.symm hΩ'pre u)] with x hx
    simpa using hx
  exact hval1.trans (hval2.trans hval3)

/-- Restrictions of global test functions are dense in `W^{1,2}(Ω)` on bounded Lipschitz domains. -/
theorem denseRange_restrictL_ofTestFunctionₗ_euclid (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    DenseRange fun φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) ↦
      W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ) := by
  obtain ⟨T, hT⟩ := exists_extensionL_euclid hd hΩ
  have hsurj : Function.Surjective (W1p.restrictL (p := 2) (mu := volume) (le_top : Ω ≤ ⊤)) :=
    fun u ↦ ⟨T u, by simpa using congrArg (· u) hT⟩
  exact hsurj.denseRange.comp (W1p.denseRange_ofTestFunctionₗ_top (by simp))
    (W1p.restrictL le_top).continuous

/-- `frontierTraceEuclidL` commutes with smooth bounded multiplication `W1p.contDiffSMul`. -/
theorem frontierTraceEuclidL_contDiffSMul_ae (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ} (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), |ψ x| ≤ M)
    (hgM : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖∇ ψ x‖ ≤ M)
    (u : W1p volume Ω 2) :
    (frontierTraceEuclidL hd hΩ (W1p.contDiffSMul ψ hψ hM hψM hgM u) :
        EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x ↦ ψ x * frontierTraceEuclidL hd hΩ u x :=
  W1p.apply_contDiffSMul_ae_of_denseRange (denseRange_restrictL_ofTestFunctionₗ_euclid hd hΩ)
    (fun _ _ hf hu ↦ frontierTraceEuclidL_ae_eq_of_continuousOn hd hΩ hf hu)
    (by
      rw [euclideanSurfaceMeasure_def]
      exact (ae_restrict_mem isClosed_frontier.measurableSet).mono fun _ hx ↦
        frontier_subset_closure hx)
    hψ hM hψM hgM u

/-- Intermediate chart-coordinate open set `(shearInv C.profile) ⁻¹' W`. -/
def chartMidOpen (hd : 0 < d) (C : BoundaryGraphChart d) (hψ : Continuous C.profile)
    (W : Opens (EuclideanSpace ℝ (Fin d))) : Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨shearInv C.profile ⁻¹' (W : Set (EuclideanSpace ℝ (Fin d))),
    W.isOpen.preimage ((shearFwdHomeomorph hd hψ).symm.continuous.congr
      fun y ↦ shearFwdHomeomorph_symm_apply hd hψ y)⟩

/-- Ambient open chart neighborhood `g '' (shearFwd C.profile '' W)` defined by preimage. -/
def chartPreOpen (hd : 0 < d) (C : BoundaryGraphChart d) (hψ : Continuous C.profile)
    (W : Opens (EuclideanSpace ℝ (Fin d))) : Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨(chartAffineIsometry C).symm ⁻¹' (chartMidOpen hd C hψ W : Set (EuclideanSpace ℝ (Fin d))),
    (chartMidOpen hd C hψ W).isOpen.preimage (chartAffineIsometry C).symm.continuous⟩

/-- Rigidly rotated domain `g ⁻¹' Ω` in chart coordinates. -/
def chartDomainMid (C : BoundaryGraphChart d) (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨chartAffineIsometry C ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin d))),
    Ω.isOpen.preimage (chartAffineIsometry C).continuous⟩

@[simp] theorem coe_chartMidOpen (hd : 0 < d) (C : BoundaryGraphChart d)
    (hψ : Continuous C.profile) (W : Opens (EuclideanSpace ℝ (Fin d))) :
    (chartMidOpen hd C hψ W : Set (EuclideanSpace ℝ (Fin d))) =
      shearInv C.profile ⁻¹' (W : Set (EuclideanSpace ℝ (Fin d))) := by rfl

@[simp] theorem coe_chartPreOpen (hd : 0 < d) (C : BoundaryGraphChart d)
    (hψ : Continuous C.profile) (W : Opens (EuclideanSpace ℝ (Fin d))) :
    (chartPreOpen hd C hψ W : Set (EuclideanSpace ℝ (Fin d))) =
      (chartAffineIsometry C).symm ⁻¹'
        (chartMidOpen hd C hψ W : Set (EuclideanSpace ℝ (Fin d))) := by rfl

@[simp] theorem coe_chartDomainMid (C : BoundaryGraphChart d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    (chartDomainMid C Ω : Set (EuclideanSpace ℝ (Fin d))) =
      chartAffineIsometry C ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin d))) := by rfl

theorem preimage_shearFwd_chartMidOpen (hd : 0 < d) (C : BoundaryGraphChart d)
    (hψ : Continuous C.profile) (W : Opens (EuclideanSpace ℝ (Fin d))) :
    shearFwd C.profile ⁻¹' (chartMidOpen hd C hψ W : Set (EuclideanSpace ℝ (Fin d))) =
      (W : Set (EuclideanSpace ℝ (Fin d))) := by
  ext z; simp [shearInv_shearFwd hd]

theorem preimage_chartAffineIsometry_chartPreOpen (hd : 0 < d) (C : BoundaryGraphChart d)
    (hψ : Continuous C.profile) (W : Opens (EuclideanSpace ℝ (Fin d))) :
    chartAffineIsometry C ⁻¹' (chartPreOpen hd C hψ W : Set (EuclideanSpace ℝ (Fin d))) =
      (chartMidOpen hd C hψ W : Set (EuclideanSpace ℝ (Fin d))) := by
  ext y; simp

theorem center_mem_chartPreOpen (hd : 0 < d) (C : BoundaryGraphChart d)
    (hψ : Continuous C.profile) (h0 : C.profile 0 = 0)
    {W : Opens (EuclideanSpace ℝ (Fin d))}
    (hW0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ (W : Set _)) :
    C.center ∈ (chartPreOpen hd C hψ W : Set (EuclideanSpace ℝ (Fin d))) := by
  change shearInv C.profile ((chartAffineIsometry C).symm C.center) ∈ (W : Set _)
  have hfwd0 : shearFwd C.profile 0 = 0 := by
    rw [shearFwd_eq_add_smul hd]
    have ht0 : tangentialCoord (0 : EuclideanSpace ℝ (Fin d)) = 0 := by ext i; simp
    simp [ht0, h0]
  have hinv0 : shearInv C.profile 0 = 0 := by
    calc shearInv C.profile 0 = shearInv C.profile (shearFwd C.profile 0) := by rw [hfwd0]
      _ = 0 := shearInv_shearFwd hd C.profile 0
  rw [chartAffineIsometry_symm_center, hinv0]
  exact hW0

/-- Quantitative chart-flattening geometry inside `ball C.center r_b`. -/
theorem chart_flatten_norm_lt (hd : 0 < d) (C : BoundaryGraphChart d)
    {r_b M : ℝ} (hrb : 0 < r_b) (hM0 : 0 ≤ M) (_h0 : C.profile 0 = 0)
    (hlip : ∀ y' : EuclideanSpace ℝ (Fin (d - 1)), |C.profile y'| ≤ M * ‖y'‖)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ closedBall 0 (r_b / (2 * (1 + M)))) :
    ‖shearFwd C.profile z‖ < r_b := by
  rw [mem_closedBall_zero_iff] at hz
  rw [shearFwd_eq_add_smul hd]
  let eLast : EuclideanSpace ℝ (Fin d) :=
    EuclideanSpace.single ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ (1 : ℝ)
  have he : ‖eLast‖ = 1 := by simp [eLast]
  have h1 : ‖z + C.profile (tangentialCoord z) • eLast‖ ≤
      ‖z‖ + |C.profile (tangentialCoord z)| := by
    calc _ ≤ ‖z‖ + ‖C.profile (tangentialCoord z) • eLast‖ := norm_add_le _ _
      _ = ‖z‖ + |C.profile (tangentialCoord z)| := by rw [norm_smul, Real.norm_eq_abs, he, mul_one]
  have h2 : |C.profile (tangentialCoord z)| ≤ M * ‖z‖ :=
    (hlip _).trans (mul_le_mul_of_nonneg_left (norm_tangentialCoord_le z) hM0)
  have h3 : (1 + M) * (r_b / (2 * (1 + M))) = r_b / 2 := by
    have hpos : (1 + M : ℝ) ≠ 0 := by positivity
    field_simp
  have h4 : (1 + M) * ‖z‖ ≤ r_b / 2 := by
    calc (1 + M) * ‖z‖ ≤ (1 + M) * (r_b / (2 * (1 + M))) :=
          mul_le_mul_of_nonneg_left hz (by positivity)
      _ = r_b / 2 := h3
  linarith

/-- Closure of `chartPreOpen hd C hψ W` stays strictly inside `ball C.center r_b`. -/
theorem closure_chartPreOpen_subset_ball (hd : 0 < d) (C : BoundaryGraphChart d)
    (hψ : Continuous C.profile) {r_b M : ℝ} (hrb : 0 < r_b) (hM0 : 0 ≤ M) (h0 : C.profile 0 = 0)
    (hlip : ∀ y' : EuclideanSpace ℝ (Fin (d - 1)), |C.profile y'| ≤ M * ‖y'‖)
    {W : Opens (EuclideanSpace ℝ (Fin d))}
    (hW : (W : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball 0 (r_b / (2 * (1 + M)))) :
    closure (chartPreOpen hd C hψ W : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball C.center r_b := by
  let H : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
    (shearFwdHomeomorph hd hψ).trans (chartAffineIsometry C).toHomeomorph
  have hpre : (chartPreOpen hd C hψ W : Set _) = H '' (W : Set _) := by
    ext x
    constructor
    · intro hx
      refine ⟨H.symm x, ?_, H.apply_symm_apply x⟩
      simpa [H] using hx
    · rintro ⟨z, hz, rfl⟩
      simpa [H, shearInv_shearFwd hd] using hz
  rw [hpre, ← H.image_closure]
  rintro _ ⟨z, hz, rfl⟩
  have hzb : z ∈ closedBall 0 (r_b / (2 * (1 + M))) :=
    closure_ball_subset_closedBall (closure_mono hW hz)
  rw [mem_ball]
  have hdist : dist (H z) C.center = ‖shearFwd C.profile z‖ := by
    have hHz : H z = chartAffineIsometry C (shearFwd C.profile z) := by simp [H]
    rw [hHz, ← chartAffineIsometry_zero C, (chartAffineIsometry C).dist_map, dist_zero_right]
  rw [hdist]
  exact chart_flatten_norm_lt hd C hrb hM0 h0 hlip hzb

/-- Exact domain equivalence between `modelDomain d true ⊓ W` and `Ω ⊓ chartPreOpen hd C hψ W`. -/
theorem chart_domain_preimage_eq (hd : 0 < d) (C : BoundaryGraphChart d)
    (hψ : Continuous C.profile) {r₀ r_b M : ℝ} (hr₀ : 0 < r₀) (hrb : 0 < r_b) (hrble : r_b ≤ r₀)
    (hM0 : 0 ≤ M) (h0 : C.profile 0 = 0)
    (hlip : ∀ y' : EuclideanSpace ℝ (Fin (d - 1)), |C.profile y'| ≤ M * ‖y'‖)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (hmatch : C.MatchesCylinder r₀ M (Ω : Set _))
    {W : Opens (EuclideanSpace ℝ (Fin d))}
    (hW : (W : Set (EuclideanSpace ℝ (Fin d))) ⊆ ball 0 (r_b / (2 * (1 + M)))) :
    ((modelDomain d true ⊓ W : Opens (EuclideanSpace ℝ (Fin d))) : Set _) =
      shearFwd C.profile ⁻¹'
        ((chartDomainMid C Ω ⊓ chartMidOpen hd C hψ W : Opens (EuclideanSpace ℝ (Fin d))) :
          Set _) := by
  ext z
  simp only [Opens.coe_inf, mem_inter_iff, mem_preimage, coe_chartDomainMid, coe_chartMidOpen,
    shearInv_shearFwd hd]
  refine ⟨fun ⟨hzH, hzW⟩ ↦ ⟨?_, hzW⟩, fun ⟨hzΩ, hzW⟩ ↦ ⟨?_, hzW⟩⟩
  · have hzb : z ∈ closedBall 0 (r_b / (2 * (1 + M))) := ball_subset_closedBall (hW hzW)
    have hnorm : ‖shearFwd C.profile z‖ < r₀ :=
      (chart_flatten_norm_lt hd C hrb hM0 h0 hlip hzb).trans_le hrble
    have hxball : chartAffineIsometry C (shearFwd C.profile z) ∈ ball C.center r₀ := by
      rw [mem_ball, ← chartAffineIsometry_zero C, (chartAffineIsometry C).dist_map, dist_zero_right]
      exact hnorm
    have hcyl : shearFwd C.profile z ∈ boundaryCylinder d r₀ M := by
      simpa [chartAffineIsometry_symm_apply] using
        C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM0 hxball
    have hlt : C.profile (tangentialCoord (shearFwd C.profile z)) <
        verticalCoord (shearFwd C.profile z) := by
      rw [tangentialCoord_shearFwd, verticalCoord_shearFwd hd]
      have hpos : 0 < verticalCoord z := by
        simpa [modelDomain_true, coe_euclideanUpperHalfSpaceOpens,
          mem_euclideanUpperHalfSpace] using hzH
      linarith
    have hmem : shearFwd C.profile z ∈
        {y | y ∈ boundaryCylinder d r₀ M ∧ C.profile (tangentialCoord y) < verticalCoord y} :=
      ⟨hcyl, hlt⟩
    rw [← (BoundaryGraphChart.matchesCylinder_iff.mp hmatch).1, mem_inter_iff,
      C.mem_image_toCoord, ← chartAffineIsometry_apply C] at hmem
    exact hmem.1
  · have hzb : z ∈ closedBall 0 (r_b / (2 * (1 + M))) := ball_subset_closedBall (hW hzW)
    have hnorm : ‖shearFwd C.profile z‖ < r₀ :=
      (chart_flatten_norm_lt hd C hrb hM0 h0 hlip hzb).trans_le hrble
    have hxball : chartAffineIsometry C (shearFwd C.profile z) ∈ ball C.center r₀ := by
      rw [mem_ball, ← chartAffineIsometry_zero C, (chartAffineIsometry C).dist_map, dist_zero_right]
      exact hnorm
    have hcyl : shearFwd C.profile z ∈ boundaryCylinder d r₀ M := by
      simpa [chartAffineIsometry_symm_apply] using
        C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM0 hxball
    have hmem : shearFwd C.profile z ∈ C.toCoord '' (Ω : Set _) ∩ boundaryCylinder d r₀ M :=
      ⟨C.mem_image_toCoord.mpr (by rwa [← chartAffineIsometry_apply C]), hcyl⟩
    rw [(BoundaryGraphChart.matchesCylinder_iff.mp hmatch).1, mem_ofPred_eq,
      tangentialCoord_shearFwd, verticalCoord_shearFwd hd] at hmem
    have hpos : 0 < verticalCoord z := by linarith [hmem.2]
    simpa [modelDomain_true, coe_euclideanUpperHalfSpaceOpens,
      mem_euclideanUpperHalfSpace] using hpos

/-- Exact frontier equivalence on `closedBall 0 (r_b / (2 * (1 + M)))`. -/
theorem chart_frontier_iff (hd : 0 < d) (C : BoundaryGraphChart d)
    {r₀ r_b M : ℝ} (hr₀ : 0 < r₀) (hrb : 0 < r_b) (hrble : r_b ≤ r₀)
    (hM0 : 0 ≤ M) (h0 : C.profile 0 = 0)
    (hlip : ∀ y' : EuclideanSpace ℝ (Fin (d - 1)), |C.profile y'| ≤ M * ‖y'‖)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hmatch : C.MatchesCylinder r₀ M Ω)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ closedBall 0 (r_b / (2 * (1 + M)))) :
    chartAffineIsometry C (shearFwd C.profile z) ∈ frontier Ω ↔ verticalCoord z = 0 := by
  have hnorm : ‖shearFwd C.profile z‖ < r₀ :=
    (chart_flatten_norm_lt hd C hrb hM0 h0 hlip hz).trans_le hrble
  have hxball : chartAffineIsometry C (shearFwd C.profile z) ∈ ball C.center r₀ := by
    rw [mem_ball, ← chartAffineIsometry_zero C, (chartAffineIsometry C).dist_map, dist_zero_right]
    exact hnorm
  have hfr := C.inter_ball_frontier_eq hmatch hr₀ hM0
  have hiff : chartAffineIsometry C (shearFwd C.profile z) ∈ ball C.center r₀ ∩ frontier Ω ↔
      chartAffineIsometry C (shearFwd C.profile z) ∈
        {x | x ∈ ball C.center r₀ ∧
          verticalCoord (C.toCoord x) = C.profile (tangentialCoord (C.toCoord x))} := by
    rw [hfr]
  simp only [mem_inter_iff, mem_ofPred_eq, hxball, true_and, ← chartAffineIsometry_symm_apply C,
    AffineIsometryEquiv.symm_apply_apply, verticalCoord_shearFwd hd,
    tangentialCoord_shearFwd] at hiff
  rw [hiff]
  constructor <;> intro h <;> linarith

/-- Pulling back a `W^{m,2}` lift from flattened chart coordinates `H ⊓ V` to `Ω ⊓ V_x`. -/
theorem chart_lame_back_lift (hd : 0 < d) {m : ℕ} (hm : 1 ≤ m) (C : BoundaryGraphChart d)
    {M : ℝ} (hM0 : 0 ≤ M) (hcd : ContDiff ℝ m C.profile)
    (hbd : ∀ j, 1 ≤ j → j ≤ m →
      ∀ y' : EuclideanSpace ℝ (Fin (d - 1)), ‖iteratedFDeriv ℝ j C.profile y'‖ ≤ M)
    {Ω V : Opens (EuclideanSpace ℝ (Fin d))}
    (hpreH : ((modelDomain d true ⊓ V : Opens (EuclideanSpace ℝ (Fin d))) : Set _) =
      shearFwd C.profile ⁻¹'
        ((chartDomainMid C Ω ⊓ chartMidOpen hd C hcd.continuous V :
          Opens (EuclideanSpace ℝ (Fin d))) : Set _))
    (u : SobolevH1Vec Ω) (U_flat : SobolevHkVec (modelDomain d true ⊓ V) m)
    (hU_flat : sobolevHkVecCastLEL hm U_flat =
      pullVecShearW1p hd hM0 (hcd.of_le (by exact_mod_cast hm)) (hbd 1 le_rfl hm)
        (hpreH ▸ mapsTo_preimage (shearFwd C.profile) _)
        (pullVecAffineL (chartAffineIsometry C)
          (by ext y; simp)
          (restrictVecH1 (inf_le_left : Ω ⊓ chartPreOpen hd C hcd.continuous V ≤ Ω) u))) :
    ∃ U : SobolevHkVec (Ω ⊓ chartPreOpen hd C hcd.continuous V) m,
      sobolevHkVecCastLEL hm U =
        restrictVecH1 (inf_le_left : Ω ⊓ chartPreOpen hd C hcd.continuous V ≤ Ω) u := by
  let g := chartAffineIsometry C
  let hψ := hcd.continuous
  let V_y := chartDomainMid C Ω ⊓ chartMidOpen hd C hψ V
  let V_x := Ω ⊓ chartPreOpen hd C hψ V
  have hpre_y : (V_y : Set _) = g ⁻¹' (V_x : Set _) := by ext y; simp [V_y, V_x, g]
  have hpre_x : (V_x : Set _) = g.symm ⁻¹' (V_y : Set _) := by
    ext x; simp [V_y, V_x, g]
  have hpre_inv : (V_y : Set _) =
      shearInv C.profile ⁻¹' ((modelDomain d true ⊓ V : Opens _) : Set _) := by
    ext y
    have h1 := Set.ext_iff.mp hpreH (shearInv C.profile y)
    simp only [mem_preimage, shearFwd_shearInv hd] at h1
    exact h1.symm
  have hcov_inv := isChangeOfVariables_shearInv hd hm hM0 hcd hbd
    (hpre_inv ▸ mapsTo_preimage (shearInv C.profile) _)
  let U_mid : SobolevHkVec V_y m := pullVecWkp m hcov_inv U_flat
  let U_x : SobolevHkVec V_x m :=
    pullVecAffineWkp m g.symm (hpre_x ▸ mapsTo_preimage g.symm _) U_mid
  refine ⟨U_x, ?_⟩
  rw [sobolevHkVecCastLEL_pullVecAffineWkp hm g.symm hpre_x U_mid]
  have hU_mid : sobolevHkVecCastLEL hm U_mid =
      pullVecAffineL g hpre_y (restrictVecH1 (inf_le_left : V_x ≤ Ω) u) := by
    refine PiLp.ext fun a ↦ ?_
    have h1 := congrArg (fun q : SobolevH1Vec V_y ↦ q a)
      (sobolevHkVecCastLEL_pullVecWkp hm hcov_inv U_flat)
    have h2 : (sobolevHkVecCastLEL hm U_flat a : W1p volume (modelDomain d true ⊓ V) 2) =
        pullVecShearW1p hd hM0 (hcd.of_le (by exact_mod_cast hm)) (hbd 1 le_rfl hm)
          (hpreH ▸ mapsTo_preimage (shearFwd C.profile) _)
          (pullVecAffineL g hpre_y (restrictVecH1 (inf_le_left : V_x ≤ Ω) u)) a :=
      congrArg (fun q : SobolevH1Vec (modelDomain d true ⊓ V) ↦ q a) hU_flat
    change (sobolevHkVecCastLEL hm U_mid : SobolevH1Vec V_y) a = _
    rw [h1]
    change W1p.compL (L := 1 + M) (shearInv C.profile) (by simp) hcov_inv.differentiableOn
        hcov_inv.injOn hcov_inv.mapsTo
        (fun y hy ↦ by
          simpa only [norm_iteratedFDeriv_one] using
            hcov_inv.norm_iteratedFDeriv_le 1 le_rfl hm y hy)
        hcov_inv.pos hcov_inv.le_abs_det
        (sobolevHkVecCastLEL hm U_flat a : W1p volume (modelDomain d true ⊓ V) 2) = _
    rw [h2, pullVecShearW1p_apply]
    exact W1p.compL_compL_of_leftInvOn (shearInv C.profile) (by simp) hcov_inv.differentiableOn
      hcov_inv.injOn hcov_inv.mapsTo
      (fun y hy ↦ by
        simpa only [norm_iteratedFDeriv_one] using
          hcov_inv.norm_iteratedFDeriv_le 1 le_rfl hm y hy)
      hcov_inv.pos hcov_inv.le_abs_det _ _ _ _ _ _
      (fun y _ ↦ shearFwd_shearInv hd C.profile y) _
  rw [hU_mid]
  exact pullVecAffineL_symm_comp g.symm hpre_x hpre_y
    (restrictVecH1 (inf_le_left : V_x ≤ Ω) u)

/-- Partial boundary trace vanishes on `H¹₀(Ω; ℝ^d)` elements. -/
theorem vecPartialBoundaryTraceL_sobolevH10VecInclL_eq_zero (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ : Set (EuclideanSpace ℝ (Fin d))) (u : SobolevH10Vec Ω) :
    vecPartialBoundaryTraceL hd hΩ Γ (sobolevH10VecInclL u) = 0 := by
  have h := sobolevH10VecInclL_mem_mixedDirichletSubmodule hd hΩ Γ u
  exact (mem_mixedDirichletSubmodule_iff hd hΩ Γ _).mp h

end ShearElasticity

end TauCeti.PDE
