module

public import PaperLib.Dynamics.Torus.NonUniformHyperbolicity

import PaperLib.Dynamics.Ergodic.BilateralExtension
import PaperLib.Dynamics.Ergodic.PlanarCocycle
import PaperLib.Dynamics.Ergodic.TwoDimOseledets
import PaperLib.Dynamics.Torus.CoveringLift
import PaperLib.Dynamics.Torus.CoveringTransfer
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Non-Uniform Hyperbolicity from Positive Toral Fiber Expansion

This module proves unconditionally under standard Lean axioms that every conservative `C^1`
covering endomorphism `f` of `UnitAddTorus (Fin 2)` satisfying
`PaperLib.Dynamics.HasPositiveToralExpansion` is non-bijective, has homotopy degree
`2 ≤ Int.natAbs E.det`, and is non-uniformly hyperbolic with respect to normalized Haar `volume`
(`PaperLib.Dynamics.IsManifoldNonUniformlyHyperbolic`). The last statement is the first part of
Theorem A of Andersson, Carrasco, and Saghin (2025).

## Main declarations

- `Dynamics.not_bijective_of_hasPositiveToralExpansion`: `C_X(f) > 0` rules out bijectivity.
- `Dynamics.two_le_natAbs_det_of_hasPositiveToralExpansion`: `C_X(f) > 0` implies `2 ≤ |det E|`.
- `Dynamics.isManifoldNonUniformlyHyperbolic_of_hasPositiveToralExpansion`: unconditional proof
  that `HasPositiveToralExpansion f` implies `IsManifoldNonUniformlyHyperbolic` with respect to
  normalized Haar `volume`.

## References

- M. Andersson, P. D. Carrasco, and R. Saghin (2025), *Non-uniformly hyperbolic endomorphisms*,
  Compositio Mathematica **161**, 1313–1356
  (DOI: `10.1112/s0010437x2500702x`, arXiv: `2206.08295`).
* Victor Janeiro, *Existence of robust non-uniformly hyperbolic endomorphism in homotopy
  classes*, arXiv:2301.02180 (2023) (source licensed under CC BY 4.0).
-/

public section

open PaperLib Bundle Filter Function Matrix MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace LinearAlgebra.Projectivization Manifold NNReal
  Topology

namespace Dynamics

open PaperLib.Dynamics

private abbrev T2 := UnitAddTorus (Fin 2)

private noncomputable abbrev M2 := Manifold.unitTorusModel (Fin 2)

private noncomputable abbrev TS2 (x : T2) := TangentSpace M2 x

private abbrev R2 := Fin 2 → ℝ

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable abbrev mkT2 : R2 → T2 := UnitAddTorus.torusMk

private noncomputable abbrev volT2 : Measure T2 := volume

private noncomputable abbrev torusMfderiv (g : T2 → T2) (y : T2) := mfderiv M2 M2 g y

/-! ### 1. Tangent-space isometry, local derivative cocycle, and uniform bounds -/

private noncomputable def tsToE2 (x : T2) : TS2 x ≃ₗᵢ[ℝ] E2 where
  toFun v := WithLp.toLp 2 (fun i : Fin 2 ↦ v i)
  invFun w := (w.ofLp : TS2 x)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' v := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Manifold.norm_unitAddTorus_tangentSpace_sq]
    dsimp only
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
    rfl

private lemma norm_tsToE2_symm (x : T2) (w : E2) :
    @norm (TS2 x) _ ((tsToE2 x).symm w) = ‖w‖ :=
  (tsToE2 x).symm.norm_map w

private noncomputable def mfderivEquiv (g : T2 → T2)
    (hg : ∀ y : T2, Function.Bijective (torusMfderiv g y)) (y : T2) : TS2 y ≃L[ℝ] TS2 (g y) :=
  (LinearEquiv.ofBijective (torusMfderiv g y).toLinearMap (hg y)).toContinuousLinearEquiv

private noncomputable def ptLin (f : T2 → T2)
    (hf_bij : ∀ y : T2, Function.Bijective (torusMfderiv f y)) (y : T2) : E2 ≃L[ℝ] E2 :=
  ((tsToE2 y).symm.toContinuousLinearEquiv.trans (mfderivEquiv f hf_bij y)).trans
    (tsToE2 (f y)).toContinuousLinearEquiv

private lemma mdifferentiableAt_of_bij {g : T2 → T2}
    (hg : ∀ y : T2, Function.Bijective (torusMfderiv g y)) (y : T2) :
    MDifferentiableAt M2 M2 g y := by
  by_contra hnd
  have h0 := mfderiv_zero_of_not_mdifferentiableAt hnd (I := M2) (I' := M2)
  have heq : torusMfderiv g y (0 : TS2 y) = torusMfderiv g y (![1, 0] : TS2 y) := by
    dsimp only [torusMfderiv]
    rw [h0]
    rfl
  exact one_ne_zero (congrFun ((hg y).1 heq) 0).symm

private lemma bijective_mfderiv_iterate {g : T2 → T2}
    (hg : ∀ y : T2, Function.Bijective (torusMfderiv g y)) (n : ℕ) :
    ∀ y : T2, Function.Bijective (torusMfderiv (g^[n]) y) := by
  intro y
  induction n generalizing y with
  | zero =>
    dsimp only [torusMfderiv]
    rw [Function.iterate_zero, mfderiv_id]
    exact Function.bijective_id
  | succ k ih =>
    dsimp only [torusMfderiv]
    rw [Function.iterate_succ', mfderiv_comp y
      (mdifferentiableAt_of_bij hg ((g^[k]) y)) (mdifferentiableAt_of_bij (fun z ↦ ih z) y)]
    exact (hg ((g^[k]) y)).comp (ih y)

private lemma conservativeCovering_iterate {E : Matrix (Fin 2) (Fin 2) ℤ} {f : T2 → T2}
    (hf : PaperLib.UnitAddTorus.IsConservativeCoveringEndo 1 E f) (n : ℕ) :
    ContMDiff M2 M2 1 (f^[n]) ∧
      (∀ y : T2, Function.Bijective (torusMfderiv (f^[n]) y)) ∧
      MeasurePreserving (f^[n]) volT2 volT2 :=
  ⟨hf.1.iterate n, bijective_mfderiv_iterate hf.2.1 n, hf.2.2.1.iterate n⟩

private lemma mfderiv_iterate_succ {g : T2 → T2}
    (hg : ∀ y : T2, Function.Bijective (torusMfderiv g y)) (n : ℕ) (y : T2) :
    torusMfderiv (g^[n + 1]) y =
      (torusMfderiv g ((g^[n]) y)).comp (torusMfderiv (g^[n]) y) := by
  dsimp only [torusMfderiv]
  rw [Function.iterate_succ', mfderiv_comp y
    (mdifferentiableAt_of_bij hg ((g^[n]) y))
    (mdifferentiableAt_of_bij (bijective_mfderiv_iterate hg n) y)]

private lemma linearEquivCocycle_ptLin_eq {f : T2 → T2}
    (hf_bij : ∀ y : T2, Function.Bijective (torusMfderiv f y)) (n : ℕ) (y : T2) :
    linearEquivCocycle f (ptLin f hf_bij) n y =
      ((tsToE2 y).symm.toContinuousLinearEquiv.trans
        (mfderivEquiv (f^[n]) (bijective_mfderiv_iterate hf_bij n) y)).trans
          (tsToE2 ((f^[n]) y)).toContinuousLinearEquiv := by
  induction n with
  | zero =>
    refine DFunLike.ext _ _ fun w ↦ ?_
    change w = (tsToE2 ((f^[0]) y)) ((torusMfderiv (f^[0]) y) ((tsToE2 y).symm w))
    dsimp only [torusMfderiv]
    rw [Function.iterate_zero, mfderiv_id, ContinuousLinearMap.id_apply]
    exact ((tsToE2 y).apply_symm_apply w).symm
  | succ k ih =>
    rw [linearEquivCocycle_succ, ih]
    refine DFunLike.ext _ _ fun w ↦ ?_
    change (tsToE2 (f ((f^[k]) y))) ((torusMfderiv f ((f^[k]) y))
      ((tsToE2 ((f^[k]) y)).symm ((tsToE2 ((f^[k]) y))
        ((torusMfderiv (f^[k]) y) ((tsToE2 y).symm w))))) =
      (tsToE2 ((f^[k + 1]) y)) ((torusMfderiv (f^[k + 1]) y) ((tsToE2 y).symm w))
    rw [(tsToE2 ((f^[k]) y)).symm_apply_apply, mfderiv_iterate_succ hf_bij k y]
    rfl

private lemma linearEquivCocycle_ptLin_apply {f : T2 → T2}
    (hf_bij : ∀ y : T2, Function.Bijective (torusMfderiv f y))
    (n : ℕ) (y : T2) (v : TS2 y) :
    linearEquivCocycle f (ptLin f hf_bij) n y (tsToE2 y v) =
      tsToE2 ((f^[n]) y) ((torusMfderiv (f^[n]) y) v) := by
  rw [linearEquivCocycle_ptLin_eq]
  change (tsToE2 ((f^[n]) y)) ((torusMfderiv (f^[n]) y) ((tsToE2 y).symm (tsToE2 y v))) = _
  rw [(tsToE2 y).symm_apply_apply]

private lemma norm_linearEquivCocycle_ptLin_apply {f : T2 → T2}
    (hf_bij : ∀ y : T2, Function.Bijective (torusMfderiv f y))
    (n : ℕ) (y : T2) (v : TS2 y) :
    ‖linearEquivCocycle f (ptLin f hf_bij) n y (tsToE2 y v)‖ =
      @norm (TS2 ((f^[n]) y)) _ ((torusMfderiv (f^[n]) y) v) := by
  rw [linearEquivCocycle_ptLin_apply, (tsToE2 ((f^[n]) y)).norm_map]

private lemma opNorm_symm_linearEquivCocycle_ptLin_ge {f : T2 → T2}
    (hf_bij : ∀ y : T2, Function.Bijective (torusMfderiv f y))
    (n : ℕ) (y : T2) (w : TS2 ((f^[n]) y)) (hw : @norm (TS2 ((f^[n]) y)) _ w = 1) :
    @norm (TS2 y) _ ((tangentInvMap M2 (f^[n]) y) w) ≤
      ‖((linearEquivCocycle f (ptLin f hf_bij) n y).symm : E2 →L[ℝ] E2)‖ := by
  have hsymm : (linearEquivCocycle f (ptLin f hf_bij) n y).symm (tsToE2 ((f^[n]) y) w) =
      tsToE2 y ((tangentInvMap M2 (f^[n]) y) w) := by
    apply (linearEquivCocycle f (ptLin f hf_bij) n y).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, linearEquivCocycle_ptLin_apply]
    exact congrArg (tsToE2 ((f^[n]) y))
      (mfderiv_apply_tangentInvMap M2 (bijective_mfderiv_iterate hf_bij n y) w).symm
  rw [← (tsToE2 y).norm_map, ← hsymm]
  calc ‖(linearEquivCocycle f (ptLin f hf_bij) n y).symm (tsToE2 ((f^[n]) y) w)‖
      ≤ ‖((linearEquivCocycle f (ptLin f hf_bij) n y).symm : E2 →L[ℝ] E2)‖ *
          ‖tsToE2 ((f^[n]) y) w‖ :=
        ((linearEquivCocycle f (ptLin f hf_bij) n y).symm : E2 →L[ℝ] E2).le_opNorm _
    _ = ‖((linearEquivCocycle f (ptLin f hf_bij) n y).symm : E2 →L[ℝ] E2)‖ := by
        rw [(tsToE2 ((f^[n]) y)).norm_map, hw, mul_one]

private lemma det_ptLin_eq {x y : T2} (L : TS2 x →L[ℝ] TS2 y) :
    LinearMap.det
        ((((tsToE2 y).toContinuousLinearMap.comp L).comp
          (tsToE2 x).symm.toContinuousLinearMap : E2 →L[ℝ] E2) : E2 →ₗ[ℝ] E2) =
      LinearMap.det (L.toLinearMap : R2 →ₗ[ℝ] R2) := by
  let φ : E2 →ₗ[ℝ] E2 :=
    (((tsToE2 y).toContinuousLinearMap.comp L).comp
      (tsToE2 x).symm.toContinuousLinearMap : E2 →L[ℝ] E2)
  let L' : R2 →ₗ[ℝ] R2 := L.toLinearMap
  change LinearMap.det φ = LinearMap.det L'
  let bE := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let bR := Pi.basisFun ℝ (Fin 2)
  have hmat : LinearMap.toMatrix bE bE φ = LinearMap.toMatrix bR bR L' := by
    ext i j
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    change ((tsToE2 y) (L ((tsToE2 x).symm (bE j)))).ofLp i = (L' (bR j)) i
    have hbj : ((tsToE2 x).symm (bE j) : R2) = bR j := funext fun k ↦ by
      have hb : bE j = EuclideanSpace.single j (1 : ℝ) := by
        simp [bE, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
      change (bE j).ofLp k = bR j k
      rw [hb]
      simp [bR, Pi.basisFun_apply, EuclideanSpace.single, PiLp.single_apply, Pi.single_apply]
    change (L ((tsToE2 x).symm (bE j))) i = (L (bR j)) i
    rw [hbj]
  rw [← LinearMap.det_toMatrix bE φ, hmat, LinearMap.det_toMatrix bR L']

private lemma det_ptLin_apply {f : T2 → T2}
    (hf_bij : ∀ y : T2, Function.Bijective (torusMfderiv f y)) (y : T2) :
    LinearMap.det ((ptLin f hf_bij y : E2 ≃L[ℝ] E2) : E2 →ₗ[ℝ] E2) =
      (torusMfderiv f y).toLinearMap.det := by
  have heq : ((ptLin f hf_bij y : E2 ≃L[ℝ] E2) : E2 →L[ℝ] E2) =
      ((tsToE2 (f y)).toContinuousLinearMap.comp (torusMfderiv f y)).comp
        (tsToE2 y).symm.toContinuousLinearMap := ContinuousLinearMap.ext fun _ ↦ rfl
  change LinearMap.det (((ptLin f hf_bij y : E2 ≃L[ℝ] E2) : E2 →L[ℝ] E2) : E2 →ₗ[ℝ] E2) = _
  rw [heq]; exact det_ptLin_eq (torusMfderiv f y)

private lemma opNorm_ptLin_eq {f : T2 → T2}
    (hf_bij : ∀ y : T2, Function.Bijective (torusMfderiv f y)) (y : T2) :
    ‖((ptLin f hf_bij y : E2 ≃L[ℝ] E2) : E2 →L[ℝ] E2)‖ = ‖torusMfderiv f y‖ := by
  let L := torusMfderiv f y
  have heq : ((ptLin f hf_bij y : E2 ≃L[ℝ] E2) : E2 →L[ℝ] E2) =
      ((tsToE2 (f y)).toContinuousLinearMap.comp L).comp
        (tsToE2 y).symm.toContinuousLinearMap := ContinuousLinearMap.ext fun _ ↦ rfl
  rw [heq]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun w ↦ ?_
    change ‖(tsToE2 (f y)) (L ((tsToE2 y).symm w))‖ ≤ ‖L‖ * ‖w‖
    rw [(tsToE2 (f y)).norm_map]
    calc @norm (TS2 (f y)) _ (L ((tsToE2 y).symm w))
        ≤ ‖L‖ * @norm (TS2 y) _ ((tsToE2 y).symm w) := L.le_opNorm _
      _ = ‖L‖ * ‖w‖ := by rw [(tsToE2 y).symm.norm_map]
  · refine ContinuousLinearMap.opNorm_le_bound L (norm_nonneg _) fun v ↦ ?_
    have hv :=
      (((tsToE2 (f y)).toContinuousLinearMap.comp L).comp
        (tsToE2 y).symm.toContinuousLinearMap).le_opNorm (tsToE2 y v)
    change ‖(tsToE2 (f y)) (L ((tsToE2 y).symm (tsToE2 y v)))‖ ≤ _ * ‖tsToE2 y v‖ at hv
    rwa [(tsToE2 y).symm_apply_apply, (tsToE2 (f y)).norm_map, (tsToE2 y).norm_map] at hv

private lemma continuous_ptLin {f : T2 → T2}
    (hcd : ContMDiff M2 M2 1 f)
    (hf_bij : ∀ y : T2, Function.Bijective (torusMfderiv f y)) :
    Continuous (fun y : T2 ↦ ((ptLin f hf_bij y : E2 ≃L[ℝ] E2) : E2 →L[ℝ] E2)) := by
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨a, _, δ, e, hδ_pos, _, ha_mk, _, _, _, hcd_e, _, hdf⟩ :=
    UnitAddTorus.exists_local_chart_diffeo_fin_two hcd hf_bij z
  let toE2 : R2 →L[ℝ] E2 := (tsToE2 0).toContinuousLinearMap
  let toR2 : E2 →L[ℝ] R2 := (tsToE2 0).symm.toContinuousLinearMap
  let φ : R2 → E2 →L[ℝ] E2 := fun u ↦ toE2.comp ((fderiv ℝ e u).comp toR2)
  have hφ_cont : ContinuousAt φ a := continuousAt_const.clm_comp
    (((hcd_e.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).continuousAt
      (isOpen_ball.mem_nhds (mem_ball_self hδ_pos))).clm_comp continuousAt_const)
  have hφ_eq : ∀ u ∈ ball a δ,
      φ u = ((ptLin f hf_bij (mkT2 u) : E2 ≃L[ℝ] E2) : E2 →L[ℝ] E2) := fun u hu ↦ by
    refine ContinuousLinearMap.ext fun w ↦ PiLp.ext fun i ↦ ?_
    change ((fderiv ℝ e u) (fun j ↦ w.ofLp j)) i =
      ((torusMfderiv f (mkT2 u)) (fun j ↦ w.ofLp j)) i
    rw [hdf u hu]; rfl
  rw [ContinuousAt]
  intro s hs
  rw [← ha_mk, ← hφ_eq a (mem_ball_self hδ_pos)] at hs
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds a hδ_pos) (hφ_cont hs))
  refine mem_nhds_iff.mpr ⟨mkT2 '' ball a r₀, ?_,
    UnitAddTorus.isOpenQuotientMap_torusMk.isOpenMap _ isOpen_ball,
    ⟨a, mem_ball_self hr₀_pos, ha_mk⟩⟩
  rintro _ ⟨u, hu, rfl⟩
  have hmem := hr₀_sub hu
  rw [mem_preimage, ← hφ_eq u hmem.1]
  exact hmem.2

private lemma continuous_ptLin_symm {f : T2 → T2}
    (hcd : ContMDiff M2 M2 1 f)
    (hf_bij : ∀ y : T2, Function.Bijective (torusMfderiv f y)) :
    Continuous (fun y : T2 ↦ ((ptLin f hf_bij y).symm : E2 →L[ℝ] E2)) := by
  let toMat : (E2 →L[ℝ] E2) → Matrix (Fin 2) (Fin 2) ℝ := fun B ↦
    Matrix.of fun i j ↦ (B (EuclideanSpace.single j 1)) i
  have htoMat_cont : Continuous toMat := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    exact (PiLp.continuous_apply 2 _ i).comp
      (isBoundedBilinearMap_apply.continuous.comp (continuous_id.prodMk continuous_const))
  have hcont_M : Continuous (fun y : T2 ↦ toMat ((ptLin f hf_bij y : E2 ≃L[ℝ] E2) : E2 →L[ℝ] E2)) :=
    htoMat_cont.comp (continuous_ptLin hcd hf_bij)
  have hBM : ∀ B : E2 →L[ℝ] E2, Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (toMat B) = B := by
    intro B
    ext v i
    rw [Matrix.toEuclideanCLM_apply_apply]
    have hv : v = ∑ j : Fin 2, v j • (EuclideanSpace.single j 1 : E2) := by
      ext k
      fin_cases k <;>
        simp [EuclideanSpace.single, Fin.sum_univ_two]
    conv_rhs => rw [hv, map_sum]
    simp [toMat, Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_comm]
  have hdet_ne : ∀ y : T2,
      (toMat ((ptLin f hf_bij y : E2 ≃L[ℝ] E2) : E2 →L[ℝ] E2)).det ≠ 0 := by
    intro y
    rw [← Matrix.det_toEuclideanCLM (toMat _), hBM]
    exact (ptLin f hf_bij y).toLinearEquiv.isUnit_det'.ne_zero
  have hinv_eq : ∀ y : T2,
      ((ptLin f hf_bij y).symm : E2 →L[ℝ] E2) =
        Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
          ((toMat ((ptLin f hf_bij y : E2 ≃L[ℝ] E2) : E2 →L[ℝ] E2))⁻¹) := by
    intro y
    let B : E2 →L[ℝ] E2 := ((ptLin f hf_bij y : E2 ≃L[ℝ] E2) : E2 →L[ℝ] E2)
    refine ContinuousLinearMap.ext fun v ↦ ?_
    apply (ptLin f hf_bij y).injective
    change (ptLin f hf_bij y) ((ptLin f hf_bij y).symm v) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    change v = B (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (toMat B)⁻¹ v)
    conv_rhs => lhs; rw [← hBM B]
    ext i
    simp only [Matrix.toEuclideanCLM_apply_apply]
    have hmv : toMat B *ᵥ ((toMat B)⁻¹ *ᵥ v.ofLp) = v.ofLp := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet_ne y)),
        Matrix.one_mulVec]
    simpa [Matrix.mulVec, dotProduct] using (congrFun hmv i).symm
  have hinv_cont : Continuous (fun y : T2 ↦
      (toMat ((ptLin f hf_bij y : E2 ≃L[ℝ] E2) : E2 →L[ℝ] E2))⁻¹) := by
    have hdet_cont : Continuous (fun y : T2 ↦
        (toMat ((ptLin f hf_bij y : E2 ≃L[ℝ] E2) : E2 →L[ℝ] E2)).det) :=
      Continuous.matrix_det hcont_M
    have hadj_cont : Continuous (fun y : T2 ↦
        (toMat ((ptLin f hf_bij y : E2 ≃L[ℝ] E2) : E2 →L[ℝ] E2)).adjugate) :=
      Continuous.matrix_adjugate hcont_M
    have heq_inv : ∀ y : T2,
        (toMat ((ptLin f hf_bij y : E2 ≃L[ℝ] E2) : E2 →L[ℝ] E2))⁻¹ =
          ((toMat ((ptLin f hf_bij y : E2 ≃L[ℝ] E2) : E2 →L[ℝ] E2)).det)⁻¹ •
            (toMat ((ptLin f hf_bij y : E2 ≃L[ℝ] E2) : E2 →L[ℝ] E2)).adjugate := fun y ↦ by
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    simp_rw [heq_inv]
    exact (hdet_cont.inv₀ hdet_ne).smul hadj_cont
  exact (funext hinv_eq).symm ▸ Matrix.continuous_toEuclideanCLM.comp hinv_cont

private lemma exists_ptLin_uniform_log_bound {f : T2 → T2}
    (hcd : ContMDiff M2 M2 1 f)
    (hf_bij : ∀ y : T2, Function.Bijective (torusMfderiv f y)) :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ y : T2, |Real.log ‖((ptLin f hf_bij y : E2 ≃L[ℝ] E2) : E2 →L[ℝ] E2)‖| ≤ B) ∧
      (∀ y : T2, |Real.log ‖((ptLin f hf_bij y).symm : E2 →L[ℝ] E2)‖| ≤ B) := by
  obtain ⟨M, hM, hM_bd⟩ := UnitAddTorus.exists_mfderiv_norm_bound_fin_two hcd hf_bij
  obtain ⟨d_min, _, hd_min_pos, hd_bd⟩ := UnitAddTorus.exists_absDet_bounds_fin_two hcd hf_bij
  let c_lo : ℝ := min (Real.sqrt d_min) (1 / M)
  let c_hi : ℝ := max M (M / d_min)
  have hc_lo_pos : 0 < c_lo := lt_min (Real.sqrt_pos.mpr hd_min_pos) (by positivity)
  have hc_hi_pos : 0 < c_hi := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let B : ℝ := max |Real.log c_lo| |Real.log c_hi|
  have hB_nn : 0 ≤ B := le_trans (abs_nonneg _) (le_max_left _ _)
  refine ⟨B, hB_nn, fun y ↦ ?_, fun y ↦ ?_⟩
  · have hnorm_eq := opNorm_ptLin_eq hf_bij y
    have hupper : ‖((ptLin f hf_bij y : E2 ≃L[ℝ] E2) : E2 →L[ℝ] E2)‖ ≤ c_hi := by
      rw [hnorm_eq]
      exact (hM_bd y).trans (le_max_left _ _)
    have hlower : c_lo ≤ ‖((ptLin f hf_bij y : E2 ≃L[ℝ] E2) : E2 →L[ℝ] E2)‖ := by
      have h1 := (ptLin f hf_bij y).one_le_norm_mul_norm_symm
      rw [(ptLin f hf_bij y).norm_symm_euclidean_fin_two, det_ptLin_apply hf_bij y] at h1
      have hadet_pos : 0 < |(torusMfderiv f y).toLinearMap.det| := hd_min_pos.trans_le (hd_bd y).1
      have h1_div : 1 ≤ ‖((ptLin f hf_bij y : E2 ≃L[ℝ] E2) : E2 →L[ℝ] E2)‖ ^ 2 /
          |(torusMfderiv f y).toLinearMap.det| := by
        calc (1 : ℝ) ≤ ‖((ptLin f hf_bij y : E2 ≃L[ℝ] E2) : E2 →L[ℝ] E2)‖ *
              (‖((ptLin f hf_bij y : E2 ≃L[ℝ] E2) : E2 →L[ℝ] E2)‖ /
                |(torusMfderiv f y).toLinearMap.det|) := h1
          _ = ‖((ptLin f hf_bij y : E2 ≃L[ℝ] E2) : E2 →L[ℝ] E2)‖ ^ 2 /
                |(torusMfderiv f y).toLinearMap.det| := by ring
      have hsq : d_min ≤ ‖((ptLin f hf_bij y : E2 ≃L[ℝ] E2) : E2 →L[ℝ] E2)‖ ^ 2 :=
        (hd_bd y).1.trans ((one_le_div hadet_pos).mp h1_div)
      have hsqrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (norm_nonneg _)] at hsqrt
      exact (min_le_left _ _).trans hsqrt
    have hlog_lo : Real.log c_lo ≤ Real.log ‖((ptLin f hf_bij y : E2 ≃L[ℝ] E2) : E2 →L[ℝ] E2)‖ :=
      Real.log_le_log hc_lo_pos hlower
    have hlog_hi : Real.log ‖((ptLin f hf_bij y : E2 ≃L[ℝ] E2) : E2 →L[ℝ] E2)‖ ≤ Real.log c_hi :=
      Real.log_le_log (ptLin f hf_bij y).norm_pos hupper
    exact abs_le.mpr
      ⟨by linarith [neg_abs_le (Real.log c_lo), le_max_left |Real.log c_lo| |Real.log c_hi|],
       hlog_hi.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  · have hsymm_eq := (ptLin f hf_bij y).norm_symm_euclidean_fin_two
    rw [opNorm_ptLin_eq hf_bij y, det_ptLin_apply hf_bij y] at hsymm_eq
    have hupper : ‖((ptLin f hf_bij y).symm : E2 →L[ℝ] E2)‖ ≤ c_hi := by
      rw [hsymm_eq]
      have hM_nn : 0 ≤ M := (norm_nonneg (torusMfderiv f y)).trans (hM_bd y)
      calc ‖torusMfderiv f y‖ / |(torusMfderiv f y).toLinearMap.det|
          ≤ M / d_min := div_le_div₀ hM_nn (hM_bd y) hd_min_pos (hd_bd y).1
        _ ≤ c_hi := le_max_right _ _
    have hlower : c_lo ≤ ‖((ptLin f hf_bij y).symm : E2 →L[ℝ] E2)‖ := by
      have h1 := (ptLin f hf_bij y).one_le_norm_mul_norm_symm
      rw [opNorm_ptLin_eq hf_bij y] at h1
      have hM_symm : 1 ≤ M * ‖((ptLin f hf_bij y).symm : E2 →L[ℝ] E2)‖ :=
        h1.trans (mul_le_mul_of_nonneg_right (hM_bd y) (norm_nonneg _))
      have h1M : 1 / M ≤ ‖((ptLin f hf_bij y).symm : E2 →L[ℝ] E2)‖ := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      exact (min_le_right _ _).trans h1M
    have hlog_lo : Real.log c_lo ≤ Real.log ‖((ptLin f hf_bij y).symm : E2 →L[ℝ] E2)‖ :=
      Real.log_le_log hc_lo_pos hlower
    have hlog_hi : Real.log ‖((ptLin f hf_bij y).symm : E2 →L[ℝ] E2)‖ ≤ Real.log c_hi :=
      Real.log_le_log (ptLin f hf_bij y).symm.norm_pos hupper
    exact abs_le.mpr
      ⟨by linarith [neg_abs_le (Real.log c_lo), le_max_left |Real.log c_lo| |Real.log c_hi|],
       hlog_hi.trans ((le_abs_self _).trans (le_max_right _ _))⟩

/-! ### 2. Non-bijectivity and degree lower bound from positive expansion -/

private lemma exists_positive_step_witness {f : T2 → T2}
    (hpos : HasPositiveToralExpansion f) :
    ∃ (N : ℕ) (r : ℝ), 1 ≤ N ∧ 0 < r ∧
      ∀ (x : T2) (v : TS2 x), @norm (TS2 x) _ v = 1 →
        (N : ℝ) * r ≤ torusFiberExpansionStep f N x v := by
  let S : Set ℝ := {r : ℝ | ∃ n : ℕ, 1 ≤ n ∧
    ∀ (x : T2) (v : TS2 x), @norm (TS2 x) _ v = 1 →
      (n : ℝ) * r ≤ torusFiberExpansionStep f n x v}
  have hS_ne : S.Nonempty := by
    by_contra hemp
    have hemp' : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hemp
    have h0 : torusFiberExpansionRate f = 0 := by
      dsimp only [S] at hemp'
      rw [torusFiberExpansionRate_def, hemp', Real.sSup_empty]
    rw [hasPositiveToralExpansion_iff, h0] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨r, ⟨N, hN, hr_bd⟩, hr_pos⟩ := exists_lt_of_lt_csSup hS_ne hpos
  exact ⟨N, r, hN, hr_pos, hr_bd⟩

/-- Every conservative `C^1` covering endomorphism of `UnitAddTorus (Fin 2)` with positive toral
fiber expansion is non-bijective. -/
theorem not_bijective_of_hasPositiveToralExpansion
    {E : Matrix (Fin 2) (Fin 2) ℤ} {f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)}
    (hf : PaperLib.UnitAddTorus.IsConservativeCoveringEndo 1 E f)
    (hpos : HasPositiveToralExpansion f) :
    ¬ Function.Bijective f := by
  intro hf_bij
  obtain ⟨N, r, hN, hr_pos, hr_bd⟩ := exists_positive_step_witness hpos
  have hiter := conservativeCovering_iterate hf N
  let g := f^[N]
  have hg_bij : Function.Bijective g := hf_bij.iterate N
  let x : T2 := g 0
  have hfib_eq : g ⁻¹' {x} = {0} := by
    ext y
    exact hg_bij.1.eq_iff
  have hsum1 := UnitAddTorus.sum_inv_abs_det_mfderiv_fiber hiter.1 hiter.2.1 hiter.2.2 x
  rw [hfib_eq, finsum_mem_singleton] at hsum1
  have hdet_eq : |(torusMfderiv g 0).toLinearMap.det| = 1 := by
    have hne : |(torusMfderiv g 0).toLinearMap.det| ≠ 0 := by
      intro hz
      rw [hz, _root_.inv_zero] at hsum1
      exact zero_ne_one hsum1
    exact inv_eq_one.mp hsum1
  let L : E2 ≃L[ℝ] E2 := ptLin g hiter.2.1 0
  have hL_det : |LinearMap.det (L : E2 →ₗ[ℝ] E2)| = 1 := by
    rw [det_ptLin_apply hiter.2.1 0]
    exact hdet_eq
  have hL_symm_norm : ‖(L.symm : E2 →L[ℝ] E2)‖ = ‖(L : E2 →L[ℝ] E2)‖ := by
    rw [L.norm_symm_euclidean_fin_two, hL_det, div_one]
  have hL_ge_one : 1 ≤ ‖(L : E2 →L[ℝ] E2)‖ := by
    have h1 := L.one_le_norm_mul_norm_symm
    rw [hL_symm_norm] at h1
    nlinarith [norm_nonneg (L : E2 →L[ℝ] E2)]
  obtain ⟨hu_norm, hL_inv_u, -⟩ := L.symm.planar_svd
  let u : E2 := Projectivization.planarMinUnitVec (L.symm : E2 →L[ℝ] E2)
  have hu_le_one : ‖L.symm u‖ ≤ 1 := by
    rw [hL_inv_u]
    exact inv_le_one_of_one_le₀ hL_ge_one
  have hu_pos : 0 < ‖L.symm u‖ := by
    rw [norm_pos_iff]
    exact L.symm.map_ne_zero_iff.mpr (Projectivization.planarMinUnitVec_ne_zero _)
  let v : TS2 x := (tsToE2 x).symm u
  have hv_norm : @norm (TS2 x) _ v = 1 := by
    rw [norm_tsToE2_symm]
    exact hu_norm
  have hinv_v_eq : (tsToE2 0) ((tangentInvMap M2 g 0) v) = L.symm u := by
    apply L.injective
    have h1 : L ((tsToE2 0) ((tangentInvMap M2 g 0) v)) =
        (tsToE2 x) ((torusMfderiv g 0) ((tangentInvMap M2 g 0) v)) := by
      change (tsToE2 x) ((torusMfderiv g 0) ((tsToE2 0).symm ((tsToE2 0) _))) = _
      rw [(tsToE2 0).symm_apply_apply]
    rw [h1, mfderiv_apply_tangentInvMap M2 (hiter.2.1 0) v, ContinuousLinearEquiv.apply_symm_apply]
    exact ((tsToE2 x).apply_symm_apply u).symm
  have hinv_norm_eq : @norm (TS2 0) _ ((tangentInvMap M2 g 0) v) = ‖L.symm u‖ := by
    rw [← (tsToE2 0).norm_map, hinv_v_eq]
  have hstep_le : torusFiberExpansionStep f N x v ≤ 0 := by
    rw [torusFiberExpansionStep_def, show f^[N] = g from rfl, hfib_eq, finsum_mem_singleton,
      hinv_norm_eq, hdet_eq, div_one]
    exact Real.log_nonpos hu_pos.le hu_le_one
  have hpos_step : 0 < (N : ℝ) * r := mul_pos (Nat.cast_pos.mpr (by omega)) hr_pos
  linarith [hr_bd x v hv_norm]

/-- Every conservative `C^1` covering endomorphism of `UnitAddTorus (Fin 2)` in homotopy class
`E` with positive toral fiber expansion satisfies `2 ≤ Int.natAbs E.det`. -/
theorem two_le_natAbs_det_of_hasPositiveToralExpansion
    {E : Matrix (Fin 2) (Fin 2) ℤ} {f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)}
    (hf : PaperLib.UnitAddTorus.IsConservativeCoveringEndo 1 E f)
    (hpos : HasPositiveToralExpansion f) :
    2 ≤ Int.natAbs E.det := by
  obtain ⟨F, hF_cont, hF_lift, hF_eq⟩ := hf.2.2.2
  have hcov : IsCoveringMap f := UnitAddTorus.isCoveringMap_of_contMDiff_bijective hf.1 hf.2.1
  have hnbij : ¬ Function.Bijective f := not_bijective_of_hasPositiveToralExpansion hf hpos
  exact UnitAddTorus.two_le_natAbs_det_of_isCoveringMap_not_bijective hcov hnbij hF_cont hF_lift
    hF_eq

/-! ### 3. Unconditional positive-expansion implies non-uniform hyperbolicity -/

private lemma tangentInvMap_comp_bijective {g₁ g₂ : T2 → T2}
    (h₁ : ∀ y : T2, Function.Bijective (torusMfderiv g₁ y))
    (h₂ : ∀ y : T2, Function.Bijective (torusMfderiv g₂ y))
    (z : T2) (v : TS2 (g₁ (g₂ z))) :
    tangentInvMap M2 (g₁ ∘ g₂) z v =
      tangentInvMap M2 g₂ z (tangentInvMap M2 g₁ (g₂ z) v) := by
  have h₁₂ : Function.Bijective (torusMfderiv (g₁ ∘ g₂) z) := by
    dsimp only [torusMfderiv]
    rw [mfderiv_comp z (mdifferentiableAt_of_bij h₁ (g₂ z)) (mdifferentiableAt_of_bij h₂ z)]
    exact (h₁ (g₂ z)).comp (h₂ z)
  apply h₁₂.1
  rw [mfderiv_apply_tangentInvMap M2 h₁₂ v]
  symm
  dsimp only [torusMfderiv]
  rw [mfderiv_comp z (mdifferentiableAt_of_bij h₁ (g₂ z)) (mdifferentiableAt_of_bij h₂ z),
    ContinuousLinearMap.comp_apply]
  change (torusMfderiv g₁ (g₂ z)) ((torusMfderiv g₂ z)
    (tangentInvMap M2 g₂ z (tangentInvMap M2 g₁ (g₂ z) v))) = v
  rw [mfderiv_apply_tangentInvMap M2 (h₂ z), mfderiv_apply_tangentInvMap M2 (h₁ (g₂ z))]

private lemma abs_det_mfderiv_comp_bijective {g₁ g₂ : T2 → T2}
    (h₁ : ∀ y : T2, Function.Bijective (torusMfderiv g₁ y))
    (h₂ : ∀ y : T2, Function.Bijective (torusMfderiv g₂ y))
    (z : T2) :
    |(torusMfderiv (g₁ ∘ g₂) z).toLinearMap.det| =
      |(torusMfderiv g₁ (g₂ z)).toLinearMap.det| * |(torusMfderiv g₂ z).toLinearMap.det| := by
  dsimp only [torusMfderiv]
  rw [mfderiv_comp z (mdifferentiableAt_of_bij h₁ (g₂ z)) (mdifferentiableAt_of_bij h₂ z)]
  let L₁ : R2 →ₗ[ℝ] R2 := (mfderiv M2 M2 g₁ (g₂ z)).toLinearMap
  let L₂ : R2 →ₗ[ℝ] R2 := (mfderiv M2 M2 g₂ z).toLinearMap
  change |(L₁.comp L₂).det| = |L₁.det| * |L₂.det|
  rw [LinearMap.det_comp, abs_mul]

private lemma torusFiberExpansionStep_iterate_mul_ge
    {g : T2 → T2} (hcd : ContMDiff M2 M2 1 g)
    (hbij : ∀ y : T2, Function.Bijective (torusMfderiv g y))
    (hmp : MeasurePreserving g volT2 volT2) {c : ℝ}
    (hc : ∀ (x : T2) (v : TS2 x), @norm (TS2 x) _ v = 1 →
      c ≤ torusFiberExpansionStep g 1 x v) :
    ∀ (m : ℕ), 1 ≤ m → ∀ (x : T2) (v : TS2 x), @norm (TS2 x) _ v = 1 →
      (m : ℝ) * c ≤ torusFiberExpansionStep g m x v := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro x v hv
    simpa only [Nat.cast_one, one_mul] using hc x v hv
  | succ k hk ih =>
    intro x v hv
    have hk1 : ContMDiff M2 M2 1 (g^[k]) := hcd.iterate k
    have hbk : ∀ y : T2, Function.Bijective (torusMfderiv (g^[k]) y) :=
      bijective_mfderiv_iterate hbij k
    have hmpk : MeasurePreserving (g^[k]) volT2 volT2 := hmp.iterate k
    have hcov_g : IsCoveringMap g := UnitAddTorus.isCoveringMap_of_contMDiff_bijective hcd hbij
    have hcov_gk : IsCoveringMap (g^[k]) :=
      UnitAddTorus.isCoveringMap_of_contMDiff_bijective hk1 hbk
    have hcov_gk1 : IsCoveringMap (g^[k + 1]) :=
      UnitAddTorus.isCoveringMap_of_contMDiff_bijective (hcd.iterate (k + 1))
        (bijective_mfderiv_iterate hbij (k + 1))
    have hfin_g := UnitAddTorus.finite_fiber_of_isCoveringMap hcov_g x
    have hfin_gk := fun y ↦ UnitAddTorus.finite_fiber_of_isCoveringMap hcov_gk y
    have hfin_gk1 := UnitAddTorus.finite_fiber_of_isCoveringMap hcov_gk1 x
    have hfinset_eq : hfin_gk1.toFinset =
        hfin_g.toFinset.biUnion (fun y ↦ (hfin_gk y).toFinset) := by
      ext z
      simp only [Finite.mem_toFinset, Finset.mem_biUnion, mem_preimage, mem_singleton_iff]
      constructor
      · intro hz
        refine ⟨(g^[k]) z, ?_, rfl⟩
        simpa [Function.iterate_succ_apply'] using hz
      · rintro ⟨y, hy, hzk⟩
        change (g^[k + 1]) z = x
        rw [Function.iterate_succ_apply', hzk, hy]
    have hdisj : (hfin_g.toFinset : Set T2).PairwiseDisjoint
        (fun y ↦ (hfin_gk y).toFinset) := fun y₁ _ y₂ _ hne ↦ by
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      simp only [Finite.mem_toFinset, mem_preimage, mem_singleton_iff] at hz₁ hz₂
      exact hne (hz₁.symm.trans hz₂)
    rw [torusFiberExpansionStep_def, finsum_mem_eq_finite_toFinset_sum _ hfin_gk1, hfinset_eq,
      Finset.sum_biUnion hdisj]
    have hterm_y : ∀ y ∈ hfin_g.toFinset,
        Real.log (@norm (TS2 y) _ ((tangentInvMap M2 g y) v)) /
          |(torusMfderiv g y).toLinearMap.det| +
          ((k : ℝ) * c) / |(torusMfderiv g y).toLinearMap.det| ≤
        ∑ z ∈ (hfin_gk y).toFinset,
          Real.log (@norm (TS2 z) _ ((tangentInvMap M2 (g^[k + 1]) z) v)) /
            |(torusMfderiv (g^[k + 1]) z).toLinearMap.det| := by
      intro y hy
      have hyx : g y = x := hfin_g.mem_toFinset.mp hy
      let w : TS2 y := (tangentInvMap M2 g y) v
      have hw_ne : w ≠ 0 := by
        intro hw0
        have hv0 : v = 0 := by
          have : (torusMfderiv g y) w = v := mfderiv_apply_tangentInvMap M2 (hbij y) v
          rw [hw0, map_zero] at this
          exact this.symm
        have hnv : @norm (TS2 x) _ v = 0 := by rw [hv0, norm_zero]
        linarith [hv, hnv]
      have hw_norm_pos : 0 < @norm (TS2 y) _ w := norm_pos_iff.mpr hw_ne
      set nw : ℝ := @norm (TS2 y) _ w
      let u : TS2 y := nw⁻¹ • w
      have hu_norm : @norm (TS2 y) _ u = 1 := by
        dsimp [u]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_norm_pos.le),
          inv_mul_cancel₀ hw_norm_pos.ne']
      have hw_eq : w = nw • u := by
        dsimp [u]
        rw [smul_smul, mul_inv_cancel₀ hw_norm_pos.ne', one_smul]
      have hdet_g_pos : 0 < |(torusMfderiv g y).toLinearMap.det| := abs_pos.mpr
        ((LinearEquiv.ofBijective (torusMfderiv g y).toLinearMap (hbij y)).isUnit_det').ne_zero
      have hsum_z_eq :
          ∑ z ∈ (hfin_gk y).toFinset,
            Real.log (@norm (TS2 z) _ ((tangentInvMap M2 (g^[k + 1]) z) v)) /
              |(torusMfderiv (g^[k + 1]) z).toLinearMap.det| =
          (Real.log nw *
            ∑ z ∈ (hfin_gk y).toFinset, |(torusMfderiv (g^[k]) z).toLinearMap.det|⁻¹ +
            ∑ z ∈ (hfin_gk y).toFinset,
              Real.log (@norm (TS2 z) _ ((tangentInvMap M2 (g^[k]) z) u)) /
                |(torusMfderiv (g^[k]) z).toLinearMap.det|) /
            |(torusMfderiv g y).toLinearMap.det| := by
        have hpiece : ∀ z ∈ (hfin_gk y).toFinset,
            Real.log (@norm (TS2 z) _ ((tangentInvMap M2 (g^[k + 1]) z) v)) /
              |(torusMfderiv (g^[k + 1]) z).toLinearMap.det| =
            (Real.log nw * |(torusMfderiv (g^[k]) z).toLinearMap.det|⁻¹ +
              Real.log (@norm (TS2 z) _ ((tangentInvMap M2 (g^[k]) z) u)) /
                |(torusMfderiv (g^[k]) z).toLinearMap.det|) /
              |(torusMfderiv g y).toLinearMap.det| := by
          intro z hz
          have hzy : (g^[k]) z = y := hfin_gk y |>.mem_toFinset.mp hz
          have hinv_z : (tangentInvMap M2 (g^[k + 1]) z) v =
              nw • ((tangentInvMap M2 (g^[k]) z) u) := by
            have hc' : g^[k + 1] = g ∘ g^[k] := Function.iterate_succ' g k
            rw [hc', tangentInvMap_comp_bijective hbij hbk z v, hzy]
            change (tangentInvMap M2 (g^[k]) z) w = _
            have h_smul : (tangentInvMap M2 (g^[k]) z) (nw • (u : TS2 ((g^[k]) z))) =
                nw • (tangentInvMap M2 (g^[k]) z) u :=
              (tangentInvMap M2 (g^[k]) z).map_smul nw (u : TS2 ((g^[k]) z))
            conv_lhs => rw [hw_eq]
            exact h_smul
          have hu_inv_ne : (tangentInvMap M2 (g^[k]) z) u ≠ 0 := by
            intro h0
            have happ := mfderiv_apply_tangentInvMap M2 (hbk z) u
            rw [hzy] at happ
            have hu0 : u = 0 := by
              have : (torusMfderiv (g^[k]) z) ((tangentInvMap M2 (g^[k]) z) u) = u := happ
              rw [h0, map_zero] at this
              exact this.symm
            have hnu : @norm (TS2 y) _ u = 0 := by rw [hu0, norm_zero]
            linarith [hu_norm, hnu]
          have hlog_z : Real.log (@norm (TS2 z) _ ((tangentInvMap M2 (g^[k + 1]) z) v)) =
              Real.log nw +
                Real.log (@norm (TS2 z) _ ((tangentInvMap M2 (g^[k]) z) u)) := by
            rw [hinv_z, norm_smul, Real.norm_of_nonneg hw_norm_pos.le,
              Real.log_mul hw_norm_pos.ne' (norm_pos_iff.mpr hu_inv_ne).ne']
          have hdet_z : |(torusMfderiv (g^[k + 1]) z).toLinearMap.det| =
              |(torusMfderiv g y).toLinearMap.det| *
                |(torusMfderiv (g^[k]) z).toLinearMap.det| := by
            have hc' : g^[k + 1] = g ∘ g^[k] := Function.iterate_succ' g k
            rw [hc', abs_det_mfderiv_comp_bijective hbij hbk z, hzy]
          rw [hlog_z, hdet_z]
          ring
        rw [Finset.sum_congr rfl hpiece, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsum_z_eq]
      have hsum1_k := UnitAddTorus.sum_inv_abs_det_mfderiv_fiber hk1 hbk hmpk y
      rw [finsum_mem_eq_finite_toFinset_sum _ (hfin_gk y)] at hsum1_k
      have hih_y := ih y u hu_norm
      rw [torusFiberExpansionStep_def, finsum_mem_eq_finite_toFinset_sum _ (hfin_gk y)] at hih_y
      rw [hsum1_k, mul_one, add_div]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right hih_y hdet_g_pos.le)
    have hsum_all := Finset.sum_le_sum hterm_y
    rw [Finset.sum_add_distrib] at hsum_all
    have hfirst : c ≤ ∑ y ∈ hfin_g.toFinset,
        Real.log (@norm (TS2 y) _ ((tangentInvMap M2 g y) v)) /
          |(torusMfderiv g y).toLinearMap.det| := by
      have h := hc x v hv
      rwa [torusFiberExpansionStep_def, Function.iterate_one,
        finsum_mem_eq_finite_toFinset_sum _ hfin_g] at h
    have hsecond : ∑ y ∈ hfin_g.toFinset,
        ((k : ℝ) * c) / |(torusMfderiv g y).toLinearMap.det| = (k : ℝ) * c := by
      have hsum1 := UnitAddTorus.sum_inv_abs_det_mfderiv_fiber hcd hbij hmp x
      rw [finsum_mem_eq_finite_toFinset_sum _ hfin_g] at hsum1
      simp_rw [div_eq_mul_inv]
      rw [← Finset.mul_sum, hsum1, mul_one]
    rw [hsecond] at hsum_all
    push_cast
    linarith

private lemma measurable_indicator_comp_continuousOn {s : Set T2} (hs : IsOpen s)
    {f : T2 → T2} (hf : ContinuousOn f s) {ψ : T2 → ℝ} (hψ : Measurable ψ) :
    Measurable (s.indicator (ψ ∘ f)) := by
  classical
  intro A hA
  have heq : s.indicator (ψ ∘ f) ⁻¹' A =
      (if (0 : ℝ) ∈ A then sᶜ else ∅) ∪
        Subtype.val '' ((s.domRestrict f) ⁻¹' (ψ ⁻¹' A)) := by
    ext x
    simp only [mem_preimage, mem_union, mem_image, Subtype.exists, domRestrict_apply]
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx]
      simp only [Function.comp_apply]
      constructor
      · intro hfx
        exact Or.inr ⟨x, hx, hfx, rfl⟩
      · rintro (h0 | ⟨y, hy, hyA, rfl⟩)
        · split_ifs at h0 with hA0
          · exact absurd hx h0
          · simp at h0
        · exact hyA
    · rw [indicator_of_notMem hx]
      constructor
      · intro h0
        left
        simp [h0, hx]
      · rintro (h0 | ⟨y, hy, _, rfl⟩)
        · split_ifs at h0 with hA0
          · exact hA0
          · simp at h0
        · exact absurd hy hx
  rw [heq]
  refine MeasurableSet.union ?_ ?_
  · split_ifs
    · exact hs.measurableSet.compl
    · exact MeasurableSet.empty
  · have hemb : MeasurableEmbedding (Subtype.val : s → T2) :=
      MeasurableEmbedding.subtypeVal hs.measurableSet
    exact hemb.measurableSet_image.mpr
      ((continuousOn_iff_continuous_domRestrict.mp hf).measurable (hψ hA))

private lemma measurable_finsum_fiber_covering {g : T2 → T2} (hcov : IsCoveringMap g)
    {ψ : T2 → ℝ} (hψ : Measurable ψ) :
    Measurable (fun x : T2 ↦ ∑ᶠ y ∈ g ⁻¹' {x}, ψ y) := by
  classical
  have hsurj := UnitAddTorus.surjective_of_isCoveringMap hcov
  let fibNonempty : ∀ x₀ : T2, Nonempty ↥(g ⁻¹' {x₀}) := fun x₀ ↦
    ⟨⟨(hsurj x₀).choose, (hsurj x₀).choose_spec⟩⟩
  let triv (x₀ : T2) : Trivialization ↥(g ⁻¹' {x₀}) g :=
    have := fibNonempty x₀; (hcov x₀).toTrivialization
  have hU_open : ∀ x₀ : T2, IsOpen (triv x₀).baseSet := fun x₀ ↦ (triv x₀).open_baseSet
  have hx₀_U : ∀ x₀ : T2, x₀ ∈ (triv x₀).baseSet := fun x₀ ↦ by
    have := fibNonempty x₀; exact (hcov x₀).mem_toTrivialization_baseSet
  obtain ⟨T, hT_cov⟩ := isCompact_univ.elim_finite_subcover (fun x₀ ↦ (triv x₀).baseSet) hU_open
    fun x _ ↦ mem_iUnion.mpr ⟨x, hx₀_U x⟩
  let pts : Fin T.card → T2 := fun k ↦ (T.equivFin.symm k).val
  let m : ℕ := T.card
  let Q : Fin m → Set T2 :=
    fun k ↦ (triv (pts k)).baseSet \ ⋃ j ∈ Finset.Iio k, (triv (pts j)).baseSet
  have hQ_meas : ∀ k : Fin m, MeasurableSet (Q k) := fun k ↦
    (hU_open (pts k)).measurableSet.diff
      (MeasurableSet.biUnion (Finset.countable_toSet _) fun j _ ↦ (hU_open (pts j)).measurableSet)
  have hQ_sub : ∀ k : Fin m, Q k ⊆ (triv (pts k)).baseSet := fun _ ↦ sdiff_subset
  have hQ_disj : Pairwise (Disjoint on Q) := fun j k hne ↦ by
    rcases lt_or_gt_of_ne hne with hjk | hkj
    · refine Set.disjoint_left.mpr fun x hxj hxk ↦ hxk.2 ?_
      exact mem_biUnion (Finset.mem_Iio.mpr hjk) (hQ_sub j hxj)
    · refine Set.disjoint_right.mpr fun x hxk hxj ↦ hxj.2 ?_
      exact mem_biUnion (Finset.mem_Iio.mpr hkj) (hQ_sub k hxk)
  have hQ_univ : (⋃ k : Fin m, Q k) = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨z, hzT, hxz⟩ := mem_iUnion₂.mp (hT_cov (mem_univ x))
    let k₀ : Fin m := T.equivFin ⟨z, hzT⟩
    let S_idx : Finset (Fin m) := Finset.univ.filter fun j ↦ x ∈ (triv (pts j)).baseSet
    have hS_ne : S_idx.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, by
      have h_eq : pts k₀ = z := congrArg Subtype.val (T.equivFin.symm_apply_apply ⟨z, hzT⟩)
      rw [h_eq]; exact hxz⟩⟩
    refine ⟨S_idx.min' hS_ne, (Finset.mem_filter.mp (Finset.min'_mem S_idx hS_ne)).2, fun hm ↦ ?_⟩
    obtain ⟨j, hj_lt, hxj⟩ := mem_iUnion₂.mp hm
    exact (Finset.mem_Iio.mp hj_lt).not_ge
      (Finset.min'_le S_idx j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩))
  let Fk : Fin m → T2 → ℝ := fun k x ↦
    let x₀ := pts k
    have : Fintype ↥(g ⁻¹' {x₀}) := (UnitAddTorus.finite_fiber_of_isCoveringMap hcov x₀).fintype
    ∑ z : ↥(g ⁻¹' {x₀}),
      (triv x₀).baseSet.indicator (ψ ∘ fun w : T2 ↦ (triv x₀).toOpenPartialHomeomorph.symm (w, z)) x
  have hFk_meas : ∀ k : Fin m, Measurable (Fk k) := fun k ↦ by
    dsimp only [Fk]
    refine Finset.measurable_sum _ fun z _ ↦
      measurable_indicator_comp_continuousOn (hU_open (pts k)) ?_ hψ
    exact (triv (pts k)).continuousOn_invFun.comp (continuousOn_id.prodMk continuousOn_const)
      fun w hw ↦ (triv (pts k)).target_eq ▸ ⟨hw, trivial⟩
  have hFk_eq : ∀ (k : Fin m) (x : T2), x ∈ (triv (pts k)).baseSet →
      Fk k x = ∑ᶠ y ∈ g ⁻¹' {x}, ψ y := by
    intro k x hx
    let x₀ := pts k
    let t := triv x₀
    have hfin_x := UnitAddTorus.finite_fiber_of_isCoveringMap hcov x
    have hfin_x₀ := UnitAddTorus.finite_fiber_of_isCoveringMap hcov x₀
    have : Fintype ↥(g ⁻¹' {x}) := hfin_x.fintype
    have : Fintype ↥(g ⁻¹' {x₀}) := hfin_x₀.fintype
    let e : ↥(g ⁻¹' {x₀}) ≃ ↥(g ⁻¹' {x}) :=
      { toFun := fun z ↦ ⟨t.toOpenPartialHomeomorph.symm (x, z), t.proj_symm_apply' hx⟩
        invFun := fun y ↦ (t y.val).2
        left_inv := fun z ↦ congrArg Prod.snd
          (t.toOpenPartialHomeomorph.right_inv (t.target_eq ▸ ⟨hx, trivial⟩))
        right_inv := fun y ↦ Subtype.ext <| by
          have hsrc := t.mem_source.mpr (y.property.symm ▸ hx)
          have hpair : t y.val = (x, (t y.val).2) :=
            Prod.ext ((t.proj_toFun y.val hsrc).trans y.property) rfl
          calc t.toOpenPartialHomeomorph.symm (x, (t y.val).2)
              = t.toOpenPartialHomeomorph.symm (t y.val) := by rw [← hpair]
            _ = y.val := t.toOpenPartialHomeomorph.left_inv hsrc }
    have hsum1 : ∑ᶠ y ∈ g ⁻¹' {x}, ψ y = ∑ y : ↥(g ⁻¹' {x}), ψ y.val := by
      rw [finsum_mem_eq_finite_toFinset_sum _ hfin_x]
      exact Finset.sum_subtype hfin_x.toFinset (fun _ ↦ hfin_x.mem_toFinset) ψ
    rw [hsum1, ← Fintype.sum_equiv e (fun z ↦ ψ (e z).val) (fun y ↦ ψ y.val) (fun _ ↦ rfl)]
    dsimp only [Fk]
    refine Finset.sum_congr (by convert rfl) fun z _ ↦ ?_
    rw [indicator_of_mem hx]; rfl
  have hfun_eq : (fun x : T2 ↦ ∑ᶠ y ∈ g ⁻¹' {x}, ψ y) =
      fun x : T2 ↦ ∑ k : Fin m, (Q k).indicator (Fk k) x := by
    ext x
    obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp (hQ_univ ▸ mem_univ x : x ∈ ⋃ k : Fin m, Q k)
    have hsingle : ∀ k : Fin m, k ≠ k₀ → (Q k).indicator (Fk k) x = 0 := fun k hne ↦
      indicator_of_notMem (fun hk ↦ (hQ_disj hne).le_bot ⟨hk, hk₀⟩) _
    rw [Finset.sum_eq_single k₀ (fun k _ hne ↦ hsingle k hne)
        (fun hmem ↦ absurd (Finset.mem_univ k₀) hmem),
      indicator_of_mem hk₀, hFk_eq k₀ x (hQ_sub k₀ hk₀)]
  rw [hfun_eq]
  exact Finset.measurable_sum _ fun k _ ↦ (hFk_meas k).indicator (hQ_meas k)

private lemma liminf_eq_of_tendsto_abs_sub_zero {u v : ℕ → ℝ} {B : ℝ}
    (hu : ∀ n, |u n| ≤ B) (hv : ∀ n, |v n| ≤ B)
    (hdiff : Tendsto (fun n : ℕ ↦ |u n - v n|) atTop (𝓝 0)) :
    liminf u atTop = liminf v atTop := by
  have hbu_ge : Filter.IsBoundedUnder (· ≥ ·) atTop u :=
    ⟨-B, eventually_map.mpr (Eventually.of_forall fun n : ℕ ↦ (abs_le.mp (hu n)).1)⟩
  have hbu_le : Filter.IsBoundedUnder (· ≤ ·) atTop u :=
    ⟨B, eventually_map.mpr (Eventually.of_forall fun n : ℕ ↦ (abs_le.mp (hu n)).2)⟩
  have hbv_ge : Filter.IsBoundedUnder (· ≥ ·) atTop v :=
    ⟨-B, eventually_map.mpr (Eventually.of_forall fun n : ℕ ↦ (abs_le.mp (hv n)).1)⟩
  have hbv_le : Filter.IsBoundedUnder (· ≤ ·) atTop v :=
    ⟨B, eventually_map.mpr (Eventually.of_forall fun n : ℕ ↦ (abs_le.mp (hv n)).2)⟩
  have hle : ∀ {p q : ℕ → ℝ},
      Filter.IsBoundedUnder (· ≥ ·) atTop p → Filter.IsBoundedUnder (· ≤ ·) atTop p →
      Filter.IsBoundedUnder (· ≥ ·) atTop q → Filter.IsBoundedUnder (· ≤ ·) atTop q →
      Tendsto (fun n : ℕ ↦ |p n - q n|) atTop (𝓝 0) →
      liminf p atTop ≤ liminf q atTop := by
    intro p q hp_ge _ _ hq_le hpq
    refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
    set ε : ℝ := (liminf p atTop - a) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    have hp_ev := Filter.eventually_lt_of_lt_liminf
      (by dsimp only [ε]; linarith : a + ε < liminf p atTop) hp_ge
    have hq_ev := (tendsto_order.mp hpq).2 ε hε
    refine Filter.le_liminf_of_le hq_le.isCoboundedUnder_ge ?_
    filter_upwards [hp_ev, hq_ev] with n hpn hdn
    have habs := abs_lt.mp hdn
    linarith
  exact le_antisymm (hle hbu_ge hbu_le hbv_ge hbv_le hdiff)
    (hle hbv_ge hbv_le hbu_ge hbu_le (hdiff.congr fun n ↦ abs_sub_comm _ _))

private lemma norm_cocycle_log_div_bounds {f : T2 → T2}
    (hf_bij : ∀ y : T2, Function.Bijective (torusMfderiv f y)) {B : ℝ} (_hB_nn : 0 ≤ B)
    (hA_bd : ∀ y : T2, |Real.log ‖((ptLin f hf_bij y : E2 ≃L[ℝ] E2) : E2 →L[ℝ] E2)‖| ≤ B)
    (hAs_bd : ∀ y : T2, |Real.log ‖((ptLin f hf_bij y).symm : E2 →L[ℝ] E2)‖| ≤ B) :
    (∀ (n : ℕ) (y : T2),
      |Real.log ‖(linearEquivCocycle f (ptLin f hf_bij) n y : E2 →L[ℝ] E2)‖| ≤ (n : ℝ) * B) ∧
    (∀ (n : ℕ) (y : T2),
      |Real.log ‖((linearEquivCocycle f (ptLin f hf_bij) n y).symm : E2 →L[ℝ] E2)‖| ≤
        (n : ℝ) * B) := by
  let A := ptLin f hf_bij
  have hnorm_le : ∀ n y, ‖(linearEquivCocycle f A n y : E2 →L[ℝ] E2)‖ ≤ Real.exp ((n : ℝ) * B) := by
    intro n y
    induction n generalizing y with
    | zero =>
      simp only [linearEquivCocycle_zero, ContinuousLinearEquiv.coe_refl,
        Nat.cast_zero, zero_mul, Real.exp_zero]
      exact ContinuousLinearMap.norm_id_le
    | succ k ih =>
      rw [linearEquivCocycle_succ_right]
      calc ‖((A y).trans (linearEquivCocycle f A k (f y)) : E2 →L[ℝ] E2)‖
          = ‖(linearEquivCocycle f A k (f y) : E2 →L[ℝ] E2).comp (A y : E2 →L[ℝ] E2)‖ := rfl
        _ ≤ ‖(linearEquivCocycle f A k (f y) : E2 →L[ℝ] E2)‖ * ‖(A y : E2 →L[ℝ] E2)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ Real.exp ((k : ℝ) * B) * Real.exp B :=
          mul_le_mul (ih (f y))
            ((Real.log_le_iff_le_exp (A y).norm_pos).mp (abs_le.mp (hA_bd y)).2)
            (norm_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (((k + 1 : ℕ) : ℝ) * B) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
  have hsymm_le : ∀ n y,
      ‖((linearEquivCocycle f A n y).symm : E2 →L[ℝ] E2)‖ ≤ Real.exp ((n : ℝ) * B) := by
    intro n y
    induction n generalizing y with
    | zero =>
      simp only [linearEquivCocycle_zero, ContinuousLinearEquiv.refl_symm,
        ContinuousLinearEquiv.coe_refl, Nat.cast_zero, zero_mul, Real.exp_zero]
      exact ContinuousLinearMap.norm_id_le
    | succ k ih =>
      have hcomp : (((linearEquivCocycle f A (k + 1) y).symm : E2 →L[ℝ] E2)) =
          ((A y).symm : E2 →L[ℝ] E2).comp
            ((linearEquivCocycle f A k (f y)).symm : E2 →L[ℝ] E2) := by
        ext v
        rw [linearEquivCocycle_succ_right]
        rfl
      rw [hcomp]
      calc ‖((A y).symm : E2 →L[ℝ] E2).comp
              ((linearEquivCocycle f A k (f y)).symm : E2 →L[ℝ] E2)‖
          ≤ ‖((A y).symm : E2 →L[ℝ] E2)‖ *
              ‖((linearEquivCocycle f A k (f y)).symm : E2 →L[ℝ] E2)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ Real.exp B * Real.exp ((k : ℝ) * B) :=
          mul_le_mul ((Real.log_le_iff_le_exp (A y).symm.norm_pos).mp (abs_le.mp (hAs_bd y)).2)
            (ih (f y)) (norm_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (((k + 1 : ℕ) : ℝ) * B) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
  refine ⟨fun n y ↦ ?_, fun n y ↦ ?_⟩
  · have hpos := (linearEquivCocycle f A n y).norm_pos
    have hup : -((n : ℝ) * B) ≤ Real.log ‖(linearEquivCocycle f A n y : E2 →L[ℝ] E2)‖ :=
      (Real.le_log_iff_exp_le hpos).mpr ?_
    · exact abs_le.mpr ⟨hup, Real.log_le_iff_le_exp hpos |>.mpr (hnorm_le n y)⟩
    · have h1 := (linearEquivCocycle f A n y).one_le_norm_mul_norm_symm
      have hsymm_pos := (linearEquivCocycle f A n y).symm.norm_pos
      calc Real.exp (-((n : ℝ) * B)) = (Real.exp ((n : ℝ) * B))⁻¹ := Real.exp_neg _
        _ ≤ ‖((linearEquivCocycle f A n y).symm : E2 →L[ℝ] E2)‖⁻¹ :=
          inv_anti₀ hsymm_pos (hsymm_le n y)
        _ ≤ ‖(linearEquivCocycle f A n y : E2 →L[ℝ] E2)‖ := by
          rw [inv_le_iff_one_le_mul₀ hsymm_pos]; exact h1
  · have hpos := (linearEquivCocycle f A n y).symm.norm_pos
    have hup : -((n : ℝ) * B) ≤ Real.log ‖((linearEquivCocycle f A n y).symm : E2 →L[ℝ] E2)‖ :=
      (Real.le_log_iff_exp_le hpos).mpr ?_
    · exact abs_le.mpr ⟨hup, Real.log_le_iff_le_exp hpos |>.mpr (hsymm_le n y)⟩
    · have h1 := (linearEquivCocycle f A n y).one_le_norm_mul_norm_symm
      have hnorm_pos := (linearEquivCocycle f A n y).norm_pos
      calc Real.exp (-((n : ℝ) * B)) = (Real.exp ((n : ℝ) * B))⁻¹ := Real.exp_neg _
        _ ≤ ‖(linearEquivCocycle f A n y : E2 →L[ℝ] E2)‖⁻¹ :=
          inv_anti₀ hnorm_pos (hnorm_le n y)
        _ ≤ ‖((linearEquivCocycle f A n y).symm : E2 →L[ℝ] E2)‖ := by
          rw [inv_le_iff_one_le_mul₀ hnorm_pos, mul_comm]; exact h1

/-- Every conservative `C^1` covering endomorphism of `UnitAddTorus (Fin 2)` with positive toral
fiber expansion is non-uniformly hyperbolic (`Dynamics.IsManifoldNonUniformlyHyperbolic`) with
respect to normalized Haar `volume` (Andersson, Carrasco, and Saghin 2025, first part of
Theorem A). -/
theorem isManifoldNonUniformlyHyperbolic_of_hasPositiveToralExpansion
    {E : Matrix (Fin 2) (Fin 2) ℤ} {f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)}
    (hf : PaperLib.UnitAddTorus.IsConservativeCoveringEndo 1 E f)
    (hpos : HasPositiveToralExpansion f) :
    IsManifoldNonUniformlyHyperbolic (Manifold.unitTorusModel (Fin 2)) f
      (volume : Measure (UnitAddTorus (Fin 2))) := by
  have hf_cd := hf.1
  have hf_bij := hf.2.1
  have hf_mp : MeasurePreserving f volT2 volT2 := hf.2.2.1
  have hnbij : ¬ Function.Bijective f := not_bijective_of_hasPositiveToralExpansion hf hpos
  obtain ⟨N, r, hN, hr_pos, hr_bd⟩ := exists_positive_step_witness hpos
  obtain ⟨B, hB_nn, hA_bd, hAs_bd⟩ := exists_ptLin_uniform_log_bound hf_cd hf_bij
  obtain ⟨hlog_norm_bd, hlog_symm_bd⟩ := norm_cocycle_log_div_bounds hf_bij hB_nn hA_bd hAs_bd
  let A := ptLin f hf_bij
  let s_top : ℕ → T2 → ℝ := fun n y ↦
    Real.log ‖(linearEquivCocycle f A n y : E2 →L[ℝ] E2)‖ / (n : ℝ)
  let s_bot : ℕ → T2 → ℝ := fun n y ↦
    -Real.log ‖((linearEquivCocycle f A n y).symm : E2 →L[ℝ] E2)‖ / (n : ℝ)
  have hs_top_bd : ∀ n y, |s_top n y| ≤ B := fun n y ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa [s_top] using hB_nn
    · have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      dsimp only [s_top]
      rw [abs_div, abs_of_pos hnR]
      exact (div_le_iff₀ hnR).mpr (by rw [mul_comm]; exact hlog_norm_bd n y)
  have hs_bot_bd : ∀ n y, |s_bot n y| ≤ B := fun n y ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa [s_bot] using hB_nn
    · have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      dsimp only [s_bot]
      rw [abs_div, abs_neg, abs_of_pos hnR]
      exact (div_le_iff₀ hnR).mpr (by rw [mul_comm]; exact hlog_symm_bd n y)
  have hs_top_cont : ∀ n : ℕ, Continuous (s_top n) := by
    intro n
    have hcoc_cont : Continuous (fun y : T2 ↦ (linearEquivCocycle f A n y : E2 →L[ℝ] E2)) := by
      induction n with
      | zero =>
        simp only [linearEquivCocycle_zero, ContinuousLinearEquiv.coe_refl]
        exact continuous_const
      | succ k ih =>
        have hEq : (fun y : T2 ↦ (linearEquivCocycle f A (k + 1) y : E2 →L[ℝ] E2)) =
            fun y ↦ ((A ((f^[k]) y) : E2 ≃L[ℝ] E2) : E2 →L[ℝ] E2).comp
              (linearEquivCocycle f A k y : E2 →L[ℝ] E2) := by
          ext y
          rw [linearEquivCocycle_succ]
          rfl
        rw [hEq]
        exact ((continuous_ptLin hf_cd hf_bij).comp (hf_cd.continuous.iterate k)).clm_comp ih
    have hnorm_ne : ∀ y : T2, ‖(linearEquivCocycle f A n y : E2 →L[ℝ] E2)‖ ≠ 0 := fun y ↦
      (linearEquivCocycle f A n y).norm_pos.ne'
    exact (hcoc_cont.norm.log hnorm_ne).div_const (n : ℝ)
  have hs_bot_cont : ∀ n : ℕ, Continuous (s_bot n) := by
    intro n
    have hcoc_cont : Continuous (fun y : T2 ↦
        ((linearEquivCocycle f A n y).symm : E2 →L[ℝ] E2)) := by
      induction n with
      | zero =>
        simp only [linearEquivCocycle_zero, ContinuousLinearEquiv.refl_symm,
          ContinuousLinearEquiv.coe_refl]
        exact continuous_const
      | succ k ih =>
        have hEq : (fun y : T2 ↦ ((linearEquivCocycle f A (k + 1) y).symm : E2 →L[ℝ] E2)) =
            fun y ↦ ((linearEquivCocycle f A k y).symm : E2 →L[ℝ] E2).comp
              ((A ((f^[k]) y)).symm : E2 →L[ℝ] E2) := by
          refine funext fun y ↦ ContinuousLinearMap.ext fun v ↦ ?_
          rw [linearEquivCocycle_succ]
          rfl
        rw [hEq]
        exact ih.clm_comp ((continuous_ptLin_symm hf_cd hf_bij).comp (hf_cd.continuous.iterate k))
    have hnorm_ne : ∀ y : T2, ‖((linearEquivCocycle f A n y).symm : E2 →L[ℝ] E2)‖ ≠ 0 := fun y ↦
      (linearEquivCocycle f A n y).symm.norm_pos.ne'
    exact ((hcoc_cont.norm.log hnorm_ne).neg).div_const (n : ℝ)
  let g_bot : T2 → ℝ := fun y ↦ liminf (fun n ↦ s_bot n y) atTop
  have hg_bot_meas : Measurable g_bot :=
    Measurable.liminf fun n ↦ (hs_bot_cont n).measurable
  have hg_bot_inv : ∀ y : T2, g_bot (f y) = g_bot y := by
    intro y
    have hstep_diff : ∀ n : ℕ, 1 ≤ n →
        |Real.log ‖((linearEquivCocycle f A (n + 1) y).symm : E2 →L[ℝ] E2)‖ -
          Real.log ‖((linearEquivCocycle f A n (f y)).symm : E2 →L[ℝ] E2)‖| ≤ B := fun n _ ↦ by
      have hsymm_eq : ((linearEquivCocycle f A (n + 1) y).symm : E2 →L[ℝ] E2) =
          ((A y).symm : E2 →L[ℝ] E2).comp
            ((linearEquivCocycle f A n (f y)).symm : E2 →L[ℝ] E2) := by
        refine ContinuousLinearMap.ext fun v ↦ ?_; rw [linearEquivCocycle_succ_right]; rfl
      have hinv_eq : ((linearEquivCocycle f A n (f y)).symm : E2 →L[ℝ] E2) =
          (A y : E2 →L[ℝ] E2).comp ((linearEquivCocycle f A (n + 1) y).symm : E2 →L[ℝ] E2) := by
        refine ContinuousLinearMap.ext fun v ↦ ?_
        have : (linearEquivCocycle f A (n + 1) y).symm v =
            (A y).symm ((linearEquivCocycle f A n (f y)).symm v) := by
          rw [linearEquivCocycle_succ_right]; rfl
        change _ = (A y) ((linearEquivCocycle f A (n + 1) y).symm v)
        rw [this]; exact ((A y).apply_symm_apply _).symm
      have hp1 := (linearEquivCocycle f A (n + 1) y).symm.norm_pos
      have hp0 := (linearEquivCocycle f A n (f y)).symm.norm_pos
      have h1 : ‖((linearEquivCocycle f A (n + 1) y).symm : E2 →L[ℝ] E2)‖ ≤
          ‖((A y).symm : E2 →L[ℝ] E2)‖ *
            ‖((linearEquivCocycle f A n (f y)).symm : E2 →L[ℝ] E2)‖ := by
        rw [hsymm_eq]; exact ContinuousLinearMap.opNorm_comp_le _ _
      have h2 : ‖((linearEquivCocycle f A n (f y)).symm : E2 →L[ℝ] E2)‖ ≤
          ‖(A y : E2 →L[ℝ] E2)‖ *
            ‖((linearEquivCocycle f A (n + 1) y).symm : E2 →L[ℝ] E2)‖ := by
        conv_lhs => rw [hinv_eq]
        exact ContinuousLinearMap.opNorm_comp_le _ _
      have hlog1 := Real.log_le_log hp1 h1
      rw [Real.log_mul (A y).symm.norm_pos.ne' hp0.ne'] at hlog1
      have hlog2 := Real.log_le_log hp0 h2
      rw [Real.log_mul (A y).norm_pos.ne' hp1.ne'] at hlog2
      have hb1 := abs_le.mp (hAs_bd y); have hb2 := abs_le.mp (hA_bd y)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hdiff_s : Tendsto (fun n : ℕ ↦ |s_bot (n + 1) y - s_bot n (f y)|) atTop (𝓝 0) := by
      have hbd_zero : Tendsto (fun n : ℕ ↦ (2 * B) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds (x := 2 * B) |>.div_atTop
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbd_zero
        (Eventually.of_forall fun _ ↦ abs_nonneg _)
        ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hn1R : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
      let L1 := Real.log ‖((linearEquivCocycle f A (n + 1) y).symm : E2 →L[ℝ] E2)‖
      let L0 := Real.log ‖((linearEquivCocycle f A n (f y)).symm : E2 →L[ℝ] E2)‖
      have hident : s_bot (n + 1) y - s_bot n (f y) =
          (-(L1 - L0)) / ((n + 1 : ℕ) : ℝ) + (L0 / (n : ℝ)) * (1 / ((n + 1 : ℕ) : ℝ)) := by
        dsimp [s_bot, L1, L0]; field_simp [hnR.ne', hn1R.ne']; push_cast; ring
      have hL0_bd : |L0 / (n : ℝ)| ≤ B := by
        simpa [s_bot, L0, neg_div, abs_neg] using hs_bot_bd n (f y)
      calc |s_bot (n + 1) y - s_bot n (f y)|
          ≤ |(-(L1 - L0)) / ((n + 1 : ℕ) : ℝ)| +
              |(L0 / (n : ℝ)) * (1 / ((n + 1 : ℕ) : ℝ))| := by
            rw [hident]; exact abs_add_le _ _
        _ = |L1 - L0| / ((n + 1 : ℕ) : ℝ) +
              |L0 / (n : ℝ)| * (1 / ((n + 1 : ℕ) : ℝ)) := by
            rw [abs_div, abs_neg, abs_of_pos hn1R, abs_mul, abs_of_pos (one_div_pos.mpr hn1R)]
        _ ≤ B / ((n + 1 : ℕ) : ℝ) + B * (1 / ((n + 1 : ℕ) : ℝ)) := by
            gcongr; exact hstep_diff n hn
        _ = (2 * B) / ((n + 1 : ℕ) : ℝ) := by ring
    have hlim_shift : liminf (fun n ↦ s_bot (n + 1) y) atTop = g_bot y :=
      Filter.liminf_nat_add (fun n ↦ s_bot n y) 1
    exact (liminf_eq_of_tendsto_abs_sub_zero (fun n ↦ hs_bot_bd (n + 1) y)
      (fun n ↦ hs_bot_bd n (f y)) hdiff_s).symm.trans hlim_shift
  let S₀ : Set T2 := {y : T2 | 0 ≤ g_bot y}
  have hS₀_meas : MeasurableSet S₀ := hg_bot_meas measurableSet_Ici
  have hS₀_inv : ∀ k : ℕ, (f^[k]) ⁻¹' S₀ = S₀ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      ext y; simp only [mem_preimage, Function.iterate_succ_apply']
      change 0 ≤ g_bot (f ((f^[k]) y)) ↔ 0 ≤ g_bot y
      rw [hg_bot_inv]; have hmem : (f^[k]) y ∈ S₀ ↔ y ∈ S₀ := by rw [← mem_preimage, ih]
      exact hmem
  have hmN_step : ∀ (m : ℕ), 1 ≤ m → ∀ (x : T2) (v : TS2 x), @norm (TS2 x) _ v = 1 →
      ((m * N : ℕ) : ℝ) * r ≤ torusFiberExpansionStep f (m * N) x v := by
    intro m hm x v hv; let g := f^[N]; have hg_iter := conservativeCovering_iterate hf N
    have h_aux : ∀ {φ₁ φ₂ : T2 → T2} {x₀ : T2} {v₀ : TS2 x₀}, φ₁ = φ₂ →
        (∑ᶠ y ∈ φ₁ ⁻¹' {x₀}, Real.log (@norm (TS2 y) _ ((tangentInvMap M2 φ₁ y) v₀)) /
          |(torusMfderiv φ₁ y).toLinearMap.det|) =
        (∑ᶠ y ∈ φ₂ ⁻¹' {x₀}, Real.log (@norm (TS2 y) _ ((tangentInvMap M2 φ₂ y) v₀)) /
          |(torusMfderiv φ₂ y).toLinearMap.det|) := by
      rintro φ₁ _ _ _ rfl; rfl
    have hstep1 : ∀ (x' : T2) (v' : TS2 x'), @norm (TS2 x') _ v' = 1 →
        (N : ℝ) * r ≤ torusFiberExpansionStep g 1 x' v' := fun x' v' hv' ↦ by
      rw [torusFiberExpansionStep_def, h_aux (Function.iterate_one g)]
      exact (torusFiberExpansionStep_def f N x' v') ▸ hr_bd x' v' hv'
    have hiter_m := torusFiberExpansionStep_iterate_mul_ge hg_iter.1 hg_iter.2.1 hg_iter.2.2 hstep1
      m hm x v hv
    have heq_f : g^[m] = f^[m * N] := by dsimp only [g]; rw [← Function.iterate_mul, Nat.mul_comm]
    have hstep_eq : torusFiberExpansionStep g m x v = torusFiberExpansionStep f (m * N) x v := by
      rw [torusFiberExpansionStep_def, torusFiberExpansionStep_def]; exact h_aux heq_f
    rw [← hstep_eq]
    calc ((m * N : ℕ) : ℝ) * r = (m : ℝ) * ((N : ℝ) * r) := by push_cast; ring
      _ ≤ torusFiberExpansionStep g m x v := hiter_m
  let e₀ : ∀ z : T2, TS2 z := fun _ ↦ (![1, 0] : R2)
  have he₀_norm : ∀ x : T2, @norm (TS2 x) _ (e₀ x) = 1 := fun x ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [Manifold.norm_unitAddTorus_tangentSpace_sq x (e₀ x), Fin.sum_univ_two]; simp [e₀]
  have hS₀_int_le : ∀ m : ℕ, 1 ≤ m →
      ∫ y in S₀, s_bot (m * N) y ∂volT2 ≤ -r * volT2.real S₀ := by
    intro m hm; let k := m * N
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
    let φ : T2 → ℝ := S₀.indicator (fun y ↦ s_bot k y)
    have hφ_meas : Measurable φ := (hs_bot_cont k).measurable.indicator hS₀_meas
    have hφ_B : ∀ y : T2, |φ y| ≤ B := fun y ↦ by
      by_cases hy : y ∈ S₀
      · simpa [φ, indicator_of_mem hy] using hs_bot_bd k y
      · simpa [φ, indicator_of_notMem hy] using hB_nn
    have hfk := conservativeCovering_iterate hf k
    have hcov_fk : IsCoveringMap (f^[k]) :=
      UnitAddTorus.isCoveringMap_of_contMDiff_bijective hfk.1 hfk.2.1
    have htr := UnitAddTorus.integral_eq_integral_finsum_fiber_div_absDet
      hfk.1 hfk.2.1 hφ_meas ⟨B, hφ_B⟩
    let fibSum : T2 → ℝ := fun x ↦
      ∑ᶠ y ∈ (f^[k]) ⁻¹' {x}, φ y / |(torusMfderiv (f^[k]) y).toLinearMap.det|
    have hfib_int : Integrable fibSum volT2 := by
      have hψ_meas :
          Measurable (fun y : T2 ↦ φ y / |(torusMfderiv (f^[k]) y).toLinearMap.det|) := by
        let J : T2 → ℝ := fun y ↦
          |LinearMap.det ((ptLin (f^[k]) hfk.2.1 y : E2 ≃L[ℝ] E2) : E2 →ₗ[ℝ] E2)|
        have hJ_eq : ∀ y : T2, |(torusMfderiv (f^[k]) y).toLinearMap.det| = J y := fun y ↦
          congrArg abs (det_ptLin_apply hfk.2.1 y).symm
        have hJ_meas : Measurable J :=
          ((ContinuousLinearMap.continuous_det.comp
            (continuous_ptLin hfk.1 hfk.2.1)).abs).measurable
        simp_rw [hJ_eq]; exact hφ_meas.div hJ_meas
      have hfib_meas : Measurable fibSum := measurable_finsum_fiber_covering hcov_fk hψ_meas
      refine Integrable.of_bound hfib_meas.aestronglyMeasurable B (Eventually.of_forall fun x ↦ ?_)
      have hfin_k := UnitAddTorus.finite_fiber_of_isCoveringMap hcov_fk x
      have hsum1 := UnitAddTorus.sum_inv_abs_det_mfderiv_fiber hfk.1 hfk.2.1 hfk.2.2 x
      rw [finsum_mem_eq_finite_toFinset_sum _ hfin_k] at hsum1
      dsimp only [fibSum]
      rw [finsum_mem_eq_finite_toFinset_sum _ hfin_k, Real.norm_eq_abs]
      calc |∑ y ∈ hfin_k.toFinset, (φ y / |(torusMfderiv (f^[k]) y).toLinearMap.det|)|
          ≤ ∑ y ∈ hfin_k.toFinset, |(φ y / |(torusMfderiv (f^[k]) y).toLinearMap.det|)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ y ∈ hfin_k.toFinset, |φ y| * |(torusMfderiv (f^[k]) y).toLinearMap.det|⁻¹ := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [abs_div, abs_abs, div_eq_mul_inv]
        _ ≤ ∑ y ∈ hfin_k.toFinset, B * |(torusMfderiv (f^[k]) y).toLinearMap.det|⁻¹ :=
            Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right (hφ_B y)
              (inv_nonneg.mpr (abs_nonneg _))
        _ = B * ∑ y ∈ hfin_k.toFinset, |(torusMfderiv (f^[k]) y).toLinearMap.det|⁻¹ :=
            (Finset.mul_sum _ _ _).symm
        _ = B := by rw [hsum1, mul_one]
    have hpt_le : ∀ x : T2, fibSum x ≤ S₀.indicator (fun _ ↦ -r) x := by
      intro x; have hfin_k := UnitAddTorus.finite_fiber_of_isCoveringMap hcov_fk x
      dsimp only [fibSum]; rw [finsum_mem_eq_finite_toFinset_sum _ hfin_k]
      by_cases hx : x ∈ S₀
      · rw [indicator_of_mem hx]
        have hterm : ∀ y ∈ hfin_k.toFinset,
            φ y / |(torusMfderiv (f^[k]) y).toLinearMap.det| ≤
              (-Real.log (@norm (TS2 y) _ ((tangentInvMap M2 (f^[k]) y) (e₀ x))) /
                (k : ℝ)) / |(torusMfderiv (f^[k]) y).toLinearMap.det| := by
          intro y hy; have hfy : (f^[k]) y = x := hfin_k.mem_toFinset.mp hy
          have hyS : y ∈ S₀ := by rw [← hS₀_inv k, mem_preimage, hfy]; exact hx
          rw [show φ y = s_bot k y from indicator_of_mem hyS _]
          refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ?_ hk_pos.le) (abs_nonneg _)
          rw [neg_le_neg_iff]
          have hinv_ne : (tangentInvMap M2 (f^[k]) y) (e₀ x) ≠ 0 := fun h0 ↦ by
            have happ := mfderiv_apply_tangentInvMap M2 (hfk.2.1 y) (e₀ ((f^[k]) y))
            have h0' : (tangentInvMap M2 (f^[k]) y) (e₀ ((f^[k]) y)) = 0 := by
              change (tangentInvMap M2 (f^[k]) y) (e₀ x) = 0; exact h0
            rw [h0', map_zero] at happ
            have hne1 : @norm (TS2 ((f^[k]) y)) _ (e₀ ((f^[k]) y)) = 0 := by
              rw [← happ, @norm_zero (TS2 ((f^[k]) y)) _]
            linarith [he₀_norm ((f^[k]) y), hne1]
          refine Real.log_le_log (norm_pos_iff.mpr hinv_ne) ?_
          exact opNorm_symm_linearEquivCocycle_ptLin_ge hf_bij k y
            (e₀ ((f^[k]) y)) (he₀_norm ((f^[k]) y))
        calc ∑ y ∈ hfin_k.toFinset, φ y / |(torusMfderiv (f^[k]) y).toLinearMap.det|
            ≤ ∑ y ∈ hfin_k.toFinset,
                (-Real.log (@norm (TS2 y) _ ((tangentInvMap M2 (f^[k]) y) (e₀ x))) /
                  (k : ℝ)) / |(torusMfderiv (f^[k]) y).toLinearMap.det| := Finset.sum_le_sum hterm
          _ = ∑ y ∈ hfin_k.toFinset,
                -(Real.log (@norm (TS2 y) _ ((tangentInvMap M2 (f^[k]) y) (e₀ x))) /
                  |(torusMfderiv (f^[k]) y).toLinearMap.det|) / (k : ℝ) :=
              Finset.sum_congr rfl fun y _ ↦ by ring
          _ = -(∑ y ∈ hfin_k.toFinset,
                Real.log (@norm (TS2 y) _ ((tangentInvMap M2 (f^[k]) y) (e₀ x))) /
                  |(torusMfderiv (f^[k]) y).toLinearMap.det|) / (k : ℝ) := by
              rw [← Finset.sum_div, Finset.sum_neg_distrib, neg_div]
          _ = -torusFiberExpansionStep f k x (e₀ x) / (k : ℝ) := by
              rw [torusFiberExpansionStep_def, finsum_mem_eq_finite_toFinset_sum _ hfin_k]
          _ ≤ -((k : ℝ) * r) / (k : ℝ) :=
              div_le_div_of_nonneg_right (neg_le_neg (hmN_step m hm x _ (he₀_norm x))) hk_pos.le
          _ = -r := by field_simp [hk_pos.ne']
      · rw [indicator_of_notMem hx]
        have hzero : ∀ y ∈ hfin_k.toFinset,
            φ y / |(torusMfderiv (f^[k]) y).toLinearMap.det| = 0 := fun y hy ↦ by
          have hfy : (f^[k]) y = x := hfin_k.mem_toFinset.mp hy
          have hyS : y ∉ S₀ := fun hmem ↦ hx (by
            have : y ∈ (f^[k]) ⁻¹' S₀ := (hS₀_inv k).symm ▸ hmem; rwa [mem_preimage, hfy] at this)
          simp [φ, indicator_of_notMem hyS]
        rw [Finset.sum_eq_zero hzero]
    calc ∫ y in S₀, s_bot k y ∂volT2
        = ∫ y, φ y ∂volT2 := (integral_indicator hS₀_meas).symm
      _ = ∫ x, fibSum x ∂volT2 := htr
      _ ≤ ∫ x, S₀.indicator (fun _ ↦ -r) x ∂volT2 :=
          integral_mono hfib_int ((integrable_const (-r)).indicator hS₀_meas) hpt_le
      _ = -r * volT2.real S₀ := by
          rw [integral_indicator hS₀_meas, setIntegral_const, smul_eq_mul, mul_comm]
  let μ_ext := bilateralExtensionMeasure hf_mp
  let T_ext := bilateralShiftMeasurableEquiv f
  let proj₀ := bilateralProj f 0
  let A₀ : BilateralExtension f → E2 ≃L[ℝ] E2 := fun ξ ↦ A (proj₀ ξ)
  have hT_ext_mp : MeasurePreserving T_ext μ_ext μ_ext := measurePreserving_bilateralShift hf_mp
  have hproj_mp : MeasurePreserving proj₀ μ_ext volT2 := measurePreserving_bilateralProj hf_mp 0
  have hA₀_asm : AEStronglyMeasurable (fun ξ ↦ (A₀ ξ : E2 →L[ℝ] E2)) μ_ext :=
    ((continuous_ptLin hf_cd hf_bij).measurable.comp
      (measurable_bilateralProj f 0)).aestronglyMeasurable
  have hint_A₀ : Integrable (fun ξ ↦ Real.log ‖(A₀ ξ : E2 →L[ℝ] E2)‖) μ_ext :=
    Integrable.of_bound
      ((((continuous_ptLin hf_cd hf_bij).norm.log fun y ↦ (A y).norm_pos.ne').measurable.comp
        (measurable_bilateralProj f 0)).aestronglyMeasurable)
      B (Eventually.of_forall fun ξ ↦ by simpa [Real.norm_eq_abs] using hA_bd (proj₀ ξ))
  have hint_A₀_symm : Integrable (fun ξ ↦ Real.log ‖((A₀ ξ).symm : E2 →L[ℝ] E2)‖) μ_ext :=
    Integrable.of_bound
      ((((continuous_ptLin_symm hf_cd hf_bij).norm.log fun y ↦
        (A y).symm.norm_pos.ne').measurable.comp
          (measurable_bilateralProj f 0)).aestronglyMeasurable)
      B (Eventually.of_forall fun ξ ↦ by simpa [Real.norm_eq_abs] using hAs_bd (proj₀ ξ))
  have hcoc_proj : ∀ k ξ, linearEquivCocycle (T_ext : _ → _) A₀ k ξ =
      linearEquivCocycle f A k (proj₀ ξ) := by
    intro k ξ
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [linearEquivCocycle_succ, linearEquivCocycle_succ, ih]
      have hsemi : proj₀ (((T_ext : _ → _)^[k]) ξ) = (f^[k]) (proj₀ ξ) :=
        bilateralProj_semiconj_iterate f 0 k ξ
      change (linearEquivCocycle f A k (proj₀ ξ)).trans (A (proj₀ (((T_ext : _ → _)^[k]) ξ))) = _
      rw [hsemi]
  have hae_bot := ae_tendsto_log_conorm_cocycle_div hT_ext_mp hA₀_asm hint_A₀ hint_A₀_symm
  have hae_top := ae_tendsto_log_norm_cocycle_div hT_ext_mp hA₀_asm hint_A₀ hint_A₀_symm
  have hS₀_null : volT2 S₀ = 0 := by
    let F_seq : ℕ → BilateralExtension f → ℝ := fun m ξ ↦
      (proj₀ ⁻¹' S₀).indicator (fun z ↦ s_bot ((m + 1) * N) (proj₀ z)) ξ
    let F_lim : BilateralExtension f → ℝ := (proj₀ ⁻¹' S₀).indicator (fun z ↦ g_bot (proj₀ z))
    have hF_seq_meas : ∀ m : ℕ, AEStronglyMeasurable (F_seq m) μ_ext := fun m ↦
      (((hs_bot_cont ((m + 1) * N)).measurable.comp (measurable_bilateralProj f 0)).indicator
        ((measurable_bilateralProj f 0) hS₀_meas)).aestronglyMeasurable
    have hF_bd : ∀ m : ℕ, ∀ᵐ ξ ∂μ_ext, ‖F_seq m ξ‖ ≤ B := fun m ↦
      Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs]
        by_cases hξ : ξ ∈ proj₀ ⁻¹' S₀
        · simpa [F_seq, indicator_of_mem hξ] using hs_bot_bd ((m + 1) * N) (proj₀ ξ)
        · simpa [F_seq, indicator_of_notMem hξ] using hB_nn
    have hm_atTop : Tendsto (fun m : ℕ ↦ (m + 1) * N) atTop atTop :=
      tendsto_atTop_atTop.mpr fun K ↦ ⟨K, fun m hm ↦ by nlinarith⟩
    have hF_ae : ∀ᵐ ξ ∂μ_ext, Tendsto (fun m : ℕ ↦ F_seq m ξ) atTop (𝓝 (F_lim ξ)) := by
      filter_upwards [hae_bot] with ξ hξ
      have hξ' : Tendsto (fun k : ℕ ↦ s_bot k (proj₀ ξ)) atTop (𝓝 (chiBot T_ext A₀ μ_ext ξ)) := by
        simpa only [s_bot, hcoc_proj] using hξ
      have hg_eq : g_bot (proj₀ ξ) = chiBot T_ext A₀ μ_ext ξ := hξ'.liminf_eq
      by_cases hmem : ξ ∈ proj₀ ⁻¹' S₀
      · simp only [F_seq, F_lim, indicator_of_mem hmem, hg_eq]; exact hξ'.comp hm_atTop
      · simp only [F_seq, F_lim, indicator_of_notMem hmem]; exact tendsto_const_nhds
    have hlim_int := tendsto_integral_of_dominated_convergence (fun _ ↦ B) hF_seq_meas
      (integrable_const B) hF_bd hF_ae
    have hF_int_le : ∀ m : ℕ, ∫ ξ, F_seq m ξ ∂μ_ext ≤ -r * volT2.real S₀ := fun m ↦ by
      have hind_eq : ∀ ξ, F_seq m ξ = S₀.indicator (fun y ↦ s_bot ((m + 1) * N) y) (proj₀ ξ) :=
        fun ξ ↦ by
          by_cases h : proj₀ ξ ∈ S₀
          · have h' : ξ ∈ proj₀ ⁻¹' S₀ := h
            rw [show F_seq m ξ = s_bot ((m + 1) * N) (proj₀ ξ) from indicator_of_mem h' _,
              indicator_of_mem h]
          · have h' : ξ ∉ proj₀ ⁻¹' S₀ := h
            rw [show F_seq m ξ = 0 from indicator_of_notMem h' _, indicator_of_notMem h]
      simp_rw [hind_eq]
      have hm₀ : AEStronglyMeasurable (S₀.indicator fun y ↦ s_bot ((m + 1) * N) y)
          (μ_ext.map proj₀) := by
        rw [hproj_mp.map_eq]
        exact ((hs_bot_cont ((m + 1) * N)).measurable.indicator hS₀_meas).aestronglyMeasurable
      rw [← integral_map (measurable_bilateralProj f 0).aemeasurable hm₀, hproj_mp.map_eq,
        integral_indicator hS₀_meas]
      exact hS₀_int_le (m + 1) (by omega)
    have hlim_le : ∫ ξ, F_lim ξ ∂μ_ext ≤ -r * volT2.real S₀ :=
      le_of_tendsto hlim_int (Eventually.of_forall hF_int_le)
    have hF_lim_nn : ∀ ξ, 0 ≤ F_lim ξ := fun ξ ↦ by
      by_cases hmem : ξ ∈ proj₀ ⁻¹' S₀
      · rw [show F_lim ξ = g_bot (proj₀ ξ) from indicator_of_mem hmem _]; exact mem_preimage.mp hmem
      · rw [show F_lim ξ = 0 from indicator_of_notMem hmem _]
    have hlim_nn : 0 ≤ ∫ ξ, F_lim ξ ∂μ_ext := integral_nonneg hF_lim_nn
    have hreal0 : volT2.real S₀ = 0 := by nlinarith [measureReal_nonneg (μ := volT2) (s := S₀)]
    exact (measureReal_eq_zero_iff).mp hreal0
  have hae_bot_neg : ∀ᵐ ξ ∂μ_ext, chiBot T_ext A₀ μ_ext ξ < 0 := by
    have hpre_null : μ_ext (proj₀ ⁻¹' S₀) = 0 := by
      rw [hproj_mp.measure_preimage hS₀_meas.nullMeasurableSet, hS₀_null]
    have hae_notS₀ : ∀ᵐ ξ ∂μ_ext, g_bot (proj₀ ξ) < 0 := by
      rw [ae_iff]; convert hpre_null using 2; ext ξ; simp [S₀]
    filter_upwards [hae_bot, hae_notS₀] with ξ hξ hlt
    have hξ' : Tendsto (fun k : ℕ ↦ s_bot k (proj₀ ξ)) atTop (𝓝 (chiBot T_ext A₀ μ_ext ξ)) := by
      simpa only [s_bot, hcoc_proj] using hξ
    rwa [← hξ'.liminf_eq]
  let S_top : Set (BilateralExtension f) := {ξ | chiTop T_ext A₀ μ_ext ξ ≤ 0}
  have hm_inv := measurable_invariants_topLyapunovExponent (T_ext : _ → _) A₀ μ_ext
  have hS_top_meas : MeasurableSet S_top := (hm_inv measurableSet_Iic).1
  have hS_top_inv : (T_ext : _ → _) ⁻¹' S_top = S_top := (hm_inv measurableSet_Iic).2
  have hS_top_null : μ_ext S_top = 0 := by
    by_contra hne0
    let ν : Measure (BilateralExtension f) := (μ_ext S_top)⁻¹ • μ_ext.restrict S_top
    have hν_prob : IsProbabilityMeasure ν := ⟨by
      rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
        ENNReal.inv_mul_cancel hne0 (measure_ne_top _ _)]⟩
    have hν_mp : MeasurePreserving T_ext ν ν := by
      refine ⟨T_ext.measurable, Measure.ext fun s hs ↦ ?_⟩
      rw [Measure.map_apply T_ext.measurable hs, smul_apply, smul_apply,
        Measure.restrict_apply (T_ext.measurable hs), Measure.restrict_apply hs, smul_eq_mul,
        smul_eq_mul]
      congr 1
      have hinter : T_ext ⁻¹' s ∩ S_top = T_ext ⁻¹' (s ∩ S_top) := by
        ext ξ
        have h1 : (T_ext : _ → _) ξ ∈ S_top ↔ ξ ∈ S_top := by rw [← mem_preimage, hS_top_inv]
        simp only [mem_inter_iff, mem_preimage]; exact and_congr_right fun _ ↦ h1.symm
      rw [hinter, hT_ext_mp.measure_preimage (hs.inter hS_top_meas).nullMeasurableSet]
    have hν_ac : ν ≪ μ_ext := Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ by
      simp [ν, Measure.restrict_apply hs, measure_mono_null inter_subset_left hμs]
    have hA₀_asm_ν : AEStronglyMeasurable (fun ξ ↦ (A₀ ξ : E2 →L[ℝ] E2)) ν :=
      hA₀_asm.mono_ac hν_ac
    have hint_A₀_ν : Integrable (fun ξ ↦ Real.log ‖(A₀ ξ : E2 →L[ℝ] E2)‖) ν :=
      (hint_A₀.mono_measure Measure.restrict_le_self).smul_measure (ENNReal.inv_ne_top.mpr hne0)
    have hint_A₀_symm_ν : Integrable (fun ξ ↦ Real.log ‖((A₀ ξ).symm : E2 →L[ℝ] E2)‖) ν :=
      (hint_A₀_symm.mono_measure Measure.restrict_le_self).smul_measure
        (ENNReal.inv_ne_top.mpr hne0)
    have hae_top_ν := ae_tendsto_log_norm_cocycle_div hν_mp hA₀_asm_ν hint_A₀_ν hint_A₀_symm_ν
    have hae_bot_le_ν := chiBot_le_chiTop_ae hν_mp hA₀_asm_ν hint_A₀_ν hint_A₀_symm_ν
    have hae_S_top_ν : ∀ᵐ ξ ∂ν, ξ ∈ S_top := by
      rw [ae_iff, smul_apply, smul_eq_mul, Measure.restrict_apply' hS_top_meas,
        show {a | a ∉ S_top} ∩ S_top = ∅ by ext; simp, measure_empty, mul_zero]
    have hae_sum_le0 : ∀ᵐ ξ ∂ν, chiTop T_ext A₀ ν ξ + chiBot T_ext A₀ ν ξ ≤ 0 := by
      filter_upwards [hae_top_ν, hν_ac hae_top, hae_bot_le_ν, hae_S_top_ν] with
        ξ hνlim hμlim hblt hξS
      have htop_eq : chiTop T_ext A₀ ν ξ = chiTop T_ext A₀ μ_ext ξ :=
        tendsto_nhds_unique hνlim hμlim
      have htop_le : chiTop T_ext A₀ ν ξ ≤ 0 := htop_eq ▸ hξS; linarith
    have hint_le0 : ∫ ξ, (chiTop T_ext A₀ ν ξ + chiBot T_ext A₀ ν ξ) ∂ν ≤ 0 :=
      integral_nonpos_of_ae hae_sum_le0
    rw [integral_chiTop_add_chiBot hν_mp hA₀_asm_ν hint_A₀_ν hint_A₀_symm_ν] at hint_le0
    obtain ⟨d₀, hd₀_gt1, hd₀_bd⟩ :=
      UnitAddTorus.exists_absDet_gt_one_of_isCoveringMap_not_bijective (hf_cd.of_le le_rfl)
        hf_bij hf_mp hnbij
    have hlog_d₀_pos : 0 < Real.log d₀ := Real.log_pos hd₀_gt1
    have hdet_ge : Real.log d₀ ≤ ∫ ξ, Real.log |LinearMap.det (A₀ ξ : E2 →ₗ[ℝ] E2)| ∂ν := by
      have hpt : ∀ ξ, Real.log d₀ ≤ Real.log |LinearMap.det (A₀ ξ : E2 →ₗ[ℝ] E2)| := fun ξ ↦ by
        rw [show LinearMap.det (A₀ ξ : E2 →ₗ[ℝ] E2) = (torusMfderiv f (proj₀ ξ)).toLinearMap.det
          from det_ptLin_apply hf_bij (proj₀ ξ)]
        exact Real.log_le_log (by linarith) (hd₀_bd (proj₀ ξ))
      have hint_det : Integrable (fun ξ ↦ Real.log |LinearMap.det (A₀ ξ : E2 →ₗ[ℝ] E2)|) ν :=
        (hint_A₀_ν.sub hint_A₀_symm_ν).congr (Eventually.of_forall fun ξ ↦
          (ContinuousLinearEquiv.log_abs_det_euclidean_fin_two (A₀ ξ)).symm)
      simpa using integral_mono (integrable_const (Real.log d₀)) hint_det hpt
    linarith
  have hae_top_pos : ∀ᵐ ξ ∂μ_ext, 0 < chiTop T_ext A₀ μ_ext ξ := by
    have hae_not : ∀ᵐ ξ ∂μ_ext, ξ ∉ S_top := ae_iff.mpr (by simpa using hS_top_null)
    filter_upwards [hae_not] with ξ hξ; exact lt_of_not_ge hξ
  let G_T2 : Set T2 := {y : T2 |
    liminf (fun n ↦ s_top n y) atTop = limsup (fun n ↦ s_top n y) atTop ∧
    liminf (fun n ↦ s_bot n y) atTop = limsup (fun n ↦ s_bot n y) atTop ∧
    liminf (fun n ↦ s_bot n y) atTop < 0 ∧ 0 < limsup (fun n ↦ s_top n y) atTop}
  have hg_top_liminf_meas : Measurable (fun y ↦ liminf (fun n ↦ s_top n y) atTop) :=
    Measurable.liminf fun n ↦ (hs_top_cont n).measurable
  have hg_top_limsup_meas : Measurable (fun y ↦ limsup (fun n ↦ s_top n y) atTop) :=
    Measurable.limsup fun n ↦ (hs_top_cont n).measurable
  have hg_bot_limsup_meas : Measurable (fun y ↦ limsup (fun n ↦ s_bot n y) atTop) :=
    Measurable.limsup fun n ↦ (hs_bot_cont n).measurable
  have hG_T2_meas : MeasurableSet G_T2 :=
    (measurableSet_eq_fun hg_top_liminf_meas hg_top_limsup_meas).inter
      ((measurableSet_eq_fun hg_bot_meas hg_bot_limsup_meas).inter
        ((hg_bot_meas (measurableSet_Iio (a := (0 : ℝ)))).inter
          (hg_top_limsup_meas (measurableSet_Ioi (a := (0 : ℝ))))))
  have hae_G_T2 : ∀ᵐ y ∂volT2, y ∈ G_T2 := by
    have hpre : μ_ext (proj₀ ⁻¹' G_T2ᶜ) = 0 := by
      refine measure_mono_null (fun ξ hξ ↦ ?_) (ae_iff.mp (hae_top.and (hae_bot.and
        (hae_bot_neg.and hae_top_pos))))
      intro ⟨ht, hb, hbn, htp⟩; apply hξ
      have ht' : Tendsto (fun n : ℕ ↦ s_top n (proj₀ ξ)) atTop
          (𝓝 (chiTop T_ext A₀ μ_ext ξ)) := by
        simpa only [s_top, hcoc_proj, operatorCocycle_def] using ht
      have hb' : Tendsto (fun n : ℕ ↦ s_bot n (proj₀ ξ)) atTop
          (𝓝 (chiBot T_ext A₀ μ_ext ξ)) := by
        simpa only [s_bot, hcoc_proj] using hb
      refine ⟨ht'.liminf_eq.trans ht'.limsup_eq.symm, hb'.liminf_eq.trans hb'.limsup_eq.symm,
        hb'.liminf_eq.symm ▸ hbn, ht'.limsup_eq.symm ▸ htp⟩
    rw [ae_iff, show {a | a ∉ G_T2} = G_T2ᶜ from rfl,
      ← hproj_mp.measure_preimage hG_T2_meas.compl.nullMeasurableSet]
    exact hpre
  refine ⟨hf_cd.mdifferentiable (by decide), ?_⟩
  filter_upwards [hae_G_T2] with y ⟨ht_eq, hb_eq, hbot_neg, htop_pos⟩
  let lamTop : ℝ := limsup (fun n ↦ s_top n y) atTop
  let lamBot : ℝ := liminf (fun n ↦ s_bot n y) atTop
  let M : ℕ → E2 ≃L[ℝ] E2 := fun k ↦ A ((f^[k]) y)
  have hP_top : Tendsto (fun n : ℕ ↦ Real.log ‖(planarProduct M n : E2 →L[ℝ] E2)‖ / (n : ℝ))
      atTop (𝓝 lamTop) := by
    have hlim := tendsto_of_liminf_eq_limsup ht_eq rfl
      ⟨B, eventually_map.mpr (Eventually.of_forall fun n : ℕ ↦ (abs_le.mp (hs_top_bd n y)).2)⟩
      ⟨-B, eventually_map.mpr (Eventually.of_forall fun n : ℕ ↦ (abs_le.mp (hs_top_bd n y)).1)⟩
    simpa only [M, planarProduct_orbit_eq_linearEquivCocycle] using hlim
  have hP_bot : Tendsto (fun n : ℕ ↦
      -Real.log ‖((planarProduct M n).symm : E2 →L[ℝ] E2)‖ / (n : ℝ)) atTop (𝓝 lamBot) := by
    have hlim := tendsto_of_liminf_eq_limsup rfl hb_eq.symm
      ⟨B, eventually_map.mpr (Eventually.of_forall fun n : ℕ ↦ (abs_le.mp (hs_bot_bd n y)).2)⟩
      ⟨-B, eventually_map.mpr (Eventually.of_forall fun n : ℕ ↦ (abs_le.mp (hs_bot_bd n y)).1)⟩
    simpa only [M, planarProduct_orbit_eq_linearEquivCocycle] using hlim
  have hM_zero : Tendsto (fun n : ℕ ↦ Real.log ‖(M n : E2 →L[ℝ] E2)‖ / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using (tendsto_const_nhds (x := -B)).div_atTop tendsto_natCast_atTop_atTop)
      (by simpa using (tendsto_const_nhds (x := B)).div_atTop tendsto_natCast_atTop_atTop)
      ((eventually_ge_atTop 1).mono fun n _ ↦
        div_le_div_of_nonneg_right (abs_le.mp (hA_bd ((f^[n]) y))).1 (Nat.cast_nonneg n))
      ((eventually_ge_atTop 1).mono fun n _ ↦
        div_le_div_of_nonneg_right (abs_le.mp (hA_bd ((f^[n]) y))).2 (Nat.cast_nonneg n))
  obtain ⟨p, ⟨_, hneg_dir, hpos_dir⟩, _⟩ :=
    existsUnique_planar_oseledets_line hP_top hP_bot (hbot_neg.trans htop_pos) hM_zero
  let wNeg : E2 := p.rep; have hwNeg_ne : wNeg ≠ 0 := p.rep_ne_zero
  have hwNeg_mk : Projectivization.mk ℝ wNeg hwNeg_ne = p := p.mk_rep
  let wPos : E2 := Projectivization.e2Rot90 wNeg
  have hwPos_ne : wPos ≠ 0 := fun h0 ↦ hwNeg_ne <| norm_eq_zero.mp <| by
    rw [← Projectivization.norm_e2Rot90 wNeg, show Projectivization.e2Rot90 wNeg = 0 from h0,
      norm_zero]
  have hwPos_mk_ne : Projectivization.mk ℝ wPos hwPos_ne ≠ p := fun heq ↦ by
    rw [← hwNeg_mk, Projectivization.mk_eq_mk_iff' ℝ _ _ hwPos_ne hwNeg_ne] at heq
    obtain ⟨c, hc⟩ := heq
    have h0 : ⟪wNeg, wPos⟫_ℝ = 0 := Projectivization.inner_self_e2Rot90 wNeg
    rw [← hc, inner_smul_right, real_inner_self_eq_norm_sq] at h0
    have hc0 : c = 0 :=
      (mul_eq_zero.mp h0).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hwNeg_ne))
    exact hwPos_ne (by rw [← hc, hc0, zero_smul])
  let vNeg : TS2 y := (tsToE2 y).symm wNeg; let vPos : TS2 y := (tsToE2 y).symm wPos
  have hvNeg_ne : vNeg ≠ 0 := (tsToE2 y).symm.map_ne_zero_iff.mpr hwNeg_ne
  have hvPos_ne : vPos ≠ 0 := (tsToE2 y).symm.map_ne_zero_iff.mpr hwPos_ne
  refine ⟨vNeg, vPos, lamBot, lamTop, hvNeg_ne, hvPos_ne, hbot_neg, htop_pos,
    Eventually.of_forall fun n ↦
      ⟨fun h0 ↦ hvNeg_ne ((bijective_mfderiv_iterate hf_bij n y).1 (by
         change (torusMfderiv (f^[n]) y) vNeg = (torusMfderiv (f^[n]) y) 0
         rw [map_zero]; exact h0)),
       fun h0 ↦ hvPos_ne ((bijective_mfderiv_iterate hf_bij n y).1 (by
         change (torusMfderiv (f^[n]) y) vPos = (torusMfderiv (f^[n]) y) 0
         rw [map_zero]; exact h0))⟩,
    (hneg_dir wNeg hwNeg_ne hwNeg_mk).congr fun n ↦ ?_,
    (hpos_dir wPos hwPos_ne hwPos_mk_ne).congr fun n ↦ ?_⟩
  · have heq := norm_linearEquivCocycle_ptLin_apply hf_bij n y vNeg
    rw [show tsToE2 y vNeg = wNeg from (tsToE2 y).apply_symm_apply wNeg,
      ← planarProduct_orbit_eq_linearEquivCocycle f A n y] at heq
    rw [heq]
  · have heq := norm_linearEquivCocycle_ptLin_apply hf_bij n y vPos
    rw [show tsToE2 y vPos = wPos from (tsToE2 y).apply_symm_apply wPos,
      ← planarProduct_orbit_eq_linearEquivCocycle f A n y] at heq
    rw [heq]

end Dynamics
