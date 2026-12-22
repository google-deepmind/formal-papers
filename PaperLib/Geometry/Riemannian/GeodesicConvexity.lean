/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.HadamardManifold
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential

/-!
# Continuity and Local Lipschitz Regularity of Geodesically Convex Functions

This module proves that every real-valued geodesically convex function on a Hadamard manifold is
locally Lipschitz, and in particular continuous, under standard Lean axioms.

## Main declarations

- `RiemannianGeometry.IsHadamardManifold.isGeodesicSegment_minGeodesic`: on a Hadamard manifold,
  `PaperLib.Manifold.minGeodesic I x y` is a minimizing geodesic segment from `x` to `y`.
- `RiemannianGeometry.locallyLipschitz_of_geodesicallyConvex`: every geodesically convex function
  `f : M → ℝ` on a Hadamard manifold is locally Lipschitz.
- `RiemannianGeometry.continuous_of_geodesicallyConvex`: every geodesically convex function
  `f : M → ℝ` on a Hadamard manifold is continuous.

## References

* Zhanyuan Cai, Emre Sahinoglu, Shahin Shahrampour, *Curvature-Independent Regret Bounds for
  Distributed Online Optimization on Hadamard Manifolds*, arXiv:2609.13646 (2026) (source
  licensed under CC BY 4.0).
-/

public noncomputable section

open Bundle Filter Manifold Metric Module Set Topology
open PaperLib.Manifold TauCeti.Manifold
open scoped ContDiff Manifold NNReal Topology

namespace RiemannianGeometry

section GeodesicConvexity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

private theorem dist_riemannianExp_eq_norm (hM : IsHadamardManifold I M) (x : M)
    (w : TangentSpace I x) :
    dist x (riemannianExp I M x w) = ‖w‖ := by
  rw [← norm_minGeodesicLog (hM.hasUniqueMinGeodesic x (riemannianExp I M x w)),
    hM.minGeodesicLog_riemannianExp]

private theorem dist_riemannianExp_smul_eq (hM : IsHadamardManifold I M) (p : M)
    (v : TangentSpace I p) (r₁ r₂ : ℝ) :
    dist (riemannianExp I M p (r₁ • v)) (riemannianExp I M p (r₂ • v)) = |r₁ - r₂| * ‖v‖ := by
  have _ := hM.complete
  let η : ℝ → M := maximalGeodesic I M p v
  have hη_geo : IsGeodesicCurve I η :=
    isGeodesicCurveOn_univ.mp (isGeodesicCurveOnFrom_maximalGeodesic_univ p v).isGeodesicCurveOn
  have hη_eq (r : ℝ) : η r = riemannianExp I M p (r • v) := (riemannianExp_smul p v r).symm
  have hη_vel0 : ‖curveVelocity I η 0‖ = ‖v‖ := by
    have hsq := inner_curveVelocity_maximalGeodesic_self (I := I) (p := p) (v := v)
      zero_mem_geodesicInterval
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by simpa only [real_inner_self_eq_norm_sq] using hsq)
  let φ : ℝ → ℝ := fun t ↦ (1 : ℝ) * t + r₁
  let δ : ℝ → M := η ∘ φ
  have hδ_geo : IsGeodesicCurve I δ := hη_geo.comp_affine 1 r₁
  have hδ0 : δ 0 = riemannianExp I M p (r₁ • v) := by
    simp [δ, φ, hη_eq]
  have hφ0 : HasDerivAt φ 1 0 := by
    simpa only [φ, one_mul] using (hasDerivAt_id' (0 : ℝ)).add_const r₁
  have hη_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I η (φ 0) :=
    hη_geo.contMDiff_infty.contMDiffAt.mdifferentiableAt (by simp)
  have hδ_vel_norm : ‖curveVelocity I δ 0‖ = ‖v‖ := by
    change ‖curveVelocity I (η ∘ φ) 0‖ = ‖v‖
    rw [curveVelocity_comp hφ0 hη_diff, one_smul,
      hη_geo.norm_curveVelocity_eq (φ 0) 0, hη_vel0]
  have hδ_from : IsGeodesicCurveOnFrom I δ univ (δ 0) (curveVelocity I δ 0) :=
    ⟨isGeodesicCurveOn_univ.mpr hδ_geo, mem_univ 0, by rw [curveVelocityWithin_univ]⟩
  have hexp_δ : riemannianExp I M (δ 0) ((r₂ - r₁) • curveVelocity I δ 0) =
      riemannianExp I M p (r₂ • v) := by
    rw [riemannianExp_smul, hδ_from.eq_maximalGeodesic_of_univ (r₂ - r₁)]
    simp [δ, φ, hη_eq]
  rw [← hδ0, ← hexp_δ, dist_riemannianExp_eq_norm hM (δ 0), norm_smul, Real.norm_eq_abs,
    hδ_vel_norm, abs_sub_comm]

private theorem isGeodesicSegment_riemannianExp_lineMap (hM : IsHadamardManifold I M)
    (p : M) (v : TangentSpace I p) (a b : ℝ) :
    TauCeti.IsGeodesicSegment
      (fun t : ℝ ↦ riemannianExp I M p (AffineMap.lineMap a b t • v))
      (riemannianExp I M p (a • v)) (riemannianExp I M p (b • v)) where
  source := by rw [AffineMap.lineMap_apply_zero]
  target := by rw [AffineMap.lineMap_apply_one]
  dist_eq s _ t _ := by
    rw [dist_riemannianExp_smul_eq hM, dist_riemannianExp_smul_eq hM, ← Real.dist_eq,
      dist_lineMap_lineMap, Real.dist_eq, Real.dist_eq, mul_assoc]

/-- On a Hadamard manifold, `PaperLib.Manifold.minGeodesic I x y` is a minimizing geodesic segment
from `x` to `y`. -/
theorem IsHadamardManifold.isGeodesicSegment_minGeodesic (hM : IsHadamardManifold I M) (x y : M) :
    TauCeti.IsGeodesicSegment (minGeodesic I x y) x y := by
  have h_eq : minGeodesic I x y =
      fun t : ℝ ↦ riemannianExp I M x (AffineMap.lineMap (0 : ℝ) 1 t • minGeodesicLog I x y) := by
    ext t
    rw [minGeodesic_def, ← riemannianExp_smul, AffineMap.lineMap_apply_ring']
    simp
  rw [h_eq]
  simpa only [zero_smul, riemannianExp_zero, one_smul, hM.riemannianExp_minGeodesicLog] using
    isGeodesicSegment_riemannianExp_lineMap hM x (minGeodesicLog I x y) 0 1

private def iterStep {d : ℕ} {X : Type*} (p₀ : X) (step : Fin d → X → ℝ → X) :
    ℕ → (Fin d → ℝ) → X
  | 0, _ => p₀
  | k + 1, t =>
      if hk : k < d then step ⟨k, hk⟩ (iterStep p₀ step k t) (t ⟨k, hk⟩) else iterStep p₀ step k t

private theorem iterStep_zero {d : ℕ} {X : Type*} (p₀ : X) (step : Fin d → X → ℝ → X)
    (t : Fin d → ℝ) : iterStep p₀ step 0 t = p₀ := rfl

private theorem iterStep_succ_lt {d : ℕ} {X : Type*} (p₀ : X) (step : Fin d → X → ℝ → X)
    {k : ℕ} (hk : k < d) (t : Fin d → ℝ) :
    iterStep p₀ step (k + 1) t = step ⟨k, hk⟩ (iterStep p₀ step k t) (t ⟨k, hk⟩) :=
  dite_eq_left hk

private theorem iterStep_succ_not_lt {d : ℕ} {X : Type*} (p₀ : X) (step : Fin d → X → ℝ → X)
    {k : ℕ} (hk : ¬ k < d) (t : Fin d → ℝ) :
    iterStep p₀ step (k + 1) t = iterStep p₀ step k t :=
  dite_eq_right_iff.mpr fun h ↦ absurd h hk

private theorem exists_isOpen_nonempty_bddAbove_of_geodesicallyConvex
    (hM : IsHadamardManifold I M) (hd_pos : 0 < Module.finrank ℝ E) {f : M → ℝ}
    (hf_conv : ∀ ⦃γ : ℝ → M⦄ ⦃a b : M⦄, TauCeti.IsGeodesicSegment γ a b →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, f (γ t) ≤ (1 - t) * f a + t * f b) :
    ∃ U : Set M, IsOpen U ∧ U.Nonempty ∧ ∃ B : ℝ, ∀ y ∈ U, f y ≤ B := by
  classical
  have _ := hM.simplyConnected
  obtain ⟨p₀⟩ := PathConnectedSpace.nonempty (X := M)
  let d := Module.finrank ℝ E
  have _ : FiniteDimensional ℝ (TangentSpace I p₀) := inferInstanceAs (FiniteDimensional ℝ E)
  let b : Module.Basis (Fin d) ℝ (TangentSpace I p₀) :=
    Module.finBasisOfFinrankEq ℝ (TangentSpace I p₀) (TauCeti.finrank_tangentSpace p₀)
  let q : Fin d → M := fun k ↦ riemannianExp I M p₀ (b k)
  let step (k : Fin d) (x : M) (s : ℝ) : M :=
    riemannianExp I M (q k) ((1 - s) • minGeodesicLog I (q k) x)
  have hstep_smooth (k : Fin d) :
      ContMDiff (I.prod 𝓘(ℝ)) I ∞ (fun p : M × ℝ ↦ step k p.1 p.2) := by
    let Φ : Diffeomorph 𝓘(ℝ, TangentSpace I (q k)) I (TangentSpace I (q k)) M ∞ :=
      (hM.isLocalDiffeomorph_riemannianExp (q k)).diffeomorphOfBijective
        (hM.bijective_riemannianExp (q k))
    have hΦ_coe : (Φ : TangentSpace I (q k) → M) = riemannianExp I M (q k) :=
      IsLocalDiffeomorph.coe_diffeomorphOfBijective _ _
    have hΦ_symm (x : M) : Φ.symm x = minGeodesicLog I (q k) x := by
      apply (hM.bijective_riemannianExp (q k)).injective
      have h1 : (Φ : TangentSpace I (q k) → M) (Φ.symm x) = x := Φ.apply_symm_apply x
      rw [hΦ_coe] at h1
      exact h1.trans (hM.riemannianExp_minGeodesicLog (q k) x).symm
    have hstep_eq : (fun p : M × ℝ ↦ step k p.1 p.2) =
        fun p : M × ℝ ↦ Φ ((1 - p.2) • Φ.symm p.1) := by
      ext p
      dsimp only [step]
      rw [hΦ_coe, hΦ_symm]
    rw [hstep_eq]
    refine Φ.contMDiff.comp ?_
    have h1 : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun p : M × ℝ ↦ (1 : ℝ) - p.2) :=
      ((contDiff_const.sub contDiff_id).contMDiff).comp contMDiff_snd
    have h2 : ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ, TangentSpace I (q k)) ∞
        (fun p : M × ℝ ↦ Φ.symm p.1) :=
      Φ.symm.contMDiff.comp contMDiff_fst
    exact h1.smul h2
  have hstep_zero (k : Fin d) (x : M) : step k x 0 = x := by
    simp only [step, sub_zero, one_smul]
    exact hM.riemannianExp_minGeodesicLog (q k) x
  have hstep_seg (k : Fin d) (x : M) : step k x = minGeodesic I x (q k) := by
    ext s
    have _ := hM.complete
    dsimp only [step]
    rw [riemannianExp_smul, ← minGeodesic_def,
      (minGeodesic_symm (hM.hasUniqueMinGeodesic (q k) x) s).symm]
  have hstep_le (k : Fin d) (x : M) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
      f (step k x s) ≤ max (f x) (f (q k)) := by
    rw [hstep_seg k x]
    have hconv := hf_conv (hM.isGeodesicSegment_minGeodesic x (q k)) s hs
    have h1 : (1 - s) * f x ≤ (1 - s) * max (f x) (f (q k)) :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hs.2)
    have h2 : s * f (q k) ≤ s * max (f x) (f (q k)) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) hs.1
    linarith
  let Gstep : ℕ → (Fin d → ℝ) → M := iterStep p₀ step
  have hGstep_smooth (k : ℕ) : ContMDiff 𝓘(ℝ, Fin d → ℝ) I ∞ (Gstep k) := by
    induction k with
    | zero => exact contMDiff_const
    | succ k ih =>
      by_cases hk : k < d
      · have hfun : Gstep (k + 1) = fun t ↦ step ⟨k, hk⟩ (Gstep k t) (t ⟨k, hk⟩) :=
          funext (iterStep_succ_lt p₀ step hk)
        rw [hfun]
        have hcoord : ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ) ∞ (fun t : Fin d → ℝ ↦ t ⟨k, hk⟩) :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) ⟨k, hk⟩).contDiff.contMDiff
        exact (hstep_smooth ⟨k, hk⟩).comp (ih.prodMk hcoord)
      · have hfun : Gstep (k + 1) = Gstep k :=
          funext (iterStep_succ_not_lt p₀ step hk)
        rw [hfun]
        exact ih
  let idx₀ : Fin d := ⟨0, hd_pos⟩
  let B : ℝ := max 0 (f p₀) + ∑ k : Fin d, max 0 (f (q k))
  have hB_p₀ : f p₀ ≤ B :=
    le_add_of_le_of_nonneg (le_max_right _ _) (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _)
  have hB_q (j : Fin d) : f (q j) ≤ B :=
    le_add_of_nonneg_of_le (le_max_left _ _)
      ((le_max_right 0 (f (q j))).trans
        (Finset.single_le_sum (f := fun k ↦ max 0 (f (q k)))
          (fun k _ ↦ le_max_left 0 (f (q k))) (Finset.mem_univ j)))
  have hGstep_le (k : ℕ) (t : Fin d → ℝ) (ht : ∀ i, t i ∈ Icc (0 : ℝ) 1) :
      f (Gstep k t) ≤ B := by
    induction k with
    | zero => exact hB_p₀
    | succ k ih =>
      by_cases hk : k < d
      · rw [show Gstep (k + 1) t = step ⟨k, hk⟩ (Gstep k t) (t ⟨k, hk⟩) from
          iterStep_succ_lt p₀ step hk t]
        exact (hstep_le ⟨k, hk⟩ (Gstep k t) (ht ⟨k, hk⟩)).trans (max_le ih (hB_q ⟨k, hk⟩))
      · rw [show Gstep (k + 1) t = Gstep k t from iterStep_succ_not_lt p₀ step hk t]
        exact ih
  have hGstep_single_le (k : ℕ) (j : Fin d) (s : ℝ) (hk : k ≤ j.val) :
      Gstep k (s • Pi.single j 1) = p₀ := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk_lt : k < d := lt_of_lt_of_le (Nat.lt_succ_self k |>.trans_le hk) j.isLt.le
      have hne : (⟨k, hk_lt⟩ : Fin d) ≠ j := by
        intro heq
        have hval : k = j.val := congrArg Fin.val heq
        omega
      rw [show Gstep (k + 1) (s • Pi.single j 1) =
          step ⟨k, hk_lt⟩ (Gstep k (s • Pi.single j 1)) ((s • Pi.single j (1 : ℝ)) ⟨k, hk_lt⟩) from
          iterStep_succ_lt p₀ step hk_lt _,
        Pi.smul_apply, Pi.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
        smul_zero, hstep_zero, ih (Nat.le_of_succ_le hk)]
  have hGstep_single_gt (k : ℕ) (j : Fin d) (s : ℝ) (hk : j.val < k) :
      Gstep k (s • Pi.single j 1) = riemannianExp I M p₀ (s • b j) := by
    induction k with
    | zero => exact absurd hk (Nat.not_lt_zero _)
    | succ k ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
      · by_cases hkd : k < d
        · have hne : (⟨k, hkd⟩ : Fin d) ≠ j := by
            intro h
            have hval : k = j.val := congrArg Fin.val h
            omega
          rw [show Gstep (k + 1) (s • Pi.single j 1) =
              step ⟨k, hkd⟩ (Gstep k (s • Pi.single j 1)) ((s • Pi.single j (1 : ℝ)) ⟨k, hkd⟩) from
              iterStep_succ_lt p₀ step hkd _,
            Pi.smul_apply, Pi.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
            smul_zero, hstep_zero, ih hlt]
        · rw [show Gstep (k + 1) (s • Pi.single j 1) = Gstep k (s • Pi.single j 1) from
              iterStep_succ_not_lt p₀ step hkd _,
            ih hlt]
      · have hk_lt : k < d := heq ▸ j.isLt
        have hidx : (⟨k, hk_lt⟩ : Fin d) = j := Fin.ext heq.symm
        rw [show Gstep (k + 1) (s • Pi.single j 1) =
            step ⟨k, hk_lt⟩ (Gstep k (s • Pi.single j 1))
              ((s • Pi.single j (1 : ℝ)) ⟨k, hk_lt⟩) from
            iterStep_succ_lt p₀ step hk_lt _,
          hidx, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
          hGstep_single_le k j s heq.symm.le, hstep_seg j p₀, minGeodesic_def,
          ← riemannianExp_smul]
        congr 1
        rw [hM.minGeodesicLog_riemannianExp]
  let G : (Fin d → ℝ) → M := Gstep d
  have hG_smooth : ContMDiff 𝓘(ℝ, Fin d → ℝ) I ∞ G := hGstep_smooth d
  have hG_single (j : Fin d) (s : ℝ) :
      G (s • Pi.single j 1) = riemannianExp I M p₀ (s • b j) :=
    hGstep_single_gt d j s j.isLt
  have hG0 : G 0 = p₀ := by
    have h0 := hG_single idx₀ 0
    simpa only [zero_smul, riemannianExp_zero] using h0
  have hderiv_single (j : Fin d) :
      (tangentSpaceCast I (G 0) p₀) (mfderiv 𝓘(ℝ, Fin d → ℝ) I G 0 (Pi.single j 1)) = b j := by
    let g : ℝ → Fin d → ℝ := fun s ↦ s • (Pi.single j 1 : Fin d → ℝ)
    have hg : HasDerivAt g (Pi.single j 1 : Fin d → ℝ) 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single j 1 : Fin d → ℝ)
    have hgz : g 0 = 0 := zero_smul ℝ _
    have hG_diff : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) I G (g 0) := by
      rw [hgz]
      exact hG_smooth.contMDiffAt.mdifferentiableAt (by simp)
    have hchain := hG_diff.curveVelocity_comp_mfderiv hg
    have hcurve : G ∘ g = fun s ↦ riemannianExp I M p₀ (s • b j) := funext (hG_single j)
    have hheq : HEq (mfderiv 𝓘(ℝ, Fin d → ℝ) I G 0 (Pi.single j 1)) (b j) := by
      have h1 : HEq (mfderiv 𝓘(ℝ, Fin d → ℝ) I G 0 (Pi.single j 1))
          (mfderiv 𝓘(ℝ, Fin d → ℝ) I G (g 0) (Pi.single j 1)) := by
        rw [hgz]
      have h2 : HEq (curveVelocity I (G ∘ g) 0) (b j) := by
        rw [hcurve, curveVelocity_riemannianExp_smul_zero]
        exact HEq.rfl
      exact h1.trans ((heq_of_eq hchain.symm).trans h2)
    exact eq_of_heq ((TauCeti.heq_tangentSpaceCast hG0 _).trans hheq)
  have hinj : Function.Injective (mfderiv 𝓘(ℝ, Fin d → ℝ) I G 0) := by
    let D : (Fin d → ℝ) →L[ℝ] TangentSpace I p₀ :=
      (tangentSpaceCast I (G 0) p₀).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ, Fin d → ℝ) I G 0)
    have hD_single (j : Fin d) : D (Pi.single j 1) = b j := hderiv_single j
    rw [injective_iff_map_eq_zero]
    intro v hv
    let v' : Fin d → ℝ := v
    have hv_sum : v' = ∑ j : Fin d, (v' j) • (Pi.single j 1 : Fin d → ℝ) := by
      funext i
      simp [Finset.sum_apply, Pi.single_apply]
    have h0 : D v' = 0 := by
      change (tangentSpaceCast I (G 0) p₀) (mfderiv 𝓘(ℝ, Fin d → ℝ) I G 0 v) = 0
      rw [hv, map_zero]
    rw [hv_sum, map_sum] at h0
    have h0' : ∑ j : Fin d, v' j • b j = 0 := by
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm.trans h0
      rw [map_smul, hD_single j]
    have hcoeff := Fintype.linearIndependent_iff.mp b.linearIndependent v' h0'
    change v' = 0
    funext i
    exact hcoeff i
  have hdim : Module.finrank ℝ (Fin d → ℝ) = Module.finrank ℝ E := by
    simp [d]
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, Fin d → ℝ) I ∞ G 0 :=
    TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv hG_smooth.contMDiffOn isOpen_univ
      (mem_univ 0) BoundarylessManifold.isInteriorPoint (by simp) hinj hdim
  let φ := hloc.localInverse
  let W : Set (Fin d → ℝ) := (G ⁻¹' φ.source) ∩ φ.target
  have hW_open : IsOpen W :=
    (hloc.localInverse_open_source.preimage hG_smooth.continuous).inter φ.open_target
  have h0W : (0 : Fin d → ℝ) ∈ W :=
    ⟨hloc.localInverse_mem_source, hloc.localInverse_mem_target⟩
  obtain ⟨δ, hδpos, hδ⟩ := Metric.isOpen_iff.mp hW_open 0 h0W
  let V : Set (Fin d → ℝ) := W ∩ Set.pi Set.univ (fun _ : Fin d ↦ Ioo (0 : ℝ) 1)
  have hV_open : IsOpen V :=
    hW_open.inter (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo)
  let c₀ : ℝ := min (1 / 2) (δ / 2)
  have hc₀_pos : 0 < c₀ := lt_min (by norm_num) (half_pos hδpos)
  have hc₀_lt_one : c₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hc₀_lt_δ : c₀ < δ := (min_le_right _ _).trans_lt (half_lt_self hδpos)
  have hc₀_mem : (fun _ : Fin d ↦ c₀) ∈ V := by
    refine ⟨hδ ?_, fun _ _ ↦ ⟨hc₀_pos, hc₀_lt_one⟩⟩
    rw [Metric.mem_ball, dist_zero_right]
    exact (pi_norm_const_le c₀).trans_lt
      (by simpa only [Real.norm_of_nonneg hc₀_pos.le] using hc₀_lt_δ)
  have hU_eq : G '' V = φ.source ∩ φ ⁻¹' V := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨ht.1.1, ?_⟩
      change φ (G t) ∈ V
      rwa [hloc.localInverse_left_inv ht.1.2]
    · rintro ⟨hy_src, hyV⟩
      refine ⟨φ y, hyV, hloc.localInverse_right_inv hy_src⟩
  refine ⟨G '' V, ?_, ⟨G (fun _ ↦ c₀), mem_image_of_mem G hc₀_mem⟩, B, ?_⟩
  · rw [hU_eq]
    exact hloc.contMDiffOn_localInverse.continuousOn.isOpen_inter_preimage
      hloc.localInverse_open_source hV_open
  · rintro _ ⟨t, ht, rfl⟩
    exact hGstep_le d t fun i ↦ ⟨(ht.2 i (mem_univ i)).1.le, (ht.2 i (mem_univ i)).2.le⟩

private theorem exists_ball_bddAbove_of_geodesicallyConvex
    (hM : IsHadamardManifold I M) (hd_pos : 0 < Module.finrank ℝ E) {f : M → ℝ}
    (hf_conv : ∀ ⦃γ : ℝ → M⦄ ⦃a b : M⦄, TauCeti.IsGeodesicSegment γ a b →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, f (γ t) ≤ (1 - t) * f a + t * f b)
    (x : M) :
    ∃ R > 0, ∃ B : ℝ, ∀ z ∈ Metric.ball x R, f z ≤ B := by
  obtain ⟨U, hU_open, ⟨q₀, hq₀U⟩, B₀, hUB₀⟩ :=
    exists_isOpen_nonempty_bddAbove_of_geodesicallyConvex hM hd_pos hf_conv
  let p_x : M := riemannianExp I M q₀ ((2 : ℝ) • minGeodesicLog I q₀ x)
  let Φ : Diffeomorph 𝓘(ℝ, TangentSpace I p_x) I (TangentSpace I p_x) M ∞ :=
    (hM.isLocalDiffeomorph_riemannianExp p_x).diffeomorphOfBijective
      (hM.bijective_riemannianExp p_x)
  have hΦ_coe : (Φ : TangentSpace I p_x → M) = riemannianExp I M p_x :=
    IsLocalDiffeomorph.coe_diffeomorphOfBijective _ _
  have hΦ_symm (w : M) : Φ.symm w = minGeodesicLog I p_x w := by
    apply (hM.bijective_riemannianExp p_x).injective
    have h1 : (Φ : TangentSpace I p_x → M) (Φ.symm w) = w := Φ.apply_symm_apply w
    rw [hΦ_coe] at h1
    exact h1.trans (hM.riemannianExp_minGeodesicLog p_x w).symm
  let Ψ : M ≃ₜ M :=
    { toFun := fun w ↦ Φ ((1 / 2 : ℝ) • Φ.symm w)
      invFun := fun w ↦ Φ ((2 : ℝ) • Φ.symm w)
      left_inv := fun w ↦ by
        simp only [smul_smul, Φ.symm_apply_apply]
        norm_num
      right_inv := fun w ↦ by
        simp only [smul_smul, Φ.symm_apply_apply]
        norm_num
      continuous_toFun :=
        Φ.continuous.comp (continuous_const.smul Φ.symm.continuous)
      continuous_invFun :=
        Φ.continuous.comp (continuous_const.smul Φ.symm.continuous) }
  have hΨ_eq (w : M) : Ψ w = minGeodesic I p_x w (1 / 2) := by
    change Φ ((1 / 2 : ℝ) • Φ.symm w) = minGeodesic I p_x w (1 / 2)
    rw [hΦ_coe, hΦ_symm, minGeodesic_def, ← riemannianExp_smul]
  have hΨ_q₀ : Ψ q₀ = x := by
    have _ := hM.complete
    rw [hΨ_eq, minGeodesic_symm (hM.hasUniqueMinGeodesic q₀ p_x) (1 / 2)]
    norm_num
    rw [minGeodesic_def, ← riemannianExp_smul]
    have hlog : minGeodesicLog I q₀ p_x = (2 : ℝ) • minGeodesicLog I q₀ x := by
      dsimp only [p_x]
      exact hM.minGeodesicLog_riemannianExp q₀ _
    rw [hlog, smul_smul]
    norm_num
    exact hM.riemannianExp_minGeodesicLog q₀ x
  have hx_mem : x ∈ Ψ '' U := ⟨q₀, hq₀U, hΨ_q₀⟩
  obtain ⟨R, hRpos, hRball⟩ := Metric.isOpen_iff.mp (Ψ.isOpenMap U hU_open) x hx_mem
  refine ⟨R, hRpos, (1 / 2 : ℝ) * f p_x + (1 / 2 : ℝ) * B₀, fun z hz ↦ ?_⟩
  obtain ⟨w, hwU, rfl⟩ := hRball hz
  rw [hΨ_eq]
  have hconv := hf_conv (hM.isGeodesicSegment_minGeodesic p_x w) (1 / 2) (by norm_num)
  have hwB : f w ≤ B₀ := hUB₀ w hwU
  linarith

private theorem locallyLipschitz_at_of_ball_bddAbove
    (hM : IsHadamardManifold I M) {f : M → ℝ}
    (hf_conv : ∀ ⦃γ : ℝ → M⦄ ⦃a b : M⦄, TauCeti.IsGeodesicSegment γ a b →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, f (γ t) ≤ (1 - t) * f a + t * f b)
    {x : M} {R B : ℝ} (hR : 0 < R) (hB : ∀ z ∈ Metric.ball x R, f z ≤ B) :
    ∃ K : ℝ≥0, ∃ t ∈ 𝓝 x, LipschitzOnWith K f t := by
  have hfx_le : f x ≤ B := hB x (Metric.mem_ball_self hR)
  have hlower : ∀ z ∈ Metric.ball x (R / 2), 2 * f x - B ≤ f z := by
    intro z hz
    let v : TangentSpace I x := minGeodesicLog I x z
    let z' : M := riemannianExp I M x (-v)
    have hz'_ball : z' ∈ Metric.ball x R := by
      rw [Metric.mem_ball, dist_comm] at hz ⊢
      rw [dist_riemannianExp_eq_norm hM, norm_neg,
        norm_minGeodesicLog (hM.hasUniqueMinGeodesic x z)]
      exact hz.trans (half_lt_self hR)
    have hfz' : f z' ≤ B := hB z' hz'_ball
    have hseg := isGeodesicSegment_riemannianExp_lineMap hM x v (1 : ℝ) (-1 : ℝ)
    have hconv := hf_conv hseg (1 / 2) (by norm_num)
    have hmid : AffineMap.lineMap (1 : ℝ) (-1 : ℝ) (1 / 2 : ℝ) = 0 := by
      rw [AffineMap.lineMap_apply_module]
      norm_num
    rw [hmid, zero_smul, riemannianExp_zero, one_smul, neg_one_smul,
      hM.riemannianExp_minGeodesicLog x z] at hconv
    change f x ≤ (1 - 1 / 2) * f z + (1 / 2) * f z' at hconv
    linarith
  let S : ℝ := R / 4
  have hS_pos : 0 < S := by positivity
  let K : ℝ := 2 * (B - f x) / S
  have hstep : ∀ z ∈ Metric.ball x S, ∀ y ∈ Metric.ball x S, f z ≤ f y + K * dist z y := by
    intro z hz y hy
    by_cases hyz : y = z
    · subst hyz
      simp
    let r : ℝ := dist y z
    have hr_pos : 0 < r := dist_pos.mpr hyz
    have hr_lt : r < R / 2 := by
      have h1 : dist y x < S := Metric.mem_ball.mp hy
      have h2 : dist z x < S := Metric.mem_ball.mp hz
      have htri : dist y z ≤ dist y x + dist x z := dist_triangle y x z
      rw [dist_comm x z] at htri
      dsimp only [r, S] at h1 h2 htri ⊢
      linarith
    let v : TangentSpace I y := minGeodesicLog I y z
    have hv_norm : ‖v‖ = r := norm_minGeodesicLog (hM.hasUniqueMinGeodesic y z)
    let w : M := riemannianExp I M y ((1 + S / r) • v)
    have hdw_z : dist z w = S := by
      have hz_eq : z = riemannianExp I M y ((1 : ℝ) • v) := by
        rw [one_smul]
        exact (hM.riemannianExp_minGeodesicLog y z).symm
      rw [hz_eq, dist_riemannianExp_smul_eq hM, hv_norm]
      have habs : |1 - (1 + S / r)| = S / r := by
        rw [show (1 : ℝ) - (1 + S / r) = -(S / r) by ring, abs_neg,
          abs_of_pos (div_pos hS_pos hr_pos)]
      rw [habs, div_mul_cancel₀ _ hr_pos.ne']
    have hw_ball : w ∈ Metric.ball x R := by
      rw [Metric.mem_ball, dist_comm]
      have htri : dist x w ≤ dist x z + dist z w := dist_triangle x z w
      have hzx : dist x z < S := by rw [dist_comm]; exact Metric.mem_ball.mp hz
      dsimp only [S] at hzx hdw_z ⊢
      linarith
    have hfw : f w ≤ B := hB w hw_ball
    have hy_half : y ∈ Metric.ball x (R / 2) :=
      Metric.ball_subset_ball (by dsimp only [S]; linarith) hy
    have hfy : 2 * f x - B ≤ f y := hlower y hy_half
    have hseg := isGeodesicSegment_riemannianExp_lineMap hM y v (0 : ℝ) (1 + S / r)
    let t : ℝ := r / (r + S)
    have ht_mem : t ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hr_pos.le (by positivity), (div_le_one (by positivity)).mpr (by linarith)⟩
    have hconv := hf_conv hseg t ht_mem
    have hline : AffineMap.lineMap (0 : ℝ) (1 + S / r) t = 1 := by
      rw [AffineMap.lineMap_apply_module]
      dsimp only [t]
      rw [smul_zero, zero_add, smul_eq_mul]
      field_simp [hr_pos.ne', (show r + S ≠ 0 by positivity)]
    rw [hline, one_smul, zero_smul, riemannianExp_zero,
      hM.riemannianExp_minGeodesicLog y z] at hconv
    have hdiff_le : f w - f y ≤ 2 * (B - f x) := by linarith
    have ht_le : t ≤ r / S := div_le_div_of_nonneg_left hr_pos.le hS_pos (by linarith)
    have hdiff_nonneg : 0 ≤ 2 * (B - f x) := by linarith
    have hsub : f z - f y ≤ t * (f w - f y) := by linarith
    have hmul1 : t * (f w - f y) ≤ t * (2 * (B - f x)) :=
      mul_le_mul_of_nonneg_left hdiff_le ht_mem.1
    have hmul2 : t * (2 * (B - f x)) ≤ (r / S) * (2 * (B - f x)) :=
      mul_le_mul_of_nonneg_right ht_le hdiff_nonneg
    have hK_eq : (r / S) * (2 * (B - f x)) = K * dist z y := by
      rw [dist_comm z y]
      dsimp only [K, r]
      ring
    linarith
  exact ⟨Real.toNNReal K, Metric.ball x S, Metric.ball_mem_nhds x hS_pos,
    LipschitzOnWith.of_le_add_mul' K hstep⟩

/-- **Local Lipschitz regularity of geodesically convex functions**: on a Hadamard manifold,
every real-valued function that is convex along all minimizing geodesic segments is locally
Lipschitz. -/
theorem locallyLipschitz_of_geodesicallyConvex
    (hM : IsHadamardManifold I M) {f : M → ℝ}
    (hf_conv : ∀ ⦃γ : ℝ → M⦄ ⦃a b : M⦄, TauCeti.IsGeodesicSegment γ a b →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, f (γ t) ≤ (1 - t) * f a + t * f b) :
    LocallyLipschitz f := by
  by_cases hd : Module.finrank ℝ E = 0
  · have _ := hM.simplyConnected
    obtain ⟨p₀⟩ := PathConnectedSpace.nonempty (X := M)
    have hsub_tan : Subsingleton (TangentSpace I p₀) :=
      Module.finrank_zero_iff.mp ((TauCeti.finrank_tangentSpace p₀).trans hd)
    have _ : Subsingleton M := (hM.bijective_riemannianExp p₀).surjective.subsingleton
    exact ((LipschitzWith.zero_iff f).mpr
      fun x y ↦ congrArg f (Subsingleton.elim x y)).locallyLipschitz
  · have hd_pos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero hd
    intro x
    obtain ⟨R, hR, B, hB⟩ := exists_ball_bddAbove_of_geodesicallyConvex hM hd_pos hf_conv x
    exact locallyLipschitz_at_of_ball_bddAbove hM hf_conv hR hB

/-- **Continuity of geodesically convex functions**: on a Hadamard manifold, every real-valued
function that is convex along all minimizing geodesic segments is continuous. -/
theorem continuous_of_geodesicallyConvex
    (hM : IsHadamardManifold I M) {f : M → ℝ}
    (hf_conv : ∀ ⦃γ : ℝ → M⦄ ⦃a b : M⦄, TauCeti.IsGeodesicSegment γ a b →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, f (γ t) ≤ (1 - t) * f a + t * f b) :
    Continuous f :=
  (locallyLipschitz_of_geodesicallyConvex hM hf_conv).continuous

end GeodesicConvexity

end RiemannianGeometry
