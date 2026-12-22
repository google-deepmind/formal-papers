/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Distance

import PaperLib.Geometry.Riemannian.FlatTorus
import TauCeti.Geometry.Manifold.Instances.AddCircle.Torus
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Anosov Diffeomorphisms on Compact Riemannian Manifolds

This module defines Anosov diffeomorphisms on `C¹` Riemannian manifolds via continuous,
`Df`-invariant hyperbolic splitting projections on the tangent bundle, establishes inversion
permanence (`f.symm` is Anosov with complementary projection `I - P`), proves global
Lipschitzness of `C¹` self-maps and Anosov diffeomorphisms on compact Riemannian manifolds, and
provides `[Nontrivial]` separation witnesses (the identity map is never Anosov, while Arnold's cat
map on the flat 2-torus `UnitAddTorus (Fin 2)` is Anosov).

## Main declarations

* `Dynamics.IsAnosovDiffeoWith`, `Dynamics.IsAnosovDiffeo`, `Dynamics.IsAnosovDiffeoWith.symm`,
  `Dynamics.IsAnosovDiffeo.symm`, `Dynamics.isAnosovDiffeo_symm_iff`: canonical hyperbolic
  splitting predicate for `C¹` diffeomorphisms on Riemannian manifolds and inversion permanence.
* `Dynamics.exists_lipschitzWith_of_contMDiff`, `Dynamics.IsAnosovDiffeo.exists_lipschitzWith`,
  `Dynamics.IsAnosovDiffeo.exists_lipschitzWith_symm`: global Lipschitz bounds on compact
  Riemannian manifolds.
* `Dynamics.not_isAnosovDiffeoWith_refl`, `Dynamics.not_isAnosovDiffeo_refl`,
  `Dynamics.exists_nontrivial_isAnosovDiffeo`: sharpness counterexample (`Homeomorph.refl M`) and
  nontrivial compact Anosov witness (Arnold's cat map on the flat 2-torus).

## References

* Wen Huang, Zeng Lian, Xiao Ma, Leiye Xu, Yiwei Zhang, *Ergodic optimization theory for a class
  of typical maps*, arXiv:1904.01915 (2019) (source licensed under CC0 1.0).
-/

@[expose] public section

open Bundle Filter Manifold MeasureTheory Set Topology
open scoped Bundle ContDiff ENNReal Manifold NNReal Topology

namespace Dynamics

section AnosovDefs

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Explicit-constant Anosov diffeomorphism predicate on a Riemannian manifold `(M, I)`: `f` is a
`C¹` diffeomorphism (`ContMDiff I I 1 f` and `ContMDiff I I 1 f.symm`) admitting a continuous,
`Df`-invariant hyperbolic splitting projection `P` on `TM` with uniform forward contraction on
`range (P x)` and uniform backward contraction on `ker (P x)` at rate `C * lam ^ n`
(`1 ≤ C`, `0 < lam < 1`). -/
def IsAnosovDiffeoWith (f : M ≃ₜ M) (C lam : ℝ) : Prop :=
  1 ≤ C ∧ 0 < lam ∧ lam < 1 ∧ ContMDiff I I 1 f ∧ ContMDiff I I 1 f.symm ∧
    ∃ P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x,
      (∀ x : M, (P x).comp (P x) = P x) ∧
      (∀ x : M, (mfderiv I I f x).comp (P x) = (P (f x)).comp (mfderiv I I f x)) ∧
      Continuous (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E) x (P x)) ∧
      (∀ (x : M) (n : ℕ) (v : TangentSpace I x),
        ‖mfderiv I I (f^[n]) x (P x v)‖ ≤ C * lam ^ n * ‖P x v‖) ∧
      (∀ (x : M) (n : ℕ) (v : TangentSpace I x),
        ‖mfderiv I I (f.symm^[n]) x (v - P x v)‖ ≤ C * lam ^ n * ‖v - P x v‖)

/-- Defining formula for `Dynamics.IsAnosovDiffeoWith`. -/
lemma isAnosovDiffeoWith_def (f : M ≃ₜ M) (C lam : ℝ) :
    IsAnosovDiffeoWith I f C lam =
      (1 ≤ C ∧ 0 < lam ∧ lam < 1 ∧ ContMDiff I I 1 f ∧ ContMDiff I I 1 f.symm ∧
        ∃ P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x,
          (∀ x : M, (P x).comp (P x) = P x) ∧
          (∀ x : M, (mfderiv I I f x).comp (P x) = (P (f x)).comp (mfderiv I I f x)) ∧
          Continuous (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E) x (P x)) ∧
          (∀ (x : M) (n : ℕ) (v : TangentSpace I x),
            ‖mfderiv I I (f^[n]) x (P x v)‖ ≤ C * lam ^ n * ‖P x v‖) ∧
          (∀ (x : M) (n : ℕ) (v : TangentSpace I x),
            ‖mfderiv I I (f.symm^[n]) x (v - P x v)‖ ≤ C * lam ^ n * ‖v - P x v‖)) := rfl

@[simp, grind =] lemma isAnosovDiffeoWith_iff {f : M ≃ₜ M} {C lam : ℝ} :
    IsAnosovDiffeoWith I f C lam ↔
      1 ≤ C ∧ 0 < lam ∧ lam < 1 ∧ ContMDiff I I 1 f ∧ ContMDiff I I 1 f.symm ∧
        ∃ P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x,
          (∀ x : M, (P x).comp (P x) = P x) ∧
          (∀ x : M, (mfderiv I I f x).comp (P x) = (P (f x)).comp (mfderiv I I f x)) ∧
          Continuous (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E) x (P x)) ∧
          (∀ (x : M) (n : ℕ) (v : TangentSpace I x),
            ‖mfderiv I I (f^[n]) x (P x v)‖ ≤ C * lam ^ n * ‖P x v‖) ∧
          (∀ (x : M) (n : ℕ) (v : TangentSpace I x),
            ‖mfderiv I I (f.symm^[n]) x (v - P x v)‖ ≤ C * lam ^ n * ‖v - P x v‖) := Iff.rfl

/-- Existential Anosov diffeomorphism predicate on `(M, I)`. -/
def IsAnosovDiffeo (f : M ≃ₜ M) : Prop := ∃ C lam, IsAnosovDiffeoWith I f C lam

/-- Defining formula for `Dynamics.IsAnosovDiffeo`. -/
lemma isAnosovDiffeo_def (f : M ≃ₜ M) :
    IsAnosovDiffeo I f = ∃ C lam, IsAnosovDiffeoWith I f C lam := rfl

@[simp, grind =] lemma isAnosovDiffeo_iff {f : M ≃ₜ M} :
    IsAnosovDiffeo I f ↔ ∃ C lam, IsAnosovDiffeoWith I f C lam := Iff.rfl

variable {I}

/-- The splitting constant `C` of an Anosov diffeomorphism satisfies `1 ≤ C`. -/
lemma IsAnosovDiffeoWith.one_le_const {f : M ≃ₜ M} {C lam : ℝ} (h : IsAnosovDiffeoWith I f C lam) :
    1 ≤ C := h.1

/-- The contraction rate `lam` of an Anosov diffeomorphism is positive. -/
lemma IsAnosovDiffeoWith.rate_pos {f : M ≃ₜ M} {C lam : ℝ} (h : IsAnosovDiffeoWith I f C lam) :
    0 < lam := h.2.1

/-- The contraction rate `lam` of an Anosov diffeomorphism satisfies `lam < 1`. -/
lemma IsAnosovDiffeoWith.rate_lt_one {f : M ≃ₜ M} {C lam : ℝ} (h : IsAnosovDiffeoWith I f C lam) :
    lam < 1 := h.2.2.1

/-- An Anosov diffeomorphism is `C¹`. -/
lemma IsAnosovDiffeoWith.contMDiff {f : M ≃ₜ M} {C lam : ℝ} (h : IsAnosovDiffeoWith I f C lam) :
    ContMDiff I I 1 f := h.2.2.2.1

/-- The inverse of an Anosov diffeomorphism is `C¹`. -/
lemma IsAnosovDiffeoWith.contMDiff_symm {f : M ≃ₜ M} {C lam : ℝ}
    (h : IsAnosovDiffeoWith I f C lam) : ContMDiff I I 1 f.symm := h.2.2.2.2.1

/-- Any `IsAnosovDiffeoWith` witness yields `Dynamics.IsAnosovDiffeo`. -/
lemma IsAnosovDiffeoWith.isAnosovDiffeo {f : M ≃ₜ M} {C lam : ℝ}
    (h : IsAnosovDiffeoWith I f C lam) : IsAnosovDiffeo I f := ⟨C, lam, h⟩

end AnosovDefs

section MFDerivHelpers

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private lemma mfderiv_symm_comp_mfderiv {f : M ≃ₜ M} (hf : ContMDiff I I 1 f)
    (hfs : ContMDiff I I 1 f.symm) (x : M) :
    (mfderiv I I f.symm (f x)).comp (mfderiv I I f x) =
      ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  rw [← mfderiv_comp x ((hfs (f x)).mdifferentiableAt one_ne_zero)
    ((hf x).mdifferentiableAt one_ne_zero)]
  have hcomp : (f.symm : M → M) ∘ f = id := funext f.symm_apply_apply
  rw [hcomp, mfderiv_id]

private lemma mfderiv_comp_mfderiv_symm {f : M ≃ₜ M} (hf : ContMDiff I I 1 f)
    (hfs : ContMDiff I I 1 f.symm) (x : M) :
    (mfderiv I I f (f.symm x)).comp (mfderiv I I f.symm x) =
      ContinuousLinearMap.id ℝ (TangentSpace I x) :=
  mfderiv_symm_comp_mfderiv (f := f.symm) hfs hf x

private lemma mfderiv_symm_apply_proj {f : M ≃ₜ M} (hf : ContMDiff I I 1 f)
    (hfs : ContMDiff I I 1 f.symm)
    {P : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hinv : ∀ x : M, (mfderiv I I f x).comp (P x) = (P (f x)).comp (mfderiv I I f x))
    (x : M) (v : TangentSpace I x) :
    mfderiv I I f.symm x (P x v) = P (f.symm x) (mfderiv I I f.symm x v) := by
  have h1 : mfderiv I I f (f.symm x) (P (f.symm x) (mfderiv I I f.symm x v)) =
      P (f (f.symm x)) (mfderiv I I f (f.symm x) (mfderiv I I f.symm x v)) :=
    DFunLike.congr_fun (hinv (f.symm x)) (mfderiv I I f.symm x v)
  have h2 : mfderiv I I f (f.symm x) (mfderiv I I f.symm x v) = v :=
    DFunLike.congr_fun (mfderiv_comp_mfderiv_symm hf hfs x) v
  rw [h2, f.apply_symm_apply x] at h1
  have h3 : mfderiv I I f.symm x
      (mfderiv I I f (f.symm x) (P (f.symm x) (mfderiv I I f.symm x v))) =
      mfderiv I I f.symm x (P x v) :=
    congrArg (mfderiv I I f.symm x) h1
  have h4 : mfderiv I I f.symm x
      (mfderiv I I f (f.symm x) (P (f.symm x) (mfderiv I I f.symm x v))) =
      P (f.symm x) (mfderiv I I f.symm x v) := by
    have hcomp := DFunLike.congr_fun (mfderiv_symm_comp_mfderiv hf hfs (f.symm x))
      (P (f.symm x) (mfderiv I I f.symm x v))
    rw [f.apply_symm_apply x] at hcomp
    exact hcomp
  exact h3.symm.trans h4

end MFDerivHelpers

section AnosovSymm

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Inversion permanence: the inverse of an Anosov diffeomorphism is Anosov with the same constants
`(C, lam)` and complementary splitting projection `I - P`. -/
theorem IsAnosovDiffeoWith.symm {f : M ≃ₜ M} {C lam : ℝ} (h : IsAnosovDiffeoWith I f C lam) :
    IsAnosovDiffeoWith I f.symm C lam := by
  rcases h with ⟨hC, hlam0, hlam1, hf, hfs, P, hPidem, hPinv, hPcont, hfwd, hbwd⟩
  refine ⟨hC, hlam0, hlam1, hfs, hf, fun x ↦ ContinuousLinearMap.id ℝ (TangentSpace I x) - P x,
    fun x ↦ ?_, fun x ↦ ?_, ?_, fun x n v ↦ ?_, fun x n v ↦ ?_⟩
  · ext v; simp [DFunLike.congr_fun (hPidem x) v]
  · ext v
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sub, Pi.sub_apply,
      ContinuousLinearMap.id_apply, map_sub, mfderiv_symm_apply_proj hf hfs hPinv x v]
  · rw [continuous_iff_continuousAt]
    intro x₀
    rw [continuousAt_hom_bundle]
    have hP₀ := (continuous_iff_continuousAt.mp hPcont x₀)
    rw [continuousAt_hom_bundle] at hP₀
    refine ⟨continuousAt_id, ?_⟩
    refine (continuousAt_const (y := ContinuousLinearMap.id ℝ E).sub hP₀.2).congr ?_
    filter_upwards [(chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀)] with x hx
    ext v
    have hbase : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := hx
    simp only [ContinuousLinearMap.inCoordinates_eq hbase hbase, FunLike.coe_sub,
      Pi.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_sub,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  · simpa only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.id_apply] using hbwd x n v
  · have hsub : v - (ContinuousLinearMap.id ℝ (TangentSpace I x) - P x) v = P x v := by
      simp [sub_sub_cancel]
    rw [hsub]
    exact hfwd x n v

/-- Existential inversion permanence for `Dynamics.IsAnosovDiffeo`. -/
theorem IsAnosovDiffeo.symm {f : M ≃ₜ M} (h : IsAnosovDiffeo I f) : IsAnosovDiffeo I f.symm := by
  rcases h with ⟨C, lam, hC⟩; exact ⟨C, lam, hC.symm⟩

/-- `f.symm` is an Anosov diffeomorphism if and only if `f` is. -/
theorem isAnosovDiffeo_symm_iff {f : M ≃ₜ M} : IsAnosovDiffeo I f.symm ↔ IsAnosovDiffeo I f :=
  ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

end AnosovSymm

section CompactLipschitz

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private lemma exists_norm_mfderiv_le_of_contMDiff {f : M → M} (hf : ContMDiff I I 1 f) :
    ∃ L : ℝ≥0, 1 ≤ L ∧ ∀ (x : M) (v : TangentSpace I x), ‖mfderiv I I f x v‖ ≤ (L : ℝ) * ‖v‖ := by
  let K : Set (TotalSpace E (TangentSpace I)) := {z | z.proj ∈ (Set.univ : Set M) ∧ ‖z.snd‖ ≤ 1}
  have hK : IsCompact K := isCompact_univ.norm_le_bundle 1
  have hcont : Continuous (fun z : TotalSpace E (TangentSpace I) ↦ ‖(tangentMap I I f z).snd‖) :=
    (TauCeti.continuous_norm_bundle E (fun x : M ↦ TangentSpace I x)).comp
      (hf.continuous_tangentMap le_rfl)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  let L : ℝ≥0 := max 1 B.toNNReal
  refine ⟨L, le_max_left _ _, fun x v ↦ ?_⟩
  have hL_ge_B : B ≤ (L : ℝ) :=
    (Real.le_coe_toNNReal B).trans (by exact_mod_cast le_max_right (1 : ℝ≥0) B.toNNReal)
  by_cases hv : v = 0
  · subst hv; simp
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : TangentSpace I x := (‖v‖⁻¹) • v
    have hu_norm : ‖u‖ ≤ 1 := by simp [u, norm_smul, inv_mul_cancel₀ hv_pos.ne']
    have hbu := hB ⟨x, u⟩ ⟨Set.mem_univ x, hu_norm⟩
    rw [Real.norm_of_nonneg (norm_nonneg _)] at hbu
    change ‖mfderiv I I f x u‖ ≤ B at hbu
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos),
      inv_mul_le_iff₀ hv_pos] at hbu
    calc ‖mfderiv I I f x v‖ ≤ ‖v‖ * B := hbu
      _ = B * ‖v‖ := mul_comm _ _
      _ ≤ (L : ℝ) * ‖v‖ := mul_le_mul_of_nonneg_right hL_ge_B hv_pos.le

/-- Every `C¹` self-map of a compact Riemannian manifold is globally Lipschitz with respect to the
Riemannian distance. -/
theorem exists_lipschitzWith_of_contMDiff [IsRiemannianManifold I M]
    {f : M → M} (hf : ContMDiff I I 1 f) : ∃ L : ℝ≥0, LipschitzWith L f := by
  obtain ⟨L, hL1, hL⟩ := exists_norm_mfderiv_le_of_contMDiff (I := I) hf
  refine ⟨L, fun x y ↦ ?_⟩
  have hL0 : (L : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (by positivity)
  rw [IsRiemannianManifold.out (I := I) (f x) (f y), IsRiemannianManifold.out (I := I) x y]
  have hdiv : riemannianEDist I (f x) (f y) / L ≤ riemannianEDist I x y := by
    refine TauCeti.Manifold.le_riemannianEDist_of_forall_le_pathELength fun γ hγ0 hγ1 hγ ↦ ?_
    have hcomp : CMDiff[Icc (0 : ℝ) 1] 1 (f ∘ γ) := hf.comp_contMDiffOn hγ
    have hlen : riemannianEDist I (f x) (f y) ≤ pathELength I (f ∘ γ) 0 1 :=
      riemannianEDist_le_pathELength hcomp (by simp [hγ0]) (by simp [hγ1]) zero_le_one
    have hpath : pathELength I (f ∘ γ) 0 1 ≤ (L : ℝ≥0∞) * pathELength I γ 0 1 := by
      rw [pathELength_eq_lintegral_mfderivWithin_Icc, pathELength_eq_lintegral_mfderivWithin_Icc,
        ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      refine setLIntegral_mono' measurableSet_Icc fun t ht ↦ ?_
      have hmf : mfderivWithin 𝓘(ℝ) I (f ∘ γ) (Icc (0 : ℝ) 1) t =
          (mfderiv I I f (γ t)).comp (mfderivWithin 𝓘(ℝ) I γ (Icc (0 : ℝ) 1) t) := by
        rw [← mfderivWithin_univ]
        exact mfderivWithin_comp_of_eq (I := 𝓘(ℝ)) (I' := I) (I'' := I)
          ((hf (γ t)).mdifferentiableAt one_ne_zero).mdifferentiableWithinAt
          (hγ.mdifferentiableOn one_ne_zero t ht) (Set.mapsTo_univ γ (Icc (0 : ℝ) 1))
          (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (uniqueDiffOn_Icc zero_lt_one t ht)) rfl
      rw [hmf, ContinuousLinearMap.comp_apply, ← ofReal_norm, ← ofReal_norm,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul L.coe_nonneg]
      exact ENNReal.ofReal_le_ofReal (hL (γ t) _)
    exact ENNReal.div_le_of_le_mul' (hlen.trans hpath)
  calc riemannianEDist I (f x) (f y) = (L : ℝ≥0∞) * (riemannianEDist I (f x) (f y) / L) :=
        (ENNReal.mul_div_cancel hL0 ENNReal.coe_ne_top).symm
    _ ≤ L * riemannianEDist I x y := by gcongr

/-- Every Anosov diffeomorphism on a compact Riemannian manifold is globally Lipschitz. -/
theorem IsAnosovDiffeo.exists_lipschitzWith [IsRiemannianManifold I M]
    {f : M ≃ₜ M} (hf : IsAnosovDiffeo I f) : ∃ L : ℝ≥0, LipschitzWith L f := by
  rcases hf with ⟨_, _, h⟩; exact exists_lipschitzWith_of_contMDiff h.contMDiff

/-- The inverse of an Anosov diffeomorphism on a compact Riemannian manifold is globally
Lipschitz. -/
theorem IsAnosovDiffeo.exists_lipschitzWith_symm [IsRiemannianManifold I M]
    {f : M ≃ₜ M} (hf : IsAnosovDiffeo I f) : ∃ L : ℝ≥0, LipschitzWith L f.symm :=
  hf.symm.exists_lipschitzWith

end CompactLipschitz

section Witnesses

section ReflCounterexample

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [Nonempty M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- On any nonempty Riemannian manifold modelled on a nontrivial normed space, `Homeomorph.refl M`
cannot satisfy `Dynamics.IsAnosovDiffeoWith` for any constants `(C, lam)`. -/
theorem not_isAnosovDiffeoWith_refl (C lam : ℝ) :
    ¬ IsAnosovDiffeoWith I (Homeomorph.refl M) C lam := by
  rintro ⟨_, hlam0, hlam1, -, -, P, -, -, -, hfwd, hbwd⟩
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let v : TangentSpace I x := v₀
  have hv : v ≠ 0 := hv₀
  have hid : ∀ n : ℕ, ((Homeomorph.refl M)^[n] : M → M) = id := fun n ↦
    funext fun y ↦ by simp
  have hids : ∀ n : ℕ, ((Homeomorph.refl M).symm^[n] : M → M) = id := fun n ↦
    funext fun y ↦ by simp
  have h1 : ∀ n : ℕ, ‖P x v‖ ≤ C * lam ^ n * ‖P x v‖ := fun n ↦ by
    have hmf := hfwd x n v
    rw [hid n, mfderiv_id, ContinuousLinearMap.id_apply] at hmf
    exact hmf
  have h2 : ∀ n : ℕ, ‖v - P x v‖ ≤ C * lam ^ n * ‖v - P x v‖ := fun n ↦ by
    have hmf := hbwd x n v
    rw [hids n, mfderiv_id, ContinuousLinearMap.id_apply] at hmf
    exact hmf
  have htend : Tendsto (fun n : ℕ ↦ C * lam ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0.le hlam1).const_mul C
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds one_pos)).exists
  have hP0 : P x v = 0 := by
    by_contra hne
    have hp : 0 < ‖P x v‖ := norm_pos_iff.mpr hne
    have hmul : C * lam ^ n * ‖P x v‖ < 1 * ‖P x v‖ := mul_lt_mul_of_pos_right hn hp
    linarith [h1 n]
  have hQ0 : v - P x v = 0 := by
    by_contra hne
    have hp : 0 < ‖v - P x v‖ := norm_pos_iff.mpr hne
    have hmul : C * lam ^ n * ‖v - P x v‖ < 1 * ‖v - P x v‖ := mul_lt_mul_of_pos_right hn hp
    linarith [h2 n]
  exact hv (by rw [← sub_add_cancel v (P x v), hQ0, hP0, add_zero])

/-- On any nonempty Riemannian manifold modelled on a nontrivial normed space, `Homeomorph.refl M`
is not an Anosov diffeomorphism. -/
theorem not_isAnosovDiffeo_refl : ¬ IsAnosovDiffeo I (Homeomorph.refl M) := by
  rintro ⟨C, lam, h⟩; exact not_isAnosovDiffeoWith_refl I C lam h

end ReflCounterexample

section ArnoldCat

open Matrix UnitAddTorus
open scoped FlatTorus

private def catMat : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 2 else 1) else 1

private def catInvMat : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else -1) else (if j = 0 then -1 else 2)

private lemma catMat_mul_catInvMat : catMat * catInvMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [catMat, catInvMat, Matrix.mul_apply]

private lemma catInvMat_mul_catMat : catInvMat * catMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [catMat, catInvMat, Matrix.mul_apply]

private lemma intMat_map_mul (A B : Matrix (Fin 2) (Fin 2) ℤ) :
    (A * B).map ((↑) : ℤ → ℝ) = A.map ((↑) : ℤ → ℝ) * B.map ((↑) : ℤ → ℝ) := by
  ext i j; simp [Matrix.mul_apply, Int.cast_mul]

private def catGL : GL (Fin 2) ℤ :=
  ⟨catMat, catInvMat, catMat_mul_catInvMat, catInvMat_mul_catMat⟩

private noncomputable def arnoldCatMap : UnitAddTorus (Fin 2) ≃ₜ UnitAddTorus (Fin 2) where
  toFun z := catGL • z
  invFun z := catGL⁻¹ • z
  left_inv z := by dsimp; rw [← mul_smul, inv_mul_cancel, one_smul]
  right_inv z := by dsimp; rw [← mul_smul, mul_inv_cancel, one_smul]
  continuous_toFun :=
    (AddCircle.instContMDiffConstSMulGeneralLinearGroup (p := 1) (n := 1)).contMDiff_const_smul
      catGL |>.continuous
  continuous_invFun :=
    (AddCircle.instContMDiffConstSMulGeneralLinearGroup (p := 1) (n := 1)).contMDiff_const_smul
      catGL⁻¹ |>.continuous

private lemma arnoldCatMap_iterate (n : ℕ) (z : UnitAddTorus (Fin 2)) :
    arnoldCatMap^[n] z = (catGL ^ n) • z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    change catGL • ((catGL ^ n) • z) = _
    rw [← mul_smul, pow_succ']

private lemma arnoldCatMap_symm_iterate (n : ℕ) (z : UnitAddTorus (Fin 2)) :
    arnoldCatMap.symm^[n] z = (catGL⁻¹ ^ n) • z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    change catGL⁻¹ • ((catGL⁻¹ ^ n) • z) = _
    rw [← mul_smul, pow_succ']

private lemma mfderiv_chartAt_addCircle {x₀ x : AddCircle (1 : ℝ)}
    (hx : x ∈ (chartAt ℝ x₀).source) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ) (chartAt ℝ x₀) x = ContinuousLinearMap.id ℝ ℝ :=
  AddCircle.mfderiv_of_coe_apply
    (fun _ hy ↦ AddCircle.coe_apply_of_mem_atlas (chart_mem_atlas ℝ x₀) hy) hx

private lemma trivializationAt_torus_apply
    (x₀ x : UnitAddTorus (Fin 2))
    (hx : x ∈ (chartAt (ModelPi fun _ : Fin 2 ↦ ℝ) x₀).source)
    (v : TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) x) :
    (trivializationAt (Fin 2 → ℝ)
      (fun z : UnitAddTorus (Fin 2) ↦
        TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) z) x₀).continuousLinearMapAt
      ℝ x v = (v : Fin 2 → ℝ) := by
  let I₂ := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)
  rw [TangentBundle.continuousLinearMapAt_trivializationAt (I := I₂) (x₀ := x₀) (x := x) hx]
  have hmf_eq : mfderiv I₂ 𝓘(ℝ, Fin 2 → ℝ) (extChartAt I₂ x₀) x =
      ContinuousLinearMap.id ℝ (Fin 2 → ℝ) := by
    ext v'
    funext i
    have hmd : MDifferentiableAt I₂ 𝓘(ℝ, Fin 2 → ℝ) (extChartAt I₂ x₀) x :=
      ((contMDiffOn_extChartAt (I := I₂) (x := x₀)).mdifferentiableOn one_ne_zero x
        hx).mdifferentiableAt ((chartAt (ModelPi fun _ : Fin 2 ↦ ℝ) x₀).open_source.mem_nhds hx)
    have hproj := (ContinuousLinearMap.proj (R := ℝ) i).hasMFDerivAt.comp x hmd.hasMFDerivAt
    have hcomp_i : ((mfderiv I₂ 𝓘(ℝ, Fin 2 → ℝ) (extChartAt I₂ x₀) x) v') i =
        mfderiv I₂ 𝓘(ℝ) (fun z : UnitAddTorus (Fin 2) ↦ extChartAt 𝓘(ℝ) (x₀ i) (z i)) x v' :=
      (congrArg (· v') hproj.mfderiv).symm
    rw [hcomp_i]
    have hxi : x i ∈ (chartAt ℝ (x₀ i)).source := hx i (Set.mem_univ i)
    have hmd_i : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (chartAt ℝ (x₀ i)) (x i) :=
      ((contMDiffOn_extChartAt (I := 𝓘(ℝ)) (x := x₀ i)).mdifferentiableOn one_ne_zero (x i)
        hxi).mdifferentiableAt ((chartAt ℝ (x₀ i)).open_source.mem_nhds hxi)
    have h1 : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (chartAt ℝ (x₀ i)) (x i)
        (ContinuousLinearMap.id ℝ ℝ) := by
      rw [← mfderiv_chartAt_addCircle hxi]
      exact hmd_i.hasMFDerivAt
    have h2 : HasMFDerivAt I₂ 𝓘(ℝ) (fun z : UnitAddTorus (Fin 2) ↦ z i) x
        (ContinuousLinearMap.proj (R := ℝ) i) :=
      TauCeti.hasMFDerivAt_apply (M := fun _ : Fin 2 ↦ AddCircle (1 : ℝ))
        (I := fun _ : Fin 2 ↦ 𝓘(ℝ)) i x
    have hhas : HasMFDerivAt I₂ 𝓘(ℝ)
        (fun z : UnitAddTorus (Fin 2) ↦ extChartAt 𝓘(ℝ) (x₀ i) (z i)) x
        (ContinuousLinearMap.proj (R := ℝ) i) :=
      (h1.comp x h2).congr_mfderiv (ContinuousLinearMap.id_comp _)
    rw [hhas.mfderiv]
    rfl
  rw [hmf_eq]
  rfl

private noncomputable def catPhi : ℝ := (1 + Real.sqrt 5) / 2

private noncomputable def catLam : ℝ := (3 - Real.sqrt 5) / 2

private lemma catLam_pos : 0 < catLam := by
  have hlt : Real.sqrt 5 < 3 := by
    nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  dsimp [catLam]; linarith

private lemma catLam_lt_one : catLam < 1 := by
  have hgt : 2 < Real.sqrt 5 := by
    nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  dsimp [catLam]; linarith

private lemma catPhi_sq : catPhi ^ 2 = catPhi + 1 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  dsimp [catPhi]; nlinarith [hsq]

private lemma catPhi_cube : catPhi ^ 3 = 2 * catPhi + 1 := by
  nlinarith [catPhi_sq]

private lemma catLam_eq : catLam = 2 - catPhi := by
  dsimp [catLam, catPhi]; ring

private noncomputable def catDenom : ℝ := 1 + catPhi ^ 2

private lemma catDenom_pos : 0 < catDenom := by
  dsimp [catDenom]; positivity

private noncomputable def catProj : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v i ↦ ((v 0 - catPhi * v 1) / catDenom) * (if i = 0 then 1 else -catPhi)
      map_add' := fun v w ↦ by ext i; dsimp; ring
      map_smul' := fun c v ↦ by ext i; dsimp; ring }

private lemma catProj_apply (v : Fin 2 → ℝ) (i : Fin 2) :
    catProj v i = ((v 0 - catPhi * v 1) / catDenom) * (if i = 0 then 1 else -catPhi) := rfl

private lemma catProj_comp_self : catProj.comp catProj = catProj := by
  ext v i
  fin_cases i <;> simp only [ContinuousLinearMap.comp_apply, catProj_apply, ↓reduceIte,
    Fin.isValue, one_ne_zero]
  · field_simp [catDenom_pos.ne']; dsimp [catDenom]; ring
  · field_simp [catDenom_pos.ne']; dsimp [catDenom]; ring

private noncomputable def catMatR : Matrix (Fin 2) (Fin 2) ℝ := catMat.map ((↑) : ℤ → ℝ)

private noncomputable def catInvMatR : Matrix (Fin 2) (Fin 2) ℝ := catInvMat.map ((↑) : ℤ → ℝ)

private noncomputable def catLin : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  (Matrix.toLin' catMatR).toContinuousLinearMap

private noncomputable def catInvLin : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  (Matrix.toLin' catInvMatR).toContinuousLinearMap

private lemma catLin_apply_catProj (v : Fin 2 → ℝ) :
    catLin (catProj v) = catLam • catProj v := by
  ext i
  change (catMatR *ᵥ catProj v) i = (catLam • catProj v) i
  rw [Pi.smul_apply, smul_eq_mul, catProj_apply]
  fin_cases i <;> simp only [catMatR, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.map_apply, Matrix.of_apply, catMat, catProj_apply, Fin.isValue, ↓reduceIte,
    one_ne_zero]
  · rw [catLam_eq]; push_cast; ring
  · rw [catLam_eq]; push_cast; field_simp [catDenom_pos.ne']; ring_nf
    rw [catPhi_cube, catPhi_sq]; ring

private lemma catProj_apply_catLin (v : Fin 2 → ℝ) :
    catProj (catLin v) = catLam • catProj v := by
  ext i
  change catProj (catMatR *ᵥ v) i = (catLam • catProj v) i
  rw [Pi.smul_apply, smul_eq_mul, catProj_apply]
  fin_cases i <;> simp only [catProj_apply, catMatR, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.map_apply, Matrix.of_apply, catMat, Fin.isValue, ↓reduceIte, one_ne_zero]
  · rw [catLam_eq]; push_cast; field_simp [catDenom_pos.ne']; ring_nf; rw [catPhi_sq]; ring
  · rw [catLam_eq]; push_cast; field_simp [catDenom_pos.ne']; ring_nf
    rw [catPhi_cube, catPhi_sq]; ring

private lemma catInvLin_apply_sub_catProj (v : Fin 2 → ℝ) :
    catInvLin (v - catProj v) = catLam • (v - catProj v) := by
  ext i
  change (catInvMatR *ᵥ (v - catProj v)) i = (catLam • (v - catProj v)) i
  rw [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  fin_cases i <;> simp only [catInvMatR, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.map_apply, Matrix.of_apply, catInvMat, Pi.sub_apply, catProj_apply, Fin.isValue,
    ↓reduceIte, one_ne_zero]
  · rw [catLam_eq]; push_cast; field_simp [catDenom_pos.ne']; dsimp [catDenom]
    ring_nf; rw [catPhi_cube, catPhi_sq]; ring
  · rw [catLam_eq]; push_cast; field_simp [catDenom_pos.ne']; dsimp [catDenom]
    ring_nf

private lemma catMatR_pow_mulVec_catProj (n : ℕ) (v : Fin 2 → ℝ) :
    (catMatR ^ n) *ᵥ (catProj v) = (catLam ^ n) • (catProj v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul]
    change catLam ^ n • catLin (catProj v) = _
    rw [catLin_apply_catProj, smul_smul, ← pow_succ]

private lemma catInvMatR_pow_mulVec_sub_catProj (n : ℕ) (v : Fin 2 → ℝ) :
    (catInvMatR ^ n) *ᵥ (v - catProj v) = (catLam ^ n) • (v - catProj v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul]
    change catLam ^ n • catInvLin (v - catProj v) = _
    rw [catInvLin_apply_sub_catProj, smul_smul, ← pow_succ]

private lemma catGL_pow_map (n : ℕ) :
    ((catGL ^ n : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ℝ) = catMatR ^ n := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [catMatR]
  | succ n ih =>
    rw [pow_succ, Units.val_mul, intMat_map_mul, ih]
    change catMatR ^ n * catMatR = catMatR ^ (n + 1)
    rw [← pow_succ]

private lemma catGL_inv_pow_map (n : ℕ) :
    ((catGL⁻¹ ^ n : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ℝ) =
      catInvMatR ^ n := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [catInvMatR]
  | succ n ih =>
    rw [pow_succ, Units.val_mul, intMat_map_mul, ih]
    change catInvMatR ^ n * catInvMatR = catInvMatR ^ (n + 1)
    rw [← pow_succ]

private noncomputable def catProjBundle (x : UnitAddTorus (Fin 2)) :
    TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) x →L[ℝ]
      TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) x :=
  catProj

private abbrev catTsVec (y : UnitAddTorus (Fin 2)) (w : Fin 2 → ℝ) :
    TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) y := w

private lemma continuous_catProjBundle :
    Continuous (fun x : UnitAddTorus (Fin 2) ↦
      TotalSpace.mk' ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) x (catProjBundle x)) := by
  let I₂ := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [continuousAt_hom_bundle]
  refine ⟨continuousAt_id, ?_⟩
  refine (continuousAt_const (y := catProj)).congr ?_
  filter_upwards [(chartAt (ModelPi fun _ : Fin 2 ↦ ℝ) x₀).open_source.mem_nhds
    (mem_chart_source (ModelPi fun _ : Fin 2 ↦ ℝ) x₀)] with x hx
  have hbase : x ∈ (trivializationAt (Fin 2 → ℝ) (TangentSpace I₂) x₀).baseSet := hx
  ext v i
  rw [ContinuousLinearMap.inCoordinates_eq hbase hbase]
  let J := (trivializationAt (Fin 2 → ℝ) (TangentSpace I₂) x₀).continuousLinearEquivAt ℝ x hbase
  have hJ_apply : ∀ w : TangentSpace I₂ x, J w = (w : Fin 2 → ℝ) := fun w ↦
    (congrFun (Trivialization.coe_continuousLinearEquivAt_eq
      (trivializationAt (Fin 2 → ℝ) (TangentSpace I₂) x₀) hbase) w).trans
      (trivializationAt_torus_apply x₀ x hx w)
  have hJ_symm : ∀ w : Fin 2 → ℝ, J.symm w = catTsVec x w := fun w ↦ by
    apply J.injective; rw [J.apply_symm_apply, hJ_apply]
  change catProj v i = (J (catProjBundle x (J.symm v))) i
  rw [hJ_symm, show catProjBundle x (catTsVec x v) = catTsVec x (catProj v) from rfl, hJ_apply]

private lemma norm_flatTorus_smul {x y : UnitAddTorus (Fin 2)} {a : ℝ} (ha : 0 ≤ a)
    (w : Fin 2 → ℝ) :
    ‖catTsVec y (a • w)‖ = a * ‖catTsVec x w‖ := by
  have hsq : ‖catTsVec y (a • w)‖ ^ 2 = (a * ‖catTsVec x w‖) ^ 2 := by
    rw [UnitAddTorus.norm_sq_flatTorus, mul_pow, UnitAddTorus.norm_sq_flatTorus, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [catTsVec, Pi.smul_apply, smul_eq_mul, mul_pow]
  have hpos1 : 0 ≤ ‖catTsVec y (a • w)‖ := norm_nonneg _
  have hpos2 : 0 ≤ a * ‖catTsVec x w‖ := mul_nonneg ha (norm_nonneg _)
  nlinarith

private lemma arnoldCatMap_norm_iterate_proj (x : UnitAddTorus (Fin 2)) (n : ℕ)
    (v : TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) x) :
    ‖mfderiv (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
        (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) (arnoldCatMap^[n]) x (catProjBundle x v)‖ ≤
      1 * catLam ^ n * ‖catProjBundle x v‖ := by
  let I₂ := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)
  let v₀ : Fin 2 → ℝ := v
  have hfn : (arnoldCatMap^[n] : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)) =
      fun y ↦ (catGL ^ n) • y := funext (arnoldCatMap_iterate n)
  have hmf : mfderiv I₂ I₂ (arnoldCatMap^[n]) x (catProjBundle x v) =
      catTsVec (arnoldCatMap^[n] x) (catLam ^ n • catProj v₀) := by
    have h1 := AddCircle.mfderiv_generalLinearGroup_smul_apply 1 (catGL ^ n) x (catProj v₀)
    rw [hfn]
    exact h1.trans (by rw [catGL_pow_map n, catMatR_pow_mulVec_catProj n v₀])
  rw [hmf, norm_flatTorus_smul (x := x) (pow_nonneg catLam_pos.le n) (catProj v₀), one_mul]
  exact le_rfl

private lemma arnoldCatMap_norm_symm_iterate_sub (x : UnitAddTorus (Fin 2)) (n : ℕ)
    (v : TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) x) :
    ‖mfderiv (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
        (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) (arnoldCatMap.symm^[n]) x
        (v - catProjBundle x v)‖ ≤
      1 * catLam ^ n * ‖v - catProjBundle x v‖ := by
  let I₂ := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)
  let v₀ : Fin 2 → ℝ := v
  have hfn : (arnoldCatMap.symm^[n] : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)) =
      fun y ↦ (catGL⁻¹ ^ n) • y := funext (arnoldCatMap_symm_iterate n)
  have hmf : mfderiv I₂ I₂ (arnoldCatMap.symm^[n]) x (v - catProjBundle x v) =
      catTsVec (arnoldCatMap.symm^[n] x) (catLam ^ n • (v₀ - catProj v₀)) := by
    have h1 := AddCircle.mfderiv_generalLinearGroup_smul_apply 1 (catGL⁻¹ ^ n) x
      (v₀ - catProj v₀)
    rw [hfn]
    exact h1.trans (by rw [catGL_inv_pow_map n, catInvMatR_pow_mulVec_sub_catProj n v₀])
  rw [hmf, norm_flatTorus_smul (x := x) (pow_nonneg catLam_pos.le n) (v₀ - catProj v₀), one_mul]
  exact le_rfl

private theorem isAnosovDiffeo_arnoldCatMap :
    IsAnosovDiffeo (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) arnoldCatMap := by
  let I₂ := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)
  refine ⟨1, catLam, le_rfl, catLam_pos, catLam_lt_one,
    (AddCircle.instContMDiffConstSMulGeneralLinearGroup (p := 1) (n := 1)).contMDiff_const_smul
      catGL,
    (AddCircle.instContMDiffConstSMulGeneralLinearGroup (p := 1) (n := 1)).contMDiff_const_smul
      catGL⁻¹,
    catProjBundle, fun _ ↦ catProj_comp_self, fun x ↦ ?_, continuous_catProjBundle,
    arnoldCatMap_norm_iterate_proj, arnoldCatMap_norm_symm_iterate_sub⟩
  ext v
  let v' : Fin 2 → ℝ := v
  change mfderiv I₂ I₂ (fun y ↦ catGL • y) x (catProj v') =
    catProj (mfderiv I₂ I₂ (fun y ↦ catGL • y) x v')
  rw [AddCircle.mfderiv_generalLinearGroup_smul_apply 1 catGL x (catProj v'),
    AddCircle.mfderiv_generalLinearGroup_smul_apply 1 catGL x v']
  change catLin (catProj v') = catProj (catLin v')
  rw [catLin_apply_catProj, catProj_apply_catLin]

/-- `[Nontrivial]` positive witness: there exists a nontrivial compact C¹ Riemannian manifold
with nontrivial tangent space carrying a non-identity Anosov diffeomorphism (Arnold's cat map on
`UnitAddTorus (Fin 2)`). -/
theorem exists_nontrivial_isAnosovDiffeo :
    ∃ (E : Type) (instNormE : NormedAddCommGroup E) (instSpaceE : NormedSpace ℝ E)
      (H : Type) (instTopH : TopologicalSpace H) (I : ModelWithCorners ℝ E H)
      (M : Type) (instTopM : TopologicalSpace M) (instChartM : ChartedSpace H M)
      (instManM : IsManifold I 1 M)
      (instR : RiemannianBundle (fun x : M ↦ TangentSpace I x))
      (f : M ≃ₜ M),
      CompactSpace M ∧ Nonempty M ∧ Nontrivial M ∧ Nontrivial E ∧
        f ≠ Homeomorph.refl M ∧
        @IsAnosovDiffeo E instNormE instSpaceE H instTopH I M instTopM instChartM instManM
          instR f := by
  have hnt : Nontrivial (UnitAddTorus (Fin 2)) := by
    refine ⟨⟨0, fun _ ↦ ((1 / 2 : ℝ) : AddCircle (1 : ℝ)), fun h ↦ ?_⟩⟩
    have h0 : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := (congrFun h 0).symm
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp ((QuotientAddGroup.eq_zero_iff _).mp h0)
    rw [zsmul_eq_mul, mul_one] at hk
    have hk2 : (2 : ℝ) * (k : ℝ) = 1 := by linarith
    have hk2' : (2 * k : ℤ) = 1 := by exact_mod_cast hk2
    omega
  refine ⟨Fin 2 → ℝ, inferInstance, inferInstance, ModelPi fun _ : Fin 2 ↦ ℝ, inferInstance,
    ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ), UnitAddTorus (Fin 2), inferInstance,
    inferInstance, inferInstance, UnitAddTorus.flatRiemannianBundle 2, arnoldCatMap,
    inferInstance, inferInstance, hnt, inferInstance, ?_, isAnosovDiffeo_arnoldCatMap⟩
  intro hEq
  exact not_isAnosovDiffeo_refl (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
    (hEq ▸ isAnosovDiffeo_arnoldCatMap)

end ArnoldCat

end Witnesses

end Dynamics
