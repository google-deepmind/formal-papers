/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Normed.Operator.Holder
import TauCeti.Topology.MetricSpace.Holder

/-!
# Local `C^{m,α}` Regularity and Hölder Helpers on Open Sets

This module defines `TauCeti.PDE.LocallyContDiffHolderOn` (functions that are `C^m` on an open
set `Ω` with `m`-th Fréchet derivative `α`-Hölder on every compact subset of `Ω`) together with
its closure properties (locality, order descent, linear composition, addition, subtraction,
finite sums, bilinear evaluation, multiplication, Cartesian products, composition with smooth
maps, and equivalence with first-derivative / coordinate-derivative regularity) and two auxiliary
Hölder preservation lemmas for difference quotients and parameter-dependent interval integrals.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Set Topology
open scoped ContDiff NNReal

namespace TauCeti.PDE

/-! ### Part 1: Local `C^{m,α}` regularity and closure properties -/

section LocallyContDiffHolder

/-- A function `f : E → F` is locally `C^{m,α}` on `Ω` if it is `C^m` on `Ω` and its `m`-th
iterated Fréchet derivative is `α`-Hölder on every compact subset of `Ω`. -/
@[expose]
def LocallyContDiffHolderOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : ℕ) (α : ℝ≥0) (f : E → F) (Ω : Set E) : Prop :=
  ContDiffOn ℝ m f Ω ∧
    ∀ S ⊆ Ω, IsCompact S → ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ m f) S

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem LocallyContDiffHolderOn.mono {m : ℕ} {α : ℝ≥0} {f : E → F} {Ω U : Set E}
    (hf : LocallyContDiffHolderOn m α f Ω) (hU : U ⊆ Ω) :
    LocallyContDiffHolderOn m α f U :=
  ⟨hf.1.mono hU, fun S hS hSc ↦ hf.2 S (hS.trans hU) hSc⟩

theorem LocallyContDiffHolderOn.of_locally [ProperSpace E] {m : ℕ} {α : ℝ≥0}
    {f : E → F} {Ω : Set E}
    (hloc : ∀ x ∈ Ω, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧
      LocallyContDiffHolderOn m α f U) :
    LocallyContDiffHolderOn m α f Ω := by
  refine ⟨fun x hx ↦ ?_, fun S hS hSc ↦ ?_⟩
  · obtain ⟨U, hUo, hxU, -, hfU⟩ := hloc x hx
    exact (hfU.1.contDiffAt (hUo.mem_nhds hxU)).contDiffWithinAt
  · have hball : ∀ x ∈ S, ∃ r > 0, ∃ L : ℝ≥0,
        HolderOnWith L α (iteratedFDeriv ℝ m f) (ball x r) := fun x hx ↦ by
      obtain ⟨U, hUo, hxU, -, hfU⟩ := hloc x (hS hx)
      obtain ⟨r, hr, hcl⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hUo.mem_nhds hxU)
      obtain ⟨L, hL⟩ := hfU.2 (closedBall x r) hcl (isCompact_closedBall x r)
      exact ⟨r, hr, L, hL.mono ball_subset_closedBall⟩
    obtain ⟨δ, hδ, L, -, hL, -⟩ := hSc.exists_holderOnWith_thickening_and_norm_le hball
    exact ⟨L, hL.mono (self_subset_thickening hδ S)⟩

theorem LocallyContDiffHolderOn.of_contDiffOn_succ [ProperSpace E] {m : ℕ} {α : ℝ≥0}
    (hα1 : α ≤ 1) {f : E → F} {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ (m + 1) f Ω) :
    LocallyContDiffHolderOn m α f Ω := by
  refine ⟨hf.of_le (by exact_mod_cast Nat.le_succ m), fun S hS hSc ↦ ?_⟩
  have hball : ∀ x ∈ S, ∃ r > 0, ∃ L : ℝ≥0,
      HolderOnWith L α (iteratedFDeriv ℝ m f) (ball x r) := fun x hx ↦ by
    obtain ⟨r, hr, hcl⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds (hS hx))
    have hcomp : IsCompact (closedBall x r) := isCompact_closedBall x r
    have hc0 : ContinuousOn (iteratedFDeriv ℝ m f) (closedBall x r) :=
      ((hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast Nat.le_succ m)
        hΩ.uniqueDiffOn).congr fun z hz ↦
          (iteratedFDerivWithin_of_isOpen m hΩ hz).symm).mono hcl
    have hc1 : ContinuousOn (iteratedFDeriv ℝ (m + 1) f) (closedBall x r) :=
      ((hf.continuousOn_iteratedFDerivWithin le_rfl hΩ.uniqueDiffOn).congr fun z hz ↦
        (iteratedFDerivWithin_of_isOpen (m + 1) hΩ hz).symm).mono hcl
    obtain ⟨M0, hM0⟩ := (hcomp.image_of_continuousOn hc0.norm).bddAbove
    obtain ⟨M1, hM1⟩ := (hcomp.image_of_continuousOn hc1.norm).bddAbove
    let N0 : ℝ≥0 := (max 0 M0).toNNReal
    let N1 : ℝ≥0 := (max 0 M1).toNNReal
    have hbd0 : ∀ y ∈ closedBall x r, ‖iteratedFDeriv ℝ m f y‖ ≤ (N0 : ℝ) := by
      intro y hy
      rw [Real.coe_toNNReal _ (le_max_left _ _)]
      exact (hM0 ⟨y, hy, rfl⟩).trans (le_max_right _ _)
    have hdiff : ∀ y ∈ closedBall x r, DifferentiableAt ℝ (iteratedFDeriv ℝ m f) y :=
      fun y hy ↦ (hf.contDiffAt (hΩ.mem_nhds (hcl hy))).differentiableAt_iteratedFDeriv
        (by exact_mod_cast Nat.lt_succ_self m)
    have hlip : LipschitzOnWith N1 (iteratedFDeriv ℝ m f) (closedBall x r) := by
      refine (convex_closedBall x r).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
        (fun y hy ↦ (hdiff y hy).hasFDerivAt.hasFDerivWithinAt) fun y hy ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm, norm_fderiv_iteratedFDeriv,
        Real.coe_toNNReal _ (le_max_left _ _)]
      exact (hM1 ⟨y, hy, rfl⟩).trans (le_max_right _ _)
    exact ⟨r, hr, N1 + 2 * N0,
      (hlip.holderOnWith_of_norm_le hbd0 hα1).mono ball_subset_closedBall⟩
  obtain ⟨δ, hδ, L, -, hL, -⟩ := hSc.exists_holderOnWith_thickening_and_norm_le hball
  exact ⟨L, hL.mono (self_subset_thickening hδ S)⟩

theorem LocallyContDiffHolderOn.of_succ [ProperSpace E] {m : ℕ} {α : ℝ≥0} (hα1 : α ≤ 1)
    {f : E → F} {Ω : Set E} (hΩ : IsOpen Ω) (hf : LocallyContDiffHolderOn (m + 1) α f Ω) :
    LocallyContDiffHolderOn m α f Ω :=
  of_contDiffOn_succ hα1 hΩ hf.1

theorem LocallyContDiffHolderOn.of_le [ProperSpace E] {k m : ℕ} {α : ℝ≥0} (hα1 : α ≤ 1)
    (hkm : k ≤ m) {f : E → F} {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : LocallyContDiffHolderOn m α f Ω) :
    LocallyContDiffHolderOn k α f Ω := by
  rcases hkm.eq_or_lt with rfl | hlt
  · exact hf
  · have hle : k + 1 ≤ m := hlt
    exact of_contDiffOn_succ hα1 hΩ (hf.1.of_le (by exact_mod_cast hle))

theorem LocallyContDiffHolderOn.of_contDiffOn_infty [ProperSpace E] (m : ℕ) {α : ℝ≥0}
    (hα1 : α ≤ 1) {f : E → F} {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) :
    LocallyContDiffHolderOn m α f Ω :=
  of_contDiffOn_succ hα1 hΩ (hf.of_le (by simp))

theorem LocallyContDiffHolderOn.clm_comp {m : ℕ} {α : ℝ≥0} {f : E → F} {Ω : Set E}
    (hΩ : IsOpen Ω) (L : F →L[ℝ] G) (hf : LocallyContDiffHolderOn m α f Ω) :
    LocallyContDiffHolderOn m α (fun x ↦ L (f x)) Ω := by
  refine ⟨L.contDiff.comp_contDiffOn hf.1, fun S hS hSc ↦ ?_⟩
  obtain ⟨K, hK⟩ := hf.2 S hS hSc
  refine ⟨‖L‖₊ * K, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  have hx' : iteratedFDeriv ℝ m (L ∘ f) x =
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ m f x) :=
    L.iteratedFDeriv_comp_left (hf.1.contDiffAt (hΩ.mem_nhds (hS hx))) le_rfl
  have hy' : iteratedFDeriv ℝ m (L ∘ f) y =
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ m f y) :=
    L.iteratedFDeriv_comp_left (hf.1.contDiffAt (hΩ.mem_nhds (hS hy))) le_rfl
  have hsub : L.compContinuousMultilinearMap (iteratedFDeriv ℝ m f x) -
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ m f y) =
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ m f x - iteratedFDeriv ℝ m f y) := by
    ext v
    change L (iteratedFDeriv ℝ m f x v) - L (iteratedFDeriv ℝ m f y v) =
      L ((iteratedFDeriv ℝ m f x - iteratedFDeriv ℝ m f y) v)
    rw [sub_apply, map_sub]
  change dist (iteratedFDeriv ℝ m (L ∘ f) x) (iteratedFDeriv ℝ m (L ∘ f) y) ≤ _
  rw [hx', hy', dist_eq_norm, hsub]
  calc ‖L.compContinuousMultilinearMap (iteratedFDeriv ℝ m f x - iteratedFDeriv ℝ m f y)‖
      ≤ ‖L‖ * ‖iteratedFDeriv ℝ m f x - iteratedFDeriv ℝ m f y‖ :=
        L.norm_compContinuousMultilinearMap_le _
    _ = ‖L‖ * dist (iteratedFDeriv ℝ m f x) (iteratedFDeriv ℝ m f y) := by rw [dist_eq_norm]
    _ ≤ ‖L‖ * ((K : ℝ) * dist x y ^ (α : ℝ)) :=
        mul_le_mul_of_nonneg_left (hK.dist_le hx hy) (norm_nonneg L)
    _ = ((‖L‖₊ * K : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by push_cast; ring

theorem LocallyContDiffHolderOn.add {m : ℕ} {α : ℝ≥0} {f g : E → F} {Ω : Set E}
    (hΩ : IsOpen Ω) (hf : LocallyContDiffHolderOn m α f Ω)
    (hg : LocallyContDiffHolderOn m α g Ω) :
    LocallyContDiffHolderOn m α (fun x ↦ f x + g x) Ω := by
  refine ⟨hf.1.add hg.1, fun S hS hSc ↦ ?_⟩
  obtain ⟨Kf, hKf⟩ := hf.2 S hS hSc
  obtain ⟨Kg, hKg⟩ := hg.2 S hS hSc
  refine ⟨Kf + Kg, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  have hx' : iteratedFDeriv ℝ m (fun z ↦ f z + g z) x =
      iteratedFDeriv ℝ m f x + iteratedFDeriv ℝ m g x :=
    iteratedFDeriv_add_apply (hf.1.contDiffAt (hΩ.mem_nhds (hS hx)))
      (hg.1.contDiffAt (hΩ.mem_nhds (hS hx)))
  have hy' : iteratedFDeriv ℝ m (fun z ↦ f z + g z) y =
      iteratedFDeriv ℝ m f y + iteratedFDeriv ℝ m g y :=
    iteratedFDeriv_add_apply (hf.1.contDiffAt (hΩ.mem_nhds (hS hy)))
      (hg.1.contDiffAt (hΩ.mem_nhds (hS hy)))
  rw [hx', hy']
  exact (hKf.add hKg).dist_le hx hy

theorem LocallyContDiffHolderOn.sub {m : ℕ} {α : ℝ≥0} {f g : E → F} {Ω : Set E}
    (hΩ : IsOpen Ω) (hf : LocallyContDiffHolderOn m α f Ω)
    (hg : LocallyContDiffHolderOn m α g Ω) :
    LocallyContDiffHolderOn m α (fun x ↦ f x - g x) Ω := by
  refine ⟨hf.1.sub hg.1, fun S hS hSc ↦ ?_⟩
  obtain ⟨Kf, hKf⟩ := hf.2 S hS hSc
  obtain ⟨Kg, hKg⟩ := hg.2 S hS hSc
  refine ⟨Kf + Kg, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  have hx' : iteratedFDeriv ℝ m (fun z ↦ f z - g z) x =
      iteratedFDeriv ℝ m f x - iteratedFDeriv ℝ m g x :=
    iteratedFDeriv_sub_apply (hf.1.contDiffAt (hΩ.mem_nhds (hS hx)))
      (hg.1.contDiffAt (hΩ.mem_nhds (hS hx)))
  have hy' : iteratedFDeriv ℝ m (fun z ↦ f z - g z) y =
      iteratedFDeriv ℝ m f y - iteratedFDeriv ℝ m g y :=
    iteratedFDeriv_sub_apply (hf.1.contDiffAt (hΩ.mem_nhds (hS hy)))
      (hg.1.contDiffAt (hΩ.mem_nhds (hS hy)))
  rw [hx', hy']
  exact (hKf.sub hKg).dist_le hx hy

theorem LocallyContDiffHolderOn.const {m : ℕ} {α : ℝ≥0} (c : F) (Ω : Set E) :
    LocallyContDiffHolderOn m α (fun _ ↦ c) Ω := by
  refine ⟨contDiffOn_const, fun S _ _ ↦ ⟨0, HolderOnWith.of_dist_le fun x _ y _ ↦ ?_⟩⟩
  cases m with
  | zero => simp [iteratedFDeriv_zero_eq_comp]
  | succ k => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]

theorem LocallyContDiffHolderOn.sum {ι : Type*} {s : Finset ι} {m : ℕ} {α : ℝ≥0}
    {f : ι → E → F} {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : ∀ i ∈ s, LocallyContDiffHolderOn m α (f i) Ω) :
    LocallyContDiffHolderOn m α (fun x ↦ ∑ i ∈ s, f i x) Ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using LocallyContDiffHolderOn.const (0 : F) Ω
  | insert a t ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
      funext x
      exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add hΩ
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem locallyContDiffHolderOn_zero_iff {α : ℝ≥0} {f : E → F} {Ω : Set E} :
    LocallyContDiffHolderOn 0 α f Ω ↔
      ContinuousOn f Ω ∧
        ∀ S ⊆ Ω, IsCompact S → ∃ K : ℝ≥0, HolderOnWith K α f S := by
  have hiso := (continuousMultilinearCurryFin0 ℝ E F).isometry
  have hiso' := (continuousMultilinearCurryFin0 ℝ E F).symm.isometry
  have heq : iteratedFDeriv ℝ 0 f = (continuousMultilinearCurryFin0 ℝ E F).symm ∘ f :=
    funext fun x ↦ by
      ext m
      simp [iteratedFDeriv_zero_apply]
  constructor
  · rintro ⟨hc, hh⟩
    refine ⟨contDiffOn_zero.1 hc, fun S hS hSc ↦ ?_⟩
    obtain ⟨K, hK⟩ := hh S hS hSc
    refine ⟨K, ?_⟩
    have hcomp := hiso.comp_holderOnWith hK
    have hfun : (continuousMultilinearCurryFin0 ℝ E F ∘ iteratedFDeriv ℝ 0 f) = f := by
      funext x
      rw [Function.comp_apply, heq, Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
    rwa [hfun] at hcomp
  · rintro ⟨hc, hh⟩
    refine ⟨contDiffOn_zero.2 hc, fun S hS hSc ↦ ?_⟩
    obtain ⟨K, hK⟩ := hh S hS hSc
    exact ⟨K, by rw [heq]; exact hiso'.comp_holderOnWith hK⟩

theorem locallyContDiffHolderOn_succ_iff_fderiv {m : ℕ} {α : ℝ≥0} {f : E → F} {Ω : Set E}
    (hΩ : IsOpen Ω) :
    LocallyContDiffHolderOn (m + 1) α f Ω ↔
      DifferentiableOn ℝ f Ω ∧ LocallyContDiffHolderOn m α (fderiv ℝ f) Ω := by
  have hiso := (continuousMultilinearCurryRightEquiv' ℝ m E F).isometry
  have hiso' := (continuousMultilinearCurryRightEquiv' ℝ m E F).symm.isometry
  have heq : iteratedFDeriv ℝ (m + 1) f =
      (continuousMultilinearCurryRightEquiv' ℝ m E F).symm ∘
        iteratedFDeriv ℝ m (fderiv ℝ f) :=
    funext fun x ↦ iteratedFDeriv_succ_eq_comp_right
  have hcast : ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 := by norm_cast
  constructor
  · rintro ⟨hc, hh⟩
    rw [hcast, contDiffOn_succ_iff_fderiv_of_isOpen hΩ] at hc
    refine ⟨hc.1, hc.2.2, fun S hS hSc ↦ ?_⟩
    obtain ⟨K, hK⟩ := hh S hS hSc
    refine ⟨K, ?_⟩
    have hcomp := hiso.comp_holderOnWith hK
    have hfun : (continuousMultilinearCurryRightEquiv' ℝ m E F ∘
        iteratedFDeriv ℝ (m + 1) f) = iteratedFDeriv ℝ m (fderiv ℝ f) := by
      funext x
      rw [Function.comp_apply, heq, Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
    rwa [hfun] at hcomp
  · rintro ⟨hdiff, hc, hh⟩
    refine ⟨?_, fun S hS hSc ↦ ?_⟩
    · rw [hcast, contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
      exact ⟨hdiff, by simp, hc⟩
    · obtain ⟨K, hK⟩ := hh S hS hSc
      exact ⟨K, by rw [heq]; exact hiso'.comp_holderOnWith hK⟩

theorem locallyContDiffHolderOn_succ_iff_coord {d m : ℕ} {α : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin d) → F} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) :
    LocallyContDiffHolderOn (m + 1) α f Ω ↔
      DifferentiableOn ℝ f Ω ∧
        ∀ k : Fin d, LocallyContDiffHolderOn m α
          (fun x ↦ fderiv ℝ f x (EuclideanSpace.single k (1 : ℝ))) Ω := by
  rw [locallyContDiffHolderOn_succ_iff_fderiv hΩ]
  refine and_congr_right fun _ ↦ ⟨fun h k ↦ ?_, fun h ↦ ?_⟩
  · exact h.clm_comp hΩ (ContinuousLinearMap.apply ℝ F (EuclideanSpace.single k (1 : ℝ)))
  · have hdecomp : fderiv ℝ f = fun x ↦ ∑ k : Fin d,
        ContinuousLinearMap.smulRightL ℝ ℝ ℝ (EuclideanSpace ℝ (Fin d)) F
          (EuclideanSpace.proj k) (fderiv ℝ f x (EuclideanSpace.single k (1 : ℝ))) := by
      funext x
      ext v
      have hv : v = ∑ k : Fin d, v k • EuclideanSpace.single k (1 : ℝ) := by
        simpa [EuclideanSpace.basisFun_apply] using
          ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v).symm
      rw [FunLike.coe_sum, Finset.sum_apply]
      conv_lhs => rw [hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul]
      rfl
    rw [hdecomp]
    exact LocallyContDiffHolderOn.sum hΩ fun k _ ↦
      (h k).clm_comp hΩ (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (EuclideanSpace ℝ (Fin d)) F
        (EuclideanSpace.proj k))

theorem LocallyContDiffHolderOn.congr_of_isOpen {m : ℕ} {α : ℝ≥0} {f g : E → F}
    {Ω : Set E} (hΩ : IsOpen Ω) (hf : LocallyContDiffHolderOn m α f Ω)
    (heq : EqOn f g Ω) :
    LocallyContDiffHolderOn m α g Ω := by
  refine ⟨hf.1.congr fun x hx ↦ (heq hx).symm, fun S hS hSc ↦ ?_⟩
  obtain ⟨K, hK⟩ := hf.2 S hS hSc
  have hcongr : EqOn (iteratedFDeriv ℝ m f) (iteratedFDeriv ℝ m g) S := fun x hx ↦
    (Filter.EventuallyEq.iteratedFDeriv ℝ
      (Filter.eventuallyEq_iff_exists_mem.2 ⟨Ω, hΩ.mem_nhds (hS hx), heq⟩) m).eq_of_nhds
  exact ⟨K, HolderOnWith.of_dist_le fun x hx y hy ↦ by
    rw [← hcongr hx, ← hcongr hy]
    exact hK.dist_le hx hy⟩

theorem LocallyContDiffHolderOn.clm_apply {d m : ℕ} {α : ℝ≥0} (hα1 : α ≤ 1)
    {A : EuclideanSpace ℝ (Fin d) → F →L[ℝ] G} {v : EuclideanSpace ℝ (Fin d) → F}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    (hA : LocallyContDiffHolderOn m α A Ω) (hv : LocallyContDiffHolderOn m α v Ω) :
    LocallyContDiffHolderOn m α (fun x ↦ A x (v x)) Ω := by
  induction m generalizing A v with
  | zero =>
    rw [locallyContDiffHolderOn_zero_iff] at hA hv ⊢
    refine ⟨hA.1.clm_apply hv.1, fun S hS hSc ↦ ?_⟩
    obtain ⟨KA, hKA⟩ := hA.2 S hS hSc
    obtain ⟨Kv, hKv⟩ := hv.2 S hS hSc
    obtain ⟨MA, hMA⟩ := (hSc.image_of_continuousOn (hA.1.mono hS).norm).bddAbove
    obtain ⟨Mv, hMv⟩ := (hSc.image_of_continuousOn (hv.1.mono hS).norm).bddAbove
    let NA : ℝ≥0 := (max 0 MA).toNNReal
    let Nv : ℝ≥0 := (max 0 Mv).toNNReal
    have hbdA : ∀ x ∈ S, ‖A x‖ ≤ NA := fun x hx ↦ by
      rw [Real.coe_toNNReal _ (le_max_left _ _)]
      exact (hMA ⟨x, hx, rfl⟩).trans (le_max_right _ _)
    have hbdv : ∀ x ∈ S, ‖v x‖ ≤ Nv := fun x hx ↦ by
      rw [Real.coe_toNNReal _ (le_max_left _ _)]
      exact (hMv ⟨x, hx, rfl⟩).trans (le_max_right _ _)
    exact ⟨_, (ContinuousLinearMap.id ℝ (F →L[ℝ] G)).holderOnWith_comp₂
      hKA hKv hbdA hbdv⟩
  | succ m ih =>
    have hA_diff : DifferentiableOn ℝ A Ω :=
      hA.1.differentiableOn (by exact_mod_cast Nat.succ_ne_zero m)
    have hv_diff : DifferentiableOn ℝ v Ω :=
      hv.1.differentiableOn (by exact_mod_cast Nat.succ_ne_zero m)
    rw [locallyContDiffHolderOn_succ_iff_coord hΩ]
    refine ⟨hA_diff.clm_apply hv_diff, fun k ↦ ?_⟩
    have hA_d : LocallyContDiffHolderOn m α
        (fun x ↦ fderiv ℝ A x (EuclideanSpace.single k (1 : ℝ))) Ω :=
      ((locallyContDiffHolderOn_succ_iff_coord hΩ).1 hA).2 k
    have hv_d : LocallyContDiffHolderOn m α
        (fun x ↦ fderiv ℝ v x (EuclideanSpace.single k (1 : ℝ))) Ω :=
      ((locallyContDiffHolderOn_succ_iff_coord hΩ).1 hv).2 k
    have hsum : LocallyContDiffHolderOn m α
        (fun x ↦ fderiv ℝ A x (EuclideanSpace.single k (1 : ℝ)) (v x) +
          A x (fderiv ℝ v x (EuclideanSpace.single k (1 : ℝ)))) Ω :=
      (ih hA_d (hv.of_succ hα1 hΩ)).add hΩ (ih (hA.of_succ hα1 hΩ) hv_d)
    refine hsum.congr_of_isOpen hΩ fun x hx ↦ ?_
    have hdA : HasFDerivAt A (fderiv ℝ A x) x :=
      (hA_diff.differentiableAt (hΩ.mem_nhds hx)).hasFDerivAt
    have hdv : HasFDerivAt v (fderiv ℝ v x) x :=
      (hv_diff.differentiableAt (hΩ.mem_nhds hx)).hasFDerivAt
    have hfd := congrArg (fun L ↦ L (EuclideanSpace.single k (1 : ℝ)))
      (hdA.clm_apply hdv).fderiv
    simpa [add_comm] using hfd.symm

theorem LocallyContDiffHolderOn.mul {d m : ℕ} {α : ℝ≥0} (hα1 : α ≤ 1)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω)
    (hf : LocallyContDiffHolderOn m α f Ω) (hg : LocallyContDiffHolderOn m α g Ω) :
    LocallyContDiffHolderOn m α (fun x ↦ f x * g x) Ω :=
  (hf.clm_comp hΩ (ContinuousLinearMap.lsmul ℝ ℝ)).clm_apply hα1 hΩ hg

theorem LocallyContDiffHolderOn.prodMk {m : ℕ} {α : ℝ≥0}
    {f : E → F} {g : E → G} {Ω : Set E} (hΩ : IsOpen Ω)
    (hf : LocallyContDiffHolderOn m α f Ω) (hg : LocallyContDiffHolderOn m α g Ω) :
    LocallyContDiffHolderOn m α (fun x ↦ (f x, g x)) Ω := by
  have heq : (fun x ↦ (f x, g x)) =
      fun x ↦ ContinuousLinearMap.inl ℝ F G (f x) + ContinuousLinearMap.inr ℝ F G (g x) := by
    funext x
    ext <;> simp
  rw [heq]
  exact (hf.clm_comp hΩ (ContinuousLinearMap.inl ℝ F G)).add hΩ
    (hg.clm_comp hΩ (ContinuousLinearMap.inr ℝ F G))

end LocallyContDiffHolder

section LocallyContDiffHolderComp

theorem LocallyContDiffHolderOn.comp_contDiffOn_infty.{u} {d m : ℕ} {α : ℝ≥0}
    (hα1 : α ≤ 1) {F G : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Φ : F → G} {v : EuclideanSpace ℝ (Fin d) → F}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {U : Set F}
    (hΩ : IsOpen Ω) (hU : IsOpen U) (hΦ : ContDiffOn ℝ ∞ Φ U)
    (hmaps : MapsTo v Ω U) (hv : LocallyContDiffHolderOn m α v Ω) :
    LocallyContDiffHolderOn m α (fun x ↦ Φ (v x)) Ω := by
  induction m generalizing G Φ with
  | zero =>
    rw [locallyContDiffHolderOn_zero_iff] at hv ⊢
    refine ⟨hΦ.continuousOn.comp hv.1 hmaps, fun S hS hSc ↦ ?_⟩
    have hball : ∀ x ∈ S, ∃ r > 0, ∃ L : ℝ≥0,
        HolderOnWith L α (fun y ↦ Φ (v y)) (ball x r) := fun x hx ↦ by
      obtain ⟨ρ, hρ, hclρ⟩ :=
        Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds (hmaps (hS hx)))
      have hpre_nhds : v ⁻¹' ball (v x) ρ ∈ 𝓝 x :=
        (hv.1.continuousAt (hΩ.mem_nhds (hS hx))).preimage_mem_nhds (ball_mem_nhds _ hρ)
      obtain ⟨r, hr, hclr⟩ := Metric.nhds_basis_closedBall.mem_iff.1
        (Filter.inter_mem (hΩ.mem_nhds (hS hx)) hpre_nhds)
      have hcompρ : IsCompact (closedBall (v x) ρ) := isCompact_closedBall (v x) ρ
      have hdΦ : ContinuousOn (fderiv ℝ Φ) (closedBall (v x) ρ) :=
        ((hΦ.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuousOn_fderiv_of_isOpen hU
          le_rfl).mono hclρ
      obtain ⟨M, hM⟩ := (hcompρ.image_of_continuousOn hdΦ.norm).bddAbove
      let LΦ : ℝ≥0 := (max 0 M).toNNReal
      have hlipΦ : LipschitzOnWith LΦ Φ (closedBall (v x) ρ) := by
        refine (convex_closedBall (v x) ρ).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
          (fun z hz ↦ ((hΦ.contDiffAt (hU.mem_nhds (hclρ hz))).differentiableAt
            (by simp)).hasFDerivAt.hasFDerivWithinAt) fun z hz ↦ ?_
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_left _ _)]
        exact (hM ⟨z, hz, rfl⟩).trans (le_max_right _ _)
      obtain ⟨Kv, hKv⟩ := hv.2 (closedBall x r) (fun y hy ↦ (hclr hy).1)
        (isCompact_closedBall x r)
      have hmap_ball : MapsTo v (ball x r) (closedBall (v x) ρ) := fun y hy ↦
        ball_subset_closedBall ((hclr (ball_subset_closedBall hy)).2)
      refine ⟨r, hr, LΦ * Kv, HolderOnWith.of_dist_le fun a ha b hb ↦ ?_⟩
      calc dist (Φ (v a)) (Φ (v b))
          ≤ (LΦ : ℝ) * dist (v a) (v b) :=
            hlipΦ.dist_le_mul _ (hmap_ball ha) _ (hmap_ball hb)
        _ ≤ (LΦ : ℝ) * ((Kv : ℝ) * dist a b ^ (α : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (hKv.dist_le (ball_subset_closedBall ha) (ball_subset_closedBall hb))
              LΦ.coe_nonneg
        _ = ((LΦ * Kv : ℝ≥0) : ℝ) * dist a b ^ (α : ℝ) := by push_cast; ring
    obtain ⟨δ, hδ, L, -, hL, -⟩ := hSc.exists_holderOnWith_thickening_and_norm_le hball
    exact ⟨L, hL.mono (self_subset_thickening hδ S)⟩
  | succ m ih =>
    have hv_diff : DifferentiableOn ℝ v Ω :=
      hv.1.differentiableOn (by exact_mod_cast Nat.succ_ne_zero m)
    have hΦ_diff : DifferentiableOn ℝ Φ U := hΦ.differentiableOn (by simp)
    have hdΦ_inf : ContDiffOn ℝ ∞ (fderiv ℝ Φ) U :=
      hΦ.fderiv_of_isOpen hU (m := ∞) (by simp)
    have hcomp_dΦ : LocallyContDiffHolderOn m α (fun x ↦ fderiv ℝ Φ (v x)) Ω :=
      ih hdΦ_inf (hv.of_succ hα1 hΩ)
    rw [locallyContDiffHolderOn_succ_iff_coord hΩ]
    refine ⟨hΦ_diff.comp hv_diff hmaps, fun k ↦ ?_⟩
    have hvk : LocallyContDiffHolderOn m α
        (fun x ↦ fderiv ℝ v x (EuclideanSpace.single k (1 : ℝ))) Ω :=
      ((locallyContDiffHolderOn_succ_iff_coord hΩ).1 hv).2 k
    have hprod := hcomp_dΦ.clm_apply hα1 hΩ hvk
    refine hprod.congr_of_isOpen hΩ fun x hx ↦ ?_
    have hd1 : HasFDerivAt Φ (fderiv ℝ Φ (v x)) (v x) :=
      (hΦ_diff.differentiableAt (hU.mem_nhds (hmaps hx))).hasFDerivAt
    have hd2 : HasFDerivAt v (fderiv ℝ v x) x :=
      (hv_diff.differentiableAt (hΩ.mem_nhds hx)).hasFDerivAt
    have hfd := congrArg (fun L ↦ L (EuclideanSpace.single k (1 : ℝ)))
      (hd1.comp x hd2).fderiv
    simpa [Function.comp_def] using hfd.symm

end LocallyContDiffHolderComp

/-! ### Part 2: Hölder preservation helpers for second derivatives and difference quotients -/

section HolderHelpers

/-- Isometric conversion between `HolderOnWith` of `iteratedFDeriv ℝ 2 u` and
`fderiv ℝ (fderiv ℝ u)`. -/
theorem holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K α : ℝ≥0} {u : E → F} {s : Set E} :
    HolderOnWith K α (fderiv ℝ (fderiv ℝ u)) s ↔
      HolderOnWith K α (iteratedFDeriv ℝ 2 u) s := by
  let e₁ := (continuousMultilinearCurryFin1 ℝ E (E →L[ℝ] F)).symm
  let e₂ := (continuousMultilinearCurryRightEquiv' ℝ 1 E F).symm
  let e : (E →L[ℝ] E →L[ℝ] F) ≃ₗᵢ[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) F :=
    e₁.trans e₂
  have heq : iteratedFDeriv ℝ 2 u = e ∘ fderiv ℝ (fderiv ℝ u) := by
    funext x
    ext m
    simp [e, e₁, e₂, iteratedFDeriv_two_apply, Fin.init_def]
  constructor
  · intro h
    rw [heq]
    exact e.isometry.comp_holderOnWith h
  · intro h
    have h' := e.symm.isometry.comp_holderOnWith h
    have hfun : e.symm ∘ iteratedFDeriv ℝ 2 u = fderiv ℝ (fderiv ℝ u) := by
      funext x
      rw [Function.comp_apply, heq, Function.comp_apply, LinearIsometryEquiv.symm_apply_apply]
    rwa [hfun] at h'

/-- On a ball where `f` is `C¹` and `∂_k f` is `(L, α)`-Hölder, every finite difference
quotient `x ↦ h⁻¹ * (f (x + h • e_k) - f x)` with `0 < |h| < r` is `(L, α)`-Hölder on the
smaller ball. -/
theorem holderOnWith_diffQuot_of_holderOnWith_fderiv {d : ℕ} {α L : ℝ≥0}
    {x₀ : EuclideanSpace ℝ (Fin d)} {r h : ℝ} (hh0 : h ≠ 0) (hh : |h| < r)
    (k : Fin d) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiffOn ℝ 1 f (ball x₀ (3 * r)))
    (hL : HolderOnWith L α (fun y ↦ fderiv ℝ f y (EuclideanSpace.single k (1 : ℝ)))
      (ball x₀ (3 * r))) :
    HolderOnWith L α
      (fun x ↦ h⁻¹ * (f (x + h • EuclideanSpace.single k (1 : ℝ)) - f x))
      (ball x₀ (2 * r)) := by
  let ek : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k (1 : ℝ)
  have hek_norm : ‖ek‖ = 1 :=
    (EuclideanSpace.orthonormal_single (ι := Fin d) (𝕜 := ℝ)).1 k
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  let η : ℝ → ℝ := fun s ↦ f (x + (s * h) • ek) - f (y + (s * h) • ek)
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ ball x₀ (2 * r),
      z + (s * h) • ek ∈ ball x₀ (3 * r) := by
    intro s hs z hz
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have hsh : |s * h| ≤ |h| := by
      rw [abs_mul, abs_of_nonneg hs.1]
      exact mul_le_of_le_one_left (abs_nonneg h) hs.2
    calc ‖z + (s * h) • ek - x₀‖ = ‖(z - x₀) + (s * h) • ek‖ := by abel_nf
      _ ≤ ‖z - x₀‖ + ‖(s * h) • ek‖ := norm_add_le _ _
      _ = ‖z - x₀‖ + |s * h| := by rw [norm_smul, Real.norm_eq_abs, hek_norm, mul_one]
      _ < 3 * r := by linarith
  have hderiv : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt η
        (h * (fderiv ℝ f (x + (s * h) • ek) ek - fderiv ℝ f (y + (s * h) • ek) ek))
        (Icc (0 : ℝ) 1) s := fun s hs ↦ by
    have hline : ∀ z ∈ ball x₀ (2 * r),
        HasDerivAt (fun t : ℝ ↦ z + (t * h) • ek) (h • ek) s := fun z _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ t * h) h s := by
        simpa using (hasDerivAt_id s).mul_const h
      simpa using (h1.smul_const ek).const_add z
    have hfx : HasDerivAt (fun t : ℝ ↦ f (x + (t * h) • ek))
        (fderiv ℝ f (x + (s * h) • ek) (h • ek)) s :=
      ((hf.contDiffAt (isOpen_ball.mem_nhds (hmem s hs x hx))).differentiableAt
        one_ne_zero).hasFDerivAt.comp_hasDerivAt s (hline x hx)
    have hfy : HasDerivAt (fun t : ℝ ↦ f (y + (t * h) • ek))
        (fderiv ℝ f (y + (s * h) • ek) (h • ek)) s :=
      ((hf.contDiffAt (isOpen_ball.mem_nhds (hmem s hs y hy))).differentiableAt
        one_ne_zero).hasFDerivAt.comp_hasDerivAt s (hline y hy)
    have hsub : HasDerivAt η
        (fderiv ℝ f (x + (s * h) • ek) (h • ek) -
          fderiv ℝ f (y + (s * h) • ek) (h • ek)) s := hfx.fun_sub hfy
    have hval : fderiv ℝ f (x + (s * h) • ek) (h • ek) -
        fderiv ℝ f (y + (s * h) • ek) (h • ek) =
        h * (fderiv ℝ f (x + (s * h) • ek) ek - fderiv ℝ f (y + (s * h) • ek) ek) := by
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_sub]
    rw [hval] at hsub
    exact hsub.hasDerivWithinAt
  have hbd : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖h * (fderiv ℝ f (x + (s * h) • ek) ek - fderiv ℝ f (y + (s * h) • ek) ek)‖ ≤
        |h| * ((L : ℝ) * dist x y ^ (α : ℝ)) := fun s hs ↦ by
    rw [norm_mul, Real.norm_eq_abs, ← dist_eq_norm]
    have hdist : dist (x + (s * h) • ek) (y + (s * h) • ek) = dist x y := by
      simp [dist_eq_norm]
    have hhol := hL.dist_le (hmem s hs x hx) (hmem s hs y hy)
    rw [hdist] at hhol
    exact mul_le_mul_of_nonneg_left hhol (abs_nonneg h)
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  have hη : η 1 - η 0 = (f (x + h • ek) - f x) - (f (y + h • ek) - f y) := by
    simp only [η, one_mul, zero_mul, zero_smul, add_zero]
    ring
  rw [dist_eq_norm, ← mul_sub, norm_mul, norm_inv, Real.norm_eq_abs, ← hη]
  calc |h|⁻¹ * ‖η 1 - η 0‖
      ≤ |h|⁻¹ * (|h| * ((L : ℝ) * dist x y ^ (α : ℝ)) * ‖(1 : ℝ) - 0‖) :=
        mul_le_mul_of_nonneg_left hmvt (inv_nonneg.2 (abs_nonneg h))
    _ = (L : ℝ) * dist x y ^ (α : ℝ) := by
        rw [sub_zero, norm_one, mul_one, inv_mul_cancel_left₀ (abs_ne_zero.2 hh0)]

/-- If `F : X → ℝ → ℝ` is continuous in `t ∈ [0, 1]` for each `x ∈ s` and uniformly
`(L, α)`-Hölder in `x ∈ s`, then `x ↦ ∫ t in (0 : ℝ)..1, F x t` is `(L, α)`-Hölder
on `s`. -/
theorem holderOnWith_intervalIntegral_zero_one {X : Type*} [PseudoMetricSpace X]
    {L α : ℝ≥0} {s : Set X} {F : X → ℝ → ℝ}
    (hcont : ∀ x ∈ s, ContinuousOn (F x) (Icc (0 : ℝ) 1))
    (hhol : ∀ t ∈ Icc (0 : ℝ) 1, HolderOnWith L α (fun x ↦ F x t) s) :
    HolderOnWith L α (fun x ↦ ∫ t in (0 : ℝ)..1, F x t) s := by
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  have hintx : IntervalIntegrable (F x) volume 0 1 :=
    (hcont x hx).intervalIntegrable_of_Icc zero_le_one
  have hinty : IntervalIntegrable (F y) volume 0 1 :=
    (hcont y hy).intervalIntegrable_of_Icc zero_le_one
  rw [dist_eq_norm, ← intervalIntegral.integral_sub hintx hinty]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun t ↦ F x t - F y t) (C := (L : ℝ) * dist x y ^ (α : ℝ)) fun t ht ↦ by
    rw [uIoc_of_le zero_le_one] at ht
    rw [← dist_eq_norm]
    exact (hhol t ⟨ht.1.le, ht.2⟩).dist_le hx hy
  simpa using hle

end HolderHelpers

end TauCeti.PDE
