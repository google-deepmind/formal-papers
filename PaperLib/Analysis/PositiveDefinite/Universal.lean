/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PositiveDefinite.AnalyticClosure
public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import PaperLib.Analysis.PositiveDefinite.KernelOperations
public import TauCeti.Analysis.PositiveDefinite.Kernel.Universal

import PaperLib.Topology.ContinuousMap.StoneWeierstrass.ZeroLocus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.Bochner.Gaussian.Basic

/-!
# Universal Kernels: Permanence Properties, Sum Dominance, Restriction, and Gaussian Kernels

Structural theory and concrete criteria for universal kernels (`TauCeti.IsUniversalKernel`),
building on `TauCeti.Analysis.PositiveDefinite.Kernel.Universal` and
`PaperLib.Analysis.PositiveDefinite`:

1. **Units scaling, homeomorphism transport, and singletons**: multiplying a kernel by a unit
   preserves and reflects universality (`TauCeti.isUniversalKernel_const_mul_iff_of_isUnit`),
   homeomorphisms transport universality (`TauCeti.isUniversalKernel_comp_homeomorph_iff`), and
   every nonvanishing kernel on a singleton space is universal
   (`TauCeti.IsUniversalKernel.of_unique`).
2. **Products and finite products**: on compact Hausdorff spaces over `RCLike 𝕜`, tensor-product
   kernels preserve universality (`TauCeti.IsUniversalKernel.prod`), extending by induction to
   finite indexed products `∀ i : Fin m, X i` and arbitrary `[Fintype ι]` products `∀ i : ι, X i`
   (`TauCeti.IsUniversalKernel.finPi`, `TauCeti.IsUniversalKernel.pi`).
3. **Positive-semidefinite additive dominance and closed-set restriction**: on compact spaces over
   `RCLike 𝕜`, adding a jointly continuous positive-semidefinite kernel preserves universality of a
   jointly continuous kernel (`TauCeti.IsUniversalKernel.add_posSemidef`,
   `TauCeti.IsUniversalKernel.posSemidef_add`), and restricting a jointly continuous
   positive-semidefinite universal kernel to any closed subset preserves universality
   (`TauCeti.IsUniversalKernel.restrict_isClosed`).
4. **Gaussian / RBF kernels**: on every real inner-product space `E`, `exp (-c ‖x - y‖²)` (positive
   semidefinite by `TauCeti.posSemidef_exp_neg_mul_sq_norm`) is universal on every compact subset
   `K : Set E` for `0 < c` (`TauCeti.isUniversalKernel_exp_neg_mul_sq_dist`,
   `TauCeti.isUniversalKernel_exp_neg_mul_sq_dist_of_isCompact`), proved via Aronszajn membership
   and Stone–Weierstrass.
5. **Sharpness witnesses**: failure of universality for constant kernels
   (`TauCeti.not_isUniversalKernel_const`), degenerate scale `c = 0`
   (`TauCeti.not_isUniversalKernel_exp_zero_finTwo`), non-PSD perturbation `K + (-K)`
   (`TauCeti.not_isUniversalKernel_add_neg_self`), and non-PSD closed-subset restriction
   (`TauCeti.not_isUniversalKernel_restrict_non_posSemidef`).

## Main declarations

* `TauCeti.isUniversalKernel_const_mul_iff_of_isUnit`, `TauCeti.isUniversalKernel_const_mul_iff`,
  `TauCeti.IsUniversalKernel.const_mul`, `TauCeti.isUniversalKernel_comp_homeomorph_iff`,
  `TauCeti.IsUniversalKernel.of_unique`
* `TauCeti.IsUniversalKernel.prod`, `TauCeti.IsUniversalKernel.finPi`,
  `TauCeti.IsUniversalKernel.pi`
* `TauCeti.IsUniversalKernel.add_posSemidef`, `TauCeti.IsUniversalKernel.posSemidef_add`,
  `TauCeti.IsUniversalKernel.restrict_isClosed`
* `TauCeti.isUniversalKernel_exp_neg_mul_sq_dist`,
  `TauCeti.isUniversalKernel_exp_neg_mul_sq_dist_of_isCompact`
* `TauCeti.not_isUniversalKernel_const`, `TauCeti.not_isUniversalKernel_exp_zero_finTwo`,
  `TauCeti.not_isUniversalKernel_add_neg_self`,
  `TauCeti.not_isUniversalKernel_restrict_non_posSemidef`

## References

* Aryan Deshwal, Syrine Belakaria, Janardhan Rao Doppa, *Bayesian Optimization over Hybrid
  Spaces*, arXiv:2106.04682 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open ContinuousMap InnerProductSpace Real
open scoped ComplexConjugate ComplexOrder RealInnerProductSpace Topology ZeroAtInfty

namespace TauCeti

/-! ### 1. Scaling, Homeomorphism Transport, and Singleton Kernels -/

section ScalingAndTransport

variable {𝕜 X : Type*} [Semiring 𝕜] [TopologicalSpace 𝕜] [IsTopologicalSemiring 𝕜]
  [TopologicalSpace X]

private lemma span_const_mul_eq_of_isUnit (k : X → X → 𝕜) {c : 𝕜} (hc : IsUnit c) :
    Submodule.span 𝕜 {f : C(X, 𝕜) | ∃ x, ⇑f = fun y ↦ c * k x y} =
      Submodule.span 𝕜 {f : C(X, 𝕜) | ∃ x, ⇑f = k x} := by
  obtain ⟨u, rfl⟩ := hc
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro f ⟨x, hfx⟩
    have hcont : Continuous (k x) := by
      have hcf : Continuous (fun y ↦ (u : 𝕜) * k x y) := hfx ▸ f.continuous
      have hmul : Continuous (fun y ↦ ((u⁻¹ : 𝕜ˣ) : 𝕜) * ((u : 𝕜) * k x y)) :=
        continuous_const.mul hcf
      simpa [← mul_assoc] using hmul
    have hfeq : f = (u : 𝕜) • (⟨k x, hcont⟩ : C(X, 𝕜)) := by
      ext y
      exact congrFun hfx y
    rw [hfeq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  · rintro f ⟨x, hfx⟩
    have hcf : Continuous (fun y ↦ (u : 𝕜) * k x y) := by
      have hk : Continuous (k x) := hfx ▸ f.continuous
      exact continuous_const.mul hk
    have hfeq : f = ((u⁻¹ : 𝕜ˣ) : 𝕜) • (⟨fun y ↦ (u : 𝕜) * k x y, hcf⟩ : C(X, 𝕜)) := by
      ext y
      have h1 : f y = k x y := congrFun hfx y
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, coe_mk, h1]
      rw [← mul_assoc, u.inv_mul, one_mul]
    rw [hfeq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

/-- Left-multiplying a kernel by a unit scalar preserves and reflects universality. -/
theorem isUniversalKernel_const_mul_iff_of_isUnit (k : X → X → 𝕜) {c : 𝕜} (hc : IsUnit c) :
    IsUniversalKernel (fun x y ↦ c * k x y) ↔ IsUniversalKernel k := by
  simp only [isUniversalKernel_def, span_const_mul_eq_of_isUnit k hc]

/-- On a singleton space `[Unique X]`, a kernel whose diagonal entry is a unit is universal. -/
theorem IsUniversalKernel.of_unique [Unique X] (k : X → X → 𝕜)
    (hk : IsUnit (k default default)) : IsUniversalKernel k := by
  let _ : DiscreteTopology X := Subsingleton.discreteTopology
  obtain ⟨u, hu⟩ := hk
  refine isUniversalKernel_of_isUnit ⟨⟨Matrix.of k, Matrix.of (fun _ _ ↦ (u⁻¹ : 𝕜ˣ)), ?_, ?_⟩, rfl⟩
  · ext i j
    rw [Unique.eq_default i, Unique.eq_default j]
    simp [Matrix.mul_apply, hu]
  · ext i j
    rw [Unique.eq_default i, Unique.eq_default j]
    simp [Matrix.mul_apply, hu]

end ScalingAndTransport

section DivisionRingScaling

variable {𝕜 X : Type*} [DivisionRing 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜]
  [TopologicalSpace X]

/-- Over a topological division ring, left-multiplying a kernel by a nonzero scalar preserves and
reflects universality. -/
theorem isUniversalKernel_const_mul_iff (k : X → X → 𝕜) {c : 𝕜} (hc : c ≠ 0) :
    IsUniversalKernel (fun x y ↦ c * k x y) ↔ IsUniversalKernel k :=
  isUniversalKernel_const_mul_iff_of_isUnit k hc.isUnit

/-- Over a topological division ring, left-multiplying a universal kernel by a nonzero scalar yields
a universal kernel. -/
theorem IsUniversalKernel.const_mul {k : X → X → 𝕜} (hk : IsUniversalKernel k) {c : 𝕜}
    (hc : c ≠ 0) : IsUniversalKernel (fun x y ↦ c * k x y) :=
  (isUniversalKernel_const_mul_iff k hc).mpr hk

end DivisionRingScaling

section HomeomorphTransport

variable {𝕜 X Y : Type*} [Semiring 𝕜] [TopologicalSpace 𝕜] [IsTopologicalSemiring 𝕜]
  [TopologicalSpace X] [TopologicalSpace Y]

/-- Precomposition along a homeomorphism `e : Y ≃ₜ X` preserves and reflects universality. -/
theorem isUniversalKernel_comp_homeomorph_iff (k : X → X → 𝕜) (e : Y ≃ₜ X) :
    IsUniversalKernel (fun y₁ y₂ ↦ k (e y₁) (e y₂)) ↔ IsUniversalKernel k := by
  let eC : C(Y, X) := ⟨e, e.continuous⟩
  let eInvC : C(X, Y) := ⟨e.symm, e.symm.continuous⟩
  let pre : C(X, 𝕜) ≃ₜ C(Y, 𝕜) :=
    { toFun := fun f ↦ f.comp eC
      invFun := fun g ↦ g.comp eInvC
      left_inv := fun f ↦ by ext x; simp [eC, eInvC]
      right_inv := fun g ↦ by ext y; simp [eC, eInvC]
      continuous_toFun := ContinuousMap.continuous_precomp eC
      continuous_invFun := ContinuousMap.continuous_precomp eInvC }
  let preL : C(X, 𝕜) ≃ₗ[𝕜] C(Y, 𝕜) :=
    { toEquiv := pre.toEquiv
      map_add' := fun _ _ ↦ by ext; simp [pre]
      map_smul' := fun _ _ ↦ by ext; simp [pre] }
  let preLin : C(X, 𝕜) →ₗ[𝕜] C(Y, 𝕜) := preL
  have hS : preLin '' {f : C(X, 𝕜) | ∃ x, ⇑f = k x} =
      {g : C(Y, 𝕜) | ∃ y, ⇑g = fun z ↦ k (e y) (e z)} := by
    ext g
    constructor
    · rintro ⟨f, ⟨x, hfx⟩, rfl⟩
      refine ⟨e.symm x, funext fun z ↦ ?_⟩
      change f (e z) = k (e (e.symm x)) (e z)
      rw [e.apply_symm_apply, hfx]
    · rintro ⟨y, hgy⟩
      have hcont : Continuous (k (e y)) := by
        have hcomp : Continuous ((fun z ↦ k (e y) (e z)) ∘ e.symm) := by
          have hg : Continuous (fun z ↦ k (e y) (e z)) := hgy ▸ g.continuous
          exact hg.comp e.symm.continuous
        simpa [Function.comp_def] using hcomp
      refine ⟨⟨k (e y), hcont⟩, ⟨e y, rfl⟩, ?_⟩
      ext z
      change k (e y) (e z) = g z
      exact (congrFun hgy z).symm
  have hcoe : (⇑preLin : C(X, 𝕜) → C(Y, 𝕜)) = ⇑pre := rfl
  have hspan : (Submodule.span 𝕜 {g : C(Y, 𝕜) | ∃ y, ⇑g = fun z ↦ k (e y) (e z)} : Set C(Y, 𝕜)) =
      pre '' (Submodule.span 𝕜 {f : C(X, 𝕜) | ∃ x, ⇑f = k x} : Set C(X, 𝕜)) := by
    rw [← hS, ← Submodule.map_span]
    ext g
    simp only [SetLike.mem_coe, Submodule.mem_map, Set.mem_image, hcoe]
  rw [isUniversalKernel_def, isUniversalKernel_def, hspan]
  exact pre.isDenseEmbedding.dense_image

end HomeomorphTransport

/-! ### 2. Product and Finite-Pi Universality on Compact Hausdorff Spaces -/

section ProductUniversality

variable {𝕜 : Type*} [RCLike 𝕜]

/-- On compact Hausdorff spaces `X` and `Y` over `RCLike 𝕜`, the tensor product of two universal
kernels is universal on `X × Y`. -/
theorem IsUniversalKernel.prod {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {k₁ : X → X → 𝕜} {k₂ : Y → Y → 𝕜}
    (hk₁ : IsUniversalKernel k₁) (hk₂ : IsUniversalKernel k₂) :
    IsUniversalKernel (fun p q : X × Y ↦ k₁ p.1 q.1 * k₂ p.2 q.2) := by
  let S₁ : Submodule 𝕜 C(X, 𝕜) := Submodule.span 𝕜 {f : C(X, 𝕜) | ∃ x, ⇑f = k₁ x}
  let S₂ : Submodule 𝕜 C(Y, 𝕜) := Submodule.span 𝕜 {g : C(Y, 𝕜) | ∃ y, ⇑g = k₂ y}
  let S : Submodule 𝕜 C(X × Y, 𝕜) :=
    Submodule.span 𝕜 {h : C(X × Y, 𝕜) | ∃ p : X × Y, ⇑h = fun q ↦ k₁ p.1 q.1 * k₂ p.2 q.2}
  let M : Submodule 𝕜 C(X × Y, 𝕜) := S.topologicalClosure
  have hS₁ : (S₁.topologicalClosure : Set C(X, 𝕜)) = Set.univ := by
    rw [Submodule.topologicalClosure_coe, ((isUniversalKernel_def k₁).mp hk₁).closure_eq]
  have hS₂ : (S₂.topologicalClosure : Set C(Y, 𝕜)) = Set.univ := by
    rw [Submodule.topologicalClosure_coe, ((isUniversalKernel_def k₂).mp hk₂).closure_eq]
  let mulPair (f : C(X, 𝕜)) (g : C(Y, 𝕜)) : C(X × Y, 𝕜) :=
    f.comp ContinuousMap.fst * g.comp ContinuousMap.snd
  have hcont_left (g : C(Y, 𝕜)) : Continuous fun f : C(X, 𝕜) ↦ mulPair f g :=
    (ContinuousMap.continuous_precomp ContinuousMap.fst).mul continuous_const
  have hcont_right (f : C(X, 𝕜)) : Continuous fun g : C(Y, 𝕜) ↦ mulPair f g :=
    continuous_const.mul (ContinuousMap.continuous_precomp ContinuousMap.snd)
  have hmem_gen : ∀ {f : C(X, 𝕜)} {g : C(Y, 𝕜)},
      (∃ x, ⇑f = k₁ x) → (∃ y, ⇑g = k₂ y) → mulPair f g ∈ M := by
    rintro f g ⟨x, hfx⟩ ⟨y, hgy⟩
    refine Submodule.le_topologicalClosure S (Submodule.subset_span ⟨(x, y), funext fun q ↦ ?_⟩)
    simp [mulPair, hfx, hgy]
  have hmem_gen_right : ∀ {f : C(X, 𝕜)}, (∃ x, ⇑f = k₁ x) → ∀ g : C(Y, 𝕜), mulPair f g ∈ M := by
    intro f hf g
    have hg : g ∈ (S₂.topologicalClosure : Set C(Y, 𝕜)) := by rw [hS₂]; trivial
    have hsub : (S₂ : Set C(Y, 𝕜)) ⊆ (fun g ↦ mulPair f g) ⁻¹' (M : Set C(X × Y, 𝕜)) := by
      intro g₀ hg₀
      change mulPair f g₀ ∈ M
      induction hg₀ using Submodule.span_induction with
      | mem _ h => exact hmem_gen hf h
      | zero =>
        have h0 : mulPair f 0 = 0 := by ext; simp [mulPair]
        rw [h0]; exact M.zero_mem
      | add g₁ g₂ _ _ ih₁ ih₂ =>
        have ha : mulPair f (g₁ + g₂) = mulPair f g₁ + mulPair f g₂ := by
          ext; simp [mulPair, mul_add]
        rw [ha]; exact M.add_mem ih₁ ih₂
      | smul c g₀ _ ih =>
        have hs : mulPair f (c • g₀) = c • mulPair f g₀ := by
          ext; simp [mulPair]
        rw [hs]; exact M.smul_mem c ih
    have hclosed : IsClosed ((fun g : C(Y, 𝕜) ↦ mulPair f g) ⁻¹' (M : Set C(X × Y, 𝕜))) :=
      (Submodule.isClosed_topologicalClosure S).preimage (hcont_right f)
    exact closure_minimal hsub hclosed hg
  have hmem_all (f : C(X, 𝕜)) (g : C(Y, 𝕜)) : mulPair f g ∈ M := by
    have hf : f ∈ (S₁.topologicalClosure : Set C(X, 𝕜)) := by rw [hS₁]; trivial
    have hsub : (S₁ : Set C(X, 𝕜)) ⊆ (fun f ↦ mulPair f g) ⁻¹' (M : Set C(X × Y, 𝕜)) := by
      intro f₀ hf₀
      change mulPair f₀ g ∈ M
      induction hf₀ using Submodule.span_induction with
      | mem _ h => exact hmem_gen_right h g
      | zero =>
        have h0 : mulPair 0 g = 0 := by ext; simp [mulPair]
        rw [h0]; exact M.zero_mem
      | add f₁ f₂ _ _ ih₁ ih₂ =>
        have ha : mulPair (f₁ + f₂) g = mulPair f₁ g + mulPair f₂ g := by
          ext; simp [mulPair, add_mul]
        rw [ha]; exact M.add_mem ih₁ ih₂
      | smul c f₀ _ ih =>
        have hs : mulPair (c • f₀) g = c • mulPair f₀ g := by
          ext; simp [mulPair]
        rw [hs]; exact M.smul_mem c ih
    have hclosed : IsClosed ((fun f : C(X, 𝕜) ↦ mulPair f g) ⁻¹' (M : Set C(X × Y, 𝕜))) :=
      (Submodule.isClosed_topologicalClosure S).preimage (hcont_left g)
    exact closure_minimal hsub hclosed hf
  rw [isUniversalKernel_def, dense_iff_closure_eq, ← Submodule.topologicalClosure_coe]
  refine Set.eq_univ_iff_forall.mpr fun h ↦ ?_
  rw [← (Submodule.isClosed_topologicalClosure S).closure_eq, Metric.mem_closure_iff]
  intro ε hε
  let A : Set C₀(X × Y, 𝕜) :=
    Set.image2 (ZeroAtInftyContinuousMap.prodMul (X := X) (Y := Y) (R := 𝕜)) Set.univ Set.univ
  have hdense₀ := ZeroAtInftyContinuousMap.dense_span_prodMul (X := X) (Y := Y) (𝕜 := 𝕜)
  let h₀ : C₀(X × Y, 𝕜) := ⟨h, by simp⟩
  obtain ⟨q, hq_mem, hq_dist⟩ :=
    Metric.mem_closure_iff.mp (hdense₀.closure_eq ▸ Set.mem_univ h₀) ε hε
  let qC : C(X × Y, 𝕜) := q.toContinuousMap
  have hqC_mem : qC ∈ M := by
    have hlift_sub : (Submodule.span 𝕜 A : Set C₀(X × Y, 𝕜)) ⊆
        {r : C₀(X × Y, 𝕜) | r.toContinuousMap ∈ M} := by
      intro r hr
      change r.toContinuousMap ∈ M
      induction hr using Submodule.span_induction with
      | mem _ hmem =>
        rcases hmem with ⟨u, -, v, -, rfl⟩
        have heq : (u.prodMul v).toContinuousMap = mulPair u.toContinuousMap v.toContinuousMap := by
          ext p; rfl
        rw [heq]; exact hmem_all _ _
      | zero =>
        have h0 : (0 : C₀(X × Y, 𝕜)).toContinuousMap = 0 := rfl
        rw [h0]; exact M.zero_mem
      | add u₁ u₂ _ _ ih₁ ih₂ =>
        have ha : (u₁ + u₂ : C₀(X × Y, 𝕜)).toContinuousMap =
            u₁.toContinuousMap + u₂.toContinuousMap := rfl
        rw [ha]; exact M.add_mem ih₁ ih₂
      | smul c u _ ih =>
        have hs : (c • u : C₀(X × Y, 𝕜)).toContinuousMap = c • u.toContinuousMap := rfl
        rw [hs]; exact M.smul_mem c ih
    exact hlift_sub hq_mem
  have hdist : dist h qC < ε := by
    rw [ContinuousMap.dist_lt_iff hε]
    intro p
    have hq_pt : dist (h₀ p) (q p) < ε :=
      (BoundedContinuousFunction.dist_coe_le_dist p).trans_lt hq_dist
    change dist (h p) (q p) < ε
    have hp_eq : h p = h₀ p := rfl
    rwa [hp_eq]
  exact ⟨qC, hqC_mem, hdist⟩

/-- On compact Hausdorff spaces `X i` (`i : Fin m`) over `RCLike 𝕜`, the product of universal
coordinate kernels is universal on `∀ i : Fin m, X i`. -/
theorem IsUniversalKernel.finPi {m : ℕ} {X : Fin m → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)]
    {k : ∀ i, X i → X i → 𝕜} (hk : ∀ i, IsUniversalKernel (k i)) :
    IsUniversalKernel (fun x y : ∀ i, X i ↦ ∏ i, k i (x i) (y i)) := by
  induction m with
  | zero =>
    refine IsUniversalKernel.of_unique _ ?_
    simp
  | succ m ih =>
    let e : (X 0 × ∀ i : Fin m, X i.succ) ≃ₜ (∀ i : Fin (m + 1), X i) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun x ↦ (x 0, fun j ↦ x j.succ)
        left_inv := fun ⟨p₁, p₂⟩ ↦
          Prod.ext (Fin.cons_zero p₁ p₂) (funext fun j ↦ Fin.cons_succ p₁ p₂ j)
        right_inv := fun x ↦ funext (Fin.cases (Fin.cons_zero _ _) (fun j ↦ Fin.cons_succ _ _ j))
        continuous_toFun := continuous_pi fun i ↦ by
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · simpa using continuous_fst
          · exact (continuous_apply j).comp continuous_snd
        continuous_invFun :=
          (continuous_apply 0).prodMk (continuous_pi fun j ↦ continuous_apply j.succ) }
    have hprod : IsUniversalKernel (fun p q : X 0 × ∀ i : Fin m, X i.succ ↦
        k 0 p.1 q.1 * ∏ i : Fin m, k i.succ (p.2 i) (q.2 i)) :=
      (hk 0).prod (ih fun i ↦ hk i.succ)
    have htrans := (isUniversalKernel_comp_homeomorph_iff
      (fun x y : ∀ i : Fin (m + 1), X i ↦ ∏ i, k i (x i) (y i)) e).mp
    refine htrans ?_
    have heq : (fun p q : X 0 × ∀ i : Fin m, X i.succ ↦
        ∏ i : Fin (m + 1), k i (e p i) (e q i)) =
        fun p q ↦ k 0 p.1 q.1 * ∏ i : Fin m, k i.succ (p.2 i) (q.2 i) := by
      ext p q
      rw [Fin.prod_univ_succ]
      simp [e]
    rwa [heq]

/-- On compact Hausdorff spaces `X i` indexed by a finite type `ι` over `RCLike 𝕜`, the product of
universal coordinate kernels is universal on `∀ i : ι, X i`. -/
theorem IsUniversalKernel.pi {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)]
    {k : ∀ i, X i → X i → 𝕜} (hk : ∀ i, IsUniversalKernel (k i)) :
    IsUniversalKernel (fun x y : ∀ i, X i ↦ ∏ i, k i (x i) (y i)) := by
  let σ := (Fintype.equivFin ι).symm
  let e : (∀ j : Fin (Fintype.card ι), X (σ j)) ≃ₜ (∀ i : ι, X i) :=
    Homeomorph.piCongrLeft (Y := X) σ
  have hfin : IsUniversalKernel (fun x y : ∀ j : Fin (Fintype.card ι), X (σ j) ↦
      ∏ j, k (σ j) (x j) (y j)) :=
    IsUniversalKernel.finPi fun j ↦ hk (σ j)
  refine (isUniversalKernel_comp_homeomorph_iff
    (fun x y : ∀ i, X i ↦ ∏ i, k i (x i) (y i)) e).mp ?_
  have heq : (fun p q : ∀ j : Fin (Fintype.card ι), X (σ j) ↦
      ∏ i : ι, k i (e p i) (e q i)) =
      fun p q ↦ ∏ j : Fin (Fintype.card ι), k (σ j) (p j) (q j) := by
    ext p q
    rw [← Equiv.prod_comp σ fun i ↦ k i (e p i) (e q i)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [e, σ]
  rwa [heq]

end ProductUniversality

/-! ### 3. Additive PSD Dominance and Closed-Subset Restriction -/

section AddAndRestrict

variable {𝕜 X : Type*} [RCLike 𝕜] [TopologicalSpace X]

omit [TopologicalSpace X] in
private lemma scalar_rkhs_kerFun_one_apply {K : X → X → 𝕜} (hK : Matrix.PosSemidef K)
    [Fact (positiveDefiniteKernelOperator fun a b ↦ conj (K a b)).PosSemidef] (x y : X) :
    RKHS.kerFun (RKHS.OfKernel (positiveDefiniteKernelOperator fun a b ↦ conj (K a b))) x 1 y =
      K x y := by
  rw [RKHS.kerFun_apply, RKHS.OfKernel.kernel_ofKernel, positiveDefiniteKernelOperator_apply,
    mul_one]
  simpa using hK.isHermitian.apply x y

private lemma exists_rkhs_coe_eq_of_mem_span {K : X → X → 𝕜} (hK : Matrix.PosSemidef K)
    [Fact (positiveDefiniteKernelOperator fun a b ↦ conj (K a b)).PosSemidef]
    {f : C(X, 𝕜)} (hf : f ∈ Submodule.span 𝕜 {g : C(X, 𝕜) | ∃ x, ⇑g = K x}) :
    ∃ h : RKHS.OfKernel (positiveDefiniteKernelOperator fun a b ↦ conj (K a b)),
      ∀ y : X, h y = f y := by
  let H := RKHS.OfKernel (positiveDefiniteKernelOperator fun a b ↦ conj (K a b))
  induction hf using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨x, hfx⟩ := hx
    refine ⟨RKHS.kerFun H x 1, fun y ↦ ?_⟩
    rw [scalar_rkhs_kerFun_one_apply hK x y]
    exact (congrFun hfx y).symm
  | zero => exact ⟨0, fun y ↦ by simp⟩
  | add _ _ _ _ ih₁ ih₂ =>
    obtain ⟨h₁, hh₁⟩ := ih₁
    obtain ⟨h₂, hh₂⟩ := ih₂
    exact ⟨h₁ + h₂, fun y ↦ by simp [hh₁ y, hh₂ y]⟩
  | smul c _ _ ih =>
    obtain ⟨h, hh⟩ := ih
    exact ⟨c • h, fun y ↦ by simp [hh y]⟩

private lemma exists_continuous_coe_eq_of_mem_span_kerFun {K : X → X → 𝕜}
    (hK : Matrix.PosSemidef K) (hKc : Continuous (Function.uncurry K))
    [Fact (positiveDefiniteKernelOperator fun a b ↦ conj (K a b)).PosSemidef]
    {q : RKHS.OfKernel (positiveDefiniteKernelOperator fun a b ↦ conj (K a b))}
    (hq : q ∈ Submodule.span 𝕜 (Set.range fun x : X ↦
      RKHS.kerFun (RKHS.OfKernel (positiveDefiniteKernelOperator fun a b ↦ conj (K a b))) x 1)) :
    ∃ qC ∈ Submodule.span 𝕜 {f : C(X, 𝕜) | ∃ x, ⇑f = K x}, ⇑qC = ⇑q := by
  let S : Set C(X, 𝕜) := {f : C(X, 𝕜) | ∃ x, ⇑f = K x}
  induction hq using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨x, rfl⟩ := hx
    have hcont : Continuous (K x) := hKc.comp (continuous_const.prodMk continuous_id)
    refine ⟨⟨K x, hcont⟩, Submodule.subset_span ⟨x, rfl⟩, funext fun y ↦ ?_⟩
    exact (scalar_rkhs_kerFun_one_apply hK x y).symm
  | zero => exact ⟨0, Submodule.zero_mem _, funext fun y ↦ by simp⟩
  | add _ _ _ _ ih₁ ih₂ =>
    obtain ⟨f₁, hf₁, hcoe₁⟩ := ih₁
    obtain ⟨f₂, hf₂, hcoe₂⟩ := ih₂
    refine ⟨f₁ + f₂, Submodule.add_mem _ hf₁ hf₂, funext fun y ↦ ?_⟩
    simp [hcoe₁, hcoe₂]
  | smul c _ _ ih =>
    obtain ⟨f, hf, hcoe⟩ := ih
    refine ⟨c • f, Submodule.smul_mem _ c hf, funext fun y ↦ ?_⟩
    simp [hcoe]

private lemma exists_pos_bound_sqrt_kernel_diag [CompactSpace X] {K : X → X → 𝕜}
    (hKc : Continuous (Function.uncurry K))
    [Fact (positiveDefiniteKernelOperator fun a b ↦ conj (K a b)).PosSemidef] :
    ∃ C : ℝ, 0 < C ∧ ∀ y : X,
      √‖RKHS.kernel (RKHS.OfKernel
        (positiveDefiniteKernelOperator fun a b ↦ conj (K a b))) y y‖ ≤ C := by
  let K' : X → X → 𝕜 := fun a b ↦ conj (K a b)
  let H := RKHS.OfKernel (positiveDefiniteKernelOperator K')
  by_cases hX : Nonempty X
  · have hcont_diag : Continuous fun y : X ↦ √‖RKHS.kernel H y y‖ := by
      have hker : (fun y : X ↦ RKHS.kernel H y y) =
          fun y ↦ ContinuousLinearMap.mul 𝕜 𝕜 (K' y y) := by
        funext y
        ext
        rw [RKHS.OfKernel.kernel_ofKernel, positiveDefiniteKernelOperator_apply]
        rfl
      have hcontK' : Continuous fun y : X ↦ K' y y :=
        RCLike.continuous_conj.comp (hKc.comp (continuous_id.prodMk continuous_id))
      have hcontM : Continuous fun y : X ↦ ContinuousLinearMap.mul 𝕜 𝕜 (K' y y) :=
        (ContinuousLinearMap.mul 𝕜 𝕜).continuous.comp hcontK'
      exact (hker ▸ hcontM).norm.sqrt
    obtain ⟨M, hM⟩ := isCompact_univ.bddAbove_image hcont_diag.continuousOn
    exact ⟨max M 1, by positivity, fun y ↦ (hM ⟨y, Set.mem_univ y, rfl⟩).trans (le_max_left _ _)⟩
  · exact ⟨1, zero_lt_one, fun y ↦ (hX ⟨y⟩).elim⟩

private lemma mem_topologicalClosure_span_of_rkhs [CompactSpace X] {K : X → X → 𝕜}
    (hK : Matrix.PosSemidef K) (hKc : Continuous (Function.uncurry K))
    [Fact (positiveDefiniteKernelOperator fun a b ↦ conj (K a b)).PosSemidef]
    {f : C(X, 𝕜)}
    (hf : ∃ h : RKHS.OfKernel (positiveDefiniteKernelOperator fun a b ↦ conj (K a b)),
      ∀ y : X, h y = f y) :
    f ∈ (Submodule.span 𝕜 {g : C(X, 𝕜) | ∃ x, ⇑g = K x}).topologicalClosure := by
  let H := RKHS.OfKernel (positiveDefiniteKernelOperator fun a b ↦ conj (K a b))
  let S : Set C(X, 𝕜) := {g : C(X, 𝕜) | ∃ x, ⇑g = K x}
  obtain ⟨C, hC_pos, hC⟩ := exists_pos_bound_sqrt_kernel_diag hKc
  obtain ⟨h, hh⟩ := hf
  have hdense_H : h ∈ Submodule.topologicalClosure
      (Submodule.span 𝕜 {RKHS.kerFun H x v | (x : X) (v : 𝕜)}) := by
    rw [RKHS.kerFun_dense H]
    trivial
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hdense_H ⊢
  intro ε hε
  obtain ⟨q, hq_mem, hq_dist⟩ := hdense_H (ε / C) (div_pos hε hC_pos)
  have hq_span : q ∈ Submodule.span 𝕜 (Set.range fun x : X ↦ RKHS.kerFun H x 1) := by
    refine Submodule.span_le.mpr ?_ hq_mem
    rintro _ ⟨x, v, rfl⟩
    rw [show RKHS.kerFun H x v = v • RKHS.kerFun H x 1 by rw [← map_smul, smul_eq_mul, mul_one]]
    exact Submodule.smul_mem _ v (Submodule.subset_span ⟨x, rfl⟩)
  obtain ⟨qC, hqC_mem, hqC_coe⟩ := exists_continuous_coe_eq_of_mem_span_kerFun hK hKc hq_span
  refine ⟨qC, hqC_mem, ?_⟩
  rw [ContinuousMap.dist_lt_iff hε]
  intro y
  have hnorm : ‖(q - h) y‖ ≤ ‖q - h‖ * √‖RKHS.kernel H y y‖ := RKHS.norm_apply_le _ _
  have hlt : ‖q - h‖ * √‖RKHS.kernel H y y‖ < ε := by
    calc ‖q - h‖ * √‖RKHS.kernel H y y‖ ≤ ‖q - h‖ * C :=
          mul_le_mul_of_nonneg_left (hC y) (norm_nonneg _)
      _ < (ε / C) * C :=
          mul_lt_mul_of_pos_right (by simpa [dist_eq_norm'] using hq_dist) hC_pos
      _ = ε := by field_simp [hC_pos.ne']
  have hdist_y : dist (f y) (qC y) = ‖(q - h) y‖ := by
    rw [dist_comm, dist_eq_norm, hqC_coe, RKHS.coe_sub, Pi.sub_apply, hh y]
  rw [hdist_y]
  exact hnorm.trans_lt hlt

private lemma dense_span_of_rkhs_ofKernel [CompactSpace X] {K : X → X → 𝕜}
    (hK : Matrix.PosSemidef K) (hKc : Continuous (Function.uncurry K))
    [Fact (positiveDefiniteKernelOperator fun a b ↦ conj (K a b)).PosSemidef]
    (happrox : ∀ (g : C(X, 𝕜)) (ε : ℝ), 0 < ε →
      ∃ h : RKHS.OfKernel (positiveDefiniteKernelOperator fun a b ↦ conj (K a b)),
        ∀ y : X, ‖h y - g y‖ < ε) :
    IsUniversalKernel K := by
  let S : Set C(X, 𝕜) := {f : C(X, 𝕜) | ∃ x, ⇑f = K x}
  rw [isUniversalKernel_def, dense_iff_closure_eq]
  refine Set.eq_univ_iff_forall.mpr fun g ↦ ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨h₀, hh₀⟩ := happrox g (ε / 2) (half_pos hε)
  let H := RKHS.OfKernel (positiveDefiniteKernelOperator fun a b ↦ conj (K a b))
  have hdense_H : h₀ ∈ Submodule.topologicalClosure
      (Submodule.span 𝕜 {RKHS.kerFun H x v | (x : X) (v : 𝕜)}) := by
    rw [RKHS.kerFun_dense H]
    trivial
  obtain ⟨C, hC_pos, hC⟩ := exists_pos_bound_sqrt_kernel_diag hKc
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hdense_H
  obtain ⟨q, hq_mem, hq_dist⟩ :=
    hdense_H (ε / (2 * C)) (div_pos hε (mul_pos zero_lt_two hC_pos))
  have hq_span : q ∈ Submodule.span 𝕜 (Set.range fun x : X ↦ RKHS.kerFun H x 1) := by
    refine Submodule.span_le.mpr ?_ hq_mem
    rintro _ ⟨x, v, rfl⟩
    rw [show RKHS.kerFun H x v = v • RKHS.kerFun H x 1 by rw [← map_smul, smul_eq_mul, mul_one]]
    exact Submodule.smul_mem _ v (Submodule.subset_span ⟨x, rfl⟩)
  obtain ⟨qC, hqC_mem, hqC_coe⟩ := exists_continuous_coe_eq_of_mem_span_kerFun hK hKc hq_span
  refine ⟨qC, hqC_mem, ?_⟩
  rw [ContinuousMap.dist_lt_iff hε]
  intro y
  have hy₁ : ‖q y - h₀ y‖ < ε / 2 := by
    have hnorm : ‖(q - h₀) y‖ ≤ ‖q - h₀‖ * √‖RKHS.kernel H y y‖ := RKHS.norm_apply_le _ _
    have hlt : ‖q - h₀‖ * √‖RKHS.kernel H y y‖ < ε / 2 := by
      calc ‖q - h₀‖ * √‖RKHS.kernel H y y‖ ≤ ‖q - h₀‖ * C :=
            mul_le_mul_of_nonneg_left (hC y) (norm_nonneg _)
        _ < (ε / (2 * C)) * C :=
            mul_lt_mul_of_pos_right (by simpa [dist_eq_norm'] using hq_dist) hC_pos
        _ = ε / 2 := by field_simp [hC_pos.ne']
    exact (le_trans (by simp) hnorm).trans_lt hlt
  have hgy : dist (g y) (qC y) = ‖q y - g y‖ := by
    rw [dist_comm, dist_eq_norm, hqC_coe]
  rw [hgy]
  calc ‖q y - g y‖ = ‖(q y - h₀ y) + (h₀ y - g y)‖ := by congr 1; abel
    _ ≤ ‖q y - h₀ y‖ + ‖h₀ y - g y‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hy₁ (hh₀ y)
    _ = ε := add_halves ε

/-- On a compact space `X` over `RCLike 𝕜`, adding a jointly continuous positive-semidefinite
kernel `K₂` to a jointly continuous universal positive-semidefinite kernel `K₁` preserves
universality. -/
theorem IsUniversalKernel.add_posSemidef [CompactSpace X] {K₁ K₂ : X → X → 𝕜}
    (hK₁_univ : IsUniversalKernel K₁) (hK₁_psd : Matrix.PosSemidef K₁)
    (hK₂_psd : Matrix.PosSemidef K₂) (hK₁_cont : Continuous (Function.uncurry K₁))
    (hK₂_cont : Continuous (Function.uncurry K₂)) :
    IsUniversalKernel (K₁ + K₂) := by
  let K₁' : X → X → 𝕜 := fun a b ↦ conj (K₁ a b)
  let K₂' : X → X → 𝕜 := fun a b ↦ conj (K₂ a b)
  let _ : Fact (positiveDefiniteKernelOperator K₁').PosSemidef :=
    ⟨posSemidef_positiveDefiniteKernelOperator hK₁_psd.conj⟩
  let _ : Fact (positiveDefiniteKernelOperator K₂').PosSemidef :=
    ⟨posSemidef_positiveDefiniteKernelOperator hK₂_psd.conj⟩
  let _ : Fact (positiveDefiniteKernelOperator fun a b ↦ conj ((K₁ + K₂) a b)).PosSemidef :=
    ⟨posSemidef_positiveDefiniteKernelOperator (hK₁_psd.add hK₂_psd).conj⟩
  let H₁ := RKHS.OfKernel (positiveDefiniteKernelOperator K₁')
  let H₂ := RKHS.OfKernel (positiveDefiniteKernelOperator K₂')
  let H := RKHS.OfKernel (positiveDefiniteKernelOperator fun a b ↦ conj ((K₁ + K₂) a b))
  have hsum_op : positiveDefiniteKernelOperator (fun a b ↦ conj ((K₁ + K₂) a b)) =
      positiveDefiniteKernelOperator K₁' + positiveDefiniteKernelOperator K₂' := by
    funext a b
    ext
    simp only [positiveDefiniteKernelOperator_apply, Matrix.add_apply,
      _root_.add_apply, K₁', K₂', Pi.add_apply, map_add, add_mul]
  have hker_eq : RKHS.kernel (RKHS.Add'.sumSpace H₁ H₂) = RKHS.kernel H := by
    rw [RKHS.Add'.kernel_sum_eq_sum_of_kernel, RKHS.OfKernel.kernel_ofKernel,
      RKHS.OfKernel.kernel_ofKernel, RKHS.OfKernel.kernel_ofKernel, ← hsum_op]
  let eqv : RKHS.Add'.sumSpace H₁ H₂ ≃ₗᵢ[𝕜] H := RKHS.equiv hker_eq
  refine dense_span_of_rkhs_ofKernel (hK₁_psd.add hK₂_psd) (hK₁_cont.add hK₂_cont) fun g ε hε ↦ ?_
  obtain ⟨f₁, hf₁_mem, hf₁_dist⟩ := Metric.mem_closure_iff.mp
    (((isUniversalKernel_def K₁).mp hK₁_univ).closure_eq ▸ Set.mem_univ g) ε hε
  obtain ⟨h₁, hh₁⟩ := exists_rkhs_coe_eq_of_mem_span hK₁_psd hf₁_mem
  refine ⟨eqv (RKHS.Add'.sumLeftCLM H₁ H₂ h₁), fun y ↦ ?_⟩
  rw [show eqv (RKHS.Add'.sumLeftCLM H₁ H₂ h₁) y =
      (RKHS.Add'.sumLeftCLM H₁ H₂ h₁) y from congrFun (RKHS.coe_equiv hker_eq _) y,
    RKHS.Add'.sumLeftCLM_apply_fun, hh₁]
  have hdist := (ContinuousMap.dist_lt_iff hε).mp hf₁_dist y
  simpa [dist_eq_norm'] using hdist

/-- Symmetric form of `TauCeti.IsUniversalKernel.add_posSemidef`. -/
theorem IsUniversalKernel.posSemidef_add [CompactSpace X] {K₁ K₂ : X → X → 𝕜}
    (hK₁_psd : Matrix.PosSemidef K₁) (hK₂_psd : Matrix.PosSemidef K₂)
    (hK₂_univ : IsUniversalKernel K₂) (hK₁_cont : Continuous (Function.uncurry K₁))
    (hK₂_cont : Continuous (Function.uncurry K₂)) :
    IsUniversalKernel (K₁ + K₂) := by
  simpa [add_comm] using hK₂_univ.add_posSemidef hK₂_psd hK₁_psd hK₂_cont hK₁_cont

/-- Restricting a jointly continuous positive-semidefinite universal kernel on a compact Hausdorff
space `X` to a closed subset `s : Set X` yields a universal kernel on `s`. -/
theorem IsUniversalKernel.restrict_isClosed [CompactSpace X] [T2Space X] {s : Set X}
    (hs : IsClosed s) {K : X → X → 𝕜} (hK_psd : Matrix.PosSemidef K)
    (hK_cont : Continuous (Function.uncurry K)) (hK_univ : IsUniversalKernel K) :
    IsUniversalKernel (fun p q : s ↦ K p q) := by
  let _ : CompactSpace s := isCompact_iff_compactSpace.mp hs.isCompact
  let Ks : s → s → 𝕜 := fun p q ↦ K p q
  have hKs_psd : Matrix.PosSemidef Ks := hK_psd.submatrix Subtype.val
  have hKs_cont : Continuous (Function.uncurry Ks) :=
    hK_cont.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp continuous_snd))
  let K' : X → X → 𝕜 := fun a b ↦ conj (K a b)
  let Ks' : s → s → 𝕜 := fun a b ↦ conj (Ks a b)
  let _ : Fact (positiveDefiniteKernelOperator K').PosSemidef :=
    ⟨posSemidef_positiveDefiniteKernelOperator hK_psd.conj⟩
  let _ : Fact (positiveDefiniteKernelOperator Ks').PosSemidef :=
    ⟨posSemidef_positiveDefiniteKernelOperator hKs_psd.conj⟩
  let H := RKHS.OfKernel (positiveDefiniteKernelOperator K')
  let Hs := RKHS.OfKernel (positiveDefiniteKernelOperator Ks')
  have hker_eq : RKHS.kernel (RKHS.RestrictSpace H s) = RKHS.kernel Hs := by
    funext p q
    ext
    rw [RKHS.kernel_pullbackSpace, RKHS.OfKernel.kernel_ofKernel,
      RKHS.OfKernel.kernel_ofKernel]
    simp only [positiveDefiniteKernelOperator_apply, K', Ks', Ks]
  let eqv : RKHS.RestrictSpace H s ≃ₗᵢ[𝕜] Hs := RKHS.equiv hker_eq
  refine dense_span_of_rkhs_ofKernel hKs_psd hKs_cont fun g ε hε ↦ ?_
  let gRe : C(s, ℝ) := ⟨fun p ↦ RCLike.re (g p), RCLike.continuous_re.comp g.continuous⟩
  let gIm : C(s, ℝ) := ⟨fun p ↦ RCLike.im (g p), RCLike.continuous_im.comp g.continuous⟩
  obtain ⟨GRe, hGRe⟩ := gRe.exists_restrict_eq hs
  obtain ⟨GIm, hGIm⟩ := gIm.exists_restrict_eq hs
  let G : C(X, 𝕜) :=
    { toFun := fun x ↦ (GRe x : 𝕜) + (GIm x : 𝕜) * RCLike.I
      continuous_toFun :=
        (RCLike.continuous_ofReal.comp GRe.continuous).add
          ((RCLike.continuous_ofReal.comp GIm.continuous).mul continuous_const) }
  have hG_res : ∀ p : s, G p = g p := fun p ↦ by
    have hre : GRe p = RCLike.re (g p) := congrFun (congrArg DFunLike.coe hGRe) p
    have him : GIm p = RCLike.im (g p) := congrFun (congrArg DFunLike.coe hGIm) p
    change (GRe p : 𝕜) + (GIm p : 𝕜) * RCLike.I = g p
    rw [hre, him, RCLike.re_add_im]
  obtain ⟨f₀, hf₀_mem, hf₀_dist⟩ := Metric.mem_closure_iff.mp
    (((isUniversalKernel_def K).mp hK_univ).closure_eq ▸ Set.mem_univ G) ε hε
  obtain ⟨h₀, hh₀⟩ := exists_rkhs_coe_eq_of_mem_span hK_psd hf₀_mem
  refine ⟨eqv (Submodule.Quotient.mk h₀), fun p ↦ ?_⟩
  have hcoe_eq : eqv (Submodule.Quotient.mk h₀) p = h₀ (p : X) := by
    rw [RKHS.coe_equiv, RKHS.pullbackSpace_mk_apply]
  rw [hcoe_eq, hh₀ (p : X), ← hG_res p]
  have hdist := (ContinuousMap.dist_lt_iff hε).mp hf₀_dist p
  simpa [dist_eq_norm'] using hdist

end AddAndRestrict

/-! ### 4. Gaussian / RBF Kernels on Real Inner-Product Spaces -/

section GaussianKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma posSemidef_norm_sq_mul_inner_sub_outer_inner (u : E) :
    Matrix.PosSemidef (fun x y : E ↦ ‖u‖ ^ 2 * ⟪x, y⟫_ℝ - ⟪u, x⟫_ℝ * ⟪u, y⟫_ℝ) := by
  refine (posSemidef_iff_finite_sum.{0, _, 0}).mpr ⟨fun a b ↦ ?_, fun v c ↦ ?_⟩
  · simp [real_inner_comm, mul_comm]
  · let z : E := ∑ i, c i • v i
    have hsum₁ : (∑ i, ∑ j, c i * (‖u‖ ^ 2 * ⟪v i, v j⟫_ℝ) * c j) = ‖u‖ ^ 2 * ‖z‖ ^ 2 := by
      have hz : ‖z‖ ^ 2 = ⟪z, z⟫_ℝ := (real_inner_self_eq_norm_sq z).symm
      rw [hz]
      simp_rw [z, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hsum₂ : (∑ i, ∑ j, c i * (⟪u, v i⟫_ℝ * ⟪u, v j⟫_ℝ) * c j) = ⟪u, z⟫_ℝ ^ 2 := by
      simp only [z, inner_sum, real_inner_smul_right, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hsplit : (∑ i, ∑ j, star (c i) * (‖u‖ ^ 2 * ⟪v i, v j⟫_ℝ - ⟪u, v i⟫_ℝ * ⟪u, v j⟫_ℝ) *
        c j) = ‖u‖ ^ 2 * ‖z‖ ^ 2 - ⟪u, z⟫_ℝ ^ 2 := by
      simp only [star_trivial, mul_sub, sub_mul, Finset.sum_sub_distrib, hsum₁, hsum₂]
    rw [hsplit, sub_nonneg]
    have hcs : |⟪u, z⟫_ℝ| ≤ ‖u‖ * ‖z‖ := abs_real_inner_le_norm u z
    have hsq : ⟪u, z⟫_ℝ ^ 2 ≤ (‖u‖ * ‖z‖) ^ 2 := by
      rw [← sq_abs ⟪u, z⟫_ℝ]
      exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
    linarith [mul_pow ‖u‖ ‖z‖ 2]

private lemma posSemidef_prod_norm_sq_mul_inner_pow_sub (n : ℕ) (a : Fin n → E) :
    Matrix.PosSemidef (fun x y : E ↦
      (∏ j, ‖a j‖ ^ 2) * ⟪x, y⟫_ℝ ^ n - (∏ j, ⟪a j, x⟫_ℝ) * ∏ j, ⟪a j, y⟫_ℝ) := by
  induction n with
  | zero =>
    have hzero : (fun x y : E ↦ (∏ j : Fin 0, ‖a j‖ ^ 2) * ⟪x, y⟫_ℝ ^ 0 -
        (∏ j : Fin 0, ⟪a j, x⟫_ℝ) * ∏ j : Fin 0, ⟪a j, y⟫_ℝ) = 0 := by
      ext x y
      simp
    rw [hzero]
    exact Matrix.PosSemidef.zero
  | succ n ih =>
    let u : E := a 0
    let a' : Fin n → E := a ∘ Fin.succ
    let G₀ : E → E → ℝ := fun x y ↦ ‖u‖ ^ 2 * ⟪x, y⟫_ℝ
    let H₀ : E → E → ℝ := fun x y ↦ ⟪u, x⟫_ℝ * ⟪u, y⟫_ℝ
    let G₁ : E → E → ℝ := fun x y ↦ (∏ j, ‖a' j‖ ^ 2) * ⟪x, y⟫_ℝ ^ n
    let H₁ : E → E → ℝ := fun x y ↦ (∏ j, ⟪a' j, x⟫_ℝ) * ∏ j, ⟪a' j, y⟫_ℝ
    have hG₀H₀ : Matrix.PosSemidef (G₀ - H₀) := posSemidef_norm_sq_mul_inner_sub_outer_inner u
    have hG₁H₁ : Matrix.PosSemidef (G₁ - H₁) := ih a'
    have hG₁ : Matrix.PosSemidef G₁ := by
      have hgram : Matrix.PosSemidef (fun x y : E ↦ ⟪x, y⟫_ℝ) :=
        posSemidef_of_inner_eq (Φ₀ := (id : E → E)) fun _ _ ↦ rfl
      exact (hgram.hadamard_pow n).smul (Finset.prod_nonneg fun (j : Fin n) _ ↦ sq_nonneg ‖a' j‖)
    have hH₀ : Matrix.PosSemidef H₀ :=
      posSemidef_of_inner_eq (Φ₀ := fun x : E ↦ ⟪u, x⟫_ℝ) fun x y ↦ by
        simp [H₀, RCLike.inner_apply, mul_comm]
    have hsum : Matrix.PosSemidef (Matrix.hadamard (G₀ - H₀) G₁ + Matrix.hadamard H₀ (G₁ - H₁)) :=
      (hG₀H₀.hadamard hG₁).add (hH₀.hadamard hG₁H₁)
    have heq : Matrix.hadamard (G₀ - H₀) G₁ + Matrix.hadamard H₀ (G₁ - H₁) = fun x y : E ↦
        (∏ j : Fin (n + 1), ‖a j‖ ^ 2) * ⟪x, y⟫_ℝ ^ (n + 1) -
          (∏ j : Fin (n + 1), ⟪a j, x⟫_ℝ) * ∏ j : Fin (n + 1), ⟪a j, y⟫_ℝ := by
      ext x y
      change (‖u‖ ^ 2 * ⟪x, y⟫_ℝ - ⟪u, x⟫_ℝ * ⟪u, y⟫_ℝ) * ((∏ j, ‖a' j‖ ^ 2) * ⟪x, y⟫_ℝ ^ n) +
          (⟪u, x⟫_ℝ * ⟪u, y⟫_ℝ) * ((∏ j, ‖a' j‖ ^ 2) * ⟪x, y⟫_ℝ ^ n -
            (∏ j, ⟪a' j, x⟫_ℝ) * ∏ j, ⟪a' j, y⟫_ℝ) =
        (∏ j : Fin (n + 1), ‖a j‖ ^ 2) * ⟪x, y⟫_ℝ ^ (n + 1) -
          (∏ j : Fin (n + 1), ⟪a j, x⟫_ℝ) * ∏ j : Fin (n + 1), ⟪a j, y⟫_ℝ
      rw [Fin.prod_univ_succ (f := fun j ↦ ‖a j‖ ^ 2),
        Fin.prod_univ_succ (f := fun j ↦ ⟪a j, x⟫_ℝ),
        Fin.prod_univ_succ (f := fun j ↦ ⟪a j, y⟫_ℝ), pow_succ']
      dsimp [u, a']
      ring
    exact heq ▸ hsum

private lemma gaussian_poly_sub_outerKernel_posSemidef {K : Set E} {c : ℝ} (hc : 0 < c)
    (n : ℕ) (a : Fin n → E) :
    let k : K → K → ℝ := fun x y ↦ Real.exp (-c * ‖(x : E) - (y : E)‖ ^ 2)
    have : Matrix.PosSemidef k := by
      have h : Matrix.PosSemidef (fun x y : E ↦ Real.exp (-c * ‖x - y‖ ^ 2)) := by
        simpa only [neg_mul] using posSemidef_exp_neg_mul_sq_norm (V := E) hc.le
      exact h.submatrix Subtype.val
    let _ : Fact (positiveDefiniteKernelOperator fun a b ↦ conj (k a b)).PosSemidef :=
      ⟨posSemidef_positiveDefiniteKernelOperator this.conj⟩
    let H := RKHS.OfKernel (positiveDefiniteKernelOperator fun a b ↦ conj (k a b))
    let g : K → ℝ := fun y ↦ Real.exp (-c * ‖(y : E)‖ ^ 2) * ∏ j, ⟪a j, (y : E)⟫_ℝ
    let C : ℝ := ((n.factorial : ℝ) / (2 * c) ^ n) * ∏ j, ‖a j‖ ^ 2
    ((Real.sqrt C : ℝ) ^ 2 • RKHS.kernel H - RKHS.outerKernel ℝ g).PosSemidef := by
  intro k hk_psd _ H g C
  have hC_nonneg : 0 ≤ C := mul_nonneg
    (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by positivity) n))
    (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
  rw [Real.sq_sqrt hC_nonneg]
  let b : ℕ → ℝ := fun m ↦ if m = n then 0 else (2 * c) ^ m / (m.factorial : ℝ)
  have hb : ∀ m, 0 ≤ b m := fun m ↦ by
    dsimp [b]
    split_ifs
    · exact le_rfl
    · positivity
  have hgram : Matrix.PosSemidef (fun x y : K ↦ ⟪(x : E), (y : E)⟫_ℝ) :=
    posSemidef_of_inner_eq (Φ₀ := Subtype.val) fun _ _ ↦ rfl
  have hsum_b' (x y : K) :
      HasSum (fun m : ℕ ↦ b m * ⟪(x : E), (y : E)⟫_ℝ ^ m)
        (Real.exp (2 * c * ⟪(x : E), (y : E)⟫_ℝ) -
          ((2 * c) ^ n / (n.factorial : ℝ)) * ⟪(x : E), (y : E)⟫_ℝ ^ n) := by
    have hexp : HasSum (fun m : ℕ ↦ ((2 * c) ^ m / (m.factorial : ℝ)) * ⟪(x : E), (y : E)⟫_ℝ ^ m)
        (Real.exp (2 * c * ⟪(x : E), (y : E)⟫_ℝ)) :=
      Real.exp_eq_exp_ℝ ▸
        (NormedSpace.expSeries_div_hasSum_exp ((2 * c) * ⟪(x : E), (y : E)⟫_ℝ)).congr_fun
          fun m ↦ by rw [mul_pow]; ring
    have hsub := hexp.sub (hasSum_ite_eq n (((2 * c) ^ n / (n.factorial : ℝ)) *
      ⟪(x : E), (y : E)⟫_ℝ ^ n))
    refine hsub.congr_fun fun m ↦ ?_
    dsimp [b]
    split_ifs with hm
    · subst hm; simp
    · simp
  have hpow_psd : Matrix.PosSemidef (fun x y : K ↦
      Real.exp (2 * c * ⟪(x : E), (y : E)⟫_ℝ) -
        ((2 * c) ^ n / (n.factorial : ℝ)) * ⟪(x : E), (y : E)⟫_ℝ ^ n) := by
    have hps := posSemidef_powerSeriesKernel hb hgram (fun x y ↦ (hsum_b' x y).summable)
    have heq : powerSeriesKernel b (fun x y : K ↦ ⟪(x : E), (y : E)⟫_ℝ) = fun x y : K ↦
        Real.exp (2 * c * ⟪(x : E), (y : E)⟫_ℝ) -
          ((2 * c) ^ n / (n.factorial : ℝ)) * ⟪(x : E), (y : E)⟫_ℝ ^ n := by
      ext x y
      rw [powerSeriesKernel_def]
      exact (hsum_b' x y).tsum_eq
    exact heq ▸ hps
  have hP₁ : Matrix.PosSemidef (fun x y : K ↦
      ((n.factorial : ℝ) / (2 * c) ^ n) * (∏ j, ‖a j‖ ^ 2) *
        (Real.exp (2 * c * ⟪(x : E), (y : E)⟫_ℝ) -
          ((2 * c) ^ n / (n.factorial : ℝ)) * ⟪(x : E), (y : E)⟫_ℝ ^ n)) :=
    hpow_psd.smul hC_nonneg
  have hP₂ : Matrix.PosSemidef (fun x y : K ↦
      (∏ j, ‖a j‖ ^ 2) * ⟪(x : E), (y : E)⟫_ℝ ^ n -
        (∏ j, ⟪a j, (x : E)⟫_ℝ) * ∏ j, ⟪a j, (y : E)⟫_ℝ) :=
    (posSemidef_prod_norm_sq_mul_inner_pow_sub n a).submatrix Subtype.val
  let w : K → ℝ := fun x ↦ Real.exp (-c * ‖(x : E)‖ ^ 2)
  have hw_psd : Matrix.PosSemidef (fun x y : K ↦ w x * w y) :=
    posSemidef_of_inner_eq (Φ₀ := w) fun _ _ ↦ by simp [RCLike.inner_apply, mul_comm]
  have hcomb : Matrix.PosSemidef (fun x y : K ↦
      C * Real.exp (2 * c * ⟪(x : E), (y : E)⟫_ℝ) -
        (∏ j, ⟪a j, (x : E)⟫_ℝ) * ∏ j, ⟪a j, (y : E)⟫_ℝ) := by
    have heq : (fun x y : K ↦
        ((n.factorial : ℝ) / (2 * c) ^ n) * (∏ j, ‖a j‖ ^ 2) *
          (Real.exp (2 * c * ⟪(x : E), (y : E)⟫_ℝ) -
            ((2 * c) ^ n / (n.factorial : ℝ)) * ⟪(x : E), (y : E)⟫_ℝ ^ n)) +
        (fun x y : K ↦
          (∏ j, ‖a j‖ ^ 2) * ⟪(x : E), (y : E)⟫_ℝ ^ n -
            (∏ j, ⟪a j, (x : E)⟫_ℝ) * ∏ j, ⟪a j, (y : E)⟫_ℝ) =
        fun x y : K ↦ C * Real.exp (2 * c * ⟪(x : E), (y : E)⟫_ℝ) -
          (∏ j, ⟪a j, (x : E)⟫_ℝ) * ∏ j, ⟪a j, (y : E)⟫_ℝ := by
      ext x y
      have h2c : ((2 * c) ^ n : ℝ) ≠ 0 := pow_ne_zero n (by positivity)
      have hfac : ((n.factorial : ℝ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      change ((n.factorial : ℝ) / (2 * c) ^ n) * (∏ j, ‖a j‖ ^ 2) *
          (Real.exp (2 * c * ⟪(x : E), (y : E)⟫_ℝ) -
            ((2 * c) ^ n / (n.factorial : ℝ)) * ⟪(x : E), (y : E)⟫_ℝ ^ n) +
          ((∏ j, ‖a j‖ ^ 2) * ⟪(x : E), (y : E)⟫_ℝ ^ n -
            (∏ j, ⟪a j, (x : E)⟫_ℝ) * ∏ j, ⟪a j, (y : E)⟫_ℝ) =
        C * Real.exp (2 * c * ⟪(x : E), (y : E)⟫_ℝ) -
          (∏ j, ⟪a j, (x : E)⟫_ℝ) * ∏ j, ⟪a j, (y : E)⟫_ℝ
      dsimp [C]
      field_simp [h2c, hfac]
      ring
    exact heq ▸ (hP₁.add hP₂)
  have hscalar : Matrix.PosSemidef (fun x y : K ↦ C * k x y - g x * g y) := by
    have heq : Matrix.hadamard (fun x y : K ↦ w x * w y) (fun x y : K ↦
        C * Real.exp (2 * c * ⟪(x : E), (y : E)⟫_ℝ) -
          (∏ j, ⟪a j, (x : E)⟫_ℝ) * ∏ j, ⟪a j, (y : E)⟫_ℝ) =
        fun x y : K ↦ C * k x y - g x * g y := by
      ext x y
      have hk_eq : k x y = w x * w y * Real.exp (2 * c * ⟪(x : E), (y : E)⟫_ℝ) := by
        dsimp [k, w]
        rw [← Real.exp_add, ← Real.exp_add, norm_sub_sq_real]
        congr 1
        ring
      change w x * w y * (C * Real.exp (2 * c * ⟪(x : E), (y : E)⟫_ℝ) -
          (∏ j, ⟪a j, (x : E)⟫_ℝ) * ∏ j, ⟪a j, (y : E)⟫_ℝ) = C * k x y - g x * g y
      rw [hk_eq]
      dsimp [g, w]
      ring
    exact heq ▸ (hw_psd.hadamard hcomb)
  have hop : C • RKHS.kernel H - RKHS.outerKernel ℝ g =
      positiveDefiniteKernelOperator (fun x y : K ↦ C * k x y - g x * g y) := by
    funext x y
    ext
    have hK_H : RKHS.kernel H x y =
        positiveDefiniteKernelOperator (fun a b ↦ conj (k a b)) x y :=
      congrFun (congrFun RKHS.OfKernel.kernel_ofKernel x) y
    simp only [Matrix.sub_apply, Matrix.smul_apply, _root_.sub_apply, _root_.smul_apply,
      smul_eq_mul, hK_H, positiveDefiniteKernelOperator_apply, RKHS.outerKernel_apply,
      rankOne_apply, RCLike.inner_apply, conj_trivial]
    ring
  simpa only [hop] using posSemidef_positiveDefiniteKernelOperator hscalar

private lemma continuous_fin_prod {Y : Type*} [TopologicalSpace Y] (n : ℕ) (f : Fin n → Y → ℝ)
    (hf : ∀ j, Continuous (f j)) : Continuous (fun y : Y ↦ ∏ j, f j y) := by
  induction n with
  | zero => simpa using continuous_const
  | succ n ih =>
    simp_rw [Fin.prod_univ_succ]
    exact (hf 0).mul (ih (f ∘ Fin.succ) fun j ↦ hf j.succ)

/-- On any compact subset `K : Set E` of an arbitrary real inner-product space `E` and any `0 < c`,
the Gaussian / RBF kernel `(x, y) ↦ exp (-c * ‖x - y‖²)` is universal on `K`. -/
theorem isUniversalKernel_exp_neg_mul_sq_dist {K : Set E} [CompactSpace K] {c : ℝ} (hc : 0 < c) :
    IsUniversalKernel (fun x y : K ↦ Real.exp (-c * ‖(x : E) - (y : E)‖ ^ 2)) := by
  let k : K → K → ℝ := fun x y ↦ Real.exp (-c * ‖(x : E) - (y : E)‖ ^ 2)
  have hk_psd : Matrix.PosSemidef k := by
    have h : Matrix.PosSemidef (fun x y : E ↦ Real.exp (-c * ‖x - y‖ ^ 2)) := by
      simpa only [neg_mul] using posSemidef_exp_neg_mul_sq_norm (V := E) hc.le
    exact h.submatrix Subtype.val
  have hk_cont : Continuous (Function.uncurry k) :=
    Real.continuous_exp.comp (continuous_const.mul
      (((continuous_subtypeVal.comp continuous_fst).sub
        (continuous_subtypeVal.comp continuous_snd)).norm.pow 2))
  let _ : Fact (positiveDefiniteKernelOperator fun a b ↦ conj (k a b)).PosSemidef :=
    ⟨posSemidef_positiveDefiniteKernelOperator hk_psd.conj⟩
  let w : K → ℝ := fun x ↦ Real.exp (-c * ‖(x : E)‖ ^ 2)
  have hw_pos : ∀ x : K, 0 < w x := fun _ ↦ Real.exp_pos _
  have hw_le : ∀ x : K, w x ≤ 1 := fun x ↦
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg _))
  let wCont : C(K, ℝ) :=
    ⟨w, Real.continuous_exp.comp (continuous_const.mul ((continuous_subtypeVal.norm).pow 2))⟩
  let S : Set C(K, ℝ) := {f : C(K, ℝ) | ∃ x : K, ⇑f = k x}
  let M : Submodule ℝ C(K, ℝ) := (Submodule.span ℝ S).topologicalClosure
  have hprod_mem_M : ∀ (n : ℕ) (a : Fin n → E),
      let g : C(K, ℝ) :=
        { toFun := fun y ↦ w y * ∏ j, ⟪a j, (y : E)⟫_ℝ
          continuous_toFun := wCont.continuous.mul
            (continuous_fin_prod (Y := K) n (fun j (y : K) ↦ ⟪a j, (y : E)⟫_ℝ)
              fun j ↦ continuous_const.inner continuous_subtypeVal) }
      g ∈ M := by
    intro n a g
    refine mem_topologicalClosure_span_of_rkhs hk_psd hk_cont ?_
    have h_op_psd := gaussian_poly_sub_outerKernel_posSemidef (K := K) hc n a
    obtain ⟨h, hh, _⟩ := (RKHS.exists_coe_eq_and_norm_le_iff_posSemidef
      (Real.sqrt_nonneg _)).mpr h_op_psd
    exact ⟨h, hh⟩
  let gen : Set C(K, ℝ) := {f : C(K, ℝ) | ∃ a : E, ⇑f = fun y : K ↦ ⟪a, (y : E)⟫_ℝ}
  let A : Subalgebra ℝ C(K, ℝ) := Algebra.adjoin ℝ gen
  have hA_sep : A.SeparatesPoints := by
    intro x y hxy
    have hne : (x : E) ≠ (y : E) := fun h ↦ hxy (Subtype.ext h)
    let a : E := (x : E) - (y : E)
    let f : C(K, ℝ) := ⟨fun z : K ↦ ⟪a, (z : E)⟫_ℝ, continuous_const.inner continuous_subtypeVal⟩
    have hfA : f ∈ A := Algebra.subset_adjoin (s := gen) ⟨a, rfl⟩
    refine ⟨⇑f, ⟨f, hfA, rfl⟩, fun hfeq ↦ hne ?_⟩
    have hdiff : ⟪a, (x : E) - (y : E)⟫_ℝ = 0 := by
      rw [inner_sub_right]
      exact sub_eq_zero.mpr hfeq
    have hnorm0 : ‖(x : E) - (y : E)‖ ^ 2 = 0 := by
      simpa [a, real_inner_self_eq_norm_sq] using hdiff
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
  have hA_top : A.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hA_sep
  have hsubmonoid : ∀ p ∈ Submonoid.closure gen,
      ∃ (n : ℕ) (a : Fin n → E), ⇑p = fun y : K ↦ ∏ j, ⟪a j, (y : E)⟫_ℝ := by
    intro p hp
    induction hp using Submonoid.closure_induction with
    | mem f hf =>
      obtain ⟨a, hfa⟩ := hf
      exact ⟨1, fun _ ↦ a, funext fun y ↦ by simp [hfa]⟩
    | one => exact ⟨0, Fin.elim0, funext fun y ↦ by simp⟩
    | mul f₁ f₂ _ _ ih₁ ih₂ =>
      obtain ⟨n₁, a₁, hf₁⟩ := ih₁
      obtain ⟨n₂, a₂, hf₂⟩ := ih₂
      refine ⟨n₁ + n₂, Fin.append a₁ a₂, funext fun y ↦ ?_⟩
      change f₁ y * f₂ y = ∏ j : Fin (n₁ + n₂), ⟪Fin.append a₁ a₂ j, (y : E)⟫_ℝ
      rw [Fin.prod_univ_add, hf₁, hf₂]
      simp [Fin.append_left, Fin.append_right]
  have hmul_A_mem_M : ∀ P ∈ A, wCont * P ∈ M := by
    intro P hP
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hP
    induction hP using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨n, a, hpa⟩ := hsubmonoid p hp
      have heq : wCont * p =
          { toFun := fun y : K ↦ w y * ∏ j : Fin n, ⟪a j, (y : E)⟫_ℝ
            continuous_toFun := wCont.continuous.mul
              (continuous_fin_prod (Y := K) n (fun j (y : K) ↦ ⟪a j, (y : E)⟫_ℝ)
                fun j ↦ continuous_const.inner continuous_subtypeVal) } := by
        ext y
        simp [wCont, hpa]
      rw [heq]
      exact hprod_mem_M n a
    | zero =>
      rw [mul_zero]
      exact M.zero_mem
    | add _ _ _ _ ih₁ ih₂ =>
      rw [mul_add]
      exact M.add_mem ih₁ ih₂
    | smul r _ _ ih =>
      rw [mul_smul_comm]
      exact M.smul_mem r ih
  let invWCont : C(K, ℝ) :=
    ⟨fun y ↦ Real.exp (c * ‖(y : E)‖ ^ 2),
      Real.continuous_exp.comp (continuous_const.mul ((continuous_subtypeVal.norm).pow 2))⟩
  rw [isUniversalKernel_def, dense_iff_closure_eq, ← Submodule.topologicalClosure_coe]
  refine Set.eq_univ_iff_forall.mpr fun g ↦ ?_
  rw [← (Submodule.isClosed_topologicalClosure (Submodule.span ℝ S)).closure_eq,
    Metric.mem_closure_iff]
  intro ε hε
  have hmem_top : g * invWCont ∈ (A.topologicalClosure : Set C(K, ℝ)) := by
    rw [congrArg SetLike.coe hA_top]
    trivial
  obtain ⟨P, hPA, hP_dist⟩ := Metric.mem_closure_iff.mp hmem_top ε hε
  refine ⟨wCont * P, hmul_A_mem_M P hPA, ?_⟩
  rw [ContinuousMap.dist_lt_iff hε]
  intro y
  have hP_pt : |g y * invWCont y - P y| < ε := by
    simpa [Real.dist_eq] using (ContinuousMap.dist_lt_iff hε).mp hP_dist y
  have hwy_inv : w y * invWCont y = 1 := by
    dsimp [w, invWCont]
    rw [← Real.exp_add]
    simp
  have hdist_y : dist (g y) ((wCont * P) y) = w y * |g y * invWCont y - P y| := by
    rw [Real.dist_eq]
    change |g y - w y * P y| = w y * |g y * invWCont y - P y|
    rw [← abs_of_pos (hw_pos y), ← abs_mul, mul_sub, ← mul_assoc, mul_comm (w y) (g y),
      mul_assoc (g y), hwy_inv, mul_one, abs_of_pos (hw_pos y)]
  rw [hdist_y]
  calc w y * |g y * invWCont y - P y| ≤ 1 * |g y * invWCont y - P y| :=
        mul_le_mul_of_nonneg_right (hw_le y) (abs_nonneg _)
    _ = |g y * invWCont y - P y| := one_mul _
    _ < ε := hP_pt

/-- On any compact subset `K : Set E` (`IsCompact K`) of a real inner-product space `E` and any
`0 < c`, the Gaussian / RBF kernel `(x, y) ↦ exp (-c * ‖x - y‖²)` is universal on `K`. -/
theorem isUniversalKernel_exp_neg_mul_sq_dist_of_isCompact {K : Set E} (hK : IsCompact K)
    {c : ℝ} (hc : 0 < c) :
    IsUniversalKernel (fun x y : K ↦ Real.exp (-c * ‖(x : E) - (y : E)‖ ^ 2)) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact isUniversalKernel_exp_neg_mul_sq_dist hc

end GaussianKernel

/-! ### 5. Sharpness and Negative Witnesses -/

section SharpnessWitnesses

/-- A constant kernel `fun _ _ ↦ a` on a compact Hausdorff space `X` with at least two points is
not universal over `RCLike 𝕜`. -/
theorem not_isUniversalKernel_const {𝕜 X : Type*} [RCLike 𝕜] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [Nontrivial X] (a : 𝕜) :
    ¬ IsUniversalKernel (fun _ _ : X ↦ a) := by
  intro huniv
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
  have hspan_const : ∀ f ∈ Submodule.span 𝕜 {g : C(X, 𝕜) | ∃ x : X, ⇑g = fun _ ↦ a},
      f x₀ = f x₁ := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨_, hga⟩ := hg
      rw [congrFun hga x₀, congrFun hga x₁]
    | zero => rfl
    | add _ _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
    | smul r _ _ ih => simp [ih]
  obtain ⟨u, hu₀, hu₁, -⟩ := exists_continuous_zero_one_of_isClosed
    isClosed_singleton isClosed_singleton (Set.disjoint_singleton.mpr hne)
  let g : C(X, 𝕜) := ⟨fun x ↦ (u x : 𝕜), RCLike.continuous_ofReal.comp u.continuous⟩
  have hmem : g ∈ closure (Submodule.span 𝕜
      {f : C(X, 𝕜) | ∃ x : X, ⇑f = fun _ ↦ a} : Set C(X, 𝕜)) := by
    rw [((isUniversalKernel_def _).mp huniv).closure_eq]
    trivial
  obtain ⟨f, hf_mem, hf_dist⟩ :=
    Metric.mem_closure_iff.mp hmem (1 / 2 : ℝ) (by norm_num)
  have hd₀ : dist (g x₀) (f x₀) < 1 / 2 := (ContinuousMap.dist_lt_iff (by norm_num)).mp hf_dist x₀
  have hd₁ : dist (g x₁) (f x₁) < 1 / 2 := (ContinuousMap.dist_lt_iff (by norm_num)).mp hf_dist x₁
  have hg₀ : g x₀ = 0 := by simp [g, hu₀ (Set.mem_singleton x₀)]
  have hg₁ : g x₁ = 1 := by simp [g, hu₁ (Set.mem_singleton x₁)]
  rw [hg₀] at hd₀
  rw [hg₁, ← hspan_const f hf_mem] at hd₁
  have htri : dist (0 : 𝕜) 1 ≤ dist (0 : 𝕜) (f x₀) + dist (f x₀) 1 := dist_triangle _ _ _
  rw [dist_comm (f x₀) 1] at htri
  have hdist01 : dist (0 : 𝕜) 1 = 1 := by simp
  linarith

/-- Degenerate scale `c = 0` in the Gaussian kernel fails universality on the two-point compact
subset `{(0 : ℝ), 1}`. -/
theorem not_isUniversalKernel_exp_zero_finTwo :
    ¬ IsUniversalKernel (fun x y : ({0, 1} : Set ℝ) ↦ Real.exp (-0 * ‖(x : ℝ) - (y : ℝ)‖ ^ 2)) := by
  let _ : CompactSpace ({0, 1} : Set ℝ) :=
    isCompact_iff_compactSpace.mp (IsCompact.insert isCompact_singleton 0)
  have : Nontrivial ({0, 1} : Set ℝ) :=
    ⟨⟨⟨0, by simp⟩, ⟨1, by simp⟩, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩⟩
  simpa using not_isUniversalKernel_const (𝕜 := ℝ) (X := ({0, 1} : Set ℝ)) 1

/-- Canceling a universal kernel `K` on a compact Hausdorff space with at least two points by `-K`
(which fails positive semidefiniteness) destroys universality, showing the PSD hypothesis on the
summand in `IsUniversalKernel.add_posSemidef` cannot be dropped. -/
theorem not_isUniversalKernel_add_neg_self {𝕜 X : Type*} [RCLike 𝕜] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [Nontrivial X] (K : X → X → 𝕜) :
    ¬ IsUniversalKernel (K + (-K)) := by
  have h0 : K + (-K) = fun _ _ : X ↦ (0 : 𝕜) := add_neg_cancel K
  rw [h0]
  exact not_isUniversalKernel_const (𝕜 := 𝕜) (X := X) 0

/-- Restricting a non-positive-semidefinite universal kernel to a closed subset need not preserve
universality: the `3 × 3` symmetric invertible matrix with rows `[1, 1, 1]`, `[1, 1, 0]`,
`[1, 0, 0]` is universal on `Fin 3`, yet its restriction to `{0, 1}` is the all-ones rank-one
kernel and is not universal. -/
theorem not_isUniversalKernel_restrict_non_posSemidef :
    let K : Fin 3 → Fin 3 → ℝ := fun i j ↦ if i.val + j.val ≤ 2 then 1 else 0
    IsUniversalKernel K ∧
      ¬ Matrix.PosSemidef K ∧
      ¬ IsUniversalKernel (fun p q : ({0, 1} : Set (Fin 3)) ↦ K p q) := by
  intro K
  have hunit : IsUnit (Matrix.of K) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_three]
    norm_num [K]
  refine ⟨isUniversalKernel_of_isUnit hunit, ?_, ?_⟩
  · intro hpsd
    have hsub02 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 ![1, 0, -2]
    simp only [star_trivial, Matrix.mulVec, dotProduct, Fin.sum_univ_three, K] at hsub02
    norm_num at hsub02
  · have hconst : (fun p q : ({0, 1} : Set (Fin 3)) ↦ K p q) = fun _ _ ↦ 1 := by
      ext ⟨p, hp⟩ ⟨q, hq⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> simp [K]
    have : Nontrivial ({0, 1} : Set (Fin 3)) :=
      ⟨⟨⟨0, by simp⟩, ⟨1, by simp⟩, fun h ↦ by cases h⟩⟩
    rw [hconst]
    exact not_isUniversalKernel_const (𝕜 := ℝ) (X := ({0, 1} : Set (Fin 3))) 1

end SharpnessWitnesses

end TauCeti
