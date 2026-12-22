/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.LocallyConvex.WithSeminorms

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# Bastiani Smoothness and Calculus in Real Locally Convex Spaces

This module develops directional derivatives, the Hahn–Banach locally convex mean value theorem,
and Bastiani (Michal–Bastiani / Keller–Hamilton–Kriegl–Michor) $C^k$ and $C^\infty$ smoothness on
open subsets of real locally convex Hausdorff spaces.

## Main declarations

- `LocallyConvex.HasDirectionalDerivAt`, `LocallyConvex.hasDirectionalDerivAt_def`,
  `LocallyConvex.directionalDeriv`, `LocallyConvex.directionalDeriv_def`,
  `LocallyConvex.HasDirectionalDerivAt.unique`,
  `LocallyConvex.HasDirectionalDerivAt.directionalDeriv_eq`,
  `LocallyConvex.hasDirectionalDerivAt_iff_directionalDeriv`,
  `LocallyConvex.hasDirectionalDerivAt_const`, `LocallyConvex.hasDirectionalDerivAt_id`,
  `LocallyConvex.hasDirectionalDerivAt_zero_dir`, `LocallyConvex.HasDirectionalDerivAt.add`,
  `LocallyConvex.HasDirectionalDerivAt.sub`, `LocallyConvex.HasDirectionalDerivAt.neg`,
  `LocallyConvex.HasDirectionalDerivAt.smul`, `LocallyConvex.HasDirectionalDerivAt.smul_dir`,
  `LocallyConvex.HasDirectionalDerivAt.prodMk`, `LocallyConvex.HasDirectionalDerivAt.clm_comp`,
  `LocallyConvex.HasDirectionalDerivAt.bilinear`, `ContinuousLinearMap.hasDirectionalDerivAt`,
  `ContinuousLinearMap.directionalDeriv_eq`: directional derivatives and their basic calculus API.
- `LocallyConvex.locallyConvex_mvt_of_hasDirectionalDerivAt`, `LocallyConvex.locallyConvex_mvt`,
  `LocallyConvex.locallyConvex_mvt_sub`: Hahn–Banach locally convex mean value inequality and
  linear-approximation remainder bound for continuous seminorms.
- `LocallyConvex.ContDiffBastianiOn`, `LocallyConvex.contDiffBastianiOn_zero`,
  `LocallyConvex.contDiffBastianiOn_succ`, `LocallyConvex.ContDiffBastianiSmoothOn`,
  `LocallyConvex.contDiffBastianiSmoothOn_def`, `LocallyConvex.contDiffBastianiSmoothOn_iff`,
  `LocallyConvex.ContDiffBastianiOn.continuousOn`, `LocallyConvex.ContDiffBastianiOn.of_le`,
  `LocallyConvex.ContDiffBastianiOn.mono`, `LocallyConvex.ContDiffBastianiOn.congr`,
  `LocallyConvex.ContDiffBastianiOn.of_local`: inductive Bastiani $C^k$ and $C^\infty$ predicates
  and structural properties on open domains.
- `LocallyConvex.directionalDeriv_add_right`, `LocallyConvex.directionalDeriv_smul_right`,
  `LocallyConvex.bastianiDerivCLM`, `LocallyConvex.bastianiDerivCLM_apply`: linearity and
  continuity of `Df(x)` for Bastiani $C^1$ maps.
- `LocallyConvex.HasDirectionalDerivAt.comp`, `LocallyConvex.ContDiffBastianiOn.comp`,
  `LocallyConvex.ContDiffBastianiSmoothOn.comp`: Bastiani $C^1$, $C^k$, and $C^\infty$ chain rules.
- `ContinuousLinearMap.contDiffBastianiOn`, `ContinuousLinearMap.contDiffBastianiSmoothOn`,
  `LocallyConvex.ContDiffBastianiOn.add`, `LocallyConvex.ContDiffBastianiOn.sub`,
  `LocallyConvex.ContDiffBastianiOn.neg`, `LocallyConvex.ContDiffBastianiOn.const_smul`,
  `LocallyConvex.ContDiffBastianiOn.prodMk`, `LocallyConvex.ContDiffBastianiOn.clm_comp`,
  `LocallyConvex.ContDiffBastianiOn.bilinear`, `LocallyConvex.ContDiffBastianiOn.smul`,
  `LocallyConvex.ContDiffBastianiSmoothOn.bilinear`, `LocallyConvex.ContDiffBastianiSmoothOn.smul`:
  closure under algebraic operations, continuous linear/bilinear maps, and scalar multiplication.
- `HasFDerivAt.hasDirectionalDerivAt`, `ContDiffOn.contDiffBastianiOn`,
  `ContDiffOn.contDiffBastianiOn_of_le`, `ContDiffOn.contDiffBastianiSmoothOn`,
  `ContDiffOn.contDiffBastianiSmoothOn_top`: bridge from Mathlib normed-space `ContDiffOn`.
- `LocallyConvex.contDiffBastianiSmoothOn_prodMul_add_sq_witness`,
  `LocallyConvex.abs_contDiffBastianiOn_zero_not_one`: positive $C^\infty$ and negative
  $C^0 \setminus C^1$ sharpness witnesses.

## References

* Yuanya Li, *Diffeomorphism Invariance of the Favre-Filtered Compressible Navier--Stokes System
  under Spacetime Dilation*, arXiv:2609.11566 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped ContDiff

universe u v w

namespace LocallyConvex

/-! ### Directional derivatives in real topological vector spaces -/

section DirectionalDeriv

section Core

variable {F G : Type*} [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]

/-- `f : F → G` has directional derivative `y` at `x` in direction `v` if the difference quotient
`s⁻¹ • (f (x + s • v) - f x)` converges to `y` along `𝓝[≠] 0`. -/
def HasDirectionalDerivAt (f : F → G) (y : G) (x v : F) : Prop :=
  Filter.Tendsto (fun s : ℝ ↦ s⁻¹ • (f (x + s • v) - f x)) (nhdsWithin 0 {0}ᶜ) (𝓝 y)

/-- Definitional unfolding of `HasDirectionalDerivAt`. -/
theorem hasDirectionalDerivAt_def (f : F → G) (y : G) (x v : F) :
    HasDirectionalDerivAt f y x v =
      Filter.Tendsto (fun s : ℝ ↦ s⁻¹ • (f (x + s • v) - f x)) (nhdsWithin 0 {0}ᶜ) (𝓝 y) := rfl

/-- The directional derivative of `f : F → G` at `x` in direction `v` as a `limUnder` limit. -/
noncomputable def directionalDeriv (f : F → G) (x v : F) : G :=
  limUnder (nhdsWithin 0 {0}ᶜ) (fun s : ℝ ↦ s⁻¹ • (f (x + s • v) - f x))

/-- Definitional unfolding of `directionalDeriv`. -/
theorem directionalDeriv_def (f : F → G) (x v : F) :
    directionalDeriv f x v =
      limUnder (nhdsWithin 0 {0}ᶜ) (fun s : ℝ ↦ s⁻¹ • (f (x + s • v) - f x)) := rfl

/-- Existence of a directional derivative implies convergence to `directionalDeriv f x v`. -/
theorem HasDirectionalDerivAt.hasDirectionalDerivAt_directionalDeriv {f : F → G} {x v : F}
    (h : ∃ y : G, HasDirectionalDerivAt f y x v) :
    HasDirectionalDerivAt f (directionalDeriv f x v) x v := tendsto_nhds_limUnder h

/-- Uniqueness of directional derivatives when the codomain is Hausdorff. -/
theorem HasDirectionalDerivAt.unique [T2Space G] {f : F → G} {y₁ y₂ : G} {x v : F}
    (h₁ : HasDirectionalDerivAt f y₁ x v) (h₂ : HasDirectionalDerivAt f y₂ x v) : y₁ = y₂ :=
  tendsto_nhds_unique h₁ h₂

/-- A witnessed directional derivative agrees with `directionalDeriv` in Hausdorff codomains. -/
theorem HasDirectionalDerivAt.directionalDeriv_eq [T2Space G] {f : F → G} {y : G} {x v : F}
    (h : HasDirectionalDerivAt f y x v) : directionalDeriv f x v = y := h.limUnder_eq

/-- Characterization of `HasDirectionalDerivAt` via existence and `directionalDeriv`. -/
theorem hasDirectionalDerivAt_iff_directionalDeriv [T2Space G] {f : F → G} {y : G} {x v : F} :
    HasDirectionalDerivAt f y x v ↔
      (∃ z : G, HasDirectionalDerivAt f z x v) ∧ directionalDeriv f x v = y :=
  ⟨fun h ↦ ⟨⟨y, h⟩, h.directionalDeriv_eq⟩,
    fun ⟨hz, hy⟩ ↦ hy ▸ HasDirectionalDerivAt.hasDirectionalDerivAt_directionalDeriv hz⟩

/-- A constant map has directional derivative `0` everywhere. -/
theorem hasDirectionalDerivAt_const (c : G) (x v : F) :
    HasDirectionalDerivAt (fun _ : F ↦ c) 0 x v := by
  simpa [HasDirectionalDerivAt] using
    (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : G)) (nhdsWithin 0 {0}ᶜ) (𝓝 0))

/-- The directional derivative of a constant map in a Hausdorff codomain is `0`. -/
@[simp] theorem directionalDeriv_const [T2Space G] (c : G) (x v : F) :
    directionalDeriv (fun _ : F ↦ c) x v = 0 :=
  (hasDirectionalDerivAt_const c x v).directionalDeriv_eq

/-- Every function has directional derivative `0` in direction `0`. -/
theorem hasDirectionalDerivAt_zero_dir (f : F → G) (x : F) : HasDirectionalDerivAt f 0 x 0 := by
  simpa [HasDirectionalDerivAt] using
    (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : G)) (nhdsWithin 0 {0}ᶜ) (𝓝 0))

/-- The directional derivative in direction `0` in a Hausdorff codomain is `0`. -/
@[simp] theorem directionalDeriv_zero_dir [T2Space G] (f : F → G) (x : F) :
    directionalDeriv f x 0 = 0 := (hasDirectionalDerivAt_zero_dir f x).directionalDeriv_eq

/-- Directional derivative of the sum of two functions. -/
theorem HasDirectionalDerivAt.add [ContinuousAdd G] {f₁ f₂ : F → G} {y₁ y₂ : G} {x v : F}
    (hf₁ : HasDirectionalDerivAt f₁ y₁ x v) (hf₂ : HasDirectionalDerivAt f₂ y₂ x v) :
    HasDirectionalDerivAt (fun z ↦ f₁ z + f₂ z) (y₁ + y₂) x v :=
  (Tendsto.add hf₁ hf₂).congr fun s ↦ by rw [← smul_add, sub_add_sub_comm]

/-- Directional derivative of the difference of two functions. -/
theorem HasDirectionalDerivAt.sub [ContinuousSub G] {f₁ f₂ : F → G} {y₁ y₂ : G} {x v : F}
    (hf₁ : HasDirectionalDerivAt f₁ y₁ x v) (hf₂ : HasDirectionalDerivAt f₂ y₂ x v) :
    HasDirectionalDerivAt (fun z ↦ f₁ z - f₂ z) (y₁ - y₂) x v :=
  (Tendsto.sub hf₁ hf₂).congr fun s ↦ by rw [← smul_sub, sub_sub_sub_comm]

/-- Directional derivative of the negation of a function. -/
theorem HasDirectionalDerivAt.neg [ContinuousNeg G] {f : F → G} {y : G} {x v : F}
    (hf : HasDirectionalDerivAt f y x v) : HasDirectionalDerivAt (fun z ↦ -f z) (-y) x v :=
  (Tendsto.neg hf).congr fun s ↦ by rw [← smul_neg]; congr 1; simp [sub_eq_add_neg, add_comm]

/-- Directional derivative of a constant scalar multiple of a function. -/
theorem HasDirectionalDerivAt.smul [ContinuousConstSMul ℝ G] {f : F → G} {y : G} {x v : F}
    (hf : HasDirectionalDerivAt f y x v) (c : ℝ) :
    HasDirectionalDerivAt (fun z ↦ c • f z) (c • y) x v :=
  (hf.const_smul c).congr fun s ↦ by rw [smul_comm, smul_sub]

/-- Scalar homogeneity of `HasDirectionalDerivAt` in the direction argument. -/
theorem HasDirectionalDerivAt.smul_dir [ContinuousConstSMul ℝ G] {f : F → G} {y : G} {x v : F}
    (hf : HasDirectionalDerivAt f y x v) (c : ℝ) :
    HasDirectionalDerivAt f (c • y) x (c • v) := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, zero_smul]; exact hasDirectionalDerivAt_zero_dir f x
  · have htend : Tendsto (fun s : ℝ ↦ s * c) (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have hmul : Continuous (fun s : ℝ ↦ s * c) :=
          (continuous_id (X := ℝ)).mul continuous_const
        simpa using (hmul.tendsto 0).mono_left nhdsWithin_le_nhds
      · exact eventually_mem_nhdsWithin.mono fun s (hs : s ≠ 0) ↦ mul_ne_zero hs hc
    refine ((hf.comp htend).const_smul c).congr'
      (eventually_mem_nhdsWithin.mono fun s (hs : s ≠ 0) ↦ ?_)
    have hsc : c * (s * c)⁻¹ = s⁻¹ := by field_simp [hs, hc]
    dsimp only [Function.comp_def]; rw [smul_smul, hsc, ← smul_smul]

/-- Directional derivative of a map paired into a product space. -/
theorem HasDirectionalDerivAt.prodMk {H : Type*} [AddCommGroup H] [Module ℝ H]
    [TopologicalSpace H] {f₁ : F → G} {f₂ : F → H} {y₁ : G} {y₂ : H} {x v : F}
    (hf₁ : HasDirectionalDerivAt f₁ y₁ x v) (hf₂ : HasDirectionalDerivAt f₂ y₂ x v) :
    HasDirectionalDerivAt (fun z ↦ (f₁ z, f₂ z)) (y₁, y₂) x v := by
  simpa [HasDirectionalDerivAt, Prod.smul_mk] using hf₁.prodMk_nhds hf₂

/-- Postcomposition with a continuous linear map preserves directional derivatives. -/
theorem HasDirectionalDerivAt.clm_comp {H : Type*} [AddCommGroup H] [Module ℝ H]
    [TopologicalSpace H] {f : F → G} {y : G} {x v : F} (L : G →L[ℝ] H)
    (hf : HasDirectionalDerivAt f y x v) : HasDirectionalDerivAt (fun z ↦ L (f z)) (L y) x v :=
  ((L.continuous.tendsto y).comp hf).congr fun s ↦ by
    dsimp only [Function.comp_def]; rw [map_smul, map_sub]

/-- Directional derivative of a continuous bilinear map. -/
theorem HasDirectionalDerivAt.bilinear {F₁ F₂ : Type*} [AddCommGroup F₁] [Module ℝ F₁]
    [AddCommGroup F₂] [Module ℝ F₂] [ContinuousAdd G] [ContinuousSMul ℝ G]
    (B : F₁ →ₗ[ℝ] F₂ →ₗ[ℝ] G) (x v : F₁ × F₂) :
    HasDirectionalDerivAt (fun p : F₁ × F₂ ↦ B p.1 p.2) (B x.1 v.2 + B v.1 x.2) x v := by
  have ht : Tendsto (fun s : ℝ ↦ B x.1 v.2 + B v.1 x.2 + s • B v.1 v.2)
      (nhdsWithin 0 {0}ᶜ) (𝓝 (B x.1 v.2 + B v.1 x.2)) := by
    have h0 : Tendsto (fun s : ℝ ↦ s • B v.1 v.2) (nhdsWithin 0 {0}ᶜ)
        (𝓝 ((0 : ℝ) • B v.1 v.2)) :=
      (((continuous_id (X := ℝ)).smul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
    simpa only [zero_smul, add_zero] using tendsto_const_nhds.add h0
  refine ht.congr' (eventually_mem_nhdsWithin.mono fun s (hs : s ≠ 0) ↦ ?_)
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply]
  calc
    B x.1 v.2 + B v.1 x.2 + s • B v.1 v.2
        = s⁻¹ • (s • (B x.1 v.2 + B v.1 x.2 + s • B v.1 v.2)) := (inv_smul_smul₀ hs _).symm
    _ = s⁻¹ • (B x.1 x.2 + s • B v.1 x.2 + s • (B x.1 v.2 + s • B v.1 v.2) - B x.1 x.2) := by
          congr 1; simp only [smul_add]; abel_nf

end Core

section IdDir

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- The identity map has directional derivative `v` at `x` in direction `v`. -/
theorem hasDirectionalDerivAt_id (x v : F) : HasDirectionalDerivAt id v x v :=
  tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun s (hs : s ≠ 0) ↦ by
    simp [inv_smul_smul₀ hs])

/-- The directional derivative of the identity map on a Hausdorff space is the direction vector. -/
@[simp] theorem directionalDeriv_id [T2Space F] (x v : F) : directionalDeriv id x v = v :=
  (hasDirectionalDerivAt_id x v).directionalDeriv_eq

private lemma tendsto_add_smul_nhds [ContinuousAdd F] [ContinuousSMul ℝ F] (x v : F) :
    Tendsto (fun s : ℝ ↦ x + s • v) (nhdsWithin 0 {0}ᶜ) (𝓝 x) := by
  have hc : Continuous (fun s : ℝ ↦ x + s • v) :=
    continuous_const.add ((continuous_id (X := ℝ)).smul continuous_const)
  simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

end IdDir

section TopologyDom

variable {F G : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]

/-- Precomposition with a continuous linear map preserves directional derivatives. -/
theorem HasDirectionalDerivAt.comp_clm_right {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {f : F → G} {y : G} {x v : E} (L : E →L[ℝ] F)
    (hf : HasDirectionalDerivAt f y (L x) (L v)) : HasDirectionalDerivAt (f ∘ L) y x v :=
  hf.congr' (Eventually.of_forall fun s ↦ by simp [map_add, map_smul])

/-- Directional differentiability depends only on the germ of the function around `x`. -/
theorem HasDirectionalDerivAt.congr_of_eventuallyEq [ContinuousAdd F] [ContinuousSMul ℝ F]
    {f f₁ : F → G} {y : G} {x v : F} (hf : HasDirectionalDerivAt f y x v) (heq : f₁ =ᶠ[𝓝 x] f) :
    HasDirectionalDerivAt f₁ y x v :=
  hf.congr' (((tendsto_add_smul_nhds x v).eventually heq).mono fun s hs ↦ by
    dsimp only; rw [hs, heq.self_of_nhds])

/-- `directionalDeriv` depends only on the germ of the function around `x`. -/
theorem directionalDeriv_congr_of_eventuallyEq [ContinuousAdd F] [ContinuousSMul ℝ F]
    {f f₁ : F → G} {x v : F} (heq : f₁ =ᶠ[𝓝 x] f) :
    directionalDeriv f₁ x v = directionalDeriv f x v :=
  congrArg Filter.lim (Filter.map_congr (((tendsto_add_smul_nhds x v).eventually heq).mono
    fun s hs ↦ by dsimp only; rw [hs, heq.self_of_nhds]))

end TopologyDom

end DirectionalDeriv

end LocallyConvex

namespace ContinuousLinearMap

open LocallyConvex

section DirectionalDeriv

variable {F G : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]

/-- Every continuous linear map `L : F →L[ℝ] G` has directional derivative `L v` at `x` in
direction `v`. -/
theorem hasDirectionalDerivAt (L : F →L[ℝ] G) (x v : F) :
    HasDirectionalDerivAt L (L v) x v :=
  tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun s (hs : s ≠ 0) ↦ by
    simp [map_add, map_smul, inv_smul_smul₀ hs])

/-- The directional derivative of a continuous linear map into a Hausdorff space is evaluation. -/
@[simp] theorem directionalDeriv_eq [T2Space G] (L : F →L[ℝ] G) (x v : F) :
    directionalDeriv L x v = L v := (L.hasDirectionalDerivAt x v).directionalDeriv_eq

end DirectionalDeriv

end ContinuousLinearMap

namespace LocallyConvex

/-! ### Locally convex Hahn–Banach mean value theorem -/

section LocallyConvexMVT

private lemma exists_strongDual_apply_eq_seminorm {G : Type*} [AddCommGroup G] [Module ℝ G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] [LocallyConvexSpace ℝ G]
    {q : Seminorm ℝ G} (hq : Continuous q) (y : G) :
    ∃ ℓ : StrongDual ℝ G, ℓ y = q y ∧ ∀ z : G, |ℓ z| ≤ q z := by
  classical
  by_cases hy : y = 0
  · refine ⟨0, by simp [hy], fun z ↦ by simp [apply_nonneg]⟩
  · let S : Submodule ℝ G := Submodule.span ℝ {y}
    let fS : S →ₗ[ℝ] ℝ :=
      { toFun := fun z ↦ Classical.choose (Submodule.mem_span_singleton.mp z.property) * q y
        map_add' := fun x z ↦ by
          have hx := Classical.choose_spec (Submodule.mem_span_singleton.mp x.property)
          have hz := Classical.choose_spec (Submodule.mem_span_singleton.mp z.property)
          have hxz := Classical.choose_spec (Submodule.mem_span_singleton.mp (x + z).property)
          have hsm : Classical.choose (Submodule.mem_span_singleton.mp (x + z).property) • y =
              (Classical.choose (Submodule.mem_span_singleton.mp x.property) +
                Classical.choose (Submodule.mem_span_singleton.mp z.property)) • y := by
            rw [hxz, add_smul, hx, hz]; rfl
          rw [smul_left_injective ℝ hy hsm, add_mul]
        map_smul' := fun r x ↦ by
          have hx := Classical.choose_spec (Submodule.mem_span_singleton.mp x.property)
          have hrx := Classical.choose_spec (Submodule.mem_span_singleton.mp (r • x).property)
          have hsm : Classical.choose (Submodule.mem_span_singleton.mp (r • x).property) • y =
              (r * Classical.choose (Submodule.mem_span_singleton.mp x.property)) • y := by
            rw [hrx, mul_smul, hx]; rfl
          simp only [RingHom.id_apply, smul_eq_mul]
          rw [smul_left_injective ℝ hy hsm, mul_assoc] }
    have hfS_le : ∀ z : S, fS z ≤ q z := fun z ↦ by
      have hz := Classical.choose_spec (Submodule.mem_span_singleton.mp z.property)
      set cz := Classical.choose (Submodule.mem_span_singleton.mp z.property)
      change cz * q y ≤ q z
      rw [← hz, map_smul_eq_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (le_abs_self cz) (apply_nonneg q y)
    obtain ⟨ℓ, hℓ_ext, hℓ_le⟩ :=
      Module.Dual.exists_continuous_extension_of_le_seminorm_real S fS hq hfS_le
    refine ⟨ℓ, ?_, hℓ_le⟩
    have hyS : y ∈ S := Submodule.mem_span_singleton_self y
    have hc := Classical.choose_spec (Submodule.mem_span_singleton.mp hyS)
    have hceq : Classical.choose (Submodule.mem_span_singleton.mp hyS) = 1 :=
      smul_left_injective ℝ hy (by simpa using hc)
    simpa [fS, hceq] using hℓ_ext ⟨y, hyS⟩

private lemma hasDerivAt_comp_strongDual {F G : Type*} [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] {f : F → G} {x h : F} {t : ℝ} {y : G}
    (hf : HasDirectionalDerivAt f y (x + t • h) h) (ℓ : StrongDual ℝ G) :
    HasDerivAt (fun s : ℝ ↦ ℓ (f (x + s • h))) (ℓ y) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine ((ℓ.continuous.tendsto y).comp hf).congr (fun s ↦ ?_)
  dsimp only [Function.comp_def]; rw [map_smul, map_sub, add_assoc, ← add_smul]

section MVTTheorems

variable {F G : Type*} [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [ContinuousSMul ℝ G] [LocallyConvexSpace ℝ G]

/-- **Locally convex mean value inequality** with an explicit derivative family along a segment. -/
theorem locallyConvex_mvt_of_hasDirectionalDerivAt {f : F → G} {f' : ℝ → G} {q : Seminorm ℝ G}
    (hq : Continuous q) {x h : F} {M : ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDirectionalDerivAt f (f' t) (x + t • h) h)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, q (f' t) ≤ M) : q (f (x + h) - f x) ≤ M := by
  obtain ⟨ℓ, hℓ_eq, hℓ_le⟩ := exists_strongDual_apply_eq_seminorm hq (f (x + h) - f x)
  let φ : ℝ → ℝ := fun t ↦ ℓ (f (x + t • h))
  have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (ℓ (f' t)) t :=
    fun t ht ↦ hasDerivAt_comp_strongDual (hf t ht) ℓ
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope φ (fun t ↦ ℓ (f' t)) zero_lt_one
    (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hφ_deriv t (Ioo_subset_Icc_self ht))
  have hslope : (φ 1 - φ 0) / (1 - 0) = q (f (x + h) - f x) := by
    simp only [φ, one_smul, zero_smul, add_zero, sub_zero, div_one]; rw [← map_sub, hℓ_eq]
  rw [hslope] at hc_eq
  rw [← hc_eq]
  exact ((le_abs_self _).trans (hℓ_le (f' c))).trans (hM c (Ioo_subset_Icc_self hc_mem))

/-- **Locally convex mean value inequality**: if `q` is a continuous seminorm on `G` and `f` is
directionally differentiable along `[x, x + h]` with `q (Df(x + t h) h) ≤ M`, then
`q (f (x + h) - f x) ≤ M`. -/
theorem locallyConvex_mvt {f : F → G} {q : Seminorm ℝ G} (hq : Continuous q) {x h : F} {M : ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDirectionalDerivAt f (directionalDeriv f (x + t • h) h) (x + t • h) h)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, q (directionalDeriv f (x + t • h) h) ≤ M) :
    q (f (x + h) - f x) ≤ M := locallyConvex_mvt_of_hasDirectionalDerivAt hq hf hM

/-- Linear-approximation remainder estimate from the locally convex mean value inequality. -/
theorem locallyConvex_mvt_sub {g : F → G} {q : Seminorm ℝ G} (hq : Continuous q) {x₀ h₀ : F}
    {w : G} {M : ℝ}
    (hg : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDirectionalDerivAt g (directionalDeriv g (x₀ + t • h₀) h₀) (x₀ + t • h₀) h₀)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, q (directionalDeriv g (x₀ + t • h₀) h₀ - w) ≤ M) :
    q (g (x₀ + h₀) - g x₀ - w) ≤ M := by
  let ψ : ℝ → G := fun r ↦ g (x₀ + r • h₀) - r • w
  let ψ' : ℝ → G := fun r ↦ directionalDeriv g (x₀ + r • h₀) h₀ - w
  have hψ : ∀ t ∈ Icc (0 : ℝ) 1, HasDirectionalDerivAt ψ (ψ' t) (0 + t • 1) 1 := by
    intro t ht
    have h1 : HasDirectionalDerivAt (fun r : ℝ ↦ g (x₀ + r • h₀))
        (directionalDeriv g (x₀ + t • h₀) h₀) (0 + t • 1) 1 :=
      (hg t ht).congr' (Eventually.of_forall fun s ↦ by simp [add_smul, add_assoc])
    have h2 : HasDirectionalDerivAt (fun r : ℝ ↦ r • w) w (0 + t • 1) 1 := by
      have h2' := ((ContinuousLinearMap.id ℝ ℝ).smulRight w).hasDirectionalDerivAt (0 + t • 1) 1
      simpa only [HasDirectionalDerivAt, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, one_smul] using h2'
    exact h1.sub h2
  have hmvt := locallyConvex_mvt_of_hasDirectionalDerivAt (f := ψ) (f' := ψ') hq (x := (0 : ℝ))
    (h := (1 : ℝ)) hψ (fun t ht ↦ by simpa [ψ'] using hM t ht)
  simp only [ψ, zero_add, one_smul, zero_smul, add_zero, sub_zero] at hmvt
  rwa [sub_right_comm] at hmvt

end MVTTheorems

end LocallyConvexMVT

/-! ### Bastiani $C^k$ and $C^\infty$ smoothness -/

section BastianiSmoothness

/-- A map `f : F → G` is **Bastiani $C^k$** on `U : Set F` (`ContDiffBastianiOn k f U`) if for
`k = 0` it is continuous on `U`, and for `k + 1` its directional derivative exists everywhere on
`U ×ˢ Set.univ` and is Bastiani $C^k$ on `U ×ˢ Set.univ`. -/
def ContDiffBastianiOn :
    ∀ (_k : ℕ) {F : Type u} {G : Type v}
      [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
      [AddCommGroup G] [Module ℝ G] [TopologicalSpace G],
      (F → G) → Set F → Prop
  | 0, _, _, _, _, _, _, _, _, f, U => ContinuousOn f U
  | k + 1, F, G, _, _, _, _, _, _, f, U =>
    (∀ x ∈ U, ∀ v : F, ∃ y : G, HasDirectionalDerivAt f y x v) ∧
      ContDiffBastianiOn k (fun p : F × F ↦ directionalDeriv f p.1 p.2) (U ×ˢ Set.univ)

section SmoothDefs

variable {F G : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]

/-- Characterization of `ContDiffBastianiOn 0` as `ContinuousOn`. -/
@[simp, grind =] theorem contDiffBastianiOn_zero (f : F → G) (U : Set F) :
    ContDiffBastianiOn 0 f U ↔ ContinuousOn f U := Iff.rfl

/-- Characterization of `ContDiffBastianiOn (k + 1)`. -/
theorem contDiffBastianiOn_succ {k : ℕ} (f : F → G) (U : Set F) :
    ContDiffBastianiOn (k + 1) f U ↔
      (∀ x ∈ U, ∀ v : F, ∃ y : G, HasDirectionalDerivAt f y x v) ∧
        ContDiffBastianiOn k (fun p : F × F ↦ directionalDeriv f p.1 p.2) (U ×ˢ Set.univ) :=
  Iff.rfl

/-- A map `f : F → G` is **Bastiani smooth** (`C^∞`) on `U : Set F` if it is Bastiani $C^k$ on `U`
for every `k : ℕ`. -/
def ContDiffBastianiSmoothOn (f : F → G) (U : Set F) : Prop := ∀ k : ℕ, ContDiffBastianiOn k f U

/-- Definitional unfolding of `ContDiffBastianiSmoothOn`. -/
theorem contDiffBastianiSmoothOn_def (f : F → G) (U : Set F) :
    ContDiffBastianiSmoothOn f U = (∀ k : ℕ, ContDiffBastianiOn k f U) := rfl

/-- Characterization of `ContDiffBastianiSmoothOn`. -/
@[simp, grind =] theorem contDiffBastianiSmoothOn_iff {f : F → G} {U : Set F} :
    ContDiffBastianiSmoothOn f U ↔ ∀ k : ℕ, ContDiffBastianiOn k f U := Iff.rfl

/-- Extracting $C^k$ smoothness from Bastiani $C^\infty$ smoothness. -/
theorem ContDiffBastianiSmoothOn.contDiffBastianiOn {f : F → G} {U : Set F}
    (hf : ContDiffBastianiSmoothOn f U) (k : ℕ) : ContDiffBastianiOn k f U := hf k

/-- Extracting directional differentiability at points of `U` from `ContDiffBastianiOn (k + 1)`. -/
theorem ContDiffBastianiOn.hasDirectionalDerivAt {k : ℕ} {f : F → G} {U : Set F}
    (hf : ContDiffBastianiOn (k + 1) f U) {x : F} (hx : x ∈ U) (v : F) :
    HasDirectionalDerivAt f (directionalDeriv f x v) x v :=
  HasDirectionalDerivAt.hasDirectionalDerivAt_directionalDeriv (hf.1 x hx v)

end SmoothDefs

private lemma exists_nhds_prod_deriv_ball {F G : Type*}
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [ContinuousSub G]
    {f : F → G} {U : Set F} (hU : IsOpen U)
    (hcont : ContinuousOn (fun p : F × F ↦ directionalDeriv f p.1 p.2) (U ×ˢ Set.univ))
    {x₀ : F} (hx₀ : x₀ ∈ U) (v₀ : F) {q : Seminorm ℝ G} (hq : Continuous q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₁ ∈ 𝓝 x₀, ∃ N₂ ∈ 𝓝 v₀, ∀ z ∈ N₁, ∀ w ∈ N₂,
      z ∈ U ∧ q (directionalDeriv f z w - directionalDeriv f x₀ v₀) < ε / 2 := by
  have hcontAt : ContinuousAt (fun p : F × F ↦ directionalDeriv f p.1 p.2) (x₀, v₀) :=
    hcont.continuousAt ((hU.prod isOpen_univ).mem_nhds ⟨hx₀, mem_univ v₀⟩)
  have hqAt : ContinuousAt (fun p : F × F ↦
      q (directionalDeriv f p.1 p.2 - directionalDeriv f x₀ v₀)) (x₀, v₀) :=
    hq.continuousAt.comp (hcontAt.sub continuousAt_const)
  have hmem1 : {p : F × F | p.1 ∈ U} ∈ 𝓝 (x₀, v₀) :=
    (continuousAt_fst (p := (x₀, v₀))).preimage_mem_nhds (hU.mem_nhds hx₀)
  have hmem2 : {p : F × F | q (directionalDeriv f p.1 p.2 - directionalDeriv f x₀ v₀) < ε / 2} ∈
      𝓝 (x₀, v₀) :=
    hqAt.preimage_mem_nhds (Iio_mem_nhds (by simpa using half_pos hε))
  have hmem_prod : {p : F × F | p.1 ∈ U ∧
      q (directionalDeriv f p.1 p.2 - directionalDeriv f x₀ v₀) < ε / 2} ∈ 𝓝 (x₀, v₀) :=
    Filter.inter_mem hmem1 hmem2
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem_prod
  obtain ⟨N₁, hN₁, N₂, hN₂, hNsub⟩ := hmem_prod
  exact ⟨N₁, hN₁, N₂, hN₂, fun z hz w hw ↦ hNsub (Set.mk_mem_prod hz hw)⟩

private lemma continuousOn_of_contDiffBastianiOn_one {F G : Type*}
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [LocallyConvexSpace ℝ F]
    [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [ContinuousSMul ℝ G] [LocallyConvexSpace ℝ G] [T2Space G]
    {f : F → G} {U : Set F} (hU : IsOpen U)
    (hdiff : ∀ x ∈ U, ∀ v : F, ∃ y : G, HasDirectionalDerivAt f y x v)
    (hcont : ContinuousOn (fun p : F × F ↦ directionalDeriv f p.1 p.2) (U ×ˢ Set.univ)) :
    ContinuousOn f U := by
  intro x₀ hx₀
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, (PolynormableSpace.withSeminorms ℝ G).tendsto_nhds f (f x₀)]
  intro ⟨q, hq⟩ ε hε
  obtain ⟨N₁, hN₁, N₂, hN₂, hNsub⟩ := exists_nhds_prod_deriv_ball hU hcont hx₀ 0 hq hε
  have hDf0 : directionalDeriv f x₀ 0 = 0 := directionalDeriv_zero_dir f x₀
  have hV_mem : (fun h : F ↦ x₀ + h) ⁻¹' N₁ ∩ N₂ ∈ 𝓝 (0 : F) :=
    Filter.inter_mem ((continuous_const.add (continuous_id (X := F))).continuousAt.preimage_mem_nhds
      (by simpa using hN₁)) hN₂
  obtain ⟨V₀, ⟨hV₀_nhds, hV₀_conv⟩, hV₀_sub⟩ :=
    (LocallyConvexSpace.convex_basis_zero ℝ F).mem_iff.mp hV_mem
  have h0_mem : (0 : F) ∈ V₀ := mem_of_mem_nhds hV₀_nhds
  have hx_mem : ∀ᶠ x in 𝓝 x₀, x - x₀ ∈ V₀ :=
    ((continuous_id (X := F)).sub continuous_const).continuousAt.preimage_mem_nhds
      (by simpa using hV₀_nhds)
  refine hx_mem.mono fun x hxV ↦ ?_
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1,
      x₀ + t • (x - x₀) ∈ U ∧ q (directionalDeriv f (x₀ + t • (x - x₀)) (x - x₀)) < ε / 2 := by
    intro t ht
    have ht_mem : t • (x - x₀) ∈ V₀ := by
      simpa using hV₀_conv h0_mem hxV (sub_nonneg.mpr ht.2) ht.1 (by ring)
    simpa [hDf0] using hNsub _ (hV₀_sub ht_mem).1 _ (hV₀_sub hxV).2
  have hmvt : q (f (x₀ + (x - x₀)) - f x₀) ≤ ε / 2 :=
    locallyConvex_mvt hq
      (fun t ht ↦ HasDirectionalDerivAt.hasDirectionalDerivAt_directionalDeriv
        (hdiff _ (hseg t ht).1 _))
      (fun t ht ↦ (hseg t ht).2.le)
  rw [add_sub_cancel] at hmvt
  exact hmvt.trans_lt (half_lt_self hε)

section LocallyConvexProps

variable {G : Type v} [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
  [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] [LocallyConvexSpace ℝ G] [T2Space G]

/-- Every Bastiani $C^k$ map on an open subset of a locally convex space into a locally convex
Hausdorff space is continuous on `U`. -/
theorem ContDiffBastianiOn.continuousOn :
    ∀ {k : ℕ} {F : Type u}
      [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
      [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F]
      {f : F → G} {U : Set F}, ContDiffBastianiOn k f U → IsOpen U → ContinuousOn f U := by
  intro k
  induction k with
  | zero => intro F _ _ _ _ _ _ f U hf _; exact hf
  | succ k ih =>
    intro F _ _ _ _ _ _ f U hf hU
    exact continuousOn_of_contDiffBastianiOn_one hU hf.1 (ih hf.2 (hU.prod isOpen_univ))

/-- Every Bastiani smooth map on an open set is continuous on `U`. -/
theorem ContDiffBastianiSmoothOn.continuousOn {F : Type u}
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F]
    {f : F → G} {U : Set F} (hf : ContDiffBastianiSmoothOn f U) (hU : IsOpen U) :
    ContinuousOn f U := (hf 0).continuousOn hU

/-- Downward monotonicity in smoothness order for `ContDiffBastianiOn` on open domains. -/
theorem ContDiffBastianiOn.of_le :
    ∀ {m n : ℕ} {F : Type u}
      [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
      [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F]
      {f : F → G} {U : Set F},
      m ≤ n → ContDiffBastianiOn n f U → IsOpen U → ContDiffBastianiOn m f U := by
  intro m
  induction m with
  | zero => intro n F _ _ _ _ _ _ f U _ hf hU; exact hf.continuousOn hU
  | succ m ih =>
    intro n F _ _ _ _ _ _ f U hmn hf hU
    cases n with
    | zero => exact (Nat.not_succ_le_zero m hmn).elim
    | succ n => exact ⟨hf.1, ih (Nat.succ_le_succ_iff.mp hmn) hf.2 (hU.prod isOpen_univ)⟩

end LocallyConvexProps

section StructuralProps

variable {G : Type v} [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]

/-- Restriction of `ContDiffBastianiOn` to any subset `V ⊆ U`. -/
theorem ContDiffBastianiOn.mono :
    ∀ {k : ℕ} {F : Type u} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
      {f : F → G} {U V : Set F}, ContDiffBastianiOn k f U → V ⊆ U → ContDiffBastianiOn k f V := by
  intro k
  induction k with
  | zero => intro F _ _ _ f U V hf hVU; exact ContinuousOn.mono hf hVU
  | succ k ih =>
    intro F _ _ _ f U V hf hVU
    exact ⟨fun x hx v ↦ hf.1 x (hVU hx) v, ih hf.2 (Set.prod_mono_left hVU)⟩

/-- Congruence of `ContDiffBastianiOn` for maps agreeing on an open set `U`. -/
theorem ContDiffBastianiOn.congr :
    ∀ {k : ℕ} {F : Type u}
      [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousAdd F] [ContinuousSMul ℝ F]
      {f f₁ : F → G} {U : Set F},
      ContDiffBastianiOn k f U → IsOpen U → Set.EqOn f₁ f U → ContDiffBastianiOn k f₁ U := by
  intro k
  induction k with
  | zero => intro F _ _ _ _ _ f f₁ U hf _ heq; exact ContinuousOn.congr hf heq
  | succ k ih =>
    intro F _ _ _ _ _ f f₁ U hf hU heq
    have hgerm : ∀ x ∈ U, f₁ =ᶠ[𝓝 x] f :=
      fun x hx ↦ Filter.eventuallyEq_of_mem (hU.mem_nhds hx) heq
    refine ⟨fun x hx v ↦ ?_, ih hf.2 (hU.prod isOpen_univ) fun p hp ↦
      directionalDeriv_congr_of_eventuallyEq (hgerm p.1 hp.1)⟩
    obtain ⟨y, hy⟩ := hf.1 x hx v
    exact ⟨y, hy.congr_of_eventuallyEq (hgerm x hx)⟩

/-- Congruence of `ContDiffBastianiSmoothOn` for maps agreeing on an open set `U`. -/
theorem ContDiffBastianiSmoothOn.congr {F : Type u} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [ContinuousAdd F] [ContinuousSMul ℝ F]
    {f f₁ : F → G} {U : Set F} (hf : ContDiffBastianiSmoothOn f U) (hU : IsOpen U)
    (heq : Set.EqOn f₁ f U) : ContDiffBastianiSmoothOn f₁ U := fun k ↦ (hf k).congr hU heq

/-- Locality of `ContDiffBastianiOn`: smoothness on open neighborhoods around every point of `U`
implies smoothness on `U`. -/
theorem ContDiffBastianiOn.of_local :
    ∀ {k : ℕ} {F : Type u} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
      {f : F → G} {U : Set F},
      (∀ x ∈ U, ∃ V, IsOpen V ∧ x ∈ V ∧ ContDiffBastianiOn k f (U ∩ V)) →
        ContDiffBastianiOn k f U := by
  intro k
  induction k with
  | zero => intro F _ _ _ f U hloc; exact continuousOn_of_locally_continuousOn hloc
  | succ k ih =>
    intro F _ _ _ f U hloc
    refine ⟨fun x hx v ↦ ?_, ih fun p hp ↦ ?_⟩
    · obtain ⟨V, _, hxV, hUV⟩ := hloc x hx; exact hUV.1 x ⟨hx, hxV⟩ v
    · obtain ⟨V, hVo, hpV, hUV⟩ := hloc p.1 hp.1
      refine ⟨V ×ˢ Set.univ, hVo.prod isOpen_univ, ⟨hpV, mem_univ p.2⟩, ?_⟩
      rw [Set.prod_inter_prod, Set.inter_univ]; exact hUV.2

section SmoothStructural

variable {F : Type u} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- Restriction of `ContDiffBastianiSmoothOn` to any subset `V ⊆ U`. -/
theorem ContDiffBastianiSmoothOn.mono {f : F → G} {U V : Set F}
    (hf : ContDiffBastianiSmoothOn f U) (hVU : V ⊆ U) : ContDiffBastianiSmoothOn f V :=
  fun k ↦ (hf k).mono hVU

/-- Locality of `ContDiffBastianiSmoothOn` on open covers. -/
theorem ContDiffBastianiSmoothOn.of_local {f : F → G} {U : Set F}
    (hloc : ∀ x ∈ U, ∃ V, IsOpen V ∧ x ∈ V ∧ ContDiffBastianiSmoothOn f (U ∩ V)) :
    ContDiffBastianiSmoothOn f U :=
  fun k ↦ ContDiffBastianiOn.of_local fun x hx ↦
    let ⟨V, hVo, hxV, hUV⟩ := hloc x hx; ⟨V, hVo, hxV, hUV k⟩

/-- A map is Bastiani $C^k$ on a union of open sets if it is Bastiani $C^k$ on each piece. -/
theorem ContDiffBastianiOn.iUnion_of_isOpen {ι : Type*} {k : ℕ} {f : F → G} {V : ι → Set F}
    (hV : ∀ i, IsOpen (V i)) (hf : ∀ i, ContDiffBastianiOn k f (V i)) :
    ContDiffBastianiOn k f (⋃ i, V i) :=
  ContDiffBastianiOn.of_local fun _ hx ↦
    let ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    ⟨V i, hV i, hi, (hf i).mono Set.inter_subset_right⟩

/-- A map is Bastiani smooth on a union of open sets if it is Bastiani smooth on each piece. -/
theorem ContDiffBastianiSmoothOn.iUnion_of_isOpen {ι : Type*} {f : F → G} {V : ι → Set F}
    (hV : ∀ i, IsOpen (V i)) (hf : ∀ i, ContDiffBastianiSmoothOn f (V i)) :
    ContDiffBastianiSmoothOn f (⋃ i, V i) :=
  fun k ↦ ContDiffBastianiOn.iUnion_of_isOpen hV fun i ↦ hf i k

/-- The total directional derivative `(x, v) ↦ directionalDeriv f x v` of a Bastiani smooth map
is Bastiani smooth on `U ×ˢ Set.univ`. -/
theorem ContDiffBastianiSmoothOn.deriv {f : F → G} {U : Set F} (hf : ContDiffBastianiSmoothOn f U) :
    ContDiffBastianiSmoothOn (fun p : F × F ↦ directionalDeriv f p.1 p.2) (U ×ˢ Set.univ) :=
  fun k ↦ (hf (k + 1)).2

end SmoothStructural

end StructuralProps

end BastianiSmoothness

/-! ### Linearity and continuity of `Df(x)` for Bastiani $C^1$ maps -/

section LinearityAndCLM

/-- Scalar homogeneity of `directionalDeriv` in the direction argument when the directional
derivative exists. -/
theorem directionalDeriv_smul_right {F G : Type*} [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [ContinuousConstSMul ℝ G] [T2Space G]
    {f : F → G} {x v : F} (h : ∃ y : G, HasDirectionalDerivAt f y x v) (c : ℝ) :
    directionalDeriv f x (c • v) = c • directionalDeriv f x v :=
  ((HasDirectionalDerivAt.hasDirectionalDerivAt_directionalDeriv h).smul_dir c).directionalDeriv_eq

/-- Continuity of `v ↦ directionalDeriv f x v` for Bastiani $C^1$ maps. -/
theorem continuous_directionalDeriv_dir {F G : Type*}
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
    {f : F → G} {U : Set F} (hf : ContDiffBastianiOn 1 f U) {x : F} (hx : x ∈ U) :
    Continuous (fun v : F ↦ directionalDeriv f x v) := by
  have hcont : ContinuousOn (fun p : F × F ↦ directionalDeriv f p.1 p.2) (U ×ˢ Set.univ) :=
    (contDiffBastianiOn_zero _ _).mp hf.2
  have hmap : Continuous (fun v : F ↦ (x, v)) := continuous_const.prodMk continuous_id
  exact hcont.comp_continuous hmap fun _ ↦ ⟨hx, mem_univ _⟩

section CLM

variable {F G : Type*}
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F]
  [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [ContinuousSMul ℝ G] [LocallyConvexSpace ℝ G] [T2Space G]

/-- Additivity of `directionalDeriv` in the direction argument for Bastiani $C^1$ maps on open
domains into real locally convex Hausdorff spaces. -/
theorem directionalDeriv_add_right {f : F → G} {U : Set F} (hf : ContDiffBastianiOn 1 f U)
    (hU : IsOpen U) {x : F} (hx : x ∈ U) (u v : F) :
    directionalDeriv f x (u + v) = directionalDeriv f x u + directionalDeriv f x v := by
  have h1 : Tendsto (fun s : ℝ ↦ s⁻¹ • (f (x + s • (u + v)) - f (x + s • u)))
      (nhdsWithin 0 {0}ᶜ) (𝓝 (directionalDeriv f x v)) := by
    rw [(PolynormableSpace.withSeminorms ℝ G).tendsto_nhds]
    intro ⟨q, hq⟩ ε hε
    have hcont : ContinuousOn (fun p : F × F ↦ directionalDeriv f p.1 p.2) (U ×ˢ Set.univ) :=
      (contDiffBastianiOn_zero _ _).mp hf.2
    obtain ⟨N₁, hN₁, N₂, hN₂, hNsub⟩ := exists_nhds_prod_deriv_ball hU hcont hx v hq hε
    have hvN₂ : v ∈ N₂ := mem_of_mem_nhds hN₂
    have htube : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), ∀ r ∈ Icc (0 : ℝ) 1, x + s • u + (s * r) • v ∈ N₁ := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun r _ ↦ ?_
      have hc : Continuous (fun z : ℝ × ℝ ↦ x + z.1 • u + (z.1 * z.2) • v) :=
        (continuous_const.add (continuous_fst.smul continuous_const)).add
          ((continuous_fst.mul continuous_snd).smul continuous_const)
      exact hc.continuousAt.preimage_mem_nhds (by simpa using hN₁)
    filter_upwards [nhdsWithin_le_nhds htube, eventually_mem_nhdsWithin] with s hs_tube hs0
    have hs_ne : s ≠ 0 := hs0
    have hpt : ∀ r ∈ Icc (0 : ℝ) 1, (x + s • u) + r • (s • v) ∈ U ∧
        q (directionalDeriv f ((x + s • u) + r • (s • v)) v - directionalDeriv f x v) < ε / 2 :=
      fun r hr ↦ hNsub _ (by simpa [add_assoc, smul_smul, mul_comm] using hs_tube r hr) _ hvN₂
    have hsub : ∀ r ∈ Icc (0 : ℝ) 1,
        q (directionalDeriv f ((x + s • u) + r • (s • v)) (s • v) - s • directionalDeriv f x v) ≤
          |s| * (ε / 2) := fun r hr ↦ by
      rw [directionalDeriv_smul_right (hf.1 _ (hpt r hr).1 v) s, ← smul_sub, map_smul_eq_mul,
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hpt r hr).2.le (abs_nonneg s)
    have hmvt := locallyConvex_mvt_sub (g := f) hq (x₀ := x + s • u) (h₀ := s • v)
      (w := s • directionalDeriv f x v) (M := |s| * (ε / 2))
      (fun r hr ↦ hf.hasDirectionalDerivAt (hpt r hr).1 (s • v)) hsub
    have hsum_pt : (x + s • u) + s • v = x + s • (u + v) := by rw [add_assoc, ← smul_add]
    rw [hsum_pt] at hmvt
    have hrew : s⁻¹ • (f (x + s • (u + v)) - f (x + s • u)) - directionalDeriv f x v =
        s⁻¹ • (f (x + s • (u + v)) - f (x + s • u) - s • directionalDeriv f x v) := by
      simp only [smul_sub, inv_smul_smul₀ hs_ne]
    rw [hrew, map_smul_eq_mul, Real.norm_eq_abs, abs_inv]
    have hsimp : |s|⁻¹ * (|s| * (ε / 2)) = ε / 2 := by
      rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hs_ne), one_mul]
    exact ((mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr (abs_nonneg s))).trans_eq
      hsimp).trans_lt (half_lt_self hε)
  have h12 : Tendsto (fun s : ℝ ↦ s⁻¹ • (f (x + s • (u + v)) - f x))
      (nhdsWithin 0 {0}ᶜ) (𝓝 (directionalDeriv f x v + directionalDeriv f x u)) :=
    (h1.add (hf.hasDirectionalDerivAt hx u)).congr fun s ↦ by
      rw [← smul_add, sub_add_sub_cancel]
  rw [tendsto_nhds_unique (hf.hasDirectionalDerivAt hx (u + v)) h12, add_comm]

/-- Bundled continuous `ℝ`-linear differential `Df(x) : F →L[ℝ] G` of a Bastiani $C^1$ map on an
open domain `U`. -/
noncomputable def bastianiDerivCLM {f : F → G} {U : Set F} (hf : ContDiffBastianiOn 1 f U)
    (hU : IsOpen U) {x : F} (hx : x ∈ U) : F →L[ℝ] G where
  toFun v := directionalDeriv f x v
  map_add' u v := directionalDeriv_add_right hf hU hx u v
  map_smul' c v := directionalDeriv_smul_right (hf.1 x hx v) c
  cont := continuous_directionalDeriv_dir hf hx

/-- Evaluation of `bastianiDerivCLM` is `directionalDeriv`. -/
@[simp, grind =] theorem bastianiDerivCLM_apply {f : F → G} {U : Set F}
    (hf : ContDiffBastianiOn 1 f U) (hU : IsOpen U) {x : F} (hx : x ∈ U) (v : F) :
    bastianiDerivCLM hf hU hx v = directionalDeriv f x v := rfl

end CLM

end LinearityAndCLM

end LocallyConvex

/-! ### Closure of basic maps and the Bastiani $C^k$ / $C^\infty$ chain rule -/

namespace ContinuousLinearMap

open LocallyConvex

/-- Every continuous linear map `L : F →L[ℝ] G` is Bastiani $C^k$ on any set `U`. -/
theorem contDiffBastianiOn :
    ∀ {k : ℕ} {F : Type u} {G : Type v}
      [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
      [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [T2Space G]
      (L : F →L[ℝ] G) (U : Set F), ContDiffBastianiOn k L U := by
  intro k
  induction k with
  | zero => intro F G _ _ _ _ _ _ _ L U; exact L.continuous.continuousOn
  | succ k ih =>
    intro F G _ _ _ _ _ _ _ L U
    refine ⟨fun x _ v ↦ ⟨L v, L.hasDirectionalDerivAt x v⟩, ?_⟩
    have hfun : (fun p : F × F ↦ directionalDeriv L p.1 p.2) =
        L.comp (ContinuousLinearMap.snd ℝ F F) := by ext p; exact L.directionalDeriv_eq p.1 p.2
    rw [hfun]; exact ih (L.comp (ContinuousLinearMap.snd ℝ F F)) (U ×ˢ Set.univ)

/-- Every continuous linear map is Bastiani smooth on any set. -/
theorem contDiffBastianiSmoothOn {F G : Type*}
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [T2Space G]
    (L : F →L[ℝ] G) (U : Set F) : ContDiffBastianiSmoothOn L U := fun _ ↦ L.contDiffBastianiOn U

end ContinuousLinearMap

namespace LocallyConvex

section ChainRuleAndClosure

section BasicSmooth

/-- Constant maps are Bastiani $C^k$ on any set `U`. -/
theorem contDiffBastianiOn_const :
    ∀ {k : ℕ} {F : Type u} {G : Type v}
      [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
      [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [T2Space G]
      (c : G) (U : Set F), ContDiffBastianiOn k (fun _ : F ↦ c) U := by
  intro k
  induction k with
  | zero => intro F G _ _ _ _ _ _ _ c U; exact continuousOn_const
  | succ k ih =>
    intro F G _ _ _ _ _ _ _ c U
    refine ⟨fun x _ v ↦ ⟨0, hasDirectionalDerivAt_const c x v⟩, ?_⟩
    have hfun : (fun p : F × F ↦ directionalDeriv (fun _ : F ↦ c) p.1 p.2) = fun _ ↦ (0 : G) := by
      ext p; exact directionalDeriv_const c p.1 p.2
    rw [hfun]; exact ih (0 : G) (U ×ˢ Set.univ)

/-- Constant maps are Bastiani smooth on any set. -/
theorem contDiffBastianiSmoothOn_const {F G : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [T2Space G]
    (c : G) (U : Set F) : ContDiffBastianiSmoothOn (fun _ : F ↦ c) U :=
  fun _ ↦ contDiffBastianiOn_const c U

/-- The identity map is Bastiani $C^k$ on any set. -/
theorem contDiffBastianiOn_id {k : ℕ} {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [T2Space F] (U : Set F) : ContDiffBastianiOn k (id : F → F) U :=
  (ContinuousLinearMap.id ℝ F).contDiffBastianiOn U

/-- The identity map is Bastiani smooth on any set. -/
theorem contDiffBastianiSmoothOn_id {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [T2Space F] (U : Set F) : ContDiffBastianiSmoothOn (id : F → F) U :=
  fun _ ↦ contDiffBastianiOn_id U

section Projections

variable {F₁ F₂ : Type*} [AddCommGroup F₁] [Module ℝ F₁] [TopologicalSpace F₁]
  [AddCommGroup F₂] [Module ℝ F₂] [TopologicalSpace F₂]

/-- The first projection `Prod.fst` is Bastiani $C^k$ on any set. -/
theorem contDiffBastianiOn_fst [T2Space F₁] {k : ℕ} (U : Set (F₁ × F₂)) :
    ContDiffBastianiOn k (Prod.fst : F₁ × F₂ → F₁) U :=
  (ContinuousLinearMap.fst ℝ F₁ F₂).contDiffBastianiOn U

/-- The first projection `Prod.fst` is Bastiani smooth on any set. -/
theorem contDiffBastianiSmoothOn_fst [T2Space F₁] (U : Set (F₁ × F₂)) :
    ContDiffBastianiSmoothOn (Prod.fst : F₁ × F₂ → F₁) U := fun _ ↦ contDiffBastianiOn_fst U

/-- The second projection `Prod.snd` is Bastiani $C^k$ on any set. -/
theorem contDiffBastianiOn_snd [T2Space F₂] {k : ℕ} (U : Set (F₁ × F₂)) :
    ContDiffBastianiOn k (Prod.snd : F₁ × F₂ → F₂) U :=
  (ContinuousLinearMap.snd ℝ F₁ F₂).contDiffBastianiOn U

/-- The second projection `Prod.snd` is Bastiani smooth on any set. -/
theorem contDiffBastianiSmoothOn_snd [T2Space F₂] (U : Set (F₁ × F₂)) :
    ContDiffBastianiSmoothOn (Prod.snd : F₁ × F₂ → F₂) U := fun _ ↦ contDiffBastianiOn_snd U

end Projections

/-- Pairing two Bastiani $C^k$ maps on an open set is Bastiani $C^k$. -/
theorem ContDiffBastianiOn.prodMk :
    ∀ {k : ℕ} {F : Type u} {G₁ : Type v} {G₂ : Type w}
      [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousAdd F] [ContinuousSMul ℝ F]
      [AddCommGroup G₁] [Module ℝ G₁] [TopologicalSpace G₁] [T2Space G₁]
      [AddCommGroup G₂] [Module ℝ G₂] [TopologicalSpace G₂] [T2Space G₂]
      {f₁ : F → G₁} {f₂ : F → G₂} {U : Set F},
      ContDiffBastianiOn k f₁ U → ContDiffBastianiOn k f₂ U → IsOpen U →
        ContDiffBastianiOn k (fun x ↦ (f₁ x, f₂ x)) U := by
  intro k
  induction k with
  | zero =>
    intro F G₁ G₂ _ _ _ _ _ _ _ _ _ _ _ _ _ f₁ f₂ U hf₁ hf₂ _; exact ContinuousOn.prodMk hf₁ hf₂
  | succ k ih =>
    intro F G₁ G₂ _ _ _ _ _ _ _ _ _ _ _ _ _ f₁ f₂ U hf₁ hf₂ hU
    refine ⟨fun x hx v ↦ ⟨(directionalDeriv f₁ x v, directionalDeriv f₂ x v),
      (hf₁.hasDirectionalDerivAt hx v).prodMk (hf₂.hasDirectionalDerivAt hx v)⟩, ?_⟩
    refine (ih hf₁.2 hf₂.2 (hU.prod isOpen_univ)).congr (hU.prod isOpen_univ) fun p hp ↦ ?_
    exact ((hf₁.hasDirectionalDerivAt hp.1 p.2).prodMk
      (hf₂.hasDirectionalDerivAt hp.1 p.2)).directionalDeriv_eq

/-- Pairing two Bastiani smooth maps on an open set is Bastiani smooth. -/
theorem ContDiffBastianiSmoothOn.prodMk {F G₁ G₂ : Type*}
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousAdd F] [ContinuousSMul ℝ F]
    [AddCommGroup G₁] [Module ℝ G₁] [TopologicalSpace G₁] [T2Space G₁]
    [AddCommGroup G₂] [Module ℝ G₂] [TopologicalSpace G₂] [T2Space G₂]
    {f₁ : F → G₁} {f₂ : F → G₂} {U : Set F}
    (hf₁ : ContDiffBastianiSmoothOn f₁ U) (hf₂ : ContDiffBastianiSmoothOn f₂ U) (hU : IsOpen U) :
    ContDiffBastianiSmoothOn (fun x ↦ (f₁ x, f₂ x)) U := fun k ↦ (hf₁ k).prodMk (hf₂ k) hU

/-- Precomposing a Bastiani $C^k$ map on an open set with a continuous linear map preserves
Bastiani $C^k$ smoothness on the preimage. -/
theorem ContDiffBastianiOn.comp_clm_right :
    ∀ {k : ℕ} {E : Type u} {F : Type v} {G : Type w}
      [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
      [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
      [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [T2Space G]
      {f : F → G} {U : Set F},
      ContDiffBastianiOn k f U → IsOpen U → ∀ L : E →L[ℝ] F,
        ContDiffBastianiOn k (f ∘ L) (L ⁻¹' U) := by
  intro k
  induction k with
  | zero =>
    intro E F G _ _ _ _ _ _ _ _ _ _ _ _ f U hf _ L
    exact hf.comp L.continuous.continuousOn (Set.mapsTo_preimage _ _)
  | succ k ih =>
    intro E F G _ _ _ _ _ _ _ _ _ _ _ _ f U hf hU L
    have hLU : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
    refine ⟨fun x hx v ↦ ⟨directionalDeriv f (L x) (L v),
      (hf.hasDirectionalDerivAt hx (L v)).comp_clm_right L⟩, ?_⟩
    let LL : E × E →L[ℝ] F × F := L.prodMap L
    have hpre : LL ⁻¹' (U ×ˢ Set.univ) = (L ⁻¹' U) ×ˢ Set.univ := by ext p; simp [LL]
    have hIH := ih hf.2 (hU.prod isOpen_univ) LL
    rw [hpre] at hIH
    refine hIH.congr (hLU.prod isOpen_univ) fun p hp ↦ ?_
    exact ((hf.hasDirectionalDerivAt hp.1 (L p.2)).comp_clm_right L).directionalDeriv_eq

/-- Precomposing a Bastiani smooth map on an open set with a continuous linear map is Bastiani
smooth on the preimage. -/
theorem ContDiffBastianiSmoothOn.comp_clm_right {E F G : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [T2Space G]
    {f : F → G} {U : Set F} (hf : ContDiffBastianiSmoothOn f U) (hU : IsOpen U)
    (L : E →L[ℝ] F) : ContDiffBastianiSmoothOn (f ∘ L) (L ⁻¹' U) :=
  fun k ↦ (hf k).comp_clm_right hU L

/-- Postcomposing a Bastiani $C^k$ map on an open set with a continuous linear map is Bastiani
$C^k$. -/
theorem ContDiffBastianiOn.clm_comp :
    ∀ {k : ℕ} {F : Type u} {G : Type v} {H : Type w}
      [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousAdd F] [ContinuousSMul ℝ F]
      [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
      [AddCommGroup H] [Module ℝ H] [TopologicalSpace H] [T2Space H]
      {f : F → G} {U : Set F},
      ContDiffBastianiOn k f U → IsOpen U → ∀ L : G →L[ℝ] H,
        ContDiffBastianiOn k (fun x ↦ L (f x)) U := by
  intro k
  induction k with
  | zero =>
    intro F G H _ _ _ _ _ _ _ _ _ _ _ _ f U hf _ L; exact L.continuous.comp_continuousOn hf
  | succ k ih =>
    intro F G H _ _ _ _ _ _ _ _ _ _ _ _ f U hf hU L
    refine ⟨fun x hx v ↦ ⟨L (directionalDeriv f x v), (hf.hasDirectionalDerivAt hx v).clm_comp L⟩,
      ?_⟩
    refine (ih hf.2 (hU.prod isOpen_univ) L).congr (hU.prod isOpen_univ) fun p hp ↦ ?_
    exact ((hf.hasDirectionalDerivAt hp.1 p.2).clm_comp L).directionalDeriv_eq

/-- Postcomposing a Bastiani smooth map on an open set with a continuous linear map is Bastiani
smooth. -/
theorem ContDiffBastianiSmoothOn.clm_comp {F G H : Type*}
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousAdd F] [ContinuousSMul ℝ F]
    [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
    [AddCommGroup H] [Module ℝ H] [TopologicalSpace H] [T2Space H]
    {f : F → G} {U : Set F} (hf : ContDiffBastianiSmoothOn f U) (hU : IsOpen U)
    (L : G →L[ℝ] H) : ContDiffBastianiSmoothOn (fun x ↦ L (f x)) U :=
  fun k ↦ (hf k).clm_comp hU L

section AlgebraicOps

variable {F G : Type*}
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousAdd F] [ContinuousSMul ℝ F]
  [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [T2Space G]

/-- Sum of two Bastiani $C^k$ maps on an open set. -/
theorem ContDiffBastianiOn.add [ContinuousAdd G] {k : ℕ} {f₁ f₂ : F → G} {U : Set F}
    (hf₁ : ContDiffBastianiOn k f₁ U) (hf₂ : ContDiffBastianiOn k f₂ U) (hU : IsOpen U) :
    ContDiffBastianiOn k (fun x ↦ f₁ x + f₂ x) U :=
  (hf₁.prodMk hf₂ hU).clm_comp hU (ContinuousLinearMap.fst ℝ G G + ContinuousLinearMap.snd ℝ G G)

/-- Sum of two Bastiani smooth maps on an open set. -/
theorem ContDiffBastianiSmoothOn.add [ContinuousAdd G] {f₁ f₂ : F → G} {U : Set F}
    (hf₁ : ContDiffBastianiSmoothOn f₁ U) (hf₂ : ContDiffBastianiSmoothOn f₂ U) (hU : IsOpen U) :
    ContDiffBastianiSmoothOn (fun x ↦ f₁ x + f₂ x) U := fun k ↦ (hf₁ k).add (hf₂ k) hU

/-- Difference of two Bastiani $C^k$ maps on an open set. -/
theorem ContDiffBastianiOn.sub [IsTopologicalAddGroup G] {k : ℕ} {f₁ f₂ : F → G} {U : Set F}
    (hf₁ : ContDiffBastianiOn k f₁ U) (hf₂ : ContDiffBastianiOn k f₂ U) (hU : IsOpen U) :
    ContDiffBastianiOn k (fun x ↦ f₁ x - f₂ x) U :=
  (hf₁.prodMk hf₂ hU).clm_comp hU (ContinuousLinearMap.fst ℝ G G - ContinuousLinearMap.snd ℝ G G)

/-- Difference of two Bastiani smooth maps on an open set. -/
theorem ContDiffBastianiSmoothOn.sub [IsTopologicalAddGroup G] {f₁ f₂ : F → G} {U : Set F}
    (hf₁ : ContDiffBastianiSmoothOn f₁ U) (hf₂ : ContDiffBastianiSmoothOn f₂ U) (hU : IsOpen U) :
    ContDiffBastianiSmoothOn (fun x ↦ f₁ x - f₂ x) U := fun k ↦ (hf₁ k).sub (hf₂ k) hU

/-- Constant scalar multiple of a Bastiani $C^k$ map on an open set. -/
theorem ContDiffBastianiOn.const_smul [ContinuousConstSMul ℝ G] {k : ℕ} {f : F → G} {U : Set F}
    (hf : ContDiffBastianiOn k f U) (hU : IsOpen U) (c : ℝ) :
    ContDiffBastianiOn k (fun x ↦ c • f x) U := hf.clm_comp hU (c • ContinuousLinearMap.id ℝ G)

/-- Constant scalar multiple of a Bastiani smooth map on an open set. -/
theorem ContDiffBastianiSmoothOn.const_smul [ContinuousConstSMul ℝ G] {f : F → G} {U : Set F}
    (hf : ContDiffBastianiSmoothOn f U) (hU : IsOpen U) (c : ℝ) :
    ContDiffBastianiSmoothOn (fun x ↦ c • f x) U := fun k ↦ (hf k).const_smul hU c

/-- Negation of a Bastiani $C^k$ map on an open set. -/
theorem ContDiffBastianiOn.neg [ContinuousConstSMul ℝ G] {k : ℕ} {f : F → G} {U : Set F}
    (hf : ContDiffBastianiOn k f U) (hU : IsOpen U) : ContDiffBastianiOn k (fun x ↦ -f x) U :=
  (hf.const_smul hU (-1)).congr hU fun x _ ↦ (neg_one_smul ℝ (f x)).symm

/-- Negation of a Bastiani smooth map on an open set. -/
theorem ContDiffBastianiSmoothOn.neg [ContinuousConstSMul ℝ G] {f : F → G} {U : Set F}
    (hf : ContDiffBastianiSmoothOn f U) (hU : IsOpen U) :
    ContDiffBastianiSmoothOn (fun x ↦ -f x) U := fun k ↦ (hf k).neg hU

end AlgebraicOps

end BasicSmooth

section ChainRule

/-- **Bastiani $C^1$ chain rule**: if `f : F → G` has directional derivative `y` at `x` in
direction `v`, and `g : G → H` is Bastiani $C^1$ on an open set `V` containing `f x`, then
`g ∘ f` has directional derivative `directionalDeriv g (f x) y` at `x` in direction `v`. -/
theorem HasDirectionalDerivAt.comp {F G H : Type*}
    [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [ContinuousSMul ℝ G]
    [AddCommGroup H] [Module ℝ H] [TopologicalSpace H] [IsTopologicalAddGroup H]
    [ContinuousSMul ℝ H] [LocallyConvexSpace ℝ H] [T2Space H]
    {g : G → H} {V : Set G} {f : F → G} {y : G} {x v : F}
    (hg : ContDiffBastianiOn 1 g V) (hV : IsOpen V)
    (hf : HasDirectionalDerivAt f y x v) (hfx : f x ∈ V) :
    HasDirectionalDerivAt (g ∘ f) (directionalDeriv g (f x) y) x v := by
  rw [hasDirectionalDerivAt_def, (PolynormableSpace.withSeminorms ℝ H).tendsto_nhds]
  intro ⟨q, hq⟩ ε hε
  have hcont : ContinuousOn (fun p : G × G ↦ directionalDeriv g p.1 p.2) (V ×ˢ Set.univ) :=
    (contDiffBastianiOn_zero _ _).mp hg.2
  obtain ⟨N₁, hN₁, N₂, hN₂, hNsub⟩ := exists_nhds_prod_deriv_ball hV hcont hfx y hq hε
  have hsmul_nhds : (fun p : ℝ × G ↦ f x + p.1 • p.2) ⁻¹' N₁ ∈ 𝓝 ((0 : ℝ), y) :=
    (continuous_const.add (continuous_fst.smul continuous_snd)).continuousAt.preimage_mem_nhds
      (by simpa using hN₁)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hsmul_nhds
  obtain ⟨A, hA, B, hB, hABsub⟩ := hsmul_nhds
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hA
  let r : ℝ → G := fun s ↦ s⁻¹ • (f (x + s • v) - f x)
  have hr_tend : Tendsto r (nhdsWithin 0 {0}ᶜ) (𝓝 y) := hf
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ_pos),
    eventually_mem_nhdsWithin, hr_tend.eventually (Filter.inter_mem hB hN₂)] with
    s hs_ball hs0 hr_mem
  have hs_ne : s ≠ 0 := hs0
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, f x + t • (f (x + s • v) - f x) ∈ V ∧
      q (directionalDeriv g (f x + t • (f (x + s • v) - f x)) (f (x + s • v) - f x) -
        s • directionalDeriv g (f x) y) ≤ |s| * (ε / 2) := by
    intro t ht
    have hst_ball : s * t ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs_ball ⊢; rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg s)
        (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)).trans_lt hs_ball
    have hsr : f (x + s • v) - f x = s • r s := by dsimp only [r]; rw [smul_inv_smul₀ hs_ne]
    have hfxt : f x + t • (f (x + s • v) - f x) = f x + (s * t) • r s := by
      rw [hsr, smul_smul, mul_comm t s]
    have hmemN₁ : f x + t • (f (x + s • v) - f x) ∈ N₁ := by
      rw [hfxt]; exact hABsub (Set.mk_mem_prod (hδ_sub hst_ball) hr_mem.1)
    have hprop := hNsub _ hmemN₁ _ hr_mem.2
    refine ⟨hprop.1, ?_⟩
    have hsmul_g := directionalDeriv_smul_right (hg.1 _ hprop.1 (r s)) s
    rw [← hsr] at hsmul_g
    rw [hsmul_g, ← smul_sub, map_smul_eq_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hprop.2.le (abs_nonneg s)
  have hmvt := locallyConvex_mvt_sub (g := g) hq (x₀ := f x) (h₀ := f (x + s • v) - f x)
    (w := s • directionalDeriv g (f x) y) (M := |s| * (ε / 2))
    (fun t ht ↦ hg.hasDirectionalDerivAt (hseg t ht).1 _) (fun t ht ↦ (hseg t ht).2)
  rw [add_sub_cancel] at hmvt
  have hrew : s⁻¹ • ((g ∘ f) (x + s • v) - (g ∘ f) x) - directionalDeriv g (f x) y =
      s⁻¹ • (g (f (x + s • v)) - g (f x) - s • directionalDeriv g (f x) y) := by
    simp only [Function.comp_def, smul_sub, inv_smul_smul₀ hs_ne]
  rw [hrew, map_smul_eq_mul, Real.norm_eq_abs, abs_inv]
  have hsimp : |s|⁻¹ * (|s| * (ε / 2)) = ε / 2 := by
    rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hs_ne), one_mul]
  exact ((mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr (abs_nonneg s))).trans_eq
    hsimp).trans_lt (half_lt_self hε)

section CompH

variable {H : Type w} [AddCommGroup H] [Module ℝ H] [TopologicalSpace H]
  [IsTopologicalAddGroup H] [ContinuousSMul ℝ H] [LocallyConvexSpace ℝ H] [T2Space H]

/-- **Bastiani $C^k$ chain rule**: composition of Bastiani $C^k$ maps on open subsets of real
locally convex Hausdorff spaces is Bastiani $C^k$. -/
theorem ContDiffBastianiOn.comp :
    ∀ {k : ℕ} {F : Type u} {G : Type v}
      [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
      [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F]
      [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [IsTopologicalAddGroup G]
      [ContinuousSMul ℝ G] [LocallyConvexSpace ℝ G] [T2Space G]
      {g : G → H} {f : F → G} {V : Set G} {U : Set F},
      ContDiffBastianiOn k g V → ContDiffBastianiOn k f U →
        IsOpen V → IsOpen U → Set.MapsTo f U V → ContDiffBastianiOn k (g ∘ f) U := by
  intro k
  induction k with
  | zero =>
    intro F G _ _ _ _ _ _ _ _ _ _ _ _ _ g f V U hg hf _ _ hmaps
    exact ContinuousOn.comp hg hf hmaps
  | succ k ih =>
    intro F G _ _ _ _ _ _ _ _ _ _ _ _ _ g f V U hg hf hV hU hmaps
    have hg1 : ContDiffBastianiOn 1 g V := hg.of_le (Nat.succ_le_succ (Nat.zero_le k)) hV
    have hf_le : ContDiffBastianiOn k f U := hf.of_le (Nat.le_succ k) hU
    refine ⟨fun x hx v ↦ ⟨directionalDeriv g (f x) (directionalDeriv f x v),
      (hf.hasDirectionalDerivAt hx v).comp hg1 hV (hmaps hx)⟩, ?_⟩
    have hpre : (ContinuousLinearMap.fst ℝ F F) ⁻¹' U = U ×ˢ Set.univ := by ext p; simp
    have hΦ_fst : ContDiffBastianiOn k (f ∘ ContinuousLinearMap.fst ℝ F F) (U ×ˢ Set.univ) := by
      rw [← hpre]; exact hf_le.comp_clm_right hU (ContinuousLinearMap.fst ℝ F F)
    have hcomp := ih hg.2 (hΦ_fst.prodMk hf.2 (hU.prod isOpen_univ))
      (hV.prod isOpen_univ) (hU.prod isOpen_univ) (fun p hp ↦ ⟨hmaps hp.1, mem_univ _⟩)
    refine hcomp.congr (hU.prod isOpen_univ) fun p hp ↦ ?_
    exact ((hf.hasDirectionalDerivAt hp.1 p.2).comp hg1 hV (hmaps hp.1)).directionalDeriv_eq

/-- **Bastiani $C^\infty$ chain rule**: composition of Bastiani smooth maps on open domains is
Bastiani smooth. -/
theorem ContDiffBastianiSmoothOn.comp {F G : Type*}
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F]
    [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [ContinuousSMul ℝ G] [LocallyConvexSpace ℝ G] [T2Space G]
    {g : G → H} {f : F → G} {V : Set G} {U : Set F}
    (hg : ContDiffBastianiSmoothOn g V) (hf : ContDiffBastianiSmoothOn f U)
    (hV : IsOpen V) (hU : IsOpen U) (hmaps : Set.MapsTo f U V) :
    ContDiffBastianiSmoothOn (g ∘ f) U := fun k ↦ (hg k).comp (hf k) hV hU hmaps

end CompH

end ChainRule

end ChainRuleAndClosure

/-! ### Continuous bilinear maps, scalar multiplication, and normed-space bridge -/

section BilinearAndBridge

section BilinearUniv

variable {F₁ F₂ G : Type*}
  [AddCommGroup F₁] [Module ℝ F₁] [TopologicalSpace F₁] [ContinuousAdd F₁] [ContinuousSMul ℝ F₁]
  [AddCommGroup F₂] [Module ℝ F₂] [TopologicalSpace F₂] [ContinuousAdd F₂] [ContinuousSMul ℝ F₂]
  [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [ContinuousAdd G] [ContinuousSMul ℝ G]
  [T2Space G]

private lemma contDiffBastianiOn_bilinear_univ (k : ℕ) (B : F₁ →ₗ[ℝ] F₂ →ₗ[ℝ] G)
    (hB : Continuous (fun p : F₁ × F₂ ↦ B p.1 p.2)) :
    ContDiffBastianiOn k (fun p : F₁ × F₂ ↦ B p.1 p.2) Set.univ := by
  induction k with
  | zero => exact hB.continuousOn
  | succ k ih =>
    refine ⟨fun x _ v ↦ ⟨B x.1 v.2 + B v.1 x.2, HasDirectionalDerivAt.bilinear B x v⟩, ?_⟩
    let L₁ : (F₁ × F₂) × (F₁ × F₂) →L[ℝ] F₁ × F₂ :=
      ((ContinuousLinearMap.fst ℝ F₁ F₂).comp (ContinuousLinearMap.fst ℝ _ _)).prod
        ((ContinuousLinearMap.snd ℝ F₁ F₂).comp (ContinuousLinearMap.snd ℝ _ _))
    let L₂ : (F₁ × F₂) × (F₁ × F₂) →L[ℝ] F₁ × F₂ :=
      ((ContinuousLinearMap.fst ℝ F₁ F₂).comp (ContinuousLinearMap.snd ℝ _ _)).prod
        ((ContinuousLinearMap.snd ℝ F₁ F₂).comp (ContinuousLinearMap.fst ℝ _ _))
    have hc₁ : ContDiffBastianiOn k ((fun p : F₁ × F₂ ↦ B p.1 p.2) ∘ L₁) Set.univ := by
      simpa only [Set.preimage_univ] using ih.comp_clm_right isOpen_univ L₁
    have hc₂ : ContDiffBastianiOn k ((fun p : F₁ × F₂ ↦ B p.1 p.2) ∘ L₂) Set.univ := by
      simpa only [Set.preimage_univ] using ih.comp_clm_right isOpen_univ L₂
    have hsum : ContDiffBastianiOn k (fun q : (F₁ × F₂) × (F₁ × F₂) ↦
        ((fun p : F₁ × F₂ ↦ B p.1 p.2) ∘ L₁) q + ((fun p : F₁ × F₂ ↦ B p.1 p.2) ∘ L₂) q)
        (Set.univ ×ˢ Set.univ) := by
      rw [Set.univ_prod_univ]; exact hc₁.add hc₂ isOpen_univ
    refine hsum.congr (isOpen_univ.prod isOpen_univ) fun q _ ↦ ?_
    exact (HasDirectionalDerivAt.bilinear B q.1 q.2).directionalDeriv_eq

/-- Every continuous `ℝ`-bilinear map `F₁ × F₂ → G` is Bastiani $C^k$ on any set `U`. -/
theorem contDiffBastianiOn_bilinear {k : ℕ} (B : F₁ →ₗ[ℝ] F₂ →ₗ[ℝ] G)
    (hB : Continuous (fun p : F₁ × F₂ ↦ B p.1 p.2)) (U : Set (F₁ × F₂)) :
    ContDiffBastianiOn k (fun p : F₁ × F₂ ↦ B p.1 p.2) U :=
  (contDiffBastianiOn_bilinear_univ k B hB).mono (Set.subset_univ U)

/-- Every continuous `ℝ`-bilinear map `F₁ × F₂ → G` is Bastiani smooth on any set `U`. -/
theorem contDiffBastianiSmoothOn_bilinear (B : F₁ →ₗ[ℝ] F₂ →ₗ[ℝ] G)
    (hB : Continuous (fun p : F₁ × F₂ ↦ B p.1 p.2)) (U : Set (F₁ × F₂)) :
    ContDiffBastianiSmoothOn (fun p : F₁ × F₂ ↦ B p.1 p.2) U :=
  fun _ ↦ contDiffBastianiOn_bilinear B hB U

end BilinearUniv

section BilinearComp

variable {E F₁ F₂ G : Type*}
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
  [AddCommGroup F₁] [Module ℝ F₁] [TopologicalSpace F₁] [IsTopologicalAddGroup F₁]
  [ContinuousSMul ℝ F₁] [LocallyConvexSpace ℝ F₁] [T2Space F₁]
  [AddCommGroup F₂] [Module ℝ F₂] [TopologicalSpace F₂] [IsTopologicalAddGroup F₂]
  [ContinuousSMul ℝ F₂] [LocallyConvexSpace ℝ F₂] [T2Space F₂]
  [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [ContinuousSMul ℝ G] [LocallyConvexSpace ℝ G] [T2Space G]

/-- Pairing two Bastiani $C^k$ maps through a continuous bilinear map on an open set is Bastiani
$C^k$. -/
theorem ContDiffBastianiOn.bilinear {k : ℕ} (B : F₁ →ₗ[ℝ] F₂ →ₗ[ℝ] G)
    (hB : Continuous (fun p : F₁ × F₂ ↦ B p.1 p.2)) {f₁ : E → F₁} {f₂ : E → F₂} {U : Set E}
    (hf₁ : ContDiffBastianiOn k f₁ U) (hf₂ : ContDiffBastianiOn k f₂ U) (hU : IsOpen U) :
    ContDiffBastianiOn k (fun x ↦ B (f₁ x) (f₂ x)) U :=
  (contDiffBastianiOn_bilinear B hB Set.univ).comp (hf₁.prodMk hf₂ hU) isOpen_univ hU
    (Set.mapsTo_univ _ _)

/-- Pairing two Bastiani smooth maps through a continuous bilinear map on an open set is Bastiani
smooth. -/
theorem ContDiffBastianiSmoothOn.bilinear (B : F₁ →ₗ[ℝ] F₂ →ₗ[ℝ] G)
    (hB : Continuous (fun p : F₁ × F₂ ↦ B p.1 p.2)) {f₁ : E → F₁} {f₂ : E → F₂} {U : Set E}
    (hf₁ : ContDiffBastianiSmoothOn f₁ U) (hf₂ : ContDiffBastianiSmoothOn f₂ U) (hU : IsOpen U) :
    ContDiffBastianiSmoothOn (fun x ↦ B (f₁ x) (f₂ x)) U :=
  fun k ↦ (hf₁ k).bilinear B hB (hf₂ k) hU

end BilinearComp

section SmulUniv

variable {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [ContinuousAdd F] [ContinuousSMul ℝ F] [T2Space F]

/-- Scalar multiplication `(c, v) ↦ c • v` on `ℝ × F` is Bastiani $C^k$ on any set. -/
theorem contDiffBastianiOn_smul {k : ℕ} (U : Set (ℝ × F)) :
    ContDiffBastianiOn k (fun p : ℝ × F ↦ p.1 • p.2) U :=
  contDiffBastianiOn_bilinear (LinearMap.lsmul ℝ F) continuous_smul U

/-- Scalar multiplication `(c, v) ↦ c • v` on `ℝ × F` is Bastiani smooth on any set. -/
theorem contDiffBastianiSmoothOn_smul (U : Set (ℝ × F)) :
    ContDiffBastianiSmoothOn (fun p : ℝ × F ↦ p.1 • p.2) U := fun _ ↦ contDiffBastianiOn_smul U

end SmulUniv

section SmulAndMul

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

/-- Scalar product `x ↦ c x • f x` of Bastiani $C^k$ maps on an open set is Bastiani $C^k$. -/
theorem ContDiffBastianiOn.smul {k : ℕ} {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    [LocallyConvexSpace ℝ F] [T2Space F] {c : E → ℝ} {f : E → F} {U : Set E}
    (hc : ContDiffBastianiOn k c U) (hf : ContDiffBastianiOn k f U) (hU : IsOpen U) :
    ContDiffBastianiOn k (fun x ↦ c x • f x) U :=
  hc.bilinear (LinearMap.lsmul ℝ F) continuous_smul hf hU

/-- Scalar product `x ↦ c x • f x` of Bastiani smooth maps on an open set is Bastiani smooth. -/
theorem ContDiffBastianiSmoothOn.smul {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    [LocallyConvexSpace ℝ F] [T2Space F] {c : E → ℝ} {f : E → F} {U : Set E}
    (hc : ContDiffBastianiSmoothOn c U) (hf : ContDiffBastianiSmoothOn f U) (hU : IsOpen U) :
    ContDiffBastianiSmoothOn (fun x ↦ c x • f x) U := fun k ↦ (hc k).smul (hf k) hU

/-- Product `x ↦ f₁ x * f₂ x` of `ℝ`-valued Bastiani $C^k$ maps on an open set is Bastiani
$C^k$. -/
theorem ContDiffBastianiOn.mul {k : ℕ} {f₁ f₂ : E → ℝ} {U : Set E}
    (hf₁ : ContDiffBastianiOn k f₁ U) (hf₂ : ContDiffBastianiOn k f₂ U) (hU : IsOpen U) :
    ContDiffBastianiOn k (fun x ↦ f₁ x * f₂ x) U := hf₁.smul hf₂ hU

/-- Product `x ↦ f₁ x * f₂ x` of `ℝ`-valued Bastiani smooth maps on an open set is Bastiani
smooth. -/
theorem ContDiffBastianiSmoothOn.mul {f₁ f₂ : E → ℝ} {U : Set E}
    (hf₁ : ContDiffBastianiSmoothOn f₁ U) (hf₂ : ContDiffBastianiSmoothOn f₂ U) (hU : IsOpen U) :
    ContDiffBastianiSmoothOn (fun x ↦ f₁ x * f₂ x) U := fun k ↦ (hf₁ k).mul (hf₂ k) hU

end SmulAndMul

end BilinearAndBridge

end LocallyConvex

namespace HasFDerivAt

open LocallyConvex

/-- A Fréchet derivative `HasFDerivAt f L x` between real normed spaces yields a directional
derivative `L v` in every direction `v`. -/
theorem hasDirectionalDerivAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {L : E →L[ℝ] F} {x : E} (hf : HasFDerivAt f L x) (v : E) :
    HasDirectionalDerivAt f (L v) x v := (hf.hasLineDerivAt v).tendsto_slope_zero

end HasFDerivAt

namespace ContDiffOn

open LocallyConvex

/-- Mathlib `ContDiffOn ℝ k f U` on an open subset of a real normed space implies Bastiani $C^k$
smoothness `ContDiffBastianiOn k f U`. -/
theorem contDiffBastianiOn :
    ∀ {k : ℕ} {E : Type u} {F : Type v}
      [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
      {f : E → F} {U : Set E}, ContDiffOn ℝ k f U → IsOpen U → ContDiffBastianiOn k f U := by
  intro k
  induction k with
  | zero => intro E F _ _ _ _ f U hf _; exact hf.continuousOn
  | succ k ih =>
    intro E F _ _ _ _ f U hf hU
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU] at hf
    obtain ⟨hdiff, -, hfderiv⟩ := hf
    refine ⟨fun x hx v ↦ ⟨fderiv ℝ f x v,
      ((hdiff x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt.hasDirectionalDerivAt v⟩, ?_⟩
    have hfd_apply : ContDiffOn ℝ k (fun p : E × E ↦ fderiv ℝ f p.1 p.2) (U ×ˢ Set.univ) :=
      (hfderiv.comp contDiffOn_fst (Set.prod_subset_preimage_fst _ _)).clm_apply contDiffOn_snd
    refine (ih hfd_apply (hU.prod isOpen_univ)).congr (hU.prod isOpen_univ) fun p hp ↦ ?_
    exact (((hdiff p.1 hp.1).differentiableAt
      (hU.mem_nhds hp.1)).hasFDerivAt.hasDirectionalDerivAt p.2).directionalDeriv_eq

section BridgeCorollaries

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {U : Set E}

/-- Mathlib `ContDiffOn ℝ n f U` on an open set implies `ContDiffBastianiOn k f U` whenever
`(k : ℕ∞ω) ≤ n`. -/
theorem contDiffBastianiOn_of_le {k : ℕ} {n : ℕ∞ω} (hf : ContDiffOn ℝ n f U)
    (hU : IsOpen U) (hk : (k : ℕ∞ω) ≤ n) : ContDiffBastianiOn k f U :=
  (hf.of_le hk).contDiffBastianiOn hU

/-- Mathlib `ContDiffOn ℝ ∞ f U` on an open subset of a real normed space implies
`ContDiffBastianiSmoothOn f U`. -/
theorem contDiffBastianiSmoothOn (hf : ContDiffOn ℝ ∞ f U) (hU : IsOpen U) :
    ContDiffBastianiSmoothOn f U := fun _ ↦ hf.contDiffBastianiOn_of_le hU (mod_cast le_top)

/-- Mathlib `ContDiffOn ℝ ⊤ f U` (`C^ω`) on an open subset of a real normed space implies
`ContDiffBastianiSmoothOn f U`. -/
theorem contDiffBastianiSmoothOn_top (hf : ContDiffOn ℝ ⊤ f U) (hU : IsOpen U) :
    ContDiffBastianiSmoothOn f U := (hf.of_le le_top).contDiffBastianiSmoothOn hU

end BridgeCorollaries

end ContDiffOn

namespace LocallyConvex

/-! ### Nontrivial positive and negative witnesses -/

section Witnesses

/-- Positive nontrivial witness: `f (x, y) = x * y + x * x` on `ℝ × ℝ` is Bastiani smooth
(`ContDiffBastianiSmoothOn`) on `Set.univ`, with nonvanishing derivative `Df(1, 2)(3, 4) = 16`. -/
theorem contDiffBastianiSmoothOn_prodMul_add_sq_witness :
    Nontrivial (ℝ × ℝ) ∧
      ∃ (hf : ContDiffBastianiSmoothOn (fun p : ℝ × ℝ ↦ p.1 * p.2 + p.1 * p.1) Set.univ),
        bastianiDerivCLM (hf 1) isOpen_univ (Set.mem_univ ((1 : ℝ), (2 : ℝ)))
          ((3 : ℝ), (4 : ℝ)) = 16 := by
  have hf1 : ContDiffBastianiSmoothOn (fun p : ℝ × ℝ ↦ p.1 * p.2) Set.univ :=
    (contDiffBastianiSmoothOn_fst Set.univ).mul (contDiffBastianiSmoothOn_snd Set.univ) isOpen_univ
  have hf2 : ContDiffBastianiSmoothOn (fun p : ℝ × ℝ ↦ p.1 * p.1) Set.univ :=
    (contDiffBastianiSmoothOn_fst Set.univ).mul (contDiffBastianiSmoothOn_fst Set.univ) isOpen_univ
  have hf : ContDiffBastianiSmoothOn (fun p : ℝ × ℝ ↦ p.1 * p.2 + p.1 * p.1) Set.univ :=
    hf1.add hf2 isOpen_univ
  refine ⟨inferInstance, hf, ?_⟩
  have h1 : HasDirectionalDerivAt (fun p : ℝ × ℝ ↦ p.1 * p.2) 10 (1, 2) (3, 4) := by
    have h1b := HasDirectionalDerivAt.bilinear (LinearMap.mul ℝ ℝ) ((1 : ℝ), (2 : ℝ))
      ((3 : ℝ), (4 : ℝ))
    have h1val : (LinearMap.mul ℝ ℝ (1 : ℝ)) (4 : ℝ) + (LinearMap.mul ℝ ℝ (3 : ℝ)) (2 : ℝ) = 10 :=
      by simp; norm_num
    rwa [h1val] at h1b
  have h2 : HasDirectionalDerivAt (fun p : ℝ × ℝ ↦ p.1 * p.1) 6 (1, 2) (3, 4) := by
    let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
    have h2b := (HasDirectionalDerivAt.bilinear (LinearMap.mul ℝ ℝ)
      (L ((1 : ℝ), (2 : ℝ))) (L ((3 : ℝ), (4 : ℝ)))).comp_clm_right L
    have h2fun : ((fun p : ℝ × ℝ ↦ (LinearMap.mul ℝ ℝ p.1) p.2) ∘ ⇑L) =
        fun p : ℝ × ℝ ↦ p.1 * p.1 := rfl
    rw [h2fun] at h2b
    have h2eq : (LinearMap.mul ℝ ℝ (L (1, 2)).1) (L (3, 4)).2 +
        (LinearMap.mul ℝ ℝ (L (3, 4)).1) (L (1, 2)).2 = 6 := by
      simp [L]; norm_num
    rwa [h2eq] at h2b
  have hsum : HasDirectionalDerivAt (fun p : ℝ × ℝ ↦ p.1 * p.2 + p.1 * p.1) 16 (1, 2) (3, 4) := by
    have h12 := h1.add h2
    have h16 : (10 : ℝ) + 6 = 16 := by norm_num
    rwa [h16] at h12
  rw [bastianiDerivCLM_apply]
  exact hsum.directionalDeriv_eq

/-- Negative sharpness witness: `|·| : ℝ → ℝ` is `ContDiffBastianiOn 0` on `Set.univ` yet fails
`ContDiffBastianiOn 1` because its directional derivative at `0` in direction `1` does not exist. -/
theorem abs_contDiffBastianiOn_zero_not_one :
    ContDiffBastianiOn 0 (abs : ℝ → ℝ) Set.univ ∧
      (¬ ∃ y : ℝ, HasDirectionalDerivAt (abs : ℝ → ℝ) y 0 1) ∧
      ¬ ContDiffBastianiOn 1 (abs : ℝ → ℝ) Set.univ := by
  have hc : ContDiffBastianiOn 0 (abs : ℝ → ℝ) Set.univ := by
    rw [contDiffBastianiOn_zero]; exact continuous_abs.continuousOn
  have hnot_dir : ¬ ∃ y : ℝ, HasDirectionalDerivAt (abs : ℝ → ℝ) y 0 1 := by
    intro h
    obtain ⟨y, hy⟩ := h
    have hr : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) (nhdsWithin 0 (Ioi 0)) (𝓝 y) := by
      refine (hy.mono_left (nhdsGT_le_nhdsNE 0)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      simp [abs_of_pos hs, inv_mul_cancel₀ hs.ne']
    have hl : Tendsto (fun _ : ℝ ↦ (-1 : ℝ)) (nhdsWithin 0 (Iio 0)) (𝓝 y) := by
      refine (hy.mono_left (nhdsLT_le_nhdsNE 0)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : s < 0)
      simp [abs_of_neg hs, inv_mul_cancel₀ hs.ne]
    linarith [tendsto_nhds_unique tendsto_const_nhds hr, tendsto_nhds_unique tendsto_const_nhds hl]
  exact ⟨hc, hnot_dir, fun h1 ↦ hnot_dir (h1.1 0 (Set.mem_univ 0) 1)⟩

end Witnesses

end LocallyConvex
