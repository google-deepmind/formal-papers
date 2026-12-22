/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Completion
public import Mathlib.Analysis.LocallyConvex.AbsConvex
public import Mathlib.Topology.Algebra.Module.Complement
public import TauCeti.Analysis.Normed.Module.TensorProduct.Map

/-!
# Projective and Injective Cross-Seminorms and Locally Convex Projective Tensor Products

This module develops projective and injective cross-seminorms on algebraic tensor products
`E ⊗[𝕜] F`, the locally convex projective tensor product `LocallyConvex.ProjectiveTensor 𝕜 E F`,
and its separated uniform completion `LocallyConvex.CompletedProjectiveTensor 𝕜 E F`.

## Main declarations

- `Seminorm.projectiveTensor`, `Seminorm.injectiveTensor`: projective and injective cross-seminorms
  on `E ⊗[𝕜] F`, with `_def`, `_tmul`, `_le_sum`, `_mono`, `_le_of_le_smul`, `_map_le`,
  `injectiveTensor_le_projectiveTensor`, `apply_lift_le_mul_projectiveTensor`, and absorbing
  convex-hull ball characterizations (`projectiveTensor_ball_eq_absConvexHull`,
  `absConvexHull_closedBall_subset_projectiveTensor_closedBall`,
  `projectiveTensor_ball_subset_absConvexHull_closedBall`).
- `LocallyConvex.ProjectiveTensor`: locally convex projective tensor product (`equiv`, `tmul`,
  `seminorm`, `withSeminorms`, `map`), with `WithSeminorms.projectiveTensor`,
  `WithSeminorms.projectiveTensor_finsetSup`, `WithSeminorms.projectiveTensor_monotone`, and
  `IsNormableSpace.projectiveTensor`.
- `LocallyConvex.CompletedProjectiveTensor`: separated uniform completion (`tmul`, `seminorm`,
  `map`), with `WithSeminorms.completedProjectiveTensor`,
  `WithSeminorms.completedProjectiveTensor_monotone`, `IsFrechetSpace.completedProjectiveTensor`,
  `IsNormableSpace.completedProjectiveTensor`, complemented projection splitting
  (`isTopCompl_range_ker_map`, `rangeMapProjEquiv`,
  `isNormableSpace_and_completeSpace_range_map_proj`), 4-summand decomposition
  (`sub_map_proj_tmul`, `seminorm_sub_map_proj_tmul_le`), and nontrivial witness
  `nontrivial_completedProjectiveTensor_euclideanSpace_fin_two`.
-/

@[expose] public section

open Filter Set Topology UniformSpace
open scoped ComplexOrder NNReal Pointwise TensorProduct Uniformity

/-! ### Projective and injective cross-seminorms on algebraic tensor products -/

section CrossSeminorms

namespace Seminorm

section NormedFieldCross

variable {𝕜 E F : Type*} [NormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

/-- The **projective cross-seminorm** `p ⊗_π q` on `E ⊗[𝕜] F`, transferred from
`TensorProduct.projectiveSeminorm 𝕜 p.Pre q.Pre` along `TensorProduct.congr p.toPre q.toPre`. -/
noncomputable def projectiveTensor (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) :
    Seminorm 𝕜 (E ⊗[𝕜] F) :=
  (TensorProduct.projectiveSeminorm 𝕜 p.Pre q.Pre).comp
    (TensorProduct.congr p.toPre q.toPre).toLinearMap

/-- Definitional characterization of `Seminorm.projectiveTensor`. -/
theorem projectiveTensor_def (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (z : E ⊗[𝕜] F) :
    (p.projectiveTensor q) z =
      TensorProduct.projectiveSeminorm 𝕜 p.Pre q.Pre
        (TensorProduct.congr p.toPre q.toPre z) := rfl

/-- The projective cross-seminorm of a pure tensor is at most the product of the factor
seminorms. -/
theorem projectiveTensor_tmul_le (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (x : E) (y : F) :
    (p.projectiveTensor q) (x ⊗ₜ[𝕜] y) ≤ p x * q y := by
  simpa only [projectiveTensor_def, TensorProduct.congr_tmul, norm_toPre] using
    TensorProduct.projectiveSeminorm_tmul_le (𝕜 := 𝕜) (p.toPre x) (q.toPre y)

/-- The projective cross-seminorm of a finite sum of pure tensors is bounded by the sum of the
products of the factor seminorms. -/
theorem projectiveTensor_le_sum {ι : Type*} (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F)
    (s : Finset ι) (x : ι → E) (y : ι → F) {z : E ⊗[𝕜] F}
    (hz : z = ∑ i ∈ s, x i ⊗ₜ[𝕜] y i) :
    (p.projectiveTensor q) z ≤ ∑ i ∈ s, p (x i) * q (y i) := by
  subst hz
  have hmap : TensorProduct.congr p.toPre q.toPre (∑ i ∈ s, x i ⊗ₜ[𝕜] y i) =
      ∑ i ∈ s, p.toPre (x i) ⊗ₜ[𝕜] q.toPre (y i) := by
    simp only [map_sum, TensorProduct.congr_tmul]
  rw [projectiveTensor_def, hmap]
  simpa only [norm_toPre] using
    TensorProduct.projectiveSeminorm_sum_tmul_le (𝕜 := 𝕜) s (fun i ↦ p.toPre (x i))
      (fun i ↦ q.toPre (y i))

/-- A strict upper bound on `(p.projectiveTensor q) z` is witnessed by a finite decomposition of
`z` as a sum of pure tensors with strictly smaller cost. -/
theorem exists_sum_tmul_eq_of_projectiveTensor_lt {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F}
    {z : E ⊗[𝕜] F} {c : ℝ} (hc : (p.projectiveTensor q) z < c) :
    ∃ (n : ℕ) (x : Fin n → E) (y : Fin n → F),
      ∑ i, x i ⊗ₜ[𝕜] y i = z ∧ ∑ i, p (x i) * q (y i) < c := by
  obtain ⟨n, u, v, huv, hsum⟩ :=
    TensorProduct.exists_sum_tmul_eq_of_projectiveSeminorm_lt
      (by simpa [projectiveTensor_def] using hc)
  refine ⟨n, fun i ↦ p.ofPre (u i), fun i ↦ q.ofPre (v i), ?_, by
    simpa only [← norm_toPre, toPre_ofPre] using hsum⟩
  apply (TensorProduct.congr p.toPre q.toPre).injective
  simpa only [map_sum, TensorProduct.congr_tmul, toPre_ofPre] using huv

/-- Universal bilinear bound for `Seminorm.projectiveTensor`: if `r (B x y) ≤ C * p x * q y` for
all `x, y`, then `r (TensorProduct.lift B z) ≤ C * (p.projectiveTensor q) z` for all `z`. -/
theorem apply_lift_le_mul_projectiveTensor {G : Type*} [AddCommGroup G] [Module 𝕜 G]
    (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (r : Seminorm 𝕜 G)
    (B : E →ₗ[𝕜] F →ₗ[𝕜] G) {C : ℝ}
    (hB : ∀ x y, r (B x y) ≤ C * p x * q y) (z : E ⊗[𝕜] F) :
    r (TensorProduct.lift B z) ≤ C * (p.projectiveTensor q) z := by
  by_cases hne : (∃ x : E, p x ≠ 0) ∧ (∃ y : F, q y ≠ 0)
  · rcases hne with ⟨⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩
    have hC : 0 ≤ C := nonneg_of_mul_nonneg_left
      (by simpa only [mul_assoc] using (apply_nonneg r (B x₀ y₀)).trans (hB x₀ y₀))
      (mul_pos (lt_of_le_of_ne (apply_nonneg p x₀) (Ne.symm hx₀))
        (lt_of_le_of_ne (apply_nonneg q y₀) (Ne.symm hy₀)))
    let f : p.Pre ⊗[𝕜] q.Pre →ₗ[𝕜] G :=
      (TensorProduct.lift B).comp (TensorProduct.congr p.ofPre q.ofPre).toLinearMap
    have hbound : ∀ (u : p.Pre) (v : q.Pre), r (f (u ⊗ₜ[𝕜] v)) ≤ C * (‖u‖ * ‖v‖) := fun u v ↦ by
      have hu : p (p.ofPre u) = ‖u‖ := by rw [← norm_toPre, toPre_ofPre]
      have hv : q (q.ofPre v) = ‖v‖ := by rw [← norm_toPre, toPre_ofPre]
      simpa only [f, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.congr_tmul,
        TensorProduct.lift.tmul, hu, hv, mul_assoc] using hB (p.ofPre u) (q.ofPre v)
    have hres := TensorProduct.apply_le_mul_projectiveSeminorm (p := r) (f := f) hC hbound
      (TensorProduct.congr p.toPre q.toPre z)
    have hfz : f (TensorProduct.congr p.toPre q.toPre z) = TensorProduct.lift B z := by
      change TensorProduct.lift B
        ((TensorProduct.congr p.toPre q.toPre).symm (TensorProduct.congr p.toPre q.toPre z)) = _
      rw [(TensorProduct.congr p.toPre q.toPre).symm_apply_apply]
    rwa [hfz, ← projectiveTensor_def] at hres
  · have hzero : ∀ x y, p x * q y = 0 := fun x y ↦ by
      by_cases hp0 : ∀ a, p a = 0
      · rw [hp0 x, zero_mul]
      · push Not at hp0
        have hq0 : ∀ b, q b = 0 := fun b ↦ by by_contra hb; exact hne ⟨hp0, ⟨b, hb⟩⟩
        rw [hq0 y, mul_zero]
    have hrz : r (TensorProduct.lift B z) = 0 := by
      induction z with
      | tmul x y =>
        have hle := hB x y; rw [mul_assoc, hzero x y, mul_zero] at hle
        exact le_antisymm (by simpa only [TensorProduct.lift.tmul] using hle) (apply_nonneg r _)
      | add u v hu hv =>
        rw [map_add]
        exact le_antisymm ((map_add_le_add r _ _).trans (by rw [hu, hv, add_zero]))
          (apply_nonneg r _)
    have hpz : (p.projectiveTensor q) z = 0 := by
      clear hrz
      induction z with
      | tmul x y =>
        exact le_antisymm ((projectiveTensor_tmul_le p q x y).trans_eq (hzero x y))
          (apply_nonneg _ _)
      | add u v hu hv =>
        exact le_antisymm ((map_add_le_add _ u v).trans (by rw [hu, hv, add_zero]))
          (apply_nonneg _ _)
    rw [hrz, hpz, mul_zero]

/-- Functorial seminorm estimate for `TensorProduct.map` under projective cross-seminorms. -/
theorem projectiveTensor_map_le {E₁ E₂ F₁ F₂ : Type*}
    [AddCommGroup E₁] [Module 𝕜 E₁] [AddCommGroup E₂] [Module 𝕜 E₂]
    [AddCommGroup F₁] [Module 𝕜 F₁] [AddCommGroup F₂] [Module 𝕜 F₂]
    {p₁ : Seminorm 𝕜 E₁} {p₂ : Seminorm 𝕜 E₂} {q₁ : Seminorm 𝕜 F₁} {q₂ : Seminorm 𝕜 F₂}
    {f : E₁ →ₗ[𝕜] E₂} {g : F₁ →ₗ[𝕜] F₂} {C₁ C₂ : ℝ}
    (hf : ∀ x, p₂ (f x) ≤ C₁ * p₁ x) (hg : ∀ y, q₂ (g y) ≤ C₂ * q₁ y) (z : E₁ ⊗[𝕜] F₁) :
    (p₂.projectiveTensor q₂) (TensorProduct.map f g z) ≤
      (C₁ * C₂) * (p₁.projectiveTensor q₁) z := by
  let B : E₁ →ₗ[𝕜] F₁ →ₗ[𝕜] E₂ ⊗[𝕜] F₂ :=
    (LinearMap.lcomp 𝕜 (E₂ ⊗[𝕜] F₂) g).comp ((TensorProduct.mk 𝕜 E₂ F₂).comp f)
  have hlift : TensorProduct.lift B = TensorProduct.map f g := by ext x y; simp [B]
  rw [← hlift]
  refine apply_lift_le_mul_projectiveTensor p₁ q₁ (p₂.projectiveTensor q₂) B (fun x y ↦ ?_) z
  calc (p₂.projectiveTensor q₂) (B x y) ≤ p₂ (f x) * q₂ (g y) :=
        projectiveTensor_tmul_le p₂ q₂ (f x) (g y)
    _ ≤ (C₁ * p₁ x) * (C₂ * q₁ y) :=
        mul_le_mul (hf x) (hg y) (apply_nonneg q₂ _) ((apply_nonneg p₂ _).trans (hf x))
    _ = (C₁ * C₂) * p₁ x * q₁ y := by ring

/-- Pointwise monotonicity of `Seminorm.projectiveTensor` in both seminorm arguments. -/
theorem projectiveTensor_mono {p₁ p₂ : Seminorm 𝕜 E} {q₁ q₂ : Seminorm 𝕜 F}
    (hp : p₁ ≤ p₂) (hq : q₁ ≤ q₂) : p₁.projectiveTensor q₁ ≤ p₂.projectiveTensor q₂ := fun z ↦ by
  simpa only [TensorProduct.map_id, LinearMap.id_apply, one_mul] using
    projectiveTensor_map_le (p₁ := p₂) (p₂ := p₁) (q₁ := q₂) (q₂ := q₁) (f := LinearMap.id)
      (g := LinearMap.id) (C₁ := 1) (C₂ := 1) (fun x ↦ by simpa using hp x)
      (fun y ↦ by simpa using hq y) z

/-- Scalar-domination monotonicity of `Seminorm.projectiveTensor`. -/
theorem projectiveTensor_le_of_le_smul {p₁ p₂ : Seminorm 𝕜 E} {q₁ q₂ : Seminorm 𝕜 F}
    {C₁ C₂ : ℝ≥0} (hp : p₁ ≤ C₁ • p₂) (hq : q₁ ≤ C₂ • q₂) :
    p₁.projectiveTensor q₁ ≤ (C₁ * C₂) • (p₂.projectiveTensor q₂) := fun z ↦ by
  simpa only [TensorProduct.map_id, LinearMap.id_apply, smul_apply, NNReal.smul_def,
    NNReal.coe_mul, smul_eq_mul] using
    projectiveTensor_map_le (p₁ := p₂) (p₂ := p₁) (q₁ := q₂) (q₂ := q₁) (f := LinearMap.id)
      (g := LinearMap.id) (C₁ := (C₁ : ℝ)) (C₂ := (C₂ : ℝ)) (fun x ↦ hp x) (fun y ↦ hq y) z

/-- The projective cross-seminorm of a zero left seminorm vanishes identically. -/
@[simp]
theorem projectiveTensor_zero_left (q : Seminorm 𝕜 F) :
    (0 : Seminorm 𝕜 E).projectiveTensor q = 0 := by
  ext z
  have hle : ((0 : Seminorm 𝕜 E).projectiveTensor q) z ≤ 0 := by
    simpa only [TensorProduct.map_id, LinearMap.id_apply, zero_mul] using
      projectiveTensor_map_le (p₁ := (0 : Seminorm 𝕜 E)) (p₂ := (0 : Seminorm 𝕜 E)) (q₁ := q)
        (q₂ := q) (f := LinearMap.id) (g := LinearMap.id) (C₁ := 0) (C₂ := 1)
        (fun _ ↦ by simp) (fun _ ↦ by simp) z
  exact le_antisymm hle (apply_nonneg _ z)

/-- The projective cross-seminorm of a zero right seminorm vanishes identically. -/
@[simp]
theorem projectiveTensor_zero_right (p : Seminorm 𝕜 E) :
    p.projectiveTensor (0 : Seminorm 𝕜 F) = 0 := by
  ext z
  have hle : (p.projectiveTensor (0 : Seminorm 𝕜 F)) z ≤ 0 := by
    simpa only [TensorProduct.map_id, LinearMap.id_apply, mul_zero, zero_mul] using
      projectiveTensor_map_le (p₁ := p) (p₂ := p) (q₁ := (0 : Seminorm 𝕜 F))
        (q₂ := (0 : Seminorm 𝕜 F)) (f := LinearMap.id) (g := LinearMap.id) (C₁ := 1) (C₂ := 0)
        (fun _ ↦ by simp) (fun _ ↦ by simp) z
  exact le_antisymm hle (apply_nonneg _ z)

end NormedFieldCross

section NontriviallyNormedCross

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

/-- The **injective cross-seminorm** `p ⊗_ε q` on `E ⊗[𝕜] F`, transferred from
`TensorProduct.injectiveSeminorm 𝕜 p.Pre q.Pre` along `TensorProduct.congr p.toPre q.toPre`. -/
noncomputable def injectiveTensor (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) :
    Seminorm 𝕜 (E ⊗[𝕜] F) :=
  (TensorProduct.injectiveSeminorm 𝕜 p.Pre q.Pre).comp
    (TensorProduct.congr p.toPre q.toPre).toLinearMap

/-- Definitional characterization of `Seminorm.injectiveTensor`. -/
theorem injectiveTensor_def (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (z : E ⊗[𝕜] F) :
    (p.injectiveTensor q) z =
      TensorProduct.injectiveSeminorm 𝕜 p.Pre q.Pre
        (TensorProduct.congr p.toPre q.toPre z) := rfl

/-- The injective cross-seminorm is bounded above by the projective cross-seminorm. -/
theorem injectiveTensor_le_projectiveTensor (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) :
    p.injectiveTensor q ≤ p.projectiveTensor q := fun z ↦
  TensorProduct.injectiveSeminorm_le_projectiveSeminorm (TensorProduct.congr p.toPre q.toPre z)

/-- Pointwise monotonicity of `Seminorm.injectiveTensor` in both seminorm arguments. -/
theorem injectiveTensor_mono {p₁ p₂ : Seminorm 𝕜 E} {q₁ q₂ : Seminorm 𝕜 F}
    (hp : p₁ ≤ p₂) (hq : q₁ ≤ q₂) : p₁.injectiveTensor q₁ ≤ p₂.injectiveTensor q₂ := fun z ↦ by
  let f : p₂.Pre →L[𝕜] p₁.Pre :=
    (p₁.toPre.toLinearMap.comp p₂.ofPre.toLinearMap).mkContinuous 1 fun x ↦ by
      simpa [norm_toPre, ofPre_apply, Pre.norm_def] using hp x.toCarrier
  let g : q₂.Pre →L[𝕜] q₁.Pre :=
    (q₁.toPre.toLinearMap.comp q₂.ofPre.toLinearMap).mkContinuous 1 fun y ↦ by
      simpa [norm_toPre, ofPre_apply, Pre.norm_def] using hq y.toCarrier
  have hfg : TensorProduct.map f.toLinearMap g.toLinearMap
      (TensorProduct.congr p₂.toPre q₂.toPre z) = TensorProduct.congr p₁.toPre q₁.toPre z := by
    induction z with
    | tmul x y => simp [f, g]
    | add u v hu hv => simp [hu, hv]
  have hf_norm : ‖f‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hg_norm : ‖g‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  calc (p₁.injectiveTensor q₁) z
      = TensorProduct.injectiveSeminorm 𝕜 p₁.Pre q₁.Pre
          (TensorProduct.map f.toLinearMap g.toLinearMap
            (TensorProduct.congr p₂.toPre q₂.toPre z)) := by rw [injectiveTensor_def, hfg]
    _ ≤ ‖f‖ * ‖g‖ * (p₂.injectiveTensor q₂) z :=
        TensorProduct.injectiveSeminorm_map_le f g (TensorProduct.congr p₂.toPre q₂.toPre z)
    _ ≤ 1 * 1 * (p₂.injectiveTensor q₂) z := by gcongr
    _ = (p₂.injectiveTensor q₂) z := by ring

end NontriviallyNormedCross

section RCLikeCross

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

/-- Over `[RCLike 𝕜]`, `Seminorm.projectiveTensor` satisfies the cross-norm identity. -/
@[simp]
theorem projectiveTensor_tmul (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (x : E) (y : F) :
    (p.projectiveTensor q) (x ⊗ₜ[𝕜] y) = p x * q y := by
  simpa only [projectiveTensor_def, TensorProduct.congr_tmul, norm_toPre] using
    TensorProduct.projectiveSeminorm_tmul (𝕜 := 𝕜) (p.toPre x) (q.toPre y)

/-- Over `[RCLike 𝕜]`, `Seminorm.injectiveTensor` satisfies the cross-norm identity. -/
@[simp]
theorem injectiveTensor_tmul (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (x : E) (y : F) :
    (p.injectiveTensor q) (x ⊗ₜ[𝕜] y) = p x * q y := by
  simpa only [injectiveTensor_def, TensorProduct.congr_tmul, norm_toPre] using
    TensorProduct.injectiveSeminorm_tmul (𝕜 := 𝕜) (p.toPre x) (q.toPre y)

private lemma absConvex_ball_zero_rcLike (s : Seminorm 𝕜 (E ⊗[𝕜] F)) (r : ℝ) :
    AbsConvex 𝕜 (s.ball 0 r) := by
  let _ : Module ℝ (E ⊗[𝕜] F) := Module.compHom (E ⊗[𝕜] F) (algebraMap ℝ 𝕜)
  have : IsScalarTower ℝ 𝕜 (E ⊗[𝕜] F) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  exact ⟨s.balanced_ball_zero r, convex_RCLike_iff_convex_real.mpr (s.convex_ball 0 r)⟩

private lemma absConvex_closedBall_zero_rcLike (s : Seminorm 𝕜 (E ⊗[𝕜] F)) (r : ℝ) :
    AbsConvex 𝕜 (s.closedBall 0 r) := by
  let _ : Module ℝ (E ⊗[𝕜] F) := Module.compHom (E ⊗[𝕜] F) (algebraMap ℝ 𝕜)
  have : IsScalarTower ℝ 𝕜 (E ⊗[𝕜] F) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  exact ⟨s.balanced_closedBall_zero r, convex_RCLike_iff_convex_real.mpr (s.convex_closedBall 0 r)⟩

/-- For `0 < r₁` and `0 < r₂`, the open ball `(p.projectiveTensor q).ball 0 (r₁ * r₂)` equals the
absolutely convex hull of `{x ⊗ₜ y | x ∈ p.ball 0 r₁, y ∈ q.ball 0 r₂}`. -/
theorem projectiveTensor_ball_eq_absConvexHull (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    (p.projectiveTensor q).ball 0 (r₁ * r₂) =
      absConvexHull 𝕜 (Set.image2 (· ⊗ₜ[𝕜] ·) (p.ball 0 r₁) (q.ball 0 r₂)) := by
  refine subset_antisymm (fun z hz ↦ ?_) (absConvexHull_min ?_ (absConvex_ball_zero_rcLike _ _))
  · obtain ⟨n, x, y, rfl, hsum⟩ :=
      exists_sum_tmul_eq_of_projectiveTensor_lt ((Seminorm.mem_ball_zero _).mp hz)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact subset_absConvexHull ⟨0, by simp [hr₁], 0, by simp [hr₂], by simp⟩
    · set R := r₁ * r₂
      have hR : 0 < R := mul_pos hr₁ hr₂
      set gap := R - ∑ i : Fin n, p (x i) * q (y i)
      have hgap : 0 < gap := sub_pos.mpr hsum
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      set w : Fin n → ℝ := fun i ↦ (p (x i) * q (y i) + gap / n) / R
      have hw_pos : ∀ i, 0 < w i := fun i ↦
        div_pos (add_pos_of_nonneg_of_pos (mul_nonneg (apply_nonneg p _) (apply_nonneg q _))
          (div_pos hgap hnR)) hR
      have hw_sum : ∑ i : Fin n, w i = 1 := by
        simp only [w, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [mul_div_cancel_left₀ gap hnR.ne', add_sub_cancel, div_self hR.ne']
      have hterm : ∀ i : Fin n, ∃ z' ∈ Set.image2 (· ⊗ₜ[𝕜] ·) (p.ball 0 r₁) (q.ball 0 r₂),
          ((w i : 𝕜) • z') = x i ⊗ₜ[𝕜] y i := fun i ↦ by
        have hwi_pos : 0 < w i := hw_pos i
        have hwi_ne : (w i : 𝕜) ≠ 0 := by exact_mod_cast hwi_pos.ne'
        set u := ((w i : 𝕜)⁻¹) • x i
        have hpu_qv : p u * q (y i) < R := by
          have hpu : p u = (w i)⁻¹ * p (x i) := by
            rw [map_smul_eq_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hwi_pos]
          have hlt : p (x i) * q (y i) < w i * R := by
            rw [div_mul_cancel₀ _ hR.ne']; linarith [div_pos hgap hnR]
          rw [hpu, mul_assoc]
          exact (mul_lt_mul_of_pos_left hlt (inv_pos.mpr hwi_pos)).trans_eq
            (inv_mul_cancel_left₀ hwi_pos.ne' R)
        have hs_ex : ∃ s : ℝ, 0 < s ∧ s * p u < r₁ ∧ s⁻¹ * q (y i) < r₂ := by
          by_cases hpu0 : p u = 0
          · have hs_pos : 0 < q (y i) / r₂ + 1 := by positivity
            refine ⟨q (y i) / r₂ + 1, hs_pos, by simpa [hpu0] using hr₁, ?_⟩
            rw [inv_mul_lt_iff₀ hs_pos]
            have hq := mul_lt_mul_of_pos_right (lt_add_one (q (y i) / r₂)) hr₂
            rw [div_mul_cancel₀ _ hr₂.ne'] at hq; linarith
          · have hpu_pos : 0 < p u := lt_of_le_of_ne (apply_nonneg p u) (Ne.symm hpu0)
            have hlt : q (y i) / r₂ < r₁ / p u := by
              rw [div_lt_div_iff₀ hr₂ hpu_pos]
              simpa only [mul_comm (q (y i)) (p u)] using hpu_qv
            obtain ⟨s, hs1, hs2⟩ := exists_between hlt
            have hs_pos : 0 < s := lt_of_le_of_lt (div_nonneg (apply_nonneg q _) hr₂.le) hs1
            refine ⟨s, hs_pos, (lt_div_iff₀ hpu_pos).mp hs2, ?_⟩
            rw [inv_mul_lt_iff₀ hs_pos]; linarith [(div_lt_iff₀ hr₂).mp hs1]
        obtain ⟨s, hs_pos, hsu, hsv⟩ := hs_ex
        have hs_ne : (s : 𝕜) ≠ 0 := by exact_mod_cast hs_pos.ne'
        refine ⟨((s : 𝕜) • u) ⊗ₜ[𝕜] ((s : 𝕜)⁻¹ • y i), ⟨(s : 𝕜) • u, ?_, (s : 𝕜)⁻¹ • y i, ?_, rfl⟩,
          by rw [TensorProduct.smul_tmul, smul_smul, mul_inv_cancel₀ hs_ne, one_smul,
            TensorProduct.smul_tmul', smul_smul, mul_inv_cancel₀ hwi_ne, one_smul]⟩
        · simpa [Seminorm.mem_ball_zero, map_smul_eq_mul, abs_of_pos hs_pos] using hsu
        · simpa [Seminorm.mem_ball_zero, map_smul_eq_mul, abs_of_pos hs_pos] using hsv
      choose z' hz'_mem hz'_eq using hterm
      let _ : Module ℝ (E ⊗[𝕜] F) := Module.compHom (E ⊗[𝕜] F) (algebraMap ℝ 𝕜)
      have : IsScalarTower ℝ 𝕜 (E ⊗[𝕜] F) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
      have hsum_mem := (convex_RCLike_iff_convex_real.mp
        (convex_absConvexHull (𝕜 := 𝕜)
          (s := Set.image2 (· ⊗ₜ[𝕜] ·) (p.ball 0 r₁) (q.ball 0 r₂)))).sum_mem
        (t := Finset.univ) (w := w) (z := z') (fun i _ ↦ (hw_pos i).le) hw_sum
        (fun i _ ↦ subset_absConvexHull (hz'_mem i))
      have hsmul_eq : ∀ i, w i • z' i = x i ⊗ₜ[𝕜] y i := fun i ↦ hz'_eq i
      simpa only [hsmul_eq] using hsum_mem
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [Seminorm.mem_ball_zero] at hx hy ⊢
    rw [projectiveTensor_tmul]
    exact mul_lt_mul'' hx hy (apply_nonneg p x) (apply_nonneg q y)

/-- For `0 ≤ r₁`, the absolutely convex hull of the tensor product of closed balls lies inside
`(p.projectiveTensor q).closedBall 0 (r₁ * r₂)`. -/
theorem absConvexHull_closedBall_subset_projectiveTensor_closedBall
    (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) :
    absConvexHull 𝕜 (Set.image2 (· ⊗ₜ[𝕜] ·) (p.closedBall 0 r₁) (q.closedBall 0 r₂)) ⊆
      (p.projectiveTensor q).closedBall 0 (r₁ * r₂) := by
  refine absConvexHull_min ?_ (absConvex_closedBall_zero_rcLike _ _)
  rintro _ ⟨x, hx, y, hy, rfl⟩
  rw [Seminorm.mem_closedBall_zero] at hx hy ⊢
  rw [projectiveTensor_tmul]
  exact mul_le_mul hx hy (apply_nonneg q y) hr₁

/-- For `0 < r₁` and `0 < r₂`, the open ball `(p.projectiveTensor q).ball 0 (r₁ * r₂)` lies inside
the absolutely convex hull of the tensor product of closed balls. -/
theorem projectiveTensor_ball_subset_absConvexHull_closedBall
    (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    (p.projectiveTensor q).ball 0 (r₁ * r₂) ⊆
      absConvexHull 𝕜 (Set.image2 (· ⊗ₜ[𝕜] ·) (p.closedBall 0 r₁) (q.closedBall 0 r₂)) := by
  rw [projectiveTensor_ball_eq_absConvexHull p q hr₁ hr₂]
  exact absConvexHull_mono (Set.image2_subset (p.ball_subset_closedBall 0 r₁)
    (q.ball_subset_closedBall 0 r₂))

end RCLikeCross

end Seminorm

end CrossSeminorms

/-! ### Locally convex projective tensor product -/

namespace LocallyConvex

section ProjectiveTensorAlgebra

variable (𝕜 E F : Type*) [NormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]

/-- The algebraic tensor product `E ⊗[𝕜] F` equipped with the locally convex projective tensor
topology generated by all continuous projective cross-seminorms `p ⊗_π q`. -/
structure ProjectiveTensor where
  /-- The underlying element of the algebraic tensor product `E ⊗[𝕜] F`. -/
  toTensorProduct : E ⊗[𝕜] F

namespace ProjectiveTensor

/-- Forget the projective tensor topology wrapper. -/
def toEquiv : ProjectiveTensor 𝕜 E F ≃ E ⊗[𝕜] F :=
  ⟨toTensorProduct, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Additive commutative group structure on `ProjectiveTensor 𝕜 E F`. -/
instance instAddCommGroup : AddCommGroup (ProjectiveTensor 𝕜 E F) :=
  (toEquiv 𝕜 E F).addCommGroup

/-- Additive equivalence forgetting the projective tensor topology wrapper. -/
def toAddEquiv : ProjectiveTensor 𝕜 E F ≃+ E ⊗[𝕜] F :=
  { toEquiv 𝕜 E F with map_add' := fun _ _ ↦ rfl }

/-- `𝕜`-module structure on `ProjectiveTensor 𝕜 E F`. -/
instance instModule : Module 𝕜 (ProjectiveTensor 𝕜 E F) :=
  (toAddEquiv 𝕜 E F).module 𝕜

/-- Linear equivalence `ProjectiveTensor 𝕜 E F ≃ₗ[𝕜] E ⊗[𝕜] F` forgetting topology. -/
def equiv : ProjectiveTensor 𝕜 E F ≃ₗ[𝕜] E ⊗[𝕜] F :=
  { toAddEquiv 𝕜 E F with map_smul' := fun _ _ ↦ rfl }

/-- `ℝ`-module structure on `ProjectiveTensor 𝕜 E F` when `𝕜` is a normed `ℝ`-algebra. -/
instance instModuleReal [NormedAlgebra ℝ 𝕜] : Module ℝ (ProjectiveTensor 𝕜 E F) :=
  Module.compHom (ProjectiveTensor 𝕜 E F) (algebraMap ℝ 𝕜)

/-- Scalar tower `ℝ → 𝕜 → ProjectiveTensor 𝕜 E F`. -/
instance instIsScalarTowerReal [NormedAlgebra ℝ 𝕜] :
    IsScalarTower ℝ 𝕜 (ProjectiveTensor 𝕜 E F) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

variable {𝕜 E F}

/-- Two elements of `ProjectiveTensor 𝕜 E F` are equal when their underlying tensors coincide. -/
@[ext]
theorem ext {u v : ProjectiveTensor 𝕜 E F} (h : u.toTensorProduct = v.toTensorProduct) : u = v :=
  (toEquiv 𝕜 E F).injective h

@[simp] theorem equiv_apply (u : ProjectiveTensor 𝕜 E F) :
    equiv 𝕜 E F u = u.toTensorProduct := rfl

@[simp] theorem equiv_symm_apply (z : E ⊗[𝕜] F) : (equiv 𝕜 E F).symm z = ⟨z⟩ := rfl

@[simp] theorem toTensorProduct_zero : (0 : ProjectiveTensor 𝕜 E F).toTensorProduct = 0 := rfl

@[simp] theorem toTensorProduct_add (u v : ProjectiveTensor 𝕜 E F) :
    (u + v).toTensorProduct = u.toTensorProduct + v.toTensorProduct := rfl

@[simp] theorem toTensorProduct_neg (u : ProjectiveTensor 𝕜 E F) :
    (-u).toTensorProduct = -u.toTensorProduct := rfl

@[simp] theorem toTensorProduct_sub (u v : ProjectiveTensor 𝕜 E F) :
    (u - v).toTensorProduct = u.toTensorProduct - v.toTensorProduct := rfl

@[simp] theorem toTensorProduct_smul (c : 𝕜) (u : ProjectiveTensor 𝕜 E F) :
    (c • u).toTensorProduct = c • u.toTensorProduct := rfl

@[simp] theorem mk_zero : (mk 0 : ProjectiveTensor 𝕜 E F) = 0 := rfl

@[simp] theorem mk_add (u v : E ⊗[𝕜] F) :
    (mk (u + v) : ProjectiveTensor 𝕜 E F) = mk u + mk v := rfl

@[simp] theorem mk_neg (u : E ⊗[𝕜] F) : (mk (-u) : ProjectiveTensor 𝕜 E F) = -mk u := rfl

@[simp] theorem mk_sub (u v : E ⊗[𝕜] F) :
    (mk (u - v) : ProjectiveTensor 𝕜 E F) = mk u - mk v := rfl

@[simp] theorem mk_smul (c : 𝕜) (u : E ⊗[𝕜] F) :
    (mk (c • u) : ProjectiveTensor 𝕜 E F) = c • mk u := rfl

variable (𝕜 E F) in
/-- Canonical bilinear pure-tensor map `E →ₗ[𝕜] F →ₗ[𝕜] ProjectiveTensor 𝕜 E F`. -/
def tmul : E →ₗ[𝕜] F →ₗ[𝕜] ProjectiveTensor 𝕜 E F :=
  (TensorProduct.mk 𝕜 E F).compr₂ (equiv 𝕜 E F).symm.toLinearMap

@[simp] theorem tmul_apply (x : E) (y : F) : tmul 𝕜 E F x y = ⟨x ⊗ₜ[𝕜] y⟩ := rfl

/-- Projective cross-seminorm on `ProjectiveTensor 𝕜 E F` associated to seminorms `p` and `q`. -/
noncomputable def seminorm (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) :
    Seminorm 𝕜 (ProjectiveTensor 𝕜 E F) :=
  (p.projectiveTensor q).comp (equiv 𝕜 E F).toLinearMap

@[simp] theorem seminorm_apply (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F)
    (u : ProjectiveTensor 𝕜 E F) : seminorm p q u = (p.projectiveTensor q) u.toTensorProduct := rfl

/-- Two linear maps out of `ProjectiveTensor 𝕜 E F` agree when they agree on pure tensors. -/
@[ext]
theorem linearMap_ext {G : Type*} [AddCommGroup G] [Module 𝕜 G]
    {f g : ProjectiveTensor 𝕜 E F →ₗ[𝕜] G}
    (h : ∀ x y, f (tmul 𝕜 E F x y) = g (tmul 𝕜 E F x y)) : f = g := by
  ext ⟨u⟩
  induction u with
  | tmul x y => exact h x y
  | add u v hu hv => simp only [mk_add, map_add, hu, hv]

section Topology

variable [TopologicalSpace E] [TopologicalSpace F]

variable (𝕜 E F) in
/-- The family of all continuous projective cross-seminorms on `ProjectiveTensor 𝕜 E F`. -/
noncomputable def seminormFamily :
    SeminormFamily 𝕜 (ProjectiveTensor 𝕜 E F)
      ({p : Seminorm 𝕜 E // Continuous p} × {q : Seminorm 𝕜 F // Continuous q}) :=
  fun pq ↦ seminorm pq.1.val pq.2.val

@[simp] theorem seminormFamily_apply
    (pq : {p : Seminorm 𝕜 E // Continuous p} × {q : Seminorm 𝕜 F // Continuous q})
    (u : ProjectiveTensor 𝕜 E F) :
    seminormFamily 𝕜 E F pq u = (pq.1.val.projectiveTensor pq.2.val) u.toTensorProduct := rfl

/-- The locally convex projective topology on `ProjectiveTensor 𝕜 E F`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (ProjectiveTensor 𝕜 E F) :=
  (seminormFamily 𝕜 E F).moduleFilterBasis.topology

/-- `ProjectiveTensor 𝕜 E F` carries the `WithSeminorms` topology of `seminormFamily 𝕜 E F`. -/
theorem withSeminorms : WithSeminorms (seminormFamily 𝕜 E F) := ⟨rfl⟩

/-- `ProjectiveTensor 𝕜 E F` is a topological additive group. -/
noncomputable instance instIsTopologicalAddGroup :
    IsTopologicalAddGroup (ProjectiveTensor 𝕜 E F) :=
  (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).isTopologicalAddGroup

/-- Translation-invariant uniformity on `ProjectiveTensor 𝕜 E F`. -/
noncomputable instance instUniformSpace : UniformSpace (ProjectiveTensor 𝕜 E F) :=
  IsTopologicalAddGroup.rightUniformSpace (ProjectiveTensor 𝕜 E F)

/-- `ProjectiveTensor 𝕜 E F` is a uniform additive group. -/
noncomputable instance instIsUniformAddGroup : IsUniformAddGroup (ProjectiveTensor 𝕜 E F) :=
  isUniformAddGroup_of_addCommGroup

/-- Scalar multiplication on `ProjectiveTensor 𝕜 E F` is jointly continuous. -/
noncomputable instance instContinuousSMul : ContinuousSMul 𝕜 (ProjectiveTensor 𝕜 E F) :=
  (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).continuousSMul

/-- Constant scalar multiplication on `ProjectiveTensor 𝕜 E F` is uniformly continuous. -/
noncomputable instance instUniformContinuousConstSMul :
    UniformContinuousConstSMul 𝕜 (ProjectiveTensor 𝕜 E F) :=
  uniformContinuousConstSMul_of_continuousConstSMul 𝕜 (ProjectiveTensor 𝕜 E F)

/-- Constant real scalar multiplication on `ProjectiveTensor 𝕜 E F` is uniformly continuous. -/
noncomputable instance instUniformContinuousConstSMulReal [NormedAlgebra ℝ 𝕜] :
    UniformContinuousConstSMul ℝ (ProjectiveTensor 𝕜 E F) :=
  ⟨fun r ↦ by
    simpa only [← algebraMap_smul 𝕜 r] using
      uniformContinuous_const_smul (algebraMap ℝ 𝕜 r) (X := ProjectiveTensor 𝕜 E F)⟩

/-- `ProjectiveTensor 𝕜 E F` is polynormable over `𝕜`. -/
noncomputable instance instPolynormableSpace : PolynormableSpace 𝕜 (ProjectiveTensor 𝕜 E F) :=
  (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).toPolynormableSpace

/-- `ProjectiveTensor 𝕜 E F` is locally convex over `ℝ` when `𝕜` is a normed `ℝ`-algebra. -/
noncomputable instance instLocallyConvexSpace [NormedAlgebra ℝ 𝕜] :
    LocallyConvexSpace ℝ (ProjectiveTensor 𝕜 E F) :=
  (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).toLocallyConvexSpace

/-- For continuous `p` and `q`, `ProjectiveTensor.seminorm p q` is continuous. -/
@[fun_prop]
theorem continuous_seminorm {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F}
    (hp : Continuous p) (hq : Continuous q) : Continuous (seminorm p q) :=
  (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).continuous_seminorm (⟨p, hp⟩, ⟨q, hq⟩)

/-- Two continuous linear maps out of `ProjectiveTensor 𝕜 E F` agree when they agree on pure
tensors. -/
@[ext]
theorem continuousLinearMap_ext {G : Type*} [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]
    {f g : ProjectiveTensor 𝕜 E F →L[𝕜] G}
    (h : ∀ x y, f (tmul 𝕜 E F x y) = g (tmul 𝕜 E F x y)) : f = g :=
  ContinuousLinearMap.coe_inj.mp (linearMap_ext h)

/-- Joint continuity of the canonical bilinear map `(x, y) ↦ tmul 𝕜 E F x y`. -/
@[fun_prop]
theorem continuous_tmul [ContinuousSub E] [ContinuousSub F] :
    Continuous (fun z : E × F ↦ tmul 𝕜 E F z.1 z.2) := by
  rw [continuous_iff_continuousAt]
  intro ⟨x₀, y₀⟩
  rw [ContinuousAt, (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).tendsto_nhds]
  intro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ ε hε
  have hp1 : Continuous fun z : E × F ↦ p (z.1 - x₀) :=
    hp.comp (continuous_fst.sub continuous_const)
  have hq1 : Continuous fun z : E × F ↦ q (z.2 - y₀) :=
    hq.comp (continuous_snd.sub continuous_const)
  have hcont : Continuous fun z : E × F ↦
      p (z.1 - x₀) * q (z.2 - y₀) + p (z.1 - x₀) * q y₀ + p x₀ * q (z.2 - y₀) :=
    ((hp1.mul hq1).add (hp1.mul continuous_const)).add (continuous_const.mul hq1)
  have hval : p (x₀ - x₀) * q (y₀ - y₀) + p (x₀ - x₀) * q y₀ + p x₀ * q (y₀ - y₀) = 0 := by simp
  filter_upwards [(hcont.tendsto (x₀, y₀)).eventually_lt_const (hval ▸ hε)] with z hz
  have hdiff : tmul 𝕜 E F z.1 z.2 - tmul 𝕜 E F x₀ y₀ =
      tmul 𝕜 E F (z.1 - x₀) (z.2 - y₀) + tmul 𝕜 E F (z.1 - x₀) y₀ +
        tmul 𝕜 E F x₀ (z.2 - y₀) := by apply ext; simp [TensorProduct.tmul_sub]; abel
  rw [hdiff]
  have h1 := map_add_le_add (seminorm p q)
    (tmul 𝕜 E F (z.1 - x₀) (z.2 - y₀) + tmul 𝕜 E F (z.1 - x₀) y₀) (tmul 𝕜 E F x₀ (z.2 - y₀))
  have h2 := map_add_le_add (seminorm p q)
    (tmul 𝕜 E F (z.1 - x₀) (z.2 - y₀)) (tmul 𝕜 E F (z.1 - x₀) y₀)
  have h3 : seminorm p q (tmul 𝕜 E F (z.1 - x₀) (z.2 - y₀)) ≤ p (z.1 - x₀) * q (z.2 - y₀) :=
    p.projectiveTensor_tmul_le q _ _
  have h4 : seminorm p q (tmul 𝕜 E F (z.1 - x₀) y₀) ≤ p (z.1 - x₀) * q y₀ :=
    p.projectiveTensor_tmul_le q _ _
  have h5 : seminorm p q (tmul 𝕜 E F x₀ (z.2 - y₀)) ≤ p x₀ * q (z.2 - y₀) :=
    p.projectiveTensor_tmul_le q _ _
  change seminorm p q _ < ε
  linarith

/-- Separate continuity of `y ↦ tmul 𝕜 E F x y` for fixed `x`. -/
@[fun_prop]
theorem continuous_tmul_right [ContinuousSub E] [ContinuousSub F] (x : E) :
    Continuous (tmul 𝕜 E F x) := continuous_tmul.comp (continuous_const.prodMk continuous_id)

/-- Separate continuity of `x ↦ tmul 𝕜 E F x y` for fixed `y`. -/
@[fun_prop]
theorem continuous_tmul_left [ContinuousSub E] [ContinuousSub F] (y : F) :
    Continuous (fun x ↦ tmul 𝕜 E F x y) :=
  continuous_tmul.comp (continuous_id.prodMk continuous_const)

end Topology

end ProjectiveTensor

end ProjectiveTensorAlgebra

section ProjectiveTensorMap

variable {𝕜 E₁ E₂ E₃ F₁ F₂ F₃ : Type*} [NormedField 𝕜]
  [AddCommGroup E₁] [Module 𝕜 E₁] [TopologicalSpace E₁]
  [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂]
  [AddCommGroup E₃] [Module 𝕜 E₃] [TopologicalSpace E₃]
  [AddCommGroup F₁] [Module 𝕜 F₁] [TopologicalSpace F₁]
  [AddCommGroup F₂] [Module 𝕜 F₂] [TopologicalSpace F₂]
  [AddCommGroup F₃] [Module 𝕜 F₃] [TopologicalSpace F₃]

namespace ProjectiveTensor

/-- Functorial continuous linear map `f ⊗ g` between locally convex projective tensor products. -/
noncomputable def map (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) :
    ProjectiveTensor 𝕜 E₁ F₁ →L[𝕜] ProjectiveTensor 𝕜 E₂ F₂ where
  toLinearMap :=
    (equiv 𝕜 E₂ F₂).symm.toLinearMap.comp
      ((TensorProduct.map f.toLinearMap g.toLinearMap).comp (equiv 𝕜 E₁ F₁).toLinearMap)
  cont := by
    refine WithSeminorms.continuous_of_isBounded withSeminorms withSeminorms _
      fun ⟨⟨p₂, hp₂⟩, ⟨q₂, hq₂⟩⟩ ↦ ?_
    refine ⟨{(⟨p₂.comp f.toLinearMap, hp₂.comp f.continuous⟩,
      ⟨q₂.comp g.toLinearMap, hq₂.comp g.continuous⟩)}, 1, fun u ↦ ?_⟩
    rw [Finset.sup_singleton, one_smul]
    change (p₂.projectiveTensor q₂)
        (TensorProduct.map f.toLinearMap g.toLinearMap u.toTensorProduct) ≤
      ((p₂.comp f.toLinearMap).projectiveTensor (q₂.comp g.toLinearMap)) u.toTensorProduct
    simpa only [one_mul] using
      Seminorm.projectiveTensor_map_le (p₁ := p₂.comp f.toLinearMap) (p₂ := p₂)
        (q₁ := q₂.comp g.toLinearMap) (q₂ := q₂) (f := f.toLinearMap) (g := g.toLinearMap)
        (C₁ := 1) (C₂ := 1) (fun _ ↦ by simp) (fun _ ↦ by simp) u.toTensorProduct

@[simp] theorem map_apply (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) (u : ProjectiveTensor 𝕜 E₁ F₁) :
    map f g u = ⟨TensorProduct.map f.toLinearMap g.toLinearMap u.toTensorProduct⟩ := rfl

@[simp] theorem map_tmul (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) (x : E₁) (y : F₁) :
    map f g (tmul 𝕜 E₁ F₁ x y) = tmul 𝕜 E₂ F₂ (f x) (g y) := by apply ext; simp

@[simp] theorem map_id :
    map (ContinuousLinearMap.id 𝕜 E₁) (ContinuousLinearMap.id 𝕜 F₁) =
      ContinuousLinearMap.id 𝕜 (ProjectiveTensor 𝕜 E₁ F₁) :=
  continuousLinearMap_ext fun _ _ ↦ by simp

theorem map_comp (f₂ : E₂ →L[𝕜] E₃) (f₁ : E₁ →L[𝕜] E₂) (g₂ : F₂ →L[𝕜] F₃) (g₁ : F₁ →L[𝕜] F₂) :
    map (f₂.comp f₁) (g₂.comp g₁) = (map f₂ g₂).comp (map f₁ g₁) :=
  continuousLinearMap_ext fun _ _ ↦ by simp

@[simp] theorem map_zero_left (g : F₁ →L[𝕜] F₂) : map (0 : E₁ →L[𝕜] E₂) g = 0 :=
  continuousLinearMap_ext fun _ _ ↦ by simp

@[simp] theorem map_zero_right (f : E₁ →L[𝕜] E₂) : map f (0 : F₁ →L[𝕜] F₂) = 0 :=
  continuousLinearMap_ext fun _ _ ↦ by simp

@[simp] theorem map_add_left [ContinuousAdd E₂] (f₁ f₂ : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) :
    map (f₁ + f₂) g = map f₁ g + map f₂ g :=
  continuousLinearMap_ext fun _ _ ↦ by apply ext; simp [TensorProduct.add_tmul]

@[simp] theorem map_add_right [ContinuousAdd F₂] (f : E₁ →L[𝕜] E₂) (g₁ g₂ : F₁ →L[𝕜] F₂) :
    map f (g₁ + g₂) = map f g₁ + map f g₂ :=
  continuousLinearMap_ext fun _ _ ↦ by apply ext; simp [TensorProduct.tmul_add]

@[simp] theorem map_smul_left [ContinuousConstSMul 𝕜 E₂] (c : 𝕜) (f : E₁ →L[𝕜] E₂)
    (g : F₁ →L[𝕜] F₂) : map (c • f) g = c • map f g :=
  continuousLinearMap_ext fun _ _ ↦ by apply ext; simp [TensorProduct.smul_tmul']

@[simp] theorem map_smul_right [ContinuousConstSMul 𝕜 F₂] (c : 𝕜) (f : E₁ →L[𝕜] E₂)
    (g : F₁ →L[𝕜] F₂) : map f (c • g) = c • map f g :=
  continuousLinearMap_ext fun _ _ ↦ by apply ext; simp

end ProjectiveTensor

end ProjectiveTensorMap

end LocallyConvex

section WithSeminormsProjectiveTensor

variable {𝕜 E F ι κ : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- If `E` and `F` carry directed generating seminorm families `p` and `q`, then the projective
tensor topology is generated by `(i, j) ↦ ProjectiveTensor.seminorm (p i) (q j)`. -/
theorem WithSeminorms.projectiveTensor {p : SeminormFamily 𝕜 E ι} {q : SeminormFamily 𝕜 F κ}
    (hp : WithSeminorms p) (hq : WithSeminorms q)
    (hp_dir : ∀ s : Finset ι, ∃ i : ι, ∃ C : ℝ≥0, s.sup p ≤ C • p i)
    (hq_dir : ∀ t : Finset κ, ∃ j : κ, ∃ C : ℝ≥0, t.sup q ≤ C • q j) :
    WithSeminorms (fun ij : ι × κ ↦
      LocallyConvex.ProjectiveTensor.seminorm (p ij.1) (q ij.2)) := by
  refine LocallyConvex.ProjectiveTensor.withSeminorms.congr ?_ ?_
  · intro ij
    exact ⟨{(⟨p ij.1, hp.continuous_seminorm ij.1⟩, ⟨q ij.2, hq.continuous_seminorm ij.2⟩)}, 1,
      fun u ↦ by simp [LocallyConvex.ProjectiveTensor.seminorm_apply]⟩
  · intro ⟨⟨p', hp'⟩, ⟨q', hq'⟩⟩
    obtain ⟨s, C₁, -, hs⟩ := Seminorm.bound_of_continuous hp p' hp'
    obtain ⟨t, C₂, -, ht⟩ := Seminorm.bound_of_continuous hq q' hq'
    obtain ⟨i, D₁, hi⟩ := hp_dir s
    obtain ⟨j, D₂, hj⟩ := hq_dir t
    have hp_le : p' ≤ (C₁ * D₁) • p i := hs.trans (by
      rw [mul_smul]; exact IsOrderedSMul.smul_le_smul_left _ _ hi C₁)
    have hq_le : q' ≤ (C₂ * D₂) • q j := ht.trans (by
      rw [mul_smul]; exact IsOrderedSMul.smul_le_smul_left _ _ hj C₂)
    refine ⟨{(i, j)}, (C₁ * D₁) * (C₂ * D₂), fun u ↦ ?_⟩
    rw [Finset.sup_singleton]
    exact Seminorm.projectiveTensor_le_of_le_smul hp_le hq_le u.toTensorProduct

/-- For any generating seminorm families `p` and `q` (without directedness), the projective tensor
topology is generated by `(s, t) ↦ ProjectiveTensor.seminorm (s.sup p) (t.sup q)`. -/
theorem WithSeminorms.projectiveTensor_finsetSup
    {p : SeminormFamily 𝕜 E ι} {q : SeminormFamily 𝕜 F κ}
    (hp : WithSeminorms p) (hq : WithSeminorms q) :
    WithSeminorms (fun st : Finset ι × Finset κ ↦
      LocallyConvex.ProjectiveTensor.seminorm (st.1.sup p) (st.2.sup q)) := by
  refine LocallyConvex.ProjectiveTensor.withSeminorms.congr ?_ ?_
  · intro ⟨s, t⟩
    exact ⟨{(⟨s.sup p, hp.continuous_finsetSup_seminorm s⟩,
      ⟨t.sup q, hq.continuous_finsetSup_seminorm t⟩)}, 1,
      fun u ↦ by simp [LocallyConvex.ProjectiveTensor.seminorm_apply]⟩
  · intro ⟨⟨p', hp'⟩, ⟨q', hq'⟩⟩
    obtain ⟨s, C₁, -, hs⟩ := Seminorm.bound_of_continuous hp p' hp'
    obtain ⟨t, C₂, -, ht⟩ := Seminorm.bound_of_continuous hq q' hq'
    refine ⟨{(s, t)}, C₁ * C₂, fun u ↦ ?_⟩
    rw [Finset.sup_singleton]
    exact Seminorm.projectiveTensor_le_of_le_smul hs ht u.toTensorProduct

/-- For monotone `ℕ`-indexed generating seminorm families `p` and `q`, the diagonal sequence
`k ↦ ProjectiveTensor.seminorm (p k) (q k)` generates the projective tensor topology. -/
theorem WithSeminorms.projectiveTensor_monotone
    {p : ℕ → Seminorm 𝕜 E} {q : ℕ → Seminorm 𝕜 F}
    (hp : WithSeminorms p) (hq : WithSeminorms q)
    (hp_mono : Monotone p) (hq_mono : Monotone q) :
    WithSeminorms (fun k : ℕ ↦ LocallyConvex.ProjectiveTensor.seminorm (p k) (q k)) := by
  have hp_dir : ∀ s : Finset ℕ, ∃ i : ℕ, ∃ C : ℝ≥0, s.sup p ≤ C • p i := fun s ↦
    ⟨s.sup id, 1, by
      rw [one_smul]; exact Finset.sup_le fun i hi ↦ hp_mono (Finset.le_sup (f := id) hi)⟩
  have hq_dir : ∀ t : Finset ℕ, ∃ j : ℕ, ∃ C : ℝ≥0, t.sup q ≤ C • q j := fun t ↦
    ⟨t.sup id, 1, by
      rw [one_smul]; exact Finset.sup_le fun j hj ↦ hq_mono (Finset.le_sup (f := id) hj)⟩
  refine (hp.projectiveTensor hq hp_dir hq_dir).congr (fun k ↦ ⟨{(k, k)}, 1, by simp⟩) ?_
  intro ⟨i, j⟩
  refine ⟨{max i j}, 1, fun u ↦ ?_⟩
  rw [Finset.sup_singleton, one_smul]
  exact Seminorm.projectiveTensor_mono (hp_mono (le_max_left i j))
    (hq_mono (le_max_right i j)) u.toTensorProduct

/-- The projective tensor product of two normable spaces is normable. -/
theorem IsNormableSpace.projectiveTensor [IsNormableSpace 𝕜 E] [IsNormableSpace 𝕜 F] :
    IsNormableSpace 𝕜 (LocallyConvex.ProjectiveTensor 𝕜 E F) := by
  let p := IsNormableSpace.seminorm 𝕜 E
  let q := IsNormableSpace.seminorm 𝕜 F
  have hprod : WithSeminorms (fun _ : Unit × Unit ↦
      LocallyConvex.ProjectiveTensor.seminorm p q) :=
    (IsNormableSpace.withSeminorms_seminorm 𝕜 E).projectiveTensor
      (IsNormableSpace.withSeminorms_seminorm 𝕜 F)
      (fun _ ↦ ⟨(), 1, by rw [one_smul]; exact Finset.sup_le fun _ _ ↦ le_rfl⟩)
      (fun _ ↦ ⟨(), 1, by rw [one_smul]; exact Finset.sup_le fun _ _ ↦ le_rfl⟩)
  exact ⟨LocallyConvex.ProjectiveTensor.seminorm p q,
    hprod.congr_equiv ⟨fun _ ↦ ((), ()), fun _ ↦ (), fun _ ↦ rfl, fun _ ↦ rfl⟩⟩

end WithSeminormsProjectiveTensor

/-! ### Completed locally convex projective tensor product -/

namespace LocallyConvex

/-- The separated uniform completion `E ⊗̂_π F` of `LocallyConvex.ProjectiveTensor 𝕜 E F`. -/
abbrev CompletedProjectiveTensor (𝕜 E F : Type*) [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] :=
  UniformSpace.Completion (ProjectiveTensor 𝕜 E F)

namespace CompletedProjectiveTensor

section Basic

variable {𝕜 E F : Type*} [NormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

variable (𝕜 E F) in
/-- Canonical bilinear pure-tensor map `E →ₗ[𝕜] F →ₗ[𝕜] CompletedProjectiveTensor 𝕜 E F`. -/
noncomputable def tmul : E →ₗ[𝕜] F →ₗ[𝕜] CompletedProjectiveTensor 𝕜 E F :=
  (ProjectiveTensor.tmul 𝕜 E F).compr₂
    (UniformSpace.Completion.toComplL (S := 𝕜) (α := ProjectiveTensor 𝕜 E F)).toLinearMap

@[simp] theorem tmul_apply (x : E) (y : F) :
    tmul 𝕜 E F x y = ((ProjectiveTensor.tmul 𝕜 E F x y : ProjectiveTensor 𝕜 E F) :
      CompletedProjectiveTensor 𝕜 E F) := rfl

/-- Joint continuity of `(x, y) ↦ CompletedProjectiveTensor.tmul 𝕜 E F x y`. -/
@[fun_prop]
theorem continuous_tmul [ContinuousSub E] [ContinuousSub F] :
    Continuous (fun z : E × F ↦ tmul 𝕜 E F z.1 z.2) :=
  (UniformSpace.Completion.continuous_coe _).comp ProjectiveTensor.continuous_tmul

/-- Continuous extension of `ProjectiveTensor.seminorm p q` to `CompletedProjectiveTensor 𝕜 E F`. -/
noncomputable def seminorm {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F}
    (hp : Continuous p) (hq : Continuous q) : Seminorm 𝕜 (CompletedProjectiveTensor 𝕜 E F) :=
  (ProjectiveTensor.seminorm p q).completion (ProjectiveTensor.continuous_seminorm hp hq)

@[simp] theorem seminorm_coe {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F}
    (hp : Continuous p) (hq : Continuous q) (u : ProjectiveTensor 𝕜 E F) :
    seminorm hp hq (u : CompletedProjectiveTensor 𝕜 E F) =
      (p.projectiveTensor q) u.toTensorProduct :=
  Seminorm.completion_coe _ _ u

@[fun_prop] theorem continuous_seminorm {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F}
    (hp : Continuous p) (hq : Continuous q) : Continuous (seminorm hp hq) :=
  Seminorm.continuous_completion _ _

/-- Upper bound `seminorm hp hq (tmul 𝕜 E F x y) ≤ p x * q y` on pure tensors. -/
theorem seminorm_tmul_le {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F}
    (hp : Continuous p) (hq : Continuous q) (x : E) (y : F) :
    seminorm hp hq (tmul 𝕜 E F x y) ≤ p x * q y := by
  rw [tmul_apply, seminorm_coe, ProjectiveTensor.tmul_apply]
  exact p.projectiveTensor_tmul_le q x y

/-- Two continuous linear maps from `CompletedProjectiveTensor 𝕜 E F` into a Hausdorff space agree
when they agree on pure tensors. -/
@[ext]
theorem continuousLinearMap_ext {G : Type*} [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]
    [T2Space G] {f g : CompletedProjectiveTensor 𝕜 E F →L[𝕜] G}
    (h : ∀ x y, f (tmul 𝕜 E F x y) = g (tmul 𝕜 E F x y)) : f = g := by
  have hz : f.comp (UniformSpace.Completion.toComplL (S := 𝕜)) =
      g.comp (UniformSpace.Completion.toComplL (S := 𝕜)) :=
    ProjectiveTensor.continuousLinearMap_ext fun x y ↦ by simpa using h x y
  ext u
  induction u using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq f.continuous g.continuous
  | ih a =>
    simpa only [ContinuousLinearMap.comp_apply, UniformSpace.Completion.coe_toComplL] using
      DFunLike.congr_fun hz a

/-- `CompletedProjectiveTensor 𝕜 E F` is polynormable over `𝕜`. -/
noncomputable instance instPolynormableSpace :
    PolynormableSpace 𝕜 (CompletedProjectiveTensor 𝕜 E F) :=
  ProjectiveTensor.withSeminorms.polynormableSpace_completion

/-- `CompletedProjectiveTensor 𝕜 E F` is locally convex over `ℝ` for a normed `ℝ`-algebra `𝕜`. -/
noncomputable instance instLocallyConvexSpace [NormedAlgebra ℝ 𝕜] :
    LocallyConvexSpace ℝ (CompletedProjectiveTensor 𝕜 E F) :=
  (ProjectiveTensor.withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).completion.toLocallyConvexSpace

end Basic

section RCLikeSeminorm

/-- Over `[RCLike 𝕜]`, `CompletedProjectiveTensor.seminorm` satisfies the cross-norm equality. -/
@[grind =]
theorem seminorm_tmul {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F} (hp : Continuous p) (hq : Continuous q) (x : E) (y : F) :
    seminorm hp hq (tmul 𝕜 E F x y) = p x * q y := by
  rw [tmul_apply, seminorm_coe, ProjectiveTensor.tmul_apply]
  exact p.projectiveTensor_tmul q x y

end RCLikeSeminorm

section Map

variable {𝕜 E₁ E₂ E₃ F₁ F₂ F₃ : Type*} [NormedField 𝕜]
  [AddCommGroup E₁] [Module 𝕜 E₁] [TopologicalSpace E₁]
  [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂]
  [AddCommGroup E₃] [Module 𝕜 E₃] [TopologicalSpace E₃]
  [AddCommGroup F₁] [Module 𝕜 F₁] [TopologicalSpace F₁]
  [AddCommGroup F₂] [Module 𝕜 F₂] [TopologicalSpace F₂]
  [AddCommGroup F₃] [Module 𝕜 F₃] [TopologicalSpace F₃]

/-- Functorial continuous linear extension
`f ⊗̂ g : CompletedProjectiveTensor 𝕜 E₁ F₁ →L[𝕜] CompletedProjectiveTensor 𝕜 E₂ F₂`. -/
noncomputable def map (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) :
    CompletedProjectiveTensor 𝕜 E₁ F₁ →L[𝕜] CompletedProjectiveTensor 𝕜 E₂ F₂ :=
  (ProjectiveTensor.map f g).completion

@[simp] theorem map_coe (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) (u : ProjectiveTensor 𝕜 E₁ F₁) :
    map f g (u : CompletedProjectiveTensor 𝕜 E₁ F₁) =
      ((ProjectiveTensor.map f g u : ProjectiveTensor 𝕜 E₂ F₂) :
        CompletedProjectiveTensor 𝕜 E₂ F₂) := ContinuousLinearMap.completion_apply_coe _ u

@[grind =] theorem map_tmul (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) (x : E₁) (y : F₁) :
    map f g (tmul 𝕜 E₁ F₁ x y) = tmul 𝕜 E₂ F₂ (f x) (g y) := by simp [tmul_apply]

@[simp] theorem map_id :
    map (ContinuousLinearMap.id 𝕜 E₁) (ContinuousLinearMap.id 𝕜 F₁) =
      ContinuousLinearMap.id 𝕜 (CompletedProjectiveTensor 𝕜 E₁ F₁) :=
  continuousLinearMap_ext fun _ _ ↦ by simp

theorem map_comp (f₂ : E₂ →L[𝕜] E₃) (f₁ : E₁ →L[𝕜] E₂) (g₂ : F₂ →L[𝕜] F₃) (g₁ : F₁ →L[𝕜] F₂) :
    map (f₂.comp f₁) (g₂.comp g₁) = (map f₂ g₂).comp (map f₁ g₁) :=
  continuousLinearMap_ext fun _ _ ↦ by simp

@[simp] theorem map_zero_left (g : F₁ →L[𝕜] F₂) : map (0 : E₁ →L[𝕜] E₂) g = 0 :=
  continuousLinearMap_ext fun _ _ ↦ by simp

@[simp] theorem map_zero_right (f : E₁ →L[𝕜] E₂) : map f (0 : F₁ →L[𝕜] F₂) = 0 :=
  continuousLinearMap_ext fun _ _ ↦ by simp

@[simp] theorem map_add_left [ContinuousAdd E₂] (f₁ f₂ : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) :
    map (f₁ + f₂) g = map f₁ g + map f₂ g :=
  continuousLinearMap_ext fun _ _ ↦ by simp [UniformSpace.Completion.coe_add]

@[simp] theorem map_add_right [ContinuousAdd F₂] (f : E₁ →L[𝕜] E₂) (g₁ g₂ : F₁ →L[𝕜] F₂) :
    map f (g₁ + g₂) = map f g₁ + map f g₂ :=
  continuousLinearMap_ext fun _ _ ↦ by simp [UniformSpace.Completion.coe_add]

@[simp] theorem map_smul_left [ContinuousConstSMul 𝕜 E₂] (c : 𝕜) (f : E₁ →L[𝕜] E₂)
    (g : F₁ →L[𝕜] F₂) : map (c • f) g = c • map f g :=
  continuousLinearMap_ext fun _ _ ↦ by simp

@[simp] theorem map_smul_right [ContinuousConstSMul 𝕜 F₂] (c : 𝕜) (f : E₁ →L[𝕜] E₂)
    (g : F₁ →L[𝕜] F₂) : map f (c • g) = c • map f g :=
  continuousLinearMap_ext fun _ _ ↦ by simp

end Map

section Projections

variable {𝕜 E F : Type*} [NormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- If `P₁` and `P₂` are continuous linear projections, then `CompletedProjectiveTensor.map P₁ P₂`
is a continuous linear projection. -/
theorem map_comp_self_of_proj {P₁ : E →L[𝕜] E} {P₂ : F →L[𝕜] F}
    (hP₁ : P₁.comp P₁ = P₁) (hP₂ : P₂.comp P₂ = P₂) :
    (map P₁ P₂).comp (map P₁ P₂) = map P₁ P₂ := by rw [← map_comp, hP₁, hP₂]

/-- The range and kernel of `CompletedProjectiveTensor.map P₁ P₂` are topological complements when
`P₁` and `P₂` are continuous linear projections. -/
theorem isTopCompl_range_ker_map {P₁ : E →L[𝕜] E} {P₂ : F →L[𝕜] F}
    (hP₁ : P₁.comp P₁ = P₁) (hP₂ : P₂.comp P₂ = P₂) :
    Submodule.IsTopCompl (LinearMap.range (map P₁ P₂).toLinearMap)
      (LinearMap.ker (map P₁ P₂).toLinearMap) :=
  ContinuousLinearMap.IsIdempotentElem.isTopCompl (map_comp_self_of_proj hP₁ hP₂)

/-- Topological linear isomorphism identifying the range of the tensor projection `map P₁ P₂` with
`CompletedProjectiveTensor 𝕜 (LinearMap.range P₁.toLinearMap) (LinearMap.range P₂.toLinearMap)`. -/
noncomputable def rangeMapProjEquiv {P₁ : E →L[𝕜] E} {P₂ : F →L[𝕜] F}
    (hP₁ : P₁.comp P₁ = P₁) (hP₂ : P₂.comp P₂ = P₂) :
    LinearMap.range (map P₁ P₂).toLinearMap ≃L[𝕜]
      CompletedProjectiveTensor 𝕜 (LinearMap.range P₁.toLinearMap)
        (LinearMap.range P₂.toLinearMap) := by
  let i₁ := (LinearMap.range P₁.toLinearMap).subtypeL
  let i₂ := (LinearMap.range P₂.toLinearMap).subtypeL
  let r₁ := P₁.codRestrict (LinearMap.range P₁.toLinearMap) fun x ↦ ⟨x, rfl⟩
  let r₂ := P₂.codRestrict (LinearMap.range P₂.toLinearMap) fun y ↦ ⟨y, rfl⟩
  have hri₁ : r₁.comp i₁ = ContinuousLinearMap.id 𝕜 _ := by
    ext ⟨_, ⟨x₀, rfl⟩⟩; exact DFunLike.congr_fun hP₁ x₀
  have hri₂ : r₂.comp i₂ = ContinuousLinearMap.id 𝕜 _ := by
    ext ⟨_, ⟨y₀, rfl⟩⟩; exact DFunLike.congr_fun hP₂ y₀
  have hir₁ : i₁.comp r₁ = P₁ := by ext _; rfl
  have hir₂ : i₂.comp r₂ = P₂ := by ext _; rfl
  let Φ := map i₁ i₂
  let Ψ := map r₁ r₂
  have hΨΦ : Ψ.comp Φ = ContinuousLinearMap.id 𝕜 _ := by
    simp only [Φ, Ψ, ← map_comp, hri₁, hri₂, map_id]
  have hΦΨ : Φ.comp Ψ = map P₁ P₂ := by simp only [Φ, Ψ, ← map_comp, hir₁, hir₂]
  let toCLM := Ψ.comp (LinearMap.range (map P₁ P₂).toLinearMap).subtypeL
  let invCLM := Φ.codRestrict (LinearMap.range (map P₁ P₂).toLinearMap) fun z ↦ ⟨Φ z, by
    change (map P₁ P₂) (Φ z) = Φ z
    have h1 : (map P₁ P₂) (Φ z) = Φ (Ψ (Φ z)) := (DFunLike.congr_fun hΦΨ (Φ z)).symm
    have h2 : Ψ (Φ z) = z := DFunLike.congr_fun hΨΦ z
    rw [h1, h2]⟩
  exact
    { toLinearMap := toCLM.toLinearMap, invFun := invCLM
      left_inv := fun ⟨u, ⟨w, hw⟩⟩ ↦ by
        apply Subtype.ext; change Φ (Ψ u) = u
        have h1 : Φ (Ψ u) = (map P₁ P₂) u := DFunLike.congr_fun hΦΨ u
        rw [h1, ← hw]
        exact DFunLike.congr_fun (map_comp_self_of_proj hP₁ hP₂) w
      right_inv := fun z ↦ DFunLike.congr_fun hΨΦ z
      continuous_toFun := toCLM.continuous, continuous_invFun := invCLM.continuous }

/-- The 4-summand decomposition helper for `(1 - map P₁ P₂)` on a pure tensor. -/
theorem sub_map_proj_tmul (P₁ : E →L[𝕜] E) (P₂ : F →L[𝕜] F) (x : E) (y : F) :
    (ContinuousLinearMap.id 𝕜 (CompletedProjectiveTensor 𝕜 E F) - map P₁ P₂) (tmul 𝕜 E F x y) =
      tmul 𝕜 E F (P₁ x) (y - P₂ y) + tmul 𝕜 E F (x - P₁ x) (P₂ y) +
        tmul 𝕜 E F (x - P₁ x) (y - P₂ y) := by
  have hexp : tmul 𝕜 E F x y =
      tmul 𝕜 E F (P₁ x) (P₂ y) + tmul 𝕜 E F (P₁ x) (y - P₂ y) +
        tmul 𝕜 E F (x - P₁ x) (P₂ y) + tmul 𝕜 E F (x - P₁ x) (y - P₂ y) := by
    conv_lhs => rw [← add_sub_cancel (P₁ x) x, ← add_sub_cancel (P₂ y) y]
    simp only [map_add, LinearMap.add_apply]; abel
  simp only [sub_apply, ContinuousLinearMap.id_apply, map_tmul]; rw [hexp]; abel

/-- Triangle-inequality seminorm bound on `(1 - map P₁ P₂) (tmul 𝕜 E F x y)` via the 4-summand
decomposition. -/
theorem seminorm_sub_map_proj_tmul_le {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F}
    (hp : Continuous p) (hq : Continuous q) (P₁ : E →L[𝕜] E) (P₂ : F →L[𝕜] F) (x : E) (y : F) :
    seminorm hp hq
        ((ContinuousLinearMap.id 𝕜 (CompletedProjectiveTensor 𝕜 E F) - map P₁ P₂)
          (tmul 𝕜 E F x y)) ≤
      p (P₁ x) * q (y - P₂ y) + p (x - P₁ x) * q (P₂ y) + p (x - P₁ x) * q (y - P₂ y) := by
  rw [sub_map_proj_tmul]
  have h1 := map_add_le_add (seminorm hp hq)
    (tmul 𝕜 E F (P₁ x) (y - P₂ y) + tmul 𝕜 E F (x - P₁ x) (P₂ y))
    (tmul 𝕜 E F (x - P₁ x) (y - P₂ y))
  have h2 := map_add_le_add (seminorm hp hq)
    (tmul 𝕜 E F (P₁ x) (y - P₂ y)) (tmul 𝕜 E F (x - P₁ x) (P₂ y))
  have h3 := seminorm_tmul_le hp hq (P₁ x) (y - P₂ y)
  have h4 := seminorm_tmul_le hp hq (x - P₁ x) (P₂ y)
  have h5 := seminorm_tmul_le hp hq (x - P₁ x) (y - P₂ y)
  linarith

end Projections

end CompletedProjectiveTensor

end LocallyConvex

section CompletedWithSeminormsAndPermanence

variable {𝕜 E F ι κ : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- Directed generating seminorm families on `E` and `F` induce a generating family of extended
cross-seminorms on `CompletedProjectiveTensor 𝕜 E F`. -/
theorem WithSeminorms.completedProjectiveTensor
    {p : SeminormFamily 𝕜 E ι} {q : SeminormFamily 𝕜 F κ}
    (hp : WithSeminorms p) (hq : WithSeminorms q)
    (hp_dir : ∀ s : Finset ι, ∃ i : ι, ∃ C : ℝ≥0, s.sup p ≤ C • p i)
    (hq_dir : ∀ t : Finset κ, ∃ j : κ, ∃ C : ℝ≥0, t.sup q ≤ C • q j) :
    WithSeminorms (fun ij : ι × κ ↦
      LocallyConvex.CompletedProjectiveTensor.seminorm
        (hp.continuous_seminorm ij.1) (hq.continuous_seminorm ij.2)) :=
  (hp.projectiveTensor hq hp_dir hq_dir).completion

/-- Monotone `ℕ`-indexed generating seminorm families induce a diagonal generating sequence of
extended cross-seminorms on `CompletedProjectiveTensor 𝕜 E F`. -/
theorem WithSeminorms.completedProjectiveTensor_monotone
    {p : ℕ → Seminorm 𝕜 E} {q : ℕ → Seminorm 𝕜 F}
    (hp : WithSeminorms p) (hq : WithSeminorms q)
    (hp_mono : Monotone p) (hq_mono : Monotone q) :
    WithSeminorms (fun k : ℕ ↦
      LocallyConvex.CompletedProjectiveTensor.seminorm
        (hp.continuous_seminorm k) (hq.continuous_seminorm k)) :=
  (hp.projectiveTensor_monotone hq hp_mono hq_mono).completion

/-- The completed projective tensor product of two normable spaces is normable (hence Banach). -/
theorem IsNormableSpace.completedProjectiveTensor [IsNormableSpace 𝕜 E] [IsNormableSpace 𝕜 F] :
    IsNormableSpace 𝕜 (LocallyConvex.CompletedProjectiveTensor 𝕜 E F) := by
  have : IsNormableSpace 𝕜 (LocallyConvex.ProjectiveTensor 𝕜 E F) :=
    IsNormableSpace.projectiveTensor
  let r := IsNormableSpace.seminorm 𝕜 (LocallyConvex.ProjectiveTensor 𝕜 E F)
  have hr : WithSeminorms (fun _ : Unit ↦ r) :=
    IsNormableSpace.withSeminorms_seminorm 𝕜 (LocallyConvex.ProjectiveTensor 𝕜 E F)
  exact ⟨r.completion (hr.continuous_seminorm ()), hr.completion⟩

/-- If `P₁` and `P₂` are continuous linear projections with normable ranges, then the range of
`CompletedProjectiveTensor.map P₁ P₂` is a Banach space (`IsNormableSpace 𝕜` and `CompleteSpace`).
-/
theorem LocallyConvex.CompletedProjectiveTensor.isNormableSpace_and_completeSpace_range_map_proj
    {P₁ : E →L[𝕜] E} {P₂ : F →L[𝕜] F} (hP₁ : P₁.comp P₁ = P₁) (hP₂ : P₂.comp P₂ = P₂)
    [IsNormableSpace 𝕜 (LinearMap.range P₁.toLinearMap)]
    [IsNormableSpace 𝕜 (LinearMap.range P₂.toLinearMap)] :
    IsNormableSpace 𝕜 (LinearMap.range (map P₁ P₂).toLinearMap) ∧
      CompleteSpace (LinearMap.range (map P₁ P₂).toLinearMap) := by
  have : IsNormableSpace 𝕜
      (CompletedProjectiveTensor 𝕜 (LinearMap.range P₁.toLinearMap)
        (LinearMap.range P₂.toLinearMap)) := IsNormableSpace.completedProjectiveTensor
  exact ⟨(rangeMapProjEquiv hP₁ hP₂).isNormableSpace,
    ((isTopCompl_range_ker_map hP₁ hP₂).isClosed).completeSpace_coe⟩

end CompletedWithSeminormsAndPermanence

section FrechetAndWitness

/-- The completed projective tensor product of two Fréchet spaces is a Fréchet space. -/
theorem IsFrechetSpace.completedProjectiveTensor {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]
    [AddCommGroup F] [Module 𝕜 F] [UniformSpace F]
    [IsFrechetSpace 𝕜 E] [IsFrechetSpace 𝕜 F] :
    IsFrechetSpace 𝕜 (LocallyConvex.CompletedProjectiveTensor 𝕜 E F) := by
  obtain ⟨p, hp_mono, hp⟩ := IsFrechetSpace.exists_monotone_nat (𝕜 := 𝕜) (E := E)
  obtain ⟨q, hq_mono, hq⟩ := IsFrechetSpace.exists_monotone_nat (𝕜 := 𝕜) (E := F)
  exact IsFrechetSpace.of_withSeminorms
    (hp.completedProjectiveTensor_monotone hq hp_mono hq_mono)

/-- Positive nontrivial witness: `CompletedProjectiveTensor 𝕜 (EuclideanSpace 𝕜 (Fin 2))
(EuclideanSpace 𝕜 (Fin 2))` is nontrivial and a Fréchet space over `[RCLike 𝕜]`. -/
theorem nontrivial_completedProjectiveTensor_euclideanSpace_fin_two (𝕜 : Type*) [RCLike 𝕜] :
    Nontrivial (LocallyConvex.CompletedProjectiveTensor 𝕜
      (EuclideanSpace 𝕜 (Fin 2)) (EuclideanSpace 𝕜 (Fin 2))) ∧
    IsFrechetSpace 𝕜 (LocallyConvex.CompletedProjectiveTensor 𝕜
      (EuclideanSpace 𝕜 (Fin 2)) (EuclideanSpace 𝕜 (Fin 2))) := by
  have hfrechet : IsFrechetSpace 𝕜 (LocallyConvex.CompletedProjectiveTensor 𝕜
      (EuclideanSpace 𝕜 (Fin 2)) (EuclideanSpace 𝕜 (Fin 2))) := by
    have : IsFrechetSpace 𝕜 (EuclideanSpace 𝕜 (Fin 2)) := IsFrechetSpace.of_normed
    exact IsFrechetSpace.completedProjectiveTensor
  refine ⟨?_, hfrechet⟩
  let e₀ : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
  refine ⟨LocallyConvex.CompletedProjectiveTensor.tmul 𝕜
    (EuclideanSpace 𝕜 (Fin 2)) (EuclideanSpace 𝕜 (Fin 2)) e₀ e₀, 0, fun h0 ↦ ?_⟩
  let nrm := normSeminorm 𝕜 (EuclideanSpace 𝕜 (Fin 2))
  have hcont : Continuous nrm := continuous_norm
  have hval := congr_arg (LocallyConvex.CompletedProjectiveTensor.seminorm hcont hcont) h0
  rw [LocallyConvex.CompletedProjectiveTensor.seminorm_tmul, map_zero] at hval
  simp [nrm, he₀] at hval

end FrechetAndWitness
