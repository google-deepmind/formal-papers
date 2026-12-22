/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.ProjectiveTensorLift
import PaperLib.Analysis.LocallyConvex.HomomorphismDuality

/-!
# Free Topological Modules and Balanced Completed Tensor Products

Base-field completed projective tensor cancellations `baseLeftEquiv`, `baseRightEquiv`,
functorial congruences `congr`, iterated projective tensor powers `ProjectiveTensorPower`, jointly
continuous left-factor tensor maps, free left topological `A`-modules `FreeLeftModule`, balanced
completed tensor products `BalancedCompletedTensor` (`M ⊗̂_A N`) with universal lifts and
functoriality, and free-left cancellation `BalancedCompletedTensor.freeLeftEquiv`.

## Main declarations

- `LocallyConvex.CompletedProjectiveTensor.continuous_map_left_bilinear`: joint continuity of
  `(y, z) ↦ map (B y) id z` for a jointly continuous family `B`.
- `LocallyConvex.CompletedProjectiveTensor.congr`, `.baseLeftEquiv`, `.baseRightEquiv`:
  functorial equivalence and canonical isomorphisms `𝕜 ⊗̂ E ≃L[𝕜] E` and `E ⊗̂ 𝕜 ≃L[𝕜] E`.
- `LocallyConvex.ProjectiveTensorPower`: `n`-fold completed projective tensor power.
- `LocallyConvex.FreeLeftModule`: free left topological `A`-module `A ⊗̂ E` and universal lift.
- `LocallyConvex.balancingSubmodule`, `LocallyConvex.BalancedCompletedTensor`: balanced completed
  tensor product `M ⊗̂_A N`, universal lift, functorial maps/equivalences, and `freeLeftEquiv`.

## References

* Anar Dosi, *Taylor spectrum of a Banach module over the quantum plane*, arXiv:2412.04824
  (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology UniformSpace
open scoped NNReal TensorProduct

namespace LocallyConvex

/-! ### Left-factor bilinear tensor maps, congruences, and base-field cancellations -/

namespace CompletedProjectiveTensor

section

variable {𝕜 E F G Y : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [PolynormableSpace 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [ContinuousConstSMul 𝕜 G]
  [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y] [PolynormableSpace 𝕜 Y]
  [IsTopologicalAddGroup Y]

/-- Joint continuity of `(y, z) ↦ map (B y) id z` for a jointly continuous family of
continuous linear maps `B : Y →ₗ[𝕜] E →L[𝕜] G`. -/
theorem continuous_map_left_bilinear
    (B : Y →ₗ[𝕜] E →L[𝕜] G)
    (hB_cont : Continuous (fun z : Y × E ↦ B z.1 z.2)) :
    Continuous (fun p : Y × CompletedProjectiveTensor 𝕜 E F ↦
      map (B p.1) (ContinuousLinearMap.id 𝕜 F) p.2) := by
  let Blin : Y →ₗ[𝕜] E →ₗ[𝕜] G :=
    { toFun := fun y ↦ (B y).toLinearMap
      map_add' := fun y₁ y₂ ↦ by ext x; simp
      map_smul' := fun c y ↦ by ext x; simp }
  rw [continuous_iff_continuousAt]
  intro ⟨y₀, z₀⟩
  have hws : WithSeminorms (fun pq : {r : Seminorm 𝕜 G // Continuous r} ×
      {q : Seminorm 𝕜 F // Continuous q} ↦ seminorm pq.1.property pq.2.property) :=
    ProjectiveTensor.withSeminorms.completion
  rw [ContinuousAt, hws.tendsto_nhds]
  intro ⟨⟨r, hr⟩, ⟨q, hq⟩⟩ ε hε
  obtain ⟨q₁, q₂, C, hq₁, hq₂, _, hB_le⟩ :=
    bilinear_seminorm_bound_of_continuous Blin hB_cont hr
  have hmap_le : ∀ y : Y, ∀ z : CompletedProjectiveTensor 𝕜 E F,
      seminorm hr hq (map (B y) (ContinuousLinearMap.id 𝕜 F) z) ≤
      (C * q₁ y) * seminorm hq₂ hq z := fun y z ↦ by
    induction z using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_le ((continuous_seminorm hr hq).comp (map _ _).continuous)
        (continuous_const.mul (continuous_seminorm hq₂ hq))
    | ih u =>
      rw [map_coe, seminorm_coe, seminorm_coe, ProjectiveTensor.map_apply]
      simpa only [mul_one, mul_assoc] using
        Seminorm.projectiveTensor_map_le (p₁ := q₂) (p₂ := r) (q₁ := q) (q₂ := q)
          (f := (B y).toLinearMap) (g := (ContinuousLinearMap.id 𝕜 F).toLinearMap)
          (C₁ := C * q₁ y) (C₂ := 1)
          (fun x ↦ (hB_le y x).trans (by ring_nf; rfl)) (fun _ ↦ by simp) u.toTensorProduct
  have htend_y : Filter.Tendsto (fun p : Y × CompletedProjectiveTensor 𝕜 E F ↦ q₁ (p.1 - y₀))
      (𝓝 (y₀, z₀)) (𝓝 0) := by
    have hcont : Continuous (fun p : Y × CompletedProjectiveTensor 𝕜 E F ↦ q₁ (p.1 - y₀)) :=
      hq₁.comp (continuous_fst.sub continuous_const)
    simpa using hcont.tendsto (y₀, z₀)
  have htend_z : Filter.Tendsto (fun p : Y × CompletedProjectiveTensor 𝕜 E F ↦
      seminorm hq₂ hq (p.2 - z₀)) (𝓝 (y₀, z₀)) (𝓝 0) := by
    have hcont : Continuous (fun p : Y × CompletedProjectiveTensor 𝕜 E F ↦
        seminorm hq₂ hq (p.2 - z₀)) :=
      (continuous_seminorm hq₂ hq).comp (continuous_snd.sub continuous_const)
    simpa using hcont.tendsto (y₀, z₀)
  have htend_fix : Filter.Tendsto (fun p : Y × CompletedProjectiveTensor 𝕜 E F ↦
      seminorm hr hq (map (B y₀) (ContinuousLinearMap.id 𝕜 F) (p.2 - z₀)))
      (𝓝 (y₀, z₀)) (𝓝 0) := by
    have hcont : Continuous (fun p : Y × CompletedProjectiveTensor 𝕜 E F ↦
        seminorm hr hq (map (B y₀) (ContinuousLinearMap.id 𝕜 F) (p.2 - z₀))) :=
      (continuous_seminorm hr hq).comp
        ((map (B y₀) (ContinuousLinearMap.id 𝕜 F)).continuous.comp
          (continuous_snd.sub continuous_const))
    simpa using hcont.tendsto (y₀, z₀)
  have hsum : Filter.Tendsto (fun p : Y × CompletedProjectiveTensor 𝕜 E F ↦
      (C * q₁ (p.1 - y₀)) * seminorm hq₂ hq (p.2 - z₀) +
      seminorm hr hq (map (B y₀) (ContinuousLinearMap.id 𝕜 F) (p.2 - z₀)) +
      (C * q₁ (p.1 - y₀)) * seminorm hq₂ hq z₀) (𝓝 (y₀, z₀)) (𝓝 0) := by
    simpa using (((tendsto_const_nhds.mul htend_y).mul htend_z).add htend_fix).add
      ((tendsto_const_nhds.mul htend_y).mul tendsto_const_nhds)
  filter_upwards [hsum.eventually_lt_const hε] with p' hp'
  have hmap_sub : map (B (p'.1 - y₀)) (ContinuousLinearMap.id 𝕜 F) =
      map (B p'.1) (ContinuousLinearMap.id 𝕜 F) - map (B y₀) (ContinuousLinearMap.id 𝕜 F) :=
    continuousLinearMap_ext fun _ _ ↦ by
      simp only [map_tmul, ContinuousLinearMap.id_apply, map_sub, sub_apply, LinearMap.sub_apply]
  have hdecomp : map (B p'.1) (ContinuousLinearMap.id 𝕜 F) p'.2 -
        map (B y₀) (ContinuousLinearMap.id 𝕜 F) z₀ =
      map (B (p'.1 - y₀)) (ContinuousLinearMap.id 𝕜 F) (p'.2 - z₀) +
      map (B y₀) (ContinuousLinearMap.id 𝕜 F) (p'.2 - z₀) +
      map (B (p'.1 - y₀)) (ContinuousLinearMap.id 𝕜 F) z₀ := by
    rw [hmap_sub]; simp only [map_sub, sub_apply]; abel
  change seminorm hr hq _ < ε
  rw [hdecomp]
  have h1 := map_add_le_add (seminorm hr hq)
    (map (B (p'.1 - y₀)) (ContinuousLinearMap.id 𝕜 F) (p'.2 - z₀) +
      map (B y₀) (ContinuousLinearMap.id 𝕜 F) (p'.2 - z₀))
    (map (B (p'.1 - y₀)) (ContinuousLinearMap.id 𝕜 F) z₀)
  have h2 := map_add_le_add (seminorm hr hq)
    (map (B (p'.1 - y₀)) (ContinuousLinearMap.id 𝕜 F) (p'.2 - z₀))
    (map (B y₀) (ContinuousLinearMap.id 𝕜 F) (p'.2 - z₀))
  have h3 := hmap_le (p'.1 - y₀) (p'.2 - z₀)
  have h4 := hmap_le (p'.1 - y₀) z₀
  linarith

end

section

variable {𝕜 E₁ E₂ F₁ F₂ : Type*} [NormedField 𝕜]
  [AddCommGroup E₁] [Module 𝕜 E₁] [TopologicalSpace E₁]
  [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂]
  [AddCommGroup F₁] [Module 𝕜 F₁] [TopologicalSpace F₁]
  [AddCommGroup F₂] [Module 𝕜 F₂] [TopologicalSpace F₂]

/-- Topological `𝕜`-linear equivalence `E₁ ⊗̂_π F₁ ≃L[𝕜] E₂ ⊗̂_π F₂` induced by
topological `𝕜`-linear equivalences `e₁ : E₁ ≃L[𝕜] E₂` and `e₂ : F₁ ≃L[𝕜] F₂`. -/
noncomputable def congr (e₁ : E₁ ≃L[𝕜] E₂) (e₂ : F₁ ≃L[𝕜] F₂) :
    CompletedProjectiveTensor 𝕜 E₁ F₁ ≃L[𝕜] CompletedProjectiveTensor 𝕜 E₂ F₂ :=
  let f : CompletedProjectiveTensor 𝕜 E₁ F₁ →L[𝕜] CompletedProjectiveTensor 𝕜 E₂ F₂ :=
    map e₁.toContinuousLinearMap e₂.toContinuousLinearMap
  let g : CompletedProjectiveTensor 𝕜 E₂ F₂ →L[𝕜] CompletedProjectiveTensor 𝕜 E₁ F₁ :=
    map e₁.symm.toContinuousLinearMap e₂.symm.toContinuousLinearMap
  { toFun := f
    invFun := g
    map_add' := f.map_add
    map_smul' := f.map_smul
    continuous_toFun := f.continuous
    continuous_invFun := g.continuous
    left_inv := fun z ↦ by
      have h : g.comp f = ContinuousLinearMap.id 𝕜 _ := by
        rw [← map_comp]
        convert map_id using 2 <;> ext x <;> simp
      exact DFunLike.congr_fun h z
    right_inv := fun z ↦ by
      have h : f.comp g = ContinuousLinearMap.id 𝕜 _ := by
        rw [← map_comp]
        convert map_id using 2 <;> ext x <;> simp
      exact DFunLike.congr_fun h z }

@[simp] theorem congr_apply (e₁ : E₁ ≃L[𝕜] E₂) (e₂ : F₁ ≃L[𝕜] F₂)
    (z : CompletedProjectiveTensor 𝕜 E₁ F₁) :
    congr e₁ e₂ z = map e₁.toContinuousLinearMap e₂.toContinuousLinearMap z := by rfl

@[simp] theorem congr_symm_apply (e₁ : E₁ ≃L[𝕜] E₂) (e₂ : F₁ ≃L[𝕜] F₂)
    (z : CompletedProjectiveTensor 𝕜 E₂ F₂) :
    (congr e₁ e₂).symm z =
      map e₁.symm.toContinuousLinearMap e₂.symm.toContinuousLinearMap z := by rfl

@[grind =] theorem congr_tmul (e₁ : E₁ ≃L[𝕜] E₂) (e₂ : F₁ ≃L[𝕜] F₂) (x : E₁) (y : F₁) :
    congr e₁ e₂ (tmul 𝕜 E₁ F₁ x y) = tmul 𝕜 E₂ F₂ (e₁ x) (e₂ y) := by
  simp [congr_apply]

end

private def baseRightBilin (𝕜 E : Type*) [CommSemiring 𝕜] [AddCommGroup E] [Module 𝕜 E] :
    E →ₗ[𝕜] 𝕜 →ₗ[𝕜] E where
  toFun x :=
    { toFun := fun c ↦ c • x
      map_add' := fun c₁ c₂ ↦ add_smul c₁ c₂ x
      map_smul' := fun c₁ c₂ ↦ by simp [smul_smul] }
  map_add' x₁ x₂ := LinearMap.ext fun c ↦ by simp [smul_add]
  map_smul' c x := LinearMap.ext fun c' ↦ by simp [smul_smul, mul_comm]

section

variable (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E] [T2Space E]
  [CompleteSpace E] [PolynormableSpace 𝕜 E] [ContinuousSMul 𝕜 E]

/-- Canonical topological linear isomorphism `𝕜 ⊗̂ E ≃L[𝕜] E`. -/
noncomputable def baseLeftEquiv : CompletedProjectiveTensor 𝕜 𝕜 E ≃L[𝕜] E :=
  let hB : Continuous (fun z : 𝕜 × E ↦ LinearMap.lsmul 𝕜 E z.1 z.2) := continuous_smul
  let toCLM : CompletedProjectiveTensor 𝕜 𝕜 E →L[𝕜] E :=
    liftContinuous (LinearMap.lsmul 𝕜 E) hB
  let invCLM : E →L[𝕜] CompletedProjectiveTensor 𝕜 𝕜 E :=
    { toLinearMap :=
        { toFun := fun x ↦ tmul 𝕜 𝕜 E 1 x
          map_add' := fun x₁ x₂ ↦ (tmul 𝕜 𝕜 E 1).map_add x₁ x₂
          map_smul' := fun c x ↦ (tmul 𝕜 𝕜 E 1).map_smul c x }
      cont := by fun_prop }
  { toFun := toCLM
    invFun := invCLM
    map_add' := toCLM.map_add
    map_smul' := toCLM.map_smul
    continuous_toFun := toCLM.continuous
    continuous_invFun := invCLM.continuous
    left_inv := fun z ↦ by
      have hcomp : invCLM.comp toCLM = ContinuousLinearMap.id 𝕜 _ :=
        continuousLinearMap_ext fun c x ↦ by
          have hto : toCLM (tmul 𝕜 𝕜 E c x) = c • x :=
            liftContinuous_tmul (LinearMap.lsmul 𝕜 E) hB c x
          change invCLM (toCLM (tmul 𝕜 𝕜 E c x)) = tmul 𝕜 𝕜 E c x
          rw [hto]
          change tmul 𝕜 𝕜 E 1 (c • x) = tmul 𝕜 𝕜 E c x
          rw [map_smul, ← LinearMap.smul_apply, ← (tmul 𝕜 𝕜 E).map_smul, smul_eq_mul, mul_one]
      exact DFunLike.congr_fun hcomp z
    right_inv := fun x ↦ by
      have hto : toCLM (tmul 𝕜 𝕜 E 1 x) = (1 : 𝕜) • x :=
        liftContinuous_tmul (LinearMap.lsmul 𝕜 E) hB 1 x
      exact hto.trans (one_smul 𝕜 x) }

/-- Action of `CompletedProjectiveTensor.baseLeftEquiv` on pure tensors. -/
@[grind =] theorem baseLeftEquiv_tmul (c : 𝕜) (x : E) :
    baseLeftEquiv 𝕜 E (tmul 𝕜 𝕜 E c x) = c • x :=
  liftContinuous_tmul (LinearMap.lsmul 𝕜 E) continuous_smul c x

@[simp] theorem baseLeftEquiv_symm_apply (x : E) :
    (baseLeftEquiv 𝕜 E).symm x = tmul 𝕜 𝕜 E 1 x := by rfl

/-- Canonical topological linear isomorphism `E ⊗̂ 𝕜 ≃L[𝕜] E`. -/
noncomputable def baseRightEquiv : CompletedProjectiveTensor 𝕜 E 𝕜 ≃L[𝕜] E :=
  let hB : Continuous (fun z : E × 𝕜 ↦ baseRightBilin 𝕜 E z.1 z.2) :=
    continuous_snd.smul continuous_fst
  let toCLM : CompletedProjectiveTensor 𝕜 E 𝕜 →L[𝕜] E :=
    liftContinuous (baseRightBilin 𝕜 E) hB
  let invCLM : E →L[𝕜] CompletedProjectiveTensor 𝕜 E 𝕜 :=
    { toLinearMap :=
        { toFun := fun x ↦ tmul 𝕜 E 𝕜 x 1
          map_add' := fun x₁ x₂ ↦ by rw [(tmul 𝕜 E 𝕜).map_add]; rfl
          map_smul' := fun c x ↦ by
            change tmul 𝕜 E 𝕜 (c • x) 1 = c • tmul 𝕜 E 𝕜 x 1
            rw [(tmul 𝕜 E 𝕜).map_smul, LinearMap.smul_apply] }
      cont := by fun_prop }
  { toFun := toCLM
    invFun := invCLM
    map_add' := toCLM.map_add
    map_smul' := toCLM.map_smul
    continuous_toFun := toCLM.continuous
    continuous_invFun := invCLM.continuous
    left_inv := fun z ↦ by
      have hcomp : invCLM.comp toCLM = ContinuousLinearMap.id 𝕜 _ :=
        continuousLinearMap_ext fun x c ↦ by
          have hto : toCLM (tmul 𝕜 E 𝕜 x c) = c • x :=
            liftContinuous_tmul (baseRightBilin 𝕜 E) hB x c
          change invCLM (toCLM (tmul 𝕜 E 𝕜 x c)) = tmul 𝕜 E 𝕜 x c
          rw [hto]
          change tmul 𝕜 E 𝕜 (c • x) 1 = tmul 𝕜 E 𝕜 x c
          rw [(tmul 𝕜 E 𝕜).map_smul, LinearMap.smul_apply, ← (tmul 𝕜 E 𝕜 x).map_smul,
            smul_eq_mul, mul_one]
      exact DFunLike.congr_fun hcomp z
    right_inv := fun x ↦ by
      have hto : toCLM (tmul 𝕜 E 𝕜 x 1) = (1 : 𝕜) • x :=
        liftContinuous_tmul (baseRightBilin 𝕜 E) hB x 1
      exact hto.trans (one_smul 𝕜 x) }

/-- Action of `CompletedProjectiveTensor.baseRightEquiv` on pure tensors. -/
@[grind =] theorem baseRightEquiv_tmul (x : E) (c : 𝕜) :
    baseRightEquiv 𝕜 E (tmul 𝕜 E 𝕜 x c) = c • x :=
  liftContinuous_tmul (baseRightBilin 𝕜 E) (continuous_snd.smul continuous_fst) x c

@[simp] theorem baseRightEquiv_symm_apply (x : E) :
    (baseRightEquiv 𝕜 E).symm x = tmul 𝕜 E 𝕜 x 1 := by rfl

end

end CompletedProjectiveTensor

/-! ### Iterated completed projective tensor powers `ProjectiveTensorPower` -/

section

universe u₁ u₂

/-- Bundled recursive data for `ProjectiveTensorPower 𝕜 E n`. -/
@[expose] noncomputable def ProjectiveTensorPower.level (𝕜 : Type u₁) (E : Type u₂)
    [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] :
    ℕ → Σ' (T : Type (max u₁ u₂)) (_ : AddCommGroup T) (_ : Module 𝕜 T), UniformSpace T
  | 0 => ⟨ULift.{u₂, u₁} 𝕜, inferInstance, inferInstance, inferInstance⟩
  | n + 1 =>
    let p := ProjectiveTensorPower.level 𝕜 E n
    let _ := p.2.1; let _ := p.2.2.1; let _ := p.2.2.2
    ⟨CompletedProjectiveTensor 𝕜 E p.1, inferInstance, inferInstance, inferInstance⟩

/-- The `n`-fold completed projective tensor power `E^{⊗̂ n}` over `𝕜`, with `0`-th power
`ULift 𝕜` (canonically isomorphic to `𝕜`) and `(n + 1)`-th power `E ⊗̂ E^{⊗̂ n}`. -/
@[expose] def ProjectiveTensorPower (𝕜 : Type u₁) (E : Type u₂) [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] (n : ℕ) : Type (max u₁ u₂) :=
  (ProjectiveTensorPower.level 𝕜 E n).1

namespace ProjectiveTensorPower

section

variable (𝕜 : Type u₁) (E : Type u₂) [NormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- Additive group structure on `ProjectiveTensorPower 𝕜 E n`. -/
noncomputable instance instAddCommGroup (n : ℕ) :
    AddCommGroup (ProjectiveTensorPower 𝕜 E n) :=
  (ProjectiveTensorPower.level 𝕜 E n).2.1

/-- `𝕜`-module structure on `ProjectiveTensorPower 𝕜 E n`. -/
noncomputable instance instModule (n : ℕ) : Module 𝕜 (ProjectiveTensorPower 𝕜 E n) :=
  (ProjectiveTensorPower.level 𝕜 E n).2.2.1

/-- Uniform structure on `ProjectiveTensorPower 𝕜 E n`. -/
noncomputable instance instUniformSpace (n : ℕ) :
    UniformSpace (ProjectiveTensorPower 𝕜 E n) :=
  (ProjectiveTensorPower.level 𝕜 E n).2.2.2

/-- Uniform additive group structure on `ProjectiveTensorPower 𝕜 E n`. -/
instance instIsUniformAddGroup (n : ℕ) : IsUniformAddGroup (ProjectiveTensorPower 𝕜 E n) :=
  match n with
  | 0 => inferInstanceAs (IsUniformAddGroup (ULift.{u₂, u₁} 𝕜))
  | n + 1 => let _ := instIsUniformAddGroup n
    show IsUniformAddGroup (CompletedProjectiveTensor 𝕜 E (ProjectiveTensorPower 𝕜 E n)) from
      inferInstance

/-- Hausdorff separation on `ProjectiveTensorPower 𝕜 E n`. -/
instance instT2Space (n : ℕ) : T2Space (ProjectiveTensorPower 𝕜 E n) :=
  match n with
  | 0 => inferInstanceAs (T2Space (ULift.{u₂, u₁} 𝕜))
  | n + 1 => let _ := instT2Space n
    show T2Space (CompletedProjectiveTensor 𝕜 E (ProjectiveTensorPower 𝕜 E n)) from inferInstance

/-- Completeness of `ProjectiveTensorPower 𝕜 E n` when `𝕜` is complete. -/
instance instCompleteSpace [CompleteSpace 𝕜] (n : ℕ) :
    CompleteSpace (ProjectiveTensorPower 𝕜 E n) :=
  match n with
  | 0 => inferInstanceAs (CompleteSpace (ULift.{u₂, u₁} 𝕜))
  | n + 1 => let _ := instCompleteSpace n
    show CompleteSpace (CompletedProjectiveTensor 𝕜 E (ProjectiveTensorPower 𝕜 E n)) from
      inferInstance

/-- Continuous scalar multiplication on `ProjectiveTensorPower 𝕜 E n`. -/
instance instContinuousSMul [ContinuousSMul 𝕜 E] (n : ℕ) :
    ContinuousSMul 𝕜 (ProjectiveTensorPower 𝕜 E n) :=
  match n with
  | 0 => inferInstanceAs (ContinuousSMul 𝕜 (ULift.{u₂, u₁} 𝕜))
  | n + 1 => let _ := instContinuousSMul n
    show ContinuousSMul 𝕜 (CompletedProjectiveTensor 𝕜 E (ProjectiveTensorPower 𝕜 E n)) from
      inferInstance

/-- Canonical identification `ProjectiveTensorPower 𝕜 E 0 ≃L[𝕜] 𝕜`. -/
def zeroEquiv : ProjectiveTensorPower 𝕜 E 0 ≃L[𝕜] 𝕜 :=
  { toFun := ULift.down, invFun := ULift.up
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
    continuous_toFun := continuous_uliftDown, continuous_invFun := continuous_uliftUp }

/-- Polynormable locally convex structure on `ProjectiveTensorPower 𝕜 E n`. -/
instance instPolynormableSpace [PolynormableSpace 𝕜 E] (n : ℕ) :
    PolynormableSpace 𝕜 (ProjectiveTensorPower 𝕜 E n) :=
  match n with
  | 0 => let e := zeroEquiv 𝕜 E
    (e.toHomeomorph.isInducing.withSeminorms (f := e.toLinearMap)
      (PolynormableSpace.withSeminorms 𝕜 𝕜)).toPolynormableSpace
  | n + 1 => let _ := instPolynormableSpace n
    show PolynormableSpace 𝕜 (CompletedProjectiveTensor 𝕜 E (ProjectiveTensorPower 𝕜 E n)) from
      inferInstance

end

/-- Fréchet structure on `ProjectiveTensorPower 𝕜 E n` when `E` is a Fréchet space. -/
instance instIsFrechetSpace {𝕜 : Type u₁} {E : Type u₂} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsFrechetSpace 𝕜 E]
    (n : ℕ) : IsFrechetSpace 𝕜 (ProjectiveTensorPower 𝕜 E n) :=
  match n with
  | 0 => by
    have hFr : IsFrechetSpace 𝕜 𝕜 := IsFrechetSpace.of_normed
    obtain ⟨p, -, hp⟩ := hFr.exists_monotone_nat; let e := zeroEquiv 𝕜 E
    exact IsFrechetSpace.of_withSeminorms
      (e.toHomeomorph.isInducing.withSeminorms (f := e.toLinearMap) hp)
  | n + 1 => let _ := instIsFrechetSpace (𝕜 := 𝕜) (E := E) n
    show IsFrechetSpace 𝕜 (CompletedProjectiveTensor 𝕜 E (ProjectiveTensorPower 𝕜 E n)) from
      IsFrechetSpace.completedProjectiveTensor

/-- Canonical identification `ProjectiveTensorPower 𝕜 E 1 ≃L[𝕜] E`. -/
noncomputable def oneEquiv (𝕜 : Type u₁) (E : Type u₂) [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E]
    [T2Space E] [CompleteSpace E] [PolynormableSpace 𝕜 E] [ContinuousSMul 𝕜 E] :
    ProjectiveTensorPower 𝕜 E 1 ≃L[𝕜] E :=
  (CompletedProjectiveTensor.congr (ContinuousLinearEquiv.refl 𝕜 E) (zeroEquiv 𝕜 E)).trans
    (CompletedProjectiveTensor.baseRightEquiv 𝕜 E)

end ProjectiveTensorPower

end

/-! ### Free left topological `A`-modules `A ⊗̂ E` -/

section

/-- Free left topological `A`-module generated by a locally convex `𝕜`-space `E`, realized as
the completed projective tensor product `A ⊗̂_π E`. -/
structure FreeLeftModule (𝕜 A E : Type*) [NormedField 𝕜]
    [AddCommGroup A] [Module 𝕜 A] [TopologicalSpace A]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] where
  /-- Underlying element of `CompletedProjectiveTensor 𝕜 A E`. -/
  toTensor : CompletedProjectiveTensor 𝕜 A E

namespace FreeLeftModule

section

variable {𝕜 A E : Type*} [NormedField 𝕜]
  [AddCommGroup A] [Module 𝕜 A] [TopologicalSpace A]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

@[ext] theorem ext {u v : FreeLeftModule 𝕜 A E} (h : u.toTensor = v.toTensor) : u = v := by
  cases u; cases v; congr

/-- Additive group structure on `FreeLeftModule 𝕜 A E`. -/
noncomputable instance instAddCommGroup : AddCommGroup (FreeLeftModule 𝕜 A E) :=
  Equiv.addCommGroup
    (show FreeLeftModule 𝕜 A E ≃ CompletedProjectiveTensor 𝕜 A E from
      ⟨toTensor, mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩)

/-- `𝕜`-module structure on `FreeLeftModule 𝕜 A E`. -/
noncomputable instance instModule : Module 𝕜 (FreeLeftModule 𝕜 A E) :=
  AddEquiv.module 𝕜
    (show FreeLeftModule 𝕜 A E ≃+ CompletedProjectiveTensor 𝕜 A E from
      ⟨⟨toTensor, mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩)

/-- Uniform structure on `FreeLeftModule 𝕜 A E`. -/
noncomputable instance instUniformSpace : UniformSpace (FreeLeftModule 𝕜 A E) :=
  UniformSpace.comap toTensor inferInstance

@[simp] theorem toTensor_zero : (0 : FreeLeftModule 𝕜 A E).toTensor = 0 := by rfl

@[simp] theorem toTensor_add (u v : FreeLeftModule 𝕜 A E) :
    (u + v).toTensor = u.toTensor + v.toTensor := by rfl

@[simp] theorem toTensor_neg (u : FreeLeftModule 𝕜 A E) : (-u).toTensor = -u.toTensor := by rfl

@[simp] theorem toTensor_sub (u v : FreeLeftModule 𝕜 A E) :
    (u - v).toTensor = u.toTensor - v.toTensor := by rfl

@[simp] theorem toTensor_smul (c : 𝕜) (u : FreeLeftModule 𝕜 A E) :
    (c • u).toTensor = c • u.toTensor := by rfl

private theorem isUniformInducing_toTensor :
    IsUniformInducing (toTensor : FreeLeftModule 𝕜 A E → CompletedProjectiveTensor 𝕜 A E) := ⟨rfl⟩

private theorem isInducing_toTensor :
    Topology.IsInducing (toTensor : FreeLeftModule 𝕜 A E → CompletedProjectiveTensor 𝕜 A E) :=
  isUniformInducing_toTensor.isInducing

end

/-- Canonical topological `𝕜`-linear equivalence `FreeLeftModule 𝕜 A E ≃L[𝕜] A ⊗̂ E`. -/
def equivTensor (𝕜 A E : Type*) [NormedField 𝕜]
    [AddCommGroup A] [Module 𝕜 A] [TopologicalSpace A]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] :
    FreeLeftModule 𝕜 A E ≃L[𝕜] CompletedProjectiveTensor 𝕜 A E where
  toFun := toTensor; invFun := mk
  map_add' := toTensor_add; map_smul' := toTensor_smul
  left_inv _ := rfl; right_inv _ := rfl
  continuous_toFun := isInducing_toTensor.continuous
  continuous_invFun := isInducing_toTensor.continuous_iff.mpr continuous_id

section

variable {𝕜 A E : Type*} [NormedField 𝕜]
  [AddCommGroup A] [Module 𝕜 A] [TopologicalSpace A]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

@[simp] theorem equivTensor_apply (u : FreeLeftModule 𝕜 A E) :
    equivTensor 𝕜 A E u = u.toTensor := by rfl

@[simp] theorem equivTensor_symm_apply (z : CompletedProjectiveTensor 𝕜 A E) :
    (equivTensor 𝕜 A E).symm z = ⟨z⟩ := by rfl

/-- Uniform additive group structure on `FreeLeftModule 𝕜 A E`. -/
instance instIsUniformAddGroup : IsUniformAddGroup (FreeLeftModule 𝕜 A E) :=
  isUniformInducing_toTensor.isUniformAddGroup
    (AddMonoidHom.mk' toTensor toTensor_add)

/-- Hausdorff separation on `FreeLeftModule 𝕜 A E`. -/
instance instT2Space : T2Space (FreeLeftModule 𝕜 A E) :=
  Topology.IsEmbedding.t2Space ⟨isInducing_toTensor, fun _ _ h ↦ ext h⟩

/-- Completeness of `FreeLeftModule 𝕜 A E`. -/
instance instCompleteSpace : CompleteSpace (FreeLeftModule 𝕜 A E) :=
  (completeSpace_iff_isComplete_range
    (isUniformInducing_toTensor (𝕜 := 𝕜) (A := A) (E := E))).mpr <| by
      rw [show Set.range (toTensor : FreeLeftModule 𝕜 A E → _) = Set.univ from
        Set.eq_univ_iff_forall.mpr fun z ↦ ⟨⟨z⟩, rfl⟩]
      exact isComplete_univ

/-- Continuous `𝕜`-scalar multiplication on `FreeLeftModule 𝕜 A E`. -/
instance instContinuousSMul : ContinuousSMul 𝕜 (FreeLeftModule 𝕜 A E) := by
  refine ⟨(isInducing_toTensor (𝕜 := 𝕜) (A := A) (E := E)).continuous_iff.mpr ?_⟩
  exact Continuous.congr
    ((show Continuous (fun p : 𝕜 × CompletedProjectiveTensor 𝕜 A E ↦ p.1 • p.2) from
        continuous_smul).comp
      (continuous_fst.prodMk ((isInducing_toTensor (𝕜 := 𝕜) (A := A) (E := E)).continuous.comp
        continuous_snd)))
    fun p ↦ (toTensor_smul p.1 p.2).symm

/-- Polynormable locally convex structure on `FreeLeftModule 𝕜 A E`. -/
instance instPolynormableSpace : PolynormableSpace 𝕜 (FreeLeftModule 𝕜 A E) :=
  ((equivTensor 𝕜 A E).toHomeomorph.isInducing.withSeminorms
    (f := (equivTensor 𝕜 A E).toLinearMap)
    (PolynormableSpace.withSeminorms 𝕜 (CompletedProjectiveTensor 𝕜 A E))).toPolynormableSpace

end

/-- Fréchet structure on `FreeLeftModule 𝕜 A E` when `A` and `E` are Fréchet spaces. -/
instance instIsFrechetSpace {𝕜 A E : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup A] [Module 𝕜 A] [UniformSpace A] [IsFrechetSpace 𝕜 A]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsFrechetSpace 𝕜 E] :
    IsFrechetSpace 𝕜 (FreeLeftModule 𝕜 A E) := by
  have hFr := IsFrechetSpace.completedProjectiveTensor (𝕜 := 𝕜) (E := A) (F := E)
  obtain ⟨p, -, hp⟩ := hFr.exists_monotone_nat
  exact IsFrechetSpace.of_withSeminorms
    ((equivTensor 𝕜 A E).toHomeomorph.isInducing.withSeminorms
      (f := (equivTensor 𝕜 A E).toLinearMap) hp)

/-- Elementary tensor `a ⊗̂ e` inside `FreeLeftModule 𝕜 A E`. -/
noncomputable def tmul (𝕜 A E : Type*) [NormedField 𝕜]
    [AddCommGroup A] [Module 𝕜 A] [TopologicalSpace A]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] :
    A →ₗ[𝕜] E →ₗ[𝕜] FreeLeftModule 𝕜 A E where
  toFun a :=
    { toFun := fun e ↦ ⟨CompletedProjectiveTensor.tmul 𝕜 A E a e⟩
      map_add' := fun e₁ e₂ ↦ ext (by rw [map_add]; rfl)
      map_smul' := fun c e ↦ ext (by rw [map_smul]; rfl) }
  map_add' a₁ a₂ := LinearMap.ext fun e ↦ ext (by rw [LinearMap.add_apply, map_add]; rfl)
  map_smul' c a := LinearMap.ext fun e ↦ ext (by rw [LinearMap.smul_apply, map_smul]; rfl)

@[simp] theorem toTensor_tmul {𝕜 A E : Type*} [NormedField 𝕜]
    [AddCommGroup A] [Module 𝕜 A] [TopologicalSpace A]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] (a : A) (e : E) :
    (tmul 𝕜 A E a e).toTensor = CompletedProjectiveTensor.tmul 𝕜 A E a e := by rfl

/-- Joint continuity of `(a, e) ↦ FreeLeftModule.tmul 𝕜 A E a e`. -/
@[fun_prop]
theorem continuous_tmul {𝕜 A E : Type*} [NormedField 𝕜]
    [AddCommGroup A] [Module 𝕜 A] [TopologicalSpace A]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [ContinuousSub A] [ContinuousSub E] :
    Continuous (fun z : A × E ↦ tmul 𝕜 A E z.1 z.2) :=
  (isInducing_toTensor (𝕜 := 𝕜) (A := A) (E := E)).continuous_iff.mpr
    CompletedProjectiveTensor.continuous_tmul

/-- Extensionality for continuous `𝕜`-linear maps out of `FreeLeftModule 𝕜 A E` on pure
tensors. -/
theorem continuousLinearMap_ext {𝕜 A E G : Type*} [NormedField 𝕜]
    [AddCommGroup A] [Module 𝕜 A] [TopologicalSpace A]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup G] [Module 𝕜 G]
    [TopologicalSpace G] [T2Space G] {f g : FreeLeftModule 𝕜 A E →L[𝕜] G}
    (h : ∀ a e, f (tmul 𝕜 A E a e) = g (tmul 𝕜 A E a e)) : f = g := by
  have hcomp : f.comp (equivTensor 𝕜 A E).symm.toContinuousLinearMap =
      g.comp (equivTensor 𝕜 A E).symm.toContinuousLinearMap :=
    CompletedProjectiveTensor.continuousLinearMap_ext fun a e ↦ h a e
  ext u
  simpa using DFunLike.congr_fun hcomp u.toTensor

section

variable {𝕜 A E : Type*} [NontriviallyNormedField 𝕜]
  [Ring A] [Algebra 𝕜 A] [TopologicalSpace A] [IsTopologicalRing A]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

private def mulLeftCLM (a : A) : A →L[𝕜] A where
  toLinearMap := Algebra.lmul 𝕜 A a
  cont := continuous_const.mul continuous_id

private def mulLeftFamily : A →ₗ[𝕜] A →L[𝕜] A where
  toFun := mulLeftCLM
  map_add' a₁ a₂ := ContinuousLinearMap.ext fun b ↦ by
    change (a₁ + a₂) * b = a₁ * b + a₂ * b; exact add_mul a₁ a₂ b
  map_smul' c a := ContinuousLinearMap.ext fun b ↦ by
    change (c • a) * b = c • (a * b); exact smul_mul_assoc c a b

/-- Left multiplication operator `a • -` on `FreeLeftModule 𝕜 A E`. -/
noncomputable def leftMul (a : A) : FreeLeftModule 𝕜 A E →L[𝕜] FreeLeftModule 𝕜 A E :=
  (equivTensor 𝕜 A E).symm.toContinuousLinearMap.comp
    ((CompletedProjectiveTensor.map (mulLeftCLM a) (ContinuousLinearMap.id 𝕜 E)).comp
      (equivTensor 𝕜 A E).toContinuousLinearMap)

@[simp] theorem leftMul_tmul (a b : A) (e : E) :
    leftMul a (tmul 𝕜 A E b e) = tmul 𝕜 A E (a * b) e := by
  ext
  simp [leftMul, mulLeftCLM]

@[simp] theorem leftMul_one :
    leftMul (1 : A) = ContinuousLinearMap.id 𝕜 (FreeLeftModule 𝕜 A E) :=
  continuousLinearMap_ext fun _ _ ↦ by simp

/-- Multiplicativity of left multiplication operators `leftMul (a * b) = leftMul a ∘ leftMul b`. -/
theorem leftMul_mul (a b : A) :
    (leftMul (𝕜 := 𝕜) (E := E) (a * b)) = (leftMul a).comp (leftMul b) :=
  continuousLinearMap_ext fun _ _ ↦ by simp [mul_assoc]

/-- Additivity of `leftMul`. -/
theorem leftMul_add (a b : A) :
    leftMul (𝕜 := 𝕜) (E := E) (a + b) = leftMul a + leftMul b :=
  continuousLinearMap_ext fun _ _ ↦ by simp [add_mul]

/-- Zero property `leftMul 0 = 0`. -/
theorem leftMul_zero : leftMul (𝕜 := 𝕜) (E := E) (0 : A) = 0 :=
  continuousLinearMap_ext fun _ _ ↦ by simp

/-- Left `A`-module structure on `FreeLeftModule 𝕜 A E`. -/
noncomputable instance instModuleLeft : Module A (FreeLeftModule 𝕜 A E) where
  smul a u := leftMul a u
  one_smul u := by change leftMul 1 u = u; rw [leftMul_one]; rfl
  mul_smul a b u := by change leftMul (a * b) u = leftMul a (leftMul b u); rw [leftMul_mul]; rfl
  smul_zero a := (leftMul a).map_zero
  smul_add a u v := (leftMul a).map_add u v
  add_smul a b u := by change leftMul (a + b) u = leftMul a u + leftMul b u; rw [leftMul_add]; rfl
  zero_smul u := by change leftMul 0 u = 0; rw [leftMul_zero]; rfl

@[simp] theorem smul_tmul (a b : A) (e : E) :
    a • tmul 𝕜 A E b e = tmul 𝕜 A E (a * b) e := leftMul_tmul a b e

/-- Scalar compatibility between `𝕜` and `A` on `FreeLeftModule 𝕜 A E`. -/
instance instIsScalarTower : IsScalarTower 𝕜 A (FreeLeftModule 𝕜 A E) where
  smul_assoc c a u := by
    change (c • a) • u = c • (a • u)
    have h : leftMul (𝕜 := 𝕜) (E := E) (c • a) = c • leftMul a :=
      continuousLinearMap_ext fun _ _ ↦ by simp [leftMul_tmul, LinearMap.smul_apply]
    exact DFunLike.congr_fun h u
end

/-- Canonical continuous `𝕜`-linear inclusion `e ↦ 1 ⊗̂ e` of `E` into `FreeLeftModule 𝕜 A E`. -/
noncomputable def unitCLM (𝕜 A E : Type*) [NormedField 𝕜]
    [Ring A] [Algebra 𝕜 A] [TopologicalSpace A] [ContinuousSub A]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousSub E] :
    E →L[𝕜] FreeLeftModule 𝕜 A E where
  toLinearMap :=
    { toFun := fun e ↦ tmul 𝕜 A E 1 e
      map_add' := fun e₁ e₂ ↦ (tmul 𝕜 A E 1).map_add e₁ e₂
      map_smul' := fun c e ↦ (tmul 𝕜 A E 1).map_smul c e }
  cont := by fun_prop

@[simp] theorem unitCLM_apply {𝕜 A E : Type*} [NormedField 𝕜]
    [Ring A] [Algebra 𝕜 A] [TopologicalSpace A] [ContinuousSub A]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousSub E] (e : E) :
    unitCLM 𝕜 A E e = tmul 𝕜 A E 1 e := by rfl

private theorem algebra_smul_comm {𝕜 A M : Type*} [CommSemiring 𝕜] [Semiring A] [Algebra 𝕜 A]
    [AddCommGroup M] [Module 𝕜 M] [Module A M] [IsScalarTower 𝕜 A M]
    (c : 𝕜) (a : A) (m : M) : a • (c • m) = c • (a • m) := by
  calc a • (c • m) = a • ((algebraMap 𝕜 A c) • m) := by rw [algebraMap_smul]
    _ = (a * algebraMap 𝕜 A c) • m := (mul_smul _ _ _).symm
    _ = (algebraMap 𝕜 A c * a) • m := by rw [Algebra.commutes]
    _ = (algebraMap 𝕜 A c) • (a • m) := mul_smul _ _ _
    _ = c • (a • m) := algebraMap_smul A c _

private theorem continuous_leftMul_bilinear {𝕜 A E : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup A] [Module 𝕜 A] [TopologicalSpace A] [PolynormableSpace 𝕜 A]
    [IsTopologicalAddGroup A] [ContinuousConstSMul 𝕜 A]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    (B : A →ₗ[𝕜] A →L[𝕜] A) (hB : Continuous (fun z : A × A ↦ B z.1 z.2)) :
    Continuous (fun p : A × CompletedProjectiveTensor 𝕜 A E ↦
      CompletedProjectiveTensor.map (B p.1) (ContinuousLinearMap.id 𝕜 E) p.2) :=
  CompletedProjectiveTensor.continuous_map_left_bilinear B hB

section

variable {𝕜 A E : Type*} [NontriviallyNormedField 𝕜]
  [Ring A] [Algebra 𝕜 A] [UniformSpace A] [IsUniformAddGroup A] [T2Space A]
  [CompleteSpace A] [PolynormableSpace 𝕜 A] [IsTopologicalRing A] [ContinuousSMul 𝕜 A]
  [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E] [T2Space E]
  [CompleteSpace E] [PolynormableSpace 𝕜 E] [ContinuousSMul 𝕜 E]

/-- Joint continuity of the left `A`-action on `FreeLeftModule 𝕜 A E`. -/
instance instContinuousSMulLeft : ContinuousSMul A (FreeLeftModule 𝕜 A E) where
  continuous_smul := by
    have hmul_cont : Continuous (fun z : A × A ↦ mulLeftFamily (𝕜 := 𝕜) z.1 z.2) :=
      continuous_fst.mul continuous_snd
    have hcont : Continuous (fun p : A × CompletedProjectiveTensor 𝕜 A E ↦
        CompletedProjectiveTensor.map (mulLeftFamily (𝕜 := 𝕜) p.1)
          (ContinuousLinearMap.id 𝕜 E) p.2) :=
      @continuous_leftMul_bilinear 𝕜 A E _ _ _ _ _ inferInstance inferInstance _ _ _
        (mulLeftFamily (𝕜 := 𝕜)) hmul_cont
    change Continuous (fun p : A × FreeLeftModule 𝕜 A E ↦
      (equivTensor 𝕜 A E).symm (CompletedProjectiveTensor.map (mulLeftFamily (𝕜 := 𝕜) p.1)
        (ContinuousLinearMap.id 𝕜 E) p.2.toTensor))
    let g := (equivTensor 𝕜 A E).symm.continuous
    let f := hcont.comp (continuous_fst.prodMk
      ((isInducing_toTensor (𝕜 := 𝕜) (A := A) (E := E)).continuous.comp continuous_snd))
    exact g.comp f

end

section

variable {𝕜 A E : Type*} [NontriviallyNormedField 𝕜]
  [Ring A] [Algebra 𝕜 A] [TopologicalSpace A] [PolynormableSpace 𝕜 A]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [PolynormableSpace 𝕜 E]

private def moduleSmulCLM {M : Type*} [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M]
    [Module A M] [IsScalarTower 𝕜 A M] [ContinuousSMul A M] (a : A) : M →L[𝕜] M where
  toFun m := a • m
  map_add' m₁ m₂ := smul_add a m₁ m₂
  map_smul' c m := algebra_smul_comm c a m
  cont := continuous_const.smul continuous_id

private def liftBilin {M : Type*} [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M]
    [Module A M] [IsScalarTower 𝕜 A M] (g : E →L[𝕜] M) : A →ₗ[𝕜] E →ₗ[𝕜] M where
  toFun a :=
    { toFun := fun e ↦ a • g e
      map_add' := fun e₁ e₂ ↦ by rw [map_add, smul_add]
      map_smul' := fun c e ↦ by simp [map_smul, algebra_smul_comm] }
  map_add' a₁ a₂ := by ext e; simp [add_smul]
  map_smul' c a := by ext e; simp [smul_assoc]

/-- Universal `A`-linear continuous lift of a continuous `𝕜`-linear map `g : E →L[𝕜] M`
from `FreeLeftModule 𝕜 A E` to any left topological `A`-module `M`. -/
noncomputable def lift {M : Type*} [AddCommGroup M] [Module 𝕜 M] [UniformSpace M]
    [IsUniformAddGroup M] [T2Space M] [CompleteSpace M] [PolynormableSpace 𝕜 M]
    [Module A M] [IsScalarTower 𝕜 A M] [ContinuousSMul A M]
    (g : E →L[𝕜] M) : FreeLeftModule 𝕜 A E →L[𝕜] M :=
  let toTensorLift : CompletedProjectiveTensor 𝕜 A E →L[𝕜] M :=
    CompletedProjectiveTensor.liftContinuous (liftBilin g)
      (continuous_smul.comp (continuous_fst.prodMk (g.continuous.comp continuous_snd)))
  toTensorLift.comp (equivTensor 𝕜 A E).toContinuousLinearMap

@[simp] theorem lift_tmul {M : Type*} [AddCommGroup M] [Module 𝕜 M] [UniformSpace M]
    [IsUniformAddGroup M] [T2Space M] [CompleteSpace M] [PolynormableSpace 𝕜 M]
    [Module A M] [IsScalarTower 𝕜 A M] [ContinuousSMul A M]
    (g : E →L[𝕜] M) (a : A) (e : E) :
    lift g (tmul 𝕜 A E a e) = a • g e := by
  change CompletedProjectiveTensor.liftContinuous (liftBilin g) _
    (CompletedProjectiveTensor.tmul 𝕜 A E a e) = _
  exact CompletedProjectiveTensor.liftContinuous_tmul (liftBilin g) _ a e

/-- `FreeLeftModule.lift g` restricts to `g` along `FreeLeftModule.unitCLM 𝕜 A E`. -/
theorem lift_unitCLM [ContinuousSub A] [ContinuousSub E]
    {M : Type*} [AddCommGroup M] [Module 𝕜 M] [UniformSpace M]
    [IsUniformAddGroup M] [T2Space M] [CompleteSpace M] [PolynormableSpace 𝕜 M]
    [Module A M] [IsScalarTower 𝕜 A M] [ContinuousSMul A M]
    (g : E →L[𝕜] M) (e : E) :
    lift g (unitCLM 𝕜 A E e) = g e := by
  rw [unitCLM_apply, lift_tmul, one_smul]

/-- `A`-linearity of `FreeLeftModule.lift g`. -/
theorem lift_smul [IsTopologicalRing A]
    {M : Type*} [AddCommGroup M] [Module 𝕜 M] [UniformSpace M]
    [IsUniformAddGroup M] [T2Space M] [CompleteSpace M] [PolynormableSpace 𝕜 M]
    [Module A M] [IsScalarTower 𝕜 A M] [ContinuousSMul A M]
    (g : E →L[𝕜] M) (a : A) (u : FreeLeftModule 𝕜 A E) :
    lift g (a • u) = a • lift g u := by
  have hcomp : (lift g).comp (leftMul a) = (moduleSmulCLM (𝕜 := 𝕜) a).comp (lift g) :=
    continuousLinearMap_ext fun b e ↦ by
      simp [moduleSmulCLM, mul_smul]
  exact DFunLike.congr_fun hcomp u

/-- Uniqueness of the `A`-linear continuous lift `FreeLeftModule.lift g`. -/
theorem lift_unique [IsTopologicalRing A] [ContinuousSub E]
    {M : Type*} [AddCommGroup M] [Module 𝕜 M] [UniformSpace M]
    [IsUniformAddGroup M] [T2Space M] [CompleteSpace M] [PolynormableSpace 𝕜 M]
    [Module A M] [IsScalarTower 𝕜 A M] [ContinuousSMul A M]
    {g : E →L[𝕜] M} {h : FreeLeftModule 𝕜 A E →L[𝕜] M}
    (h_smul : ∀ (a : A) u, h (a • u) = a • h u) (h_unit : ∀ e, h (unitCLM 𝕜 A E e) = g e) :
    h = lift g :=
  continuousLinearMap_ext fun a e ↦ by
    have ha : tmul 𝕜 A E a e = a • unitCLM 𝕜 A E e := by simp
    rw [ha, h_smul, h_unit, lift_smul, lift_unitCLM]

end
end FreeLeftModule
end

/-! ### Balanced completed tensor products `M ⊗̂_A N` -/
section

/-- Closed submodule of `CompletedProjectiveTensor 𝕜 M N` generated by balancing relations
`(op a • m) ⊗̂ n - m ⊗̂ (a • n)` for a right `A`-module `M` and a left `A`-module `N`. -/
noncomputable def balancingSubmodule (𝕜 A M N : Type*) [NormedField 𝕜] [Semiring A]
    [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M] [Module Aᵐᵒᵖ M]
    [AddCommGroup N] [Module 𝕜 N] [TopologicalSpace N] [Module A N] :
    Submodule 𝕜 (CompletedProjectiveTensor 𝕜 M N) :=
  (Submodule.span 𝕜 { z | ∃ (m : M) (a : A) (n : N),
    z = CompletedProjectiveTensor.tmul 𝕜 M N (MulOpposite.op a • m) n -
        CompletedProjectiveTensor.tmul 𝕜 M N m (a • n) }).topologicalClosure

/-- `balancingSubmodule 𝕜 A M N` is closed in `CompletedProjectiveTensor 𝕜 M N`. -/
theorem isClosed_balancingSubmodule (𝕜 A M N : Type*) [NormedField 𝕜] [Semiring A]
    [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M] [Module Aᵐᵒᵖ M]
    [AddCommGroup N] [Module 𝕜 N] [TopologicalSpace N] [Module A N] :
    IsClosed (balancingSubmodule 𝕜 A M N : Set (CompletedProjectiveTensor 𝕜 M N)) :=
  Submodule.isClosed_topologicalClosure _

/-- Balanced completed projective tensor product `M ⊗̂_A N` of a right topological `A`-module
`M` and a left topological `A`-module `N`, wrapped over the Hausdorff quotient of `M ⊗̂_π N`
by the closed balancing submodule. -/
structure BalancedCompletedTensor (𝕜 A M N : Type*) [NormedField 𝕜] [Semiring A]
    [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M] [Module Aᵐᵒᵖ M]
    [AddCommGroup N] [Module 𝕜 N] [TopologicalSpace N] [Module A N] where
  /-- Underlying element in `(M ⊗̂_π N) ⧸ balancingSubmodule 𝕜 A M N`. -/
  toQuotient : CompletedProjectiveTensor 𝕜 M N ⧸ balancingSubmodule 𝕜 A M N

namespace BalancedCompletedTensor

section

variable (𝕜 A M N : Type*) [NormedField 𝕜] [Semiring A]
  [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M] [Module Aᵐᵒᵖ M]
  [AddCommGroup N] [Module 𝕜 N] [TopologicalSpace N] [Module A N]

@[ext] theorem ext {x y : BalancedCompletedTensor 𝕜 A M N}
    (h : x.toQuotient = y.toQuotient) : x = y := by
  cases x; cases y; congr

/-- Additive group structure on `BalancedCompletedTensor 𝕜 A M N`. -/
noncomputable instance instAddCommGroup : AddCommGroup (BalancedCompletedTensor 𝕜 A M N) :=
  Equiv.addCommGroup
    (show BalancedCompletedTensor 𝕜 A M N ≃
        (CompletedProjectiveTensor 𝕜 M N ⧸ balancingSubmodule 𝕜 A M N) from
      ⟨toQuotient, mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩)

/-- `𝕜`-module structure on `BalancedCompletedTensor 𝕜 A M N`. -/
noncomputable instance instModule : Module 𝕜 (BalancedCompletedTensor 𝕜 A M N) :=
  AddEquiv.module 𝕜
    (show BalancedCompletedTensor 𝕜 A M N ≃+
        (CompletedProjectiveTensor 𝕜 M N ⧸ balancingSubmodule 𝕜 A M N) from
      ⟨⟨toQuotient, mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩)

/-- Uniform structure on `BalancedCompletedTensor 𝕜 A M N`. -/
noncomputable instance instUniformSpace :
    UniformSpace (BalancedCompletedTensor 𝕜 A M N) :=
  let _ : UniformSpace (CompletedProjectiveTensor 𝕜 M N ⧸ balancingSubmodule 𝕜 A M N) :=
    IsTopologicalAddGroup.rightUniformSpace _
  UniformSpace.comap toQuotient inferInstance

@[simp] theorem toQuotient_zero : (0 : BalancedCompletedTensor 𝕜 A M N).toQuotient = 0 := by rfl

@[simp] theorem toQuotient_add (x y : BalancedCompletedTensor 𝕜 A M N) :
    (x + y).toQuotient = x.toQuotient + y.toQuotient := by rfl

@[simp] theorem toQuotient_neg (x : BalancedCompletedTensor 𝕜 A M N) :
    (-x).toQuotient = -x.toQuotient := by rfl

@[simp] theorem toQuotient_sub (x y : BalancedCompletedTensor 𝕜 A M N) :
    (x - y).toQuotient = x.toQuotient - y.toQuotient := by rfl

@[simp] theorem toQuotient_smul (c : 𝕜) (x : BalancedCompletedTensor 𝕜 A M N) :
    (c • x).toQuotient = c • x.toQuotient := by rfl

private theorem isUniformInducing_toQuotient :
    @IsUniformInducing (BalancedCompletedTensor 𝕜 A M N)
      (CompletedProjectiveTensor 𝕜 M N ⧸ balancingSubmodule 𝕜 A M N)
      (instUniformSpace 𝕜 A M N) (IsTopologicalAddGroup.rightUniformSpace _) toQuotient :=
  @IsUniformInducing.mk (BalancedCompletedTensor 𝕜 A M N)
    (CompletedProjectiveTensor 𝕜 M N ⧸ balancingSubmodule 𝕜 A M N)
    (instUniformSpace 𝕜 A M N) (IsTopologicalAddGroup.rightUniformSpace _) toQuotient rfl

private theorem isInducing_toQuotient :
    Topology.IsInducing (toQuotient : BalancedCompletedTensor 𝕜 A M N →
      CompletedProjectiveTensor 𝕜 M N ⧸ balancingSubmodule 𝕜 A M N) :=
  ⟨rfl⟩

/-- Canonical topological `𝕜`-linear equivalence identifying `BalancedCompletedTensor 𝕜 A M N`
with `(CompletedProjectiveTensor 𝕜 M N) ⧸ balancingSubmodule 𝕜 A M N`. -/
def equivQuotient :
    BalancedCompletedTensor 𝕜 A M N ≃L[𝕜]
      (CompletedProjectiveTensor 𝕜 M N ⧸ balancingSubmodule 𝕜 A M N) where
  toFun := toQuotient
  invFun := mk
  map_add' := toQuotient_add 𝕜 A M N
  map_smul' := toQuotient_smul 𝕜 A M N
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (isInducing_toQuotient 𝕜 A M N).continuous
  continuous_invFun := (isInducing_toQuotient 𝕜 A M N).continuous_iff.mpr continuous_id

@[simp] theorem equivQuotient_apply (x : BalancedCompletedTensor 𝕜 A M N) :
    equivQuotient 𝕜 A M N x = x.toQuotient := by rfl

@[simp] theorem equivQuotient_symm_apply
    (q : CompletedProjectiveTensor 𝕜 M N ⧸ balancingSubmodule 𝕜 A M N) :
    (equivQuotient 𝕜 A M N).symm q = ⟨q⟩ := by rfl

/-- Uniform additive group structure on `BalancedCompletedTensor 𝕜 A M N`. -/
instance instIsUniformAddGroup : IsUniformAddGroup (BalancedCompletedTensor 𝕜 A M N) := by
  let _ : UniformSpace (CompletedProjectiveTensor 𝕜 M N ⧸ balancingSubmodule 𝕜 A M N) :=
    IsTopologicalAddGroup.rightUniformSpace _
  have _ : IsUniformAddGroup (CompletedProjectiveTensor 𝕜 M N ⧸ balancingSubmodule 𝕜 A M N) :=
    isUniformAddGroup_of_addCommGroup
  exact (isUniformInducing_toQuotient 𝕜 A M N).isUniformAddGroup
    (AddMonoidHom.mk' toQuotient (toQuotient_add 𝕜 A M N))

/-- Hausdorff separation on `BalancedCompletedTensor 𝕜 A M N`. -/
instance instT2Space : T2Space (BalancedCompletedTensor 𝕜 A M N) := by
  have _ : IsClosed (balancingSubmodule 𝕜 A M N : Set (CompletedProjectiveTensor 𝕜 M N)) :=
    isClosed_balancingSubmodule 𝕜 A M N
  have _ : T3Space (CompletedProjectiveTensor 𝕜 M N ⧸ balancingSubmodule 𝕜 A M N) :=
    Submodule.t3_quotient_of_isClosed (balancingSubmodule 𝕜 A M N)
  exact Topology.IsEmbedding.t2Space
    ⟨isInducing_toQuotient 𝕜 A M N, fun _ _ h ↦ BalancedCompletedTensor.ext _ _ _ _ h⟩

/-- Continuous `𝕜`-scalar multiplication on `BalancedCompletedTensor 𝕜 A M N`. -/
instance instContinuousSMul : ContinuousSMul 𝕜 (BalancedCompletedTensor 𝕜 A M N) := by
  refine ⟨(isInducing_toQuotient 𝕜 A M N).continuous_iff.mpr ?_⟩
  exact Continuous.congr
    ((show Continuous (fun p : 𝕜 ×
          (CompletedProjectiveTensor 𝕜 M N ⧸ balancingSubmodule 𝕜 A M N) ↦ p.1 • p.2) from
        continuous_smul).comp
      (continuous_fst.prodMk ((isInducing_toQuotient 𝕜 A M N).continuous.comp continuous_snd)))
    fun p ↦ (toQuotient_smul 𝕜 A M N p.1 p.2).symm

/-- Polynormable locally convex structure on `BalancedCompletedTensor 𝕜 A M N`. -/
instance instPolynormableSpace : PolynormableSpace 𝕜 (BalancedCompletedTensor 𝕜 A M N) := by
  have hQ : PolynormableSpace 𝕜 (CompletedProjectiveTensor 𝕜 M N ⧸ balancingSubmodule 𝕜 A M N) :=
    PolynormableSpace.quotient _
  exact ((equivQuotient 𝕜 A M N).toHomeomorph.isInducing.withSeminorms
    (f := (equivQuotient 𝕜 A M N).toLinearMap)
    (PolynormableSpace.withSeminorms 𝕜 _)).toPolynormableSpace

/-- Canonical quotient continuous linear map `M ⊗̂ N →L[𝕜] M ⊗̂_A N`. -/
noncomputable def mkQCLM :
    CompletedProjectiveTensor 𝕜 M N →L[𝕜] BalancedCompletedTensor 𝕜 A M N where
  toLinearMap := (equivQuotient 𝕜 A M N).symm.toLinearMap.comp (balancingSubmodule 𝕜 A M N).mkQ
  cont := (equivQuotient 𝕜 A M N).symm.continuous.comp continuous_quot_mk

@[simp] theorem mkQCLM_apply (z : CompletedProjectiveTensor 𝕜 M N) :
    mkQCLM 𝕜 A M N z = ⟨Submodule.Quotient.mk z⟩ := by rfl

/-- Elementary balanced tensor `m ⊗̂_A n`. -/
noncomputable def tmul (m : M) (n : N) : BalancedCompletedTensor 𝕜 A M N :=
  mkQCLM 𝕜 A M N (CompletedProjectiveTensor.tmul 𝕜 M N m n)

/-- Balancing relation `(op a • m) ⊗̂_A n = m ⊗̂_A (a • n)`. -/
theorem tmul_balanced (m : M) (a : A) (n : N) :
    tmul 𝕜 A M N (MulOpposite.op a • m) n = tmul 𝕜 A M N m (a • n) := by
  ext
  simp only [tmul, mkQCLM_apply, Submodule.Quotient.eq]
  exact Submodule.le_topologicalClosure _ <| Submodule.subset_span ⟨m, a, n, rfl⟩

@[simp] theorem tmul_zero_right (m : M) : tmul 𝕜 A M N m 0 = 0 := by rw [tmul, map_zero, map_zero]

theorem tmul_add_right (m : M) (n₁ n₂ : N) :
    tmul 𝕜 A M N m (n₁ + n₂) = tmul 𝕜 A M N m n₁ + tmul 𝕜 A M N m n₂ := by
  rw [tmul, map_add, map_add]; rfl

theorem tmul_sub_right (m : M) (n₁ n₂ : N) :
    tmul 𝕜 A M N m (n₁ - n₂) = tmul 𝕜 A M N m n₁ - tmul 𝕜 A M N m n₂ := by
  rw [tmul, map_sub, map_sub]; rfl

theorem tmul_smul_right (m : M) (c : 𝕜) (n : N) :
    tmul 𝕜 A M N m (c • n) = c • tmul 𝕜 A M N m n := by rw [tmul, map_smul, map_smul]; rfl
end

/-- Extensionality for continuous `𝕜`-linear maps out of `BalancedCompletedTensor 𝕜 A M N` on
pure balanced tensors. -/
theorem continuousLinearMap_ext {𝕜 A M N G : Type*} [NormedField 𝕜] [Semiring A]
    [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M] [Module Aᵐᵒᵖ M]
    [AddCommGroup N] [Module 𝕜 N] [TopologicalSpace N] [Module A N]
    [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G] [T2Space G]
    {f g : BalancedCompletedTensor 𝕜 A M N →L[𝕜] G}
    (h : ∀ m n, f (tmul 𝕜 A M N m n) = g (tmul 𝕜 A M N m n)) : f = g := by
  have hcomp : f.comp (mkQCLM 𝕜 A M N) = g.comp (mkQCLM 𝕜 A M N) :=
    CompletedProjectiveTensor.continuousLinearMap_ext fun m n ↦ h m n
  ext x
  obtain ⟨q⟩ := x
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ q
  rw [← hz]
  exact DFunLike.congr_fun hcomp z

/-- Fréchet structure on `BalancedCompletedTensor 𝕜 A M N` when `M` and `N` are Fréchet spaces.
-/
instance instIsFrechetSpace {𝕜 A M N : Type*} [NontriviallyNormedField 𝕜] [Semiring A]
    [AddCommGroup M] [Module 𝕜 M] [UniformSpace M] [IsFrechetSpace 𝕜 M] [Module Aᵐᵒᵖ M]
    [AddCommGroup N] [Module 𝕜 N] [UniformSpace N] [IsFrechetSpace 𝕜 N] [Module A N] :
    IsFrechetSpace 𝕜 (BalancedCompletedTensor 𝕜 A M N) := by
  have := IsFrechetSpace.completedProjectiveTensor (𝕜 := 𝕜) (E := M) (F := N)
  let _ : UniformSpace (CompletedProjectiveTensor 𝕜 M N ⧸ balancingSubmodule 𝕜 A M N) :=
    IsTopologicalAddGroup.rightUniformSpace _
  have hFrQ : IsFrechetSpace 𝕜
      (CompletedProjectiveTensor 𝕜 M N ⧸ balancingSubmodule 𝕜 A M N) :=
    IsFrechetSpace.quotient (balancingSubmodule 𝕜 A M N) (isClosed_balancingSubmodule 𝕜 A M N)
  obtain ⟨p, -, hp⟩ := hFrQ.exists_monotone_nat
  have hpB : WithSeminorms (fun n : ℕ ↦ (p n).comp (equivQuotient 𝕜 A M N).toLinearMap) :=
    (equivQuotient 𝕜 A M N).toHomeomorph.isInducing.withSeminorms
      (f := (equivQuotient 𝕜 A M N).toLinearMap) hp
  have hCompl : CompleteSpace (BalancedCompletedTensor 𝕜 A M N) :=
    (@completeSpace_iff_isComplete_range _ _ (instUniformSpace 𝕜 A M N)
      (IsTopologicalAddGroup.rightUniformSpace _) _
      (isUniformInducing_toQuotient 𝕜 A M N)).mpr (by
        have : CompleteSpace (CompletedProjectiveTensor 𝕜 M N ⧸ balancingSubmodule 𝕜 A M N) :=
          hFrQ.completeSpace
        rw [show Set.range (toQuotient : BalancedCompletedTensor 𝕜 A M N → _) = Set.univ from
          Set.eq_univ_iff_forall.mpr fun q ↦ ⟨⟨q⟩, rfl⟩]
        exact isComplete_univ)
  have _ := hCompl
  exact IsFrechetSpace.of_withSeminorms hpB

/-- Completeness of `BalancedCompletedTensor 𝕜 A M N` when `M` and `N` are Fréchet spaces. -/
instance instCompleteSpace {𝕜 A M N : Type*} [NontriviallyNormedField 𝕜] [Semiring A]
    [AddCommGroup M] [Module 𝕜 M] [UniformSpace M] [IsFrechetSpace 𝕜 M] [Module Aᵐᵒᵖ M]
    [AddCommGroup N] [Module 𝕜 N] [UniformSpace N] [IsFrechetSpace 𝕜 N] [Module A N] :
    CompleteSpace (BalancedCompletedTensor 𝕜 A M N) :=
  IsFrechetSpace.completeSpace 𝕜

section

private noncomputable def factorQuotCLM {𝕜 A M N G : Type*} [NormedField 𝕜] [Semiring A]
    [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M] [Module Aᵐᵒᵖ M]
    [AddCommGroup N] [Module 𝕜 N] [TopologicalSpace N] [Module A N]
    [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]
    (f : CompletedProjectiveTensor 𝕜 M N →L[𝕜] G)
    (hker : balancingSubmodule 𝕜 A M N ≤ LinearMap.ker f.toLinearMap) :
    BalancedCompletedTensor 𝕜 A M N →L[𝕜] G :=
  ({ toLinearMap := (balancingSubmodule 𝕜 A M N).liftQ f.toLinearMap hker
     cont := Continuous.quotient_liftOn' f.continuous fun a b h ↦ by
       have ha : f (-a + b) = 0 :=
         LinearMap.mem_ker.mp (hker (QuotientAddGroup.leftRel_apply.mp h))
       rw [map_add, map_neg, neg_add_eq_zero] at ha
       exact ha } :
      (CompletedProjectiveTensor 𝕜 M N ⧸ balancingSubmodule 𝕜 A M N) →L[𝕜] G).comp
    (equivQuotient 𝕜 A M N).toContinuousLinearMap

private theorem factorQuotCLM_tmul {𝕜 A M N G : Type*} [NormedField 𝕜] [Semiring A]
    [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M] [Module Aᵐᵒᵖ M]
    [AddCommGroup N] [Module 𝕜 N] [TopologicalSpace N] [Module A N]
    [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]
    (f : CompletedProjectiveTensor 𝕜 M N →L[𝕜] G)
    (hker : balancingSubmodule 𝕜 A M N ≤ LinearMap.ker f.toLinearMap) (m : M) (n : N) :
    factorQuotCLM f hker (tmul 𝕜 A M N m n) = f (CompletedProjectiveTensor.tmul 𝕜 M N m n) :=
  Submodule.liftQ_apply (balancingSubmodule 𝕜 A M N) f.toLinearMap (h := hker)
    (CompletedProjectiveTensor.tmul 𝕜 M N m n)

section

variable {𝕜 A M N G : Type*} [NontriviallyNormedField 𝕜] [Semiring A]
  [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M] [PolynormableSpace 𝕜 M] [Module Aᵐᵒᵖ M]
  [AddCommGroup N] [Module 𝕜 N] [TopologicalSpace N] [PolynormableSpace 𝕜 N] [Module A N]
  [AddCommGroup G] [Module 𝕜 G] [UniformSpace G] [IsUniformAddGroup G] [T2Space G]
  [CompleteSpace G] [PolynormableSpace 𝕜 G]

private theorem liftContinuous_le_ker
    (B : M →ₗ[𝕜] N →ₗ[𝕜] G) (hB : Continuous (fun z : M × N ↦ B z.1 z.2))
    (hbal : ∀ (m : M) (a : A) (n : N), B (MulOpposite.op a • m) n = B m (a • n)) :
    balancingSubmodule 𝕜 A M N ≤
      LinearMap.ker (CompletedProjectiveTensor.liftContinuous B hB).toLinearMap := by
  refine Submodule.topologicalClosure_minimal _ ?_
    (isClosed_eq (CompletedProjectiveTensor.liftContinuous B hB).continuous continuous_const)
  rw [Submodule.span_le]
  rintro _ ⟨m, a, n, rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub,
    CompletedProjectiveTensor.liftContinuous_tmul, sub_eq_zero]
  exact hbal m a n

/-- Universal continuous linear extension of a jointly continuous `A`-balanced `𝕜`-bilinear
map `B : M →ₗ[𝕜] N →ₗ[𝕜] G` to `BalancedCompletedTensor 𝕜 A M N →L[𝕜] G`. -/
noncomputable def liftContinuous
    (B : M →ₗ[𝕜] N →ₗ[𝕜] G) (hB : Continuous (fun z : M × N ↦ B z.1 z.2))
    (hbal : ∀ (m : M) (a : A) (n : N), B (MulOpposite.op a • m) n = B m (a • n)) :
    BalancedCompletedTensor 𝕜 A M N →L[𝕜] G :=
  factorQuotCLM (CompletedProjectiveTensor.liftContinuous B hB)
    (liftContinuous_le_ker B hB hbal)

@[simp] theorem liftContinuous_tmul
    (B : M →ₗ[𝕜] N →ₗ[𝕜] G) (hB : Continuous (fun z : M × N ↦ B z.1 z.2))
    (hbal : ∀ (m : M) (a : A) (n : N), B (MulOpposite.op a • m) n = B m (a • n))
    (m : M) (n : N) :
    liftContinuous B hB hbal (tmul 𝕜 A M N m n) = B m n :=
  (factorQuotCLM_tmul (𝕜 := 𝕜) (A := A) (M := M) (N := N)
    (CompletedProjectiveTensor.liftContinuous B hB)
    (liftContinuous_le_ker B hB hbal) m n).trans
    (CompletedProjectiveTensor.liftContinuous_tmul B hB m n)

end

section

variable {𝕜 A M₁ M₂ N₁ N₂ : Type*} [NormedField 𝕜] [Semiring A]
  [AddCommGroup M₁] [Module 𝕜 M₁] [TopologicalSpace M₁] [Module Aᵐᵒᵖ M₁]
  [AddCommGroup M₂] [Module 𝕜 M₂] [TopologicalSpace M₂] [Module Aᵐᵒᵖ M₂]
  [AddCommGroup N₁] [Module 𝕜 N₁] [TopologicalSpace N₁] [Module A N₁]
  [AddCommGroup N₂] [Module 𝕜 N₂] [TopologicalSpace N₂] [Module A N₂]

private theorem map_le_ker (f : M₁ →L[𝕜] M₂) (g : N₁ →L[𝕜] N₂)
    (hf : ∀ (a : A) (m : M₁), f (MulOpposite.op a • m) = MulOpposite.op a • f m)
    (hg : ∀ (a : A) (n : N₁), g (a • n) = a • g n) :
    balancingSubmodule 𝕜 A M₁ N₁ ≤ LinearMap.ker
      ((mkQCLM 𝕜 A M₂ N₂).comp (CompletedProjectiveTensor.map f g)).toLinearMap := by
  refine Submodule.topologicalClosure_minimal _ ?_
    (isClosed_eq ((mkQCLM 𝕜 A M₂ N₂).comp (CompletedProjectiveTensor.map f g)).continuous
      continuous_const)
  rw [Submodule.span_le]
  rintro _ ⟨m, a, n, rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub,
    ContinuousLinearMap.comp_apply, CompletedProjectiveTensor.map_tmul, hf a m, hg a n]
  rw [sub_eq_zero]
  exact tmul_balanced 𝕜 A M₂ N₂ (f m) a (g n)

/-- Functoriality `f ⊗̂_A g : M₁ ⊗̂_A N₁ →L[𝕜] M₂ ⊗̂_A N₂` of a right `A`-linear continuous map
`f : M₁ →L[𝕜] M₂` and a left `A`-linear continuous map `g : N₁ →L[𝕜] N₂`. -/
noncomputable def map (f : M₁ →L[𝕜] M₂) (g : N₁ →L[𝕜] N₂)
    (hf : ∀ (a : A) (m : M₁), f (MulOpposite.op a • m) = MulOpposite.op a • f m)
    (hg : ∀ (a : A) (n : N₁), g (a • n) = a • g n) :
    BalancedCompletedTensor 𝕜 A M₁ N₁ →L[𝕜] BalancedCompletedTensor 𝕜 A M₂ N₂ :=
  factorQuotCLM ((mkQCLM 𝕜 A M₂ N₂).comp (CompletedProjectiveTensor.map f g))
    (map_le_ker f g hf hg)

@[simp] theorem map_tmul (f : M₁ →L[𝕜] M₂) (g : N₁ →L[𝕜] N₂)
    (hf : ∀ (a : A) (m : M₁), f (MulOpposite.op a • m) = MulOpposite.op a • f m)
    (hg : ∀ (a : A) (n : N₁), g (a • n) = a • g n) (m : M₁) (n : N₁) :
    map f g hf hg (tmul 𝕜 A M₁ N₁ m n) = tmul 𝕜 A M₂ N₂ (f m) (g n) := by
  rw [map, factorQuotCLM_tmul]
  simp [tmul]

/-- Functorial topological `𝕜`-linear equivalence `M₁ ⊗̂_A N₁ ≃L[𝕜] M₂ ⊗̂_A N₂` induced by
equivariant topological `𝕜`-linear equivalences `e₁ : M₁ ≃L[𝕜] M₂` and
`e₂ : N₁ ≃L[𝕜] N₂`. -/
noncomputable def mapEquiv (e₁ : M₁ ≃L[𝕜] M₂) (e₂ : N₁ ≃L[𝕜] N₂)
    (he₁ : ∀ (a : A) (m : M₁), e₁ (MulOpposite.op a • m) = MulOpposite.op a • e₁ m)
    (he₂ : ∀ (a : A) (n : N₁), e₂ (a • n) = a • e₂ n) :
    BalancedCompletedTensor 𝕜 A M₁ N₁ ≃L[𝕜] BalancedCompletedTensor 𝕜 A M₂ N₂ :=
  let f₁ : M₁ →L[𝕜] M₂ := e₁.toContinuousLinearMap
  let f₂ : N₁ →L[𝕜] N₂ := e₂.toContinuousLinearMap
  let g₁ : M₂ →L[𝕜] M₁ := e₁.symm.toContinuousLinearMap
  let g₂ : N₂ →L[𝕜] N₁ := e₂.symm.toContinuousLinearMap
  have hf₁ : ∀ (a : A) (m : M₁), f₁ (MulOpposite.op a • m) = MulOpposite.op a • f₁ m := he₁
  have hf₂ : ∀ (a : A) (n : N₁), f₂ (a • n) = a • f₂ n := he₂
  have hg₁ : ∀ (a : A) (m : M₂), g₁ (MulOpposite.op a • m) = MulOpposite.op a • g₁ m :=
    fun a m ↦ e₁.injective (by simp [g₁, he₁])
  have hg₂ : ∀ (a : A) (n : N₂), g₂ (a • n) = a • g₂ n :=
    fun a n ↦ e₂.injective (by simp [g₂, he₂])
  let toCLM := map (A := A) f₁ f₂ hf₁ hf₂
  let invCLM := map (A := A) g₁ g₂ hg₁ hg₂
  { toFun := toCLM, invFun := invCLM
    map_add' := toCLM.map_add, map_smul' := toCLM.map_smul
    continuous_toFun := toCLM.continuous, continuous_invFun := invCLM.continuous
    left_inv := fun q ↦ by
      have h : invCLM.comp toCLM = ContinuousLinearMap.id 𝕜 _ :=
        continuousLinearMap_ext fun m n ↦ by
          change invCLM (toCLM (tmul 𝕜 A M₁ N₁ m n)) = tmul 𝕜 A M₁ N₁ m n
          dsimp only [invCLM, toCLM]; rw [map_tmul, map_tmul]; simp [f₁, f₂, g₁, g₂]
      exact DFunLike.congr_fun h q
    right_inv := fun q ↦ by
      have h : toCLM.comp invCLM = ContinuousLinearMap.id 𝕜 _ :=
        continuousLinearMap_ext fun m n ↦ by
          change toCLM (invCLM (tmul 𝕜 A M₂ N₂ m n)) = tmul 𝕜 A M₂ N₂ m n
          dsimp only [invCLM, toCLM]; rw [map_tmul, map_tmul]; simp [f₁, f₂, g₁, g₂]
      exact DFunLike.congr_fun h q }

@[simp] theorem mapEquiv_tmul (e₁ : M₁ ≃L[𝕜] M₂) (e₂ : N₁ ≃L[𝕜] N₂)
    (he₁ : ∀ (a : A) (m : M₁), e₁ (MulOpposite.op a • m) = MulOpposite.op a • e₁ m)
    (he₂ : ∀ (a : A) (n : N₁), e₂ (a • n) = a • e₂ n) (m : M₁) (n : N₁) :
    mapEquiv e₁ e₂ he₁ he₂ (tmul 𝕜 A M₁ N₁ m n) = tmul 𝕜 A M₂ N₂ (e₁ m) (e₂ n) := by
  let f₁ : M₁ →L[𝕜] M₂ := e₁.toContinuousLinearMap
  let f₂ : N₁ →L[𝕜] N₂ := e₂.toContinuousLinearMap
  have hf₁ : ∀ (a : A) (m' : M₁), f₁ (MulOpposite.op a • m') = MulOpposite.op a • f₁ m' := he₁
  have hf₂ : ∀ (a : A) (n' : N₁), f₂ (a • n') = a • f₂ n' := he₂
  change map (A := A) f₁ f₂ hf₁ hf₂ (tmul 𝕜 A M₁ N₁ m n) = tmul 𝕜 A M₂ N₂ (f₁ m) (f₂ n)
  exact map_tmul f₁ f₂ hf₁ hf₂ m n

@[simp] theorem mapEquiv_symm_tmul (e₁ : M₁ ≃L[𝕜] M₂) (e₂ : N₁ ≃L[𝕜] N₂)
    (he₁ : ∀ (a : A) (m : M₁), e₁ (MulOpposite.op a • m) = MulOpposite.op a • e₁ m)
    (he₂ : ∀ (a : A) (n : N₁), e₂ (a • n) = a • e₂ n) (m : M₂) (n : N₂) :
    (mapEquiv e₁ e₂ he₁ he₂).symm (tmul 𝕜 A M₂ N₂ m n) =
      tmul 𝕜 A M₁ N₁ (e₁.symm m) (e₂.symm n) := by
  let g₁ : M₂ →L[𝕜] M₁ := e₁.symm.toContinuousLinearMap
  let g₂ : N₂ →L[𝕜] N₁ := e₂.symm.toContinuousLinearMap
  have hg₁ : ∀ (a : A) (m' : M₂), g₁ (MulOpposite.op a • m') = MulOpposite.op a • g₁ m' :=
    fun a m' ↦ e₁.injective (by simp [g₁, he₁])
  have hg₂ : ∀ (a : A) (n' : N₂), g₂ (a • n') = a • g₂ n' :=
    fun a n' ↦ e₂.injective (by simp [g₂, he₂])
  change map (A := A) g₁ g₂ hg₁ hg₂ (tmul 𝕜 A M₂ N₂ m n) = tmul 𝕜 A M₁ N₁ (g₁ m) (g₂ n)
  exact map_tmul g₁ g₂ hg₁ hg₂ m n

end

/-- Functorial identity `map id id = id`. -/
theorem map_id {𝕜 A M N : Type*} [NormedField 𝕜] [Semiring A]
    [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M] [Module Aᵐᵒᵖ M]
    [AddCommGroup N] [Module 𝕜 N] [TopologicalSpace N] [Module A N] :
    map (ContinuousLinearMap.id 𝕜 M) (ContinuousLinearMap.id 𝕜 N)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) =
    ContinuousLinearMap.id 𝕜 (BalancedCompletedTensor 𝕜 A M N) :=
  continuousLinearMap_ext fun m n ↦ map_tmul (ContinuousLinearMap.id 𝕜 M)
    (ContinuousLinearMap.id 𝕜 N) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) m n

/-- Functorial composition `map (f₂ ∘ f₁) (g₂ ∘ g₁) = map f₂ g₂ ∘ map f₁ g₁`. -/
theorem map_comp {𝕜 A M₁ M₂ M₃ N₁ N₂ N₃ : Type*} [NormedField 𝕜] [Semiring A]
    [AddCommGroup M₁] [Module 𝕜 M₁] [TopologicalSpace M₁] [Module Aᵐᵒᵖ M₁]
    [AddCommGroup M₂] [Module 𝕜 M₂] [TopologicalSpace M₂] [Module Aᵐᵒᵖ M₂]
    [AddCommGroup M₃] [Module 𝕜 M₃] [TopologicalSpace M₃] [Module Aᵐᵒᵖ M₃]
    [AddCommGroup N₁] [Module 𝕜 N₁] [TopologicalSpace N₁] [Module A N₁]
    [AddCommGroup N₂] [Module 𝕜 N₂] [TopologicalSpace N₂] [Module A N₂]
    [AddCommGroup N₃] [Module 𝕜 N₃] [TopologicalSpace N₃] [Module A N₃]
    (f₂ : M₂ →L[𝕜] M₃) (f₁ : M₁ →L[𝕜] M₂) (g₂ : N₂ →L[𝕜] N₃) (g₁ : N₁ →L[𝕜] N₂)
    (hf₂ : ∀ (a : A) (m : M₂), f₂ (MulOpposite.op a • m) = MulOpposite.op a • f₂ m)
    (hf₁ : ∀ (a : A) (m : M₁), f₁ (MulOpposite.op a • m) = MulOpposite.op a • f₁ m)
    (hg₂ : ∀ (a : A) (n : N₂), g₂ (a • n) = a • g₂ n)
    (hg₁ : ∀ (a : A) (n : N₁), g₁ (a • n) = a • g₁ n) :
    map (f₂.comp f₁) (g₂.comp g₁) (fun a m ↦ by simp [hf₁, hf₂])
      (fun a n ↦ by simp [hg₁, hg₂]) =
    (map f₂ g₂ hf₂ hg₂).comp (map f₁ g₁ hf₁ hg₁) :=
  continuousLinearMap_ext fun m n ↦ by simp

end

section
private theorem op_smul_comm {𝕜 A M : Type*} [CommSemiring 𝕜] [Semiring A] [Algebra 𝕜 A]
    [AddCommGroup M] [Module 𝕜 M] [Module Aᵐᵒᵖ M] [IsScalarTower 𝕜 Aᵐᵒᵖ M]
    (c : 𝕜) (a : A) (m : M) :
    MulOpposite.op a • (c • m) = c • (MulOpposite.op a • m) := by
  have h1 : MulOpposite.op (algebraMap 𝕜 A c) • m = c • m := by
    rw [show MulOpposite.op (algebraMap 𝕜 A c) = c • (1 : Aᵐᵒᵖ) from
      MulOpposite.unop_injective (by simp [Algebra.algebraMap_eq_smul_one]), smul_assoc, one_smul]
  have h2 : MulOpposite.op (algebraMap 𝕜 A c * a) = c • MulOpposite.op a :=
    MulOpposite.unop_injective (by simp [Algebra.smul_def, Algebra.commutes])
  calc MulOpposite.op a • (c • m)
      = MulOpposite.op a • (MulOpposite.op (algebraMap 𝕜 A c) • m) := by rw [h1]
    _ = MulOpposite.op (algebraMap 𝕜 A c * a) • m := (mul_smul _ _ _).symm
    _ = c • (MulOpposite.op a • m) := by rw [h2, smul_assoc]

private theorem continuous_rightAction_bilinear {𝕜 M A E : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M] [PolynormableSpace 𝕜 M]
    [IsTopologicalAddGroup M] [ContinuousConstSMul 𝕜 M]
    [AddCommGroup A] [Module 𝕜 A] [TopologicalSpace A] [PolynormableSpace 𝕜 A]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    (B : M →ₗ[𝕜] A →L[𝕜] M) (hB : Continuous (fun z : M × A ↦ B z.1 z.2)) :
    Continuous (fun p : M × CompletedProjectiveTensor 𝕜 A E ↦
      CompletedProjectiveTensor.map (B p.1) (ContinuousLinearMap.id 𝕜 E) p.2) :=
  CompletedProjectiveTensor.continuous_map_left_bilinear B hB

section
variable {𝕜 A M E : Type*} [NontriviallyNormedField 𝕜]
  [Ring A] [Algebra 𝕜 A] [TopologicalSpace A]
  [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M]
  [Module Aᵐᵒᵖ M] [IsScalarTower 𝕜 Aᵐᵒᵖ M] [ContinuousSMul Aᵐᵒᵖ M]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

private def rightActionCLM (m : M) : A →L[𝕜] M where
  toFun a := MulOpposite.op a • m
  map_add' a₁ a₂ := by simp [MulOpposite.op_add, add_smul]
  map_smul' c a := by simp [MulOpposite.op_smul, smul_assoc]
  cont := Continuous.smul MulOpposite.continuous_op continuous_const

private noncomputable def freeLeftAction (m : M) :
    FreeLeftModule 𝕜 A E →L[𝕜] CompletedProjectiveTensor 𝕜 M E :=
  (CompletedProjectiveTensor.map (rightActionCLM m) (ContinuousLinearMap.id 𝕜 E)).comp
    (FreeLeftModule.equivTensor 𝕜 A E).toContinuousLinearMap

private theorem freeLeftAction_tmul (m : M) (a : A) (e : E) :
    freeLeftAction m (FreeLeftModule.tmul 𝕜 A E a e) =
      CompletedProjectiveTensor.tmul 𝕜 M E (MulOpposite.op a • m) e := by
  simp only [freeLeftAction, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    FreeLeftModule.equivTensor_apply, FreeLeftModule.toTensor_tmul,
    CompletedProjectiveTensor.map_tmul, ContinuousLinearMap.id_apply]; rfl

private noncomputable def freeLeftBilin :
    M →ₗ[𝕜] FreeLeftModule 𝕜 A E →ₗ[𝕜] CompletedProjectiveTensor 𝕜 M E where
  toFun m := (freeLeftAction m).toLinearMap
  map_add' m₁ m₂ := LinearMap.ext fun u ↦ DFunLike.congr_fun
    (show freeLeftAction (m₁ + m₂) = freeLeftAction m₁ + freeLeftAction m₂ from
      FreeLeftModule.continuousLinearMap_ext fun a e ↦ by
        rw [add_apply, freeLeftAction_tmul, freeLeftAction_tmul, freeLeftAction_tmul,
          smul_add, map_add, LinearMap.add_apply]) u
  map_smul' c m := LinearMap.ext fun u ↦ DFunLike.congr_fun
    (show freeLeftAction (c • m) = c • freeLeftAction m from
      FreeLeftModule.continuousLinearMap_ext fun a e ↦ by
        rw [smul_apply, freeLeftAction_tmul, freeLeftAction_tmul, op_smul_comm, map_smul,
          LinearMap.smul_apply]) u

private theorem freeLeftBilin_balanced [IsTopologicalRing A]
    (m : M) (a : A) (u : FreeLeftModule 𝕜 A E) :
    freeLeftBilin (MulOpposite.op a • m) u = freeLeftBilin m (a • u) :=
  DFunLike.congr_fun
    (show freeLeftAction (MulOpposite.op a • m) =
        (freeLeftAction m).comp (FreeLeftModule.leftMul a) from
      FreeLeftModule.continuousLinearMap_ext fun b e ↦ by
        simp only [ContinuousLinearMap.comp_apply, FreeLeftModule.leftMul_tmul,
          freeLeftAction_tmul, MulOpposite.op_mul, mul_smul]) u

private def rightActionFamily [IsTopologicalAddGroup M] [ContinuousConstSMul 𝕜 M] :
    M →ₗ[𝕜] A →L[𝕜] M where
  toFun := rightActionCLM
  map_add' m₁ m₂ := by ext a; simp [rightActionCLM, smul_add]
  map_smul' c m := by ext a; simp [rightActionCLM, op_smul_comm]

private theorem continuous_freeLeftBilin [PolynormableSpace 𝕜 A]
    [PolynormableSpace 𝕜 M] [IsTopologicalAddGroup M] [ContinuousConstSMul 𝕜 M] :
    Continuous (fun p : M × FreeLeftModule 𝕜 A E ↦ freeLeftBilin p.1 p.2) := by
  have hact_cont : Continuous (fun z : M × A ↦
      rightActionFamily (𝕜 := 𝕜) (A := A) (M := M) z.1 z.2) :=
    @Continuous.smul Aᵐᵒᵖ M (M × A) _ _ _ _ _ (fun z ↦ MulOpposite.op z.2) (fun z ↦ z.1)
      (MulOpposite.continuous_op.comp continuous_snd) continuous_fst
  have hcont := continuous_rightAction_bilinear (E := E)
    (rightActionFamily (𝕜 := 𝕜) (A := A) (M := M)) hact_cont
  exact (hcont.comp (continuous_fst.prodMk
    ((FreeLeftModule.equivTensor 𝕜 A E).continuous.comp continuous_snd))).congr fun _ ↦ rfl
end

private noncomputable def freeLeftToCLM {𝕜 A M E : Type*} [NontriviallyNormedField 𝕜]
    [Ring A] [Algebra 𝕜 A] [TopologicalSpace A] [PolynormableSpace 𝕜 A] [IsTopologicalRing A]
    [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [PolynormableSpace 𝕜 M] [ContinuousConstSMul 𝕜 M]
    [Module Aᵐᵒᵖ M] [IsScalarTower 𝕜 Aᵐᵒᵖ M] [ContinuousSMul Aᵐᵒᵖ M]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] :
    BalancedCompletedTensor 𝕜 A M (FreeLeftModule 𝕜 A E) →L[𝕜]
      CompletedProjectiveTensor 𝕜 M E :=
  liftContinuous (𝕜 := 𝕜) (A := A) (M := M) (N := FreeLeftModule 𝕜 A E)
    freeLeftBilin continuous_freeLeftBilin freeLeftBilin_balanced

private noncomputable def freeLeftInvCLM {𝕜 A M E : Type*} [NontriviallyNormedField 𝕜]
    [Ring A] [Algebra 𝕜 A] [TopologicalSpace A] [IsTopologicalRing A]
    [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M] [Module Aᵐᵒᵖ M]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousSub E] :
    CompletedProjectiveTensor 𝕜 M E →L[𝕜]
      BalancedCompletedTensor 𝕜 A M (FreeLeftModule 𝕜 A E) :=
  (mkQCLM 𝕜 A M (FreeLeftModule 𝕜 A E)).comp
    (CompletedProjectiveTensor.map (ContinuousLinearMap.id 𝕜 M) (FreeLeftModule.unitCLM 𝕜 A E))

private noncomputable def leftInsertBalancedCLM {𝕜 A M E : Type*} [NontriviallyNormedField 𝕜]
    [Ring A] [Algebra 𝕜 A] [TopologicalSpace A] [IsTopologicalRing A]
    [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M] [Module Aᵐᵒᵖ M] [ContinuousSub M]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    (m : M) :
    FreeLeftModule 𝕜 A E →L[𝕜] BalancedCompletedTensor 𝕜 A M (FreeLeftModule 𝕜 A E) where
  toLinearMap := (mkQCLM 𝕜 A M (FreeLeftModule 𝕜 A E)).toLinearMap.comp
    (CompletedProjectiveTensor.tmul 𝕜 M (FreeLeftModule 𝕜 A E) m)
  cont := (mkQCLM 𝕜 A M _).continuous.comp (by fun_prop)

end

/-- Canonical free-left-module cancellation isomorphism
`M ⊗̂_A (A ⊗̂ E) ≃L[𝕜] M ⊗̂ E`. -/
noncomputable def freeLeftEquiv (𝕜 A M E : Type*) [NontriviallyNormedField 𝕜]
    [Ring A] [Algebra 𝕜 A] [TopologicalSpace A] [PolynormableSpace 𝕜 A] [IsTopologicalRing A]
    [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [PolynormableSpace 𝕜 M] [ContinuousConstSMul 𝕜 M]
    [Module Aᵐᵒᵖ M] [IsScalarTower 𝕜 Aᵐᵒᵖ M] [ContinuousSMul Aᵐᵒᵖ M]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousSub E] :
    BalancedCompletedTensor 𝕜 A M (FreeLeftModule 𝕜 A E) ≃L[𝕜]
      CompletedProjectiveTensor 𝕜 M E where
  toFun := freeLeftToCLM
  invFun := freeLeftInvCLM
  map_add' := freeLeftToCLM.map_add
  map_smul' := freeLeftToCLM.map_smul
  continuous_toFun := freeLeftToCLM.continuous
  continuous_invFun := freeLeftInvCLM.continuous
  left_inv q := by
    have hcomp : (freeLeftInvCLM (𝕜 := 𝕜) (A := A) (M := M) (E := E)).comp freeLeftToCLM =
        ContinuousLinearMap.id 𝕜 _ := by
      refine continuousLinearMap_ext (𝕜 := 𝕜) (A := A) (M := M)
        (N := FreeLeftModule 𝕜 A E) fun m u ↦ ?_
      have hlr : (freeLeftInvCLM (𝕜 := 𝕜) (A := A) (M := M) (E := E)).comp
          ((freeLeftToCLM (𝕜 := 𝕜) (A := A) (M := M) (E := E)).comp
            (leftInsertBalancedCLM m)) = leftInsertBalancedCLM m :=
        FreeLeftModule.continuousLinearMap_ext fun a e ↦ by
          change freeLeftInvCLM (freeLeftToCLM (tmul 𝕜 A M (FreeLeftModule 𝕜 A E) m
            (FreeLeftModule.tmul 𝕜 A E a e))) =
            tmul 𝕜 A M (FreeLeftModule 𝕜 A E) m (FreeLeftModule.tmul 𝕜 A E a e)
          have h1 : freeLeftToCLM (tmul 𝕜 A M (FreeLeftModule 𝕜 A E) m
              (FreeLeftModule.tmul 𝕜 A E a e)) =
              CompletedProjectiveTensor.tmul 𝕜 M E (MulOpposite.op a • m) e := by
            unfold freeLeftToCLM; rw [liftContinuous_tmul]; exact freeLeftAction_tmul m a e
          rw [h1]
          change mkQCLM 𝕜 A M (FreeLeftModule 𝕜 A E)
            (CompletedProjectiveTensor.map (ContinuousLinearMap.id 𝕜 M)
              (FreeLeftModule.unitCLM 𝕜 A E)
              (CompletedProjectiveTensor.tmul 𝕜 M E (MulOpposite.op a • m) e)) = _
          rw [CompletedProjectiveTensor.map_tmul]
          change tmul 𝕜 A M (FreeLeftModule 𝕜 A E) (MulOpposite.op a • m)
            (FreeLeftModule.unitCLM 𝕜 A E e) = _
          rw [tmul_balanced]; simp
      exact DFunLike.congr_fun hlr u
    exact DFunLike.congr_fun hcomp q
  right_inv z := by
    have hcomp : (freeLeftToCLM (𝕜 := 𝕜) (A := A) (M := M) (E := E)).comp freeLeftInvCLM =
        ContinuousLinearMap.id 𝕜 _ :=
      CompletedProjectiveTensor.continuousLinearMap_ext fun m e ↦ by
        simp only [ContinuousLinearMap.comp_apply, freeLeftInvCLM,
          CompletedProjectiveTensor.map_tmul, ContinuousLinearMap.coe_id', id_eq]
        change freeLeftToCLM (tmul 𝕜 A M (FreeLeftModule 𝕜 A E) m
          (FreeLeftModule.unitCLM 𝕜 A E e)) = CompletedProjectiveTensor.tmul 𝕜 M E m e
        unfold freeLeftToCLM; rw [liftContinuous_tmul]
        change freeLeftAction m (FreeLeftModule.tmul 𝕜 A E 1 e) = _
        rw [freeLeftAction_tmul, MulOpposite.op_one, one_smul]
    exact DFunLike.congr_fun hcomp z

section
variable {𝕜 A M E : Type*} [NontriviallyNormedField 𝕜]
  [Ring A] [Algebra 𝕜 A] [TopologicalSpace A] [PolynormableSpace 𝕜 A] [IsTopologicalRing A]
  [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [PolynormableSpace 𝕜 M] [ContinuousConstSMul 𝕜 M]
  [Module Aᵐᵒᵖ M] [IsScalarTower 𝕜 Aᵐᵒᵖ M] [ContinuousSMul Aᵐᵒᵖ M]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [ContinuousSub E]

/-- Evaluation of `BalancedCompletedTensor.freeLeftEquiv` on pure tensors. -/
@[simp] theorem freeLeftEquiv_tmul (m : M) (a : A) (e : E) :
    freeLeftEquiv 𝕜 A M E (tmul 𝕜 A M (FreeLeftModule 𝕜 A E) m
      (FreeLeftModule.tmul 𝕜 A E a e)) =
      CompletedProjectiveTensor.tmul 𝕜 M E (MulOpposite.op a • m) e := by
  change freeLeftToCLM _ = _
  unfold freeLeftToCLM; rw [liftContinuous_tmul]; exact freeLeftAction_tmul m a e

/-- Evaluation of `(BalancedCompletedTensor.freeLeftEquiv).symm` on pure tensors. -/
@[grind =] theorem freeLeftEquiv_symm_tmul (m : M) (e : E) :
    (freeLeftEquiv 𝕜 A M E).symm (CompletedProjectiveTensor.tmul 𝕜 M E m e) =
      tmul 𝕜 A M (FreeLeftModule 𝕜 A E) m (FreeLeftModule.unitCLM 𝕜 A E e) := by
  change freeLeftInvCLM _ = _
  simp [freeLeftInvCLM, tmul]
end
end BalancedCompletedTensor
end

/-! ### Nontrivial Banach and Fréchet witnesses -/
section
/-- Nontrivial Fréchet witness for `FreeLeftModule` and `BalancedCompletedTensor.freeLeftEquiv`
over a complete nontrivially normed field `𝕜`: `𝕜 ⊗̂_𝕜 (𝕜 ⊗̂ ℓ²(Fin 2))` is nontrivial and
isomorphic to `𝕜 ⊗̂ ℓ²(Fin 2)`. -/
theorem balancedCompletedTensor_free_witness (𝕜 : Type*) [RCLike 𝕜] :
    Nontrivial (BalancedCompletedTensor 𝕜 𝕜 𝕜
      (FreeLeftModule 𝕜 𝕜 (EuclideanSpace 𝕜 (Fin 2)))) ∧
      Nonempty (BalancedCompletedTensor 𝕜 𝕜 𝕜
        (FreeLeftModule 𝕜 𝕜 (EuclideanSpace 𝕜 (Fin 2))) ≃L[𝕜] EuclideanSpace 𝕜 (Fin 2)) := by
  let _ : IsFrechetSpace 𝕜 𝕜 := IsFrechetSpace.of_normed
  let _ : IsFrechetSpace 𝕜 (EuclideanSpace 𝕜 (Fin 2)) := IsFrechetSpace.of_normed
  let e := (BalancedCompletedTensor.freeLeftEquiv 𝕜 𝕜 𝕜 (EuclideanSpace 𝕜 (Fin 2))).trans
    (CompletedProjectiveTensor.baseLeftEquiv 𝕜 (EuclideanSpace 𝕜 (Fin 2)))
  exact ⟨e.toEquiv.nontrivial, ⟨e⟩⟩

/-- Non-degeneracy witness for `BalancedCompletedTensor`: pure tensors separate points via the
scalar multiplication bilinear map, while balanced relations hold. -/
theorem balancedCompletedTensor_nontrivial_witness (𝕜 : Type*) [RCLike 𝕜] :
    let e₀ : EuclideanSpace 𝕜 (Fin 2) := (EuclideanSpace.equiv (Fin 2) 𝕜).symm ![1, 0]
    BalancedCompletedTensor.tmul 𝕜 𝕜 𝕜 (EuclideanSpace 𝕜 (Fin 2)) (1 : 𝕜) e₀ ≠ 0 ∧
      BalancedCompletedTensor.tmul 𝕜 𝕜 𝕜 (EuclideanSpace 𝕜 (Fin 2))
        (MulOpposite.op (2 : 𝕜) • (1 : 𝕜)) e₀ =
        BalancedCompletedTensor.tmul 𝕜 𝕜 𝕜 (EuclideanSpace 𝕜 (Fin 2)) (1 : 𝕜) ((2 : 𝕜) • e₀) := by
  intro e₀
  let proj0 : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] 𝕜 :=
    (ContinuousLinearMap.proj 0).comp (EuclideanSpace.equiv (Fin 2) 𝕜).toContinuousLinearMap
  let B : 𝕜 →ₗ[𝕜] EuclideanSpace 𝕜 (Fin 2) →ₗ[𝕜] 𝕜 :=
    (LinearMap.mul 𝕜 𝕜).compl₂ proj0.toLinearMap
  let hB : Continuous (fun z : 𝕜 × EuclideanSpace 𝕜 (Fin 2) ↦ B z.1 z.2) :=
    continuous_fst.mul (proj0.continuous.comp continuous_snd)
  let hbal : ∀ (m a : 𝕜) (n : EuclideanSpace 𝕜 (Fin 2)),
      B (MulOpposite.op a • m) n = B m (a • n) := fun m a n ↦ by
    simp only [B, LinearMap.compl₂_apply, LinearMap.mul_apply', ContinuousLinearMap.coe_coe,
      map_smul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul]; ring
  let f := BalancedCompletedTensor.liftContinuous (𝕜 := 𝕜) (A := 𝕜) (M := 𝕜)
    (N := EuclideanSpace 𝕜 (Fin 2)) (G := 𝕜) B hB hbal
  refine ⟨fun h0 ↦ ?_,
    BalancedCompletedTensor.tmul_balanced 𝕜 𝕜 𝕜 (EuclideanSpace 𝕜 (Fin 2)) 1 (2 : 𝕜) e₀⟩
  have h1 : B (1 : 𝕜) e₀ = 0 :=
    (BalancedCompletedTensor.liftContinuous_tmul B hB hbal 1 e₀).symm.trans
      ((congr_arg f h0).trans (map_zero f))
  simp [B, proj0, e₀] at h1
end
end LocallyConvex
