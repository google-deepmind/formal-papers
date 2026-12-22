/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lie.ComplexGroup.SubgroupQuotient
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.ZMod.Defs
public import TauCeti.Geometry.Manifold.Algebra.Quotient
public import TauCeti.Geometry.Manifold.Algebra.TypeTags

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.Lie.Exponential.Generation

/-!
# Complex Linearizer, Complex-Linear Lie Groups, and the Morimoto Subgroup

This module develops the complex linearizer, complex-linear Lie groups, and the Morimoto subgroup
for finite-dimensional complex analytic Lie groups `[LieGroup 𝓘(ℂ, E) ω G]` under standard Lean
axioms, together with positive linear examples (`ℂˣ`, `(ℂˣ)^k`, `Multiplicative ℂ`, products),
compact holomorphic rigidity, the disconnected exponent-two counterexample
`LieGroup.InfiniteElemTwoGroup`, and the compact complex `1`-torus `LieGroup.GaussianComplexTorus`.

## Main declarations

* `LieGroup.closure_range_complexLieExp_eq_top`,
  `LieGroup.eq_const_of_mdifferentiable_compact_preconnected`.
* `LieGroup.complexLinearizer`, `LieGroup.mem_complexLinearizer_iff`,
  `LieGroup.mem_complexLinearizer_iff_forall_normedSpace`, `LieGroup.instNormalComplexLinearizer`,
  `LieGroup.isComplexLieSubgroup_complexLinearizer`, `LieGroup.map_complexLinearizer_le`,
  `LieGroup.ComplexLieEquiv.map_complexLinearizer`,
  `LieGroup.ComplexLieEquiv.complexLinearizerCongr`, `LieGroup.complexLinearizer_le_center`,
  `LieGroup.mdifferentiable_quotientGroup_lift`, `LieGroup.complexLinearizer_quotient_self_eq_bot`.
* `LieGroup.IsComplexLinearLieGroup`, `LieGroup.IsComplexLinearLieGroup.of_injective_holomorphic`,
  `LieGroup.isComplexLinearLieGroup_units_complex`,
  `LieGroup.isComplexLinearLieGroup_pi_units_complex`,
  `LieGroup.isComplexLinearLieGroup_multiplicative_complex`,
  `LieGroup.isComplexLinearLieGroup_prod`,
  `LieGroup.not_isComplexLinearLieGroup_of_compact_preconnected_nontrivial`,
  `LieGroup.InfiniteElemTwoGroup`, `LieGroup.complexLinearizer_infiniteElemTwoGroup`,
  `LieGroup.not_isComplexLinearLieGroup_infiniteElemTwoGroup`.
* `LieGroup.morimotoSubgroup`, `LieGroup.instNormalMorimotoSubgroup`,
  `LieGroup.isComplexLieSubgroup_morimotoSubgroup`, `LieGroup.morimotoSubgroup_le`,
  `LieGroup.complexLieEquivQuotientBot`, `LieGroup.morimotoSubgroup_eq_bot_of_isSteinManifold`,
  `LieGroup.morimotoSubgroup_eq_top_of_compact_preconnected`,
  `LieGroup.gaussianLattice`, `LieGroup.GaussianComplexTorus`,
  `LieGroup.morimotoSubgroup_gaussianComplexTorus`,
  `LieGroup.not_isComplexLinearLieGroup_gaussianComplexTorus`.

## References

* Oleg Aristov, *The structure of the linearizer of a connected complex Lie group*,
  arXiv:2203.04145 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Manifold Set Topology TauCeti.Lie
open scoped ContDiff LieGroup Manifold Pointwise Topology

noncomputable section

universe u v w

namespace LieGroup

/-! ### 1. Exponential generation and holomorphic rigidity on compact preconnected groups -/

section CompactRigidity

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]

/-- A preconnected finite-dimensional complex Lie group is generated as a subgroup by the image of
its complex exponential map `complexLieExp`. -/
theorem closure_range_complexLieExp_eq_top [PreconnectedSpace G] :
    Subgroup.closure (Set.range (complexLieExp (E := E) (G := G))) = ⊤ := by
  let _ : LieGroup 𝓘(ℝ, E) ∞ G := lieGroup_real_infty
  let _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let _ := t2Space_of_complexLieGroup (E := E) (n := ω) (G := G)
  let _ : BoundarylessManifold 𝓘(ℝ, E) G := ContMDiffMul.boundarylessManifold
  have hrange : Set.range (complexLieExp (E := E) (G := G)) =
      Set.range (lieExp (I := 𝓘(ℝ, E)) (G := G)) := by
    ext g; simp only [Set.mem_range, complexLieExp_def]
    exact ⟨fun ⟨X, hX⟩ ↦ ⟨_, hX⟩, fun ⟨D, hD⟩ ↦
      ⟨(realificationDerivationEquiv (E := E) (G := G)).symm D, by simpa using hD⟩⟩
  rw [hrange]
  exact TauCeti.closure_range_lieExp_eq_top (I := 𝓘(ℝ, E)) (G := G)

/-- Every global holomorphic function `f : G → ℂ` on a compact preconnected finite-dimensional
complex Lie group is constant. -/
theorem eq_const_of_mdifferentiable_compact_preconnected [CompactSpace G] [PreconnectedSpace G]
    {f : G → ℂ} (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f) (g : G) : f g = f 1 := by
  have hbdd : Bornology.IsBounded (f '' Set.univ) := (isCompact_univ.image hf.continuous).isBounded
  have hexp_inv (a : G) (X : GroupLieAlgebra 𝓘(ℂ, E) G) : f (a * complexLieExp X) = f a := by
    let v : E := tangentSpaceCastModel 𝓘(ℂ, E) (1 : G) X
    have hlin : Differentiable ℂ (fun z : ℂ ↦ z • v) :=
      (ContinuousLinearMap.id ℂ ℂ).differentiable.smul_const v
    have hexp : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) (fun w : E ↦ complexLieExp (E := E) (G := G)
        ((tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)).symm w)) :=
      mdifferentiable_complexLieExp (E := E) (G := G)
    let φ : ℂ → ℂ := fun z ↦ f (a * complexLieExp
      ((tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)).symm (z • v)))
    have hmul : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) (fun x : G ↦ a * x) :=
      (contMDiff_mul_left (I := 𝓘(ℂ, E)) (n := ω) (a := a)).mdifferentiable (by simp)
    have hφ : Differentiable ℂ φ := mdifferentiable_iff_differentiable.mp
      (hf.comp (hmul.comp (hexp.comp hlin.mdifferentiable)))
    have h10 := hφ.apply_eq_apply_of_bounded
      (hbdd.subset (by rintro _ ⟨z, rfl⟩; exact ⟨_, Set.mem_univ _, rfl⟩)) 1 0
    have hv1 : (tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)).symm ((1 : ℂ) • v) = X := by simp [v]
    have hv0 : (tangentSpaceCastModel 𝓘(ℂ, E) (1 : G)).symm ((0 : ℂ) • v) = 0 := by simp [v]
    simpa only [φ, hv1, hv0, complexLieExp_zero, mul_one] using h10
  let H : Subgroup G :=
    { carrier := {x : G | ∀ a : G, f (a * x) = f a}
      one_mem' := fun a ↦ by simp
      mul_mem' := fun {x y} hx hy a ↦ by rw [← mul_assoc, hy (a * x), hx a]
      inv_mem' := fun {x} hx a ↦ by simpa [mul_assoc] using (hx (a * x⁻¹)).symm }
  have hle : Subgroup.closure (Set.range (complexLieExp (E := E) (G := G))) ≤ H := by
    rw [Subgroup.closure_le]; rintro _ ⟨X, rfl⟩ a; exact hexp_inv a X
  rw [closure_range_complexLieExp_eq_top] at hle
  simpa using hle (Subgroup.mem_top g) 1

end CompactRigidity

/-! ### 2. Complex linearizer and complex-linear Lie groups -/

private lemma mdifferentiable_units_val_iff {E₀ H₀ M R : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℂ E₀] [TopologicalSpace H₀]
    {J : ModelWithCorners ℂ E₀ H₀} [TopologicalSpace M] [ChartedSpace H₀ M]
    [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] {f : M → Rˣ} :
    MDifferentiable J 𝓘(ℂ, R) f ↔ MDifferentiable J 𝓘(ℂ, R) (fun x ↦ (f x : R)) := by
  refine ⟨fun hf ↦ ((Units.contMDiff_val (𝕜 := ℂ) (R := R) (n := ω)).mdifferentiable
    (by simp)).comp hf, fun hf x ↦ ?_⟩
  have hfx := hf x
  rw [mdifferentiableAt_iff] at hfx ⊢
  refine ⟨Units.isOpenEmbedding_val.isInducing.continuousAt_iff.mpr hfx.1, ?_⟩
  have heq : writtenInExtChartAt J 𝓘(ℂ, R) x f =
      writtenInExtChartAt J 𝓘(ℂ, R) x (fun z ↦ (f z : R)) := by
    ext1 y; simp [writtenInExtChartAt, extChartAt]
  exact heq ▸ hfx.2

private def conjCLMUnits {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (e : V ≃L[ℂ] W) :
    (V →L[ℂ] V)ˣ →* (W →L[ℂ] W)ˣ where
  toFun u :=
    { val := (e : V →L[ℂ] W) ∘L (u : V →L[ℂ] V) ∘L (e.symm : W →L[ℂ] V)
      inv := (e : V →L[ℂ] W) ∘L (↑u⁻¹ : V →L[ℂ] V) ∘L (e.symm : W →L[ℂ] V)
      val_inv := ContinuousLinearMap.ext fun w ↦ by
        simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply, one_apply_eq_self]
        have h := DFunLike.congr_fun u.val_inv (e.symm w)
        simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          one_apply_eq_self] at h
        change e (((u : V →L[ℂ] V) ((u.inv) (e.symm w)))) = w
        rw [h, e.apply_symm_apply]
      inv_val := ContinuousLinearMap.ext fun w ↦ by
        simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply, one_apply_eq_self]
        have h := DFunLike.congr_fun u.inv_val (e.symm w)
        simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          one_apply_eq_self] at h
        change e (((u.inv) ((u : V →L[ℂ] V) (e.symm w)))) = w
        rw [h, e.apply_symm_apply] }
  map_one' := Units.ext <| ContinuousLinearMap.ext fun w ↦ by simp
  map_mul' _ _ := Units.ext <| ContinuousLinearMap.ext fun w ↦ by simp

private lemma conjCLMUnits_injective {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (e : V ≃L[ℂ] W) :
    Function.Injective (conjCLMUnits e) := by
  intro u₁ u₂ h
  have h' := congrArg (conjCLMUnits e.symm) h
  have hleft (u : (V →L[ℂ] V)ˣ) : conjCLMUnits e.symm (conjCLMUnits e u) = u :=
    Units.ext <| ContinuousLinearMap.ext fun v ↦ by simp [conjCLMUnits]
  rwa [hleft, hleft] at h'

private lemma mdifferentiable_conjCLMUnits {E₀ H₀ M V W : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℂ E₀] [TopologicalSpace H₀]
    {J : ModelWithCorners ℂ E₀ H₀} [TopologicalSpace M] [ChartedSpace H₀ M]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (e : V ≃L[ℂ] W) {f : M → (V →L[ℂ] V)ˣ}
    (hf : MDifferentiable J 𝓘(ℂ, V →L[ℂ] V) (fun x ↦ (f x : V →L[ℂ] V))) :
    MDifferentiable J 𝓘(ℂ, W →L[ℂ] W) (fun x ↦ (conjCLMUnits e (f x) : W →L[ℂ] W)) := by
  let L : (V →L[ℂ] V) →ₗ[ℂ] (W →L[ℂ] W) :=
    { toFun := fun T ↦ (e : V →L[ℂ] W) ∘L T ∘L (e.symm : W →L[ℂ] V)
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp }
  exact L.toContinuousLinearMap.differentiable.mdifferentiable.comp hf

section ComplexLinearizer

/-- The *complex linearizer* of a complex charted group `G` modeled on `E`, defined as the
intersection of the kernels of all finite-dimensional holomorphic representations
`G →* GL_n(ℂ)`. -/
def complexLinearizer (E G : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] : Subgroup G :=
  ⨅ (n : ℕ) (ρ : G →* ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ))ˣ)
    (_ : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))
      (fun g ↦ (ρ g : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)))),
    ρ.ker

section BasicAPI

variable {E G E' G' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace G] [ChartedSpace E G] [Group G]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [TopologicalSpace G'] [ChartedSpace E' G'] [Group G']

/-- Definitional unfolding of `LieGroup.complexLinearizer`. -/
theorem complexLinearizer_def :
    complexLinearizer E G =
      ⨅ (n : ℕ) (ρ : G →* ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ))ˣ)
        (_ : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))
          (fun g ↦ (ρ g : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)))),
        ρ.ker := by rfl

@[simp]
theorem mem_complexLinearizer_iff {g : G} :
    g ∈ complexLinearizer E G ↔
      ∀ (n : ℕ) (ρ : G →* ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ))ˣ),
        MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))
          (fun x ↦ (ρ x : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))) → ρ g = 1 := by
  simp [complexLinearizer]

/-- The complex linearizer `complexLinearizer E G` is a normal subgroup of `G`. -/
instance instNormalComplexLinearizer : (complexLinearizer E G).Normal where
  conj_mem x hx g := mem_complexLinearizer_iff.mpr fun n ρ hρ ↦ by
    simp [mem_complexLinearizer_iff.mp hx n ρ hρ]

/-- Every holomorphic group homomorphism maps the complex linearizer of the source into the complex
linearizer of the target. -/
theorem map_complexLinearizer_le (f : G →* G') (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') f) :
    (complexLinearizer E G).map f ≤ complexLinearizer E' G' := by
  rintro _ ⟨g, hg, rfl⟩
  exact mem_complexLinearizer_iff.mpr fun n ρ hρ ↦
    mem_complexLinearizer_iff.mp hg n (ρ.comp f) (hρ.comp hf)

/-- A biholomorphic equivalence of complex Lie groups maps the complex linearizer onto the complex
linearizer. -/
theorem ComplexLieEquiv.map_complexLinearizer (e : ComplexLieEquiv E G E' G') :
    (complexLinearizer E G).map e.toMulEquiv.toMonoidHom = complexLinearizer E' G' := by
  refine le_antisymm (map_complexLinearizer_le e.toMulEquiv.toMonoidHom e.mdifferentiable) ?_
  intro y hy
  exact ⟨e.symm y, map_complexLinearizer_le e.symm.toMulEquiv.toMonoidHom e.mdifferentiable_symm
    (Subgroup.mem_map_of_mem _ hy), e.apply_symm_apply y⟩

end BasicAPI

/-- An element of `complexLinearizer E G` acts trivially in every holomorphic representation on a
finite-dimensional complex normed space `V`. -/
theorem apply_eq_one_of_mem_complexLinearizer {E : Type u} {G : Type v} {V : Type w}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {g : G} (hg : g ∈ complexLinearizer E G) (ρ : G →* (V →L[ℂ] V)ˣ)
    (hρ : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, V →L[ℂ] V) (fun x ↦ (ρ x : V →L[ℂ] V))) :
    ρ g = 1 := by
  let e : V ≃L[ℂ] (Fin (Module.finrank ℂ V) → ℂ) :=
    (Module.finBasis ℂ V).equivFun.toContinuousLinearEquiv
  exact conjCLMUnits_injective e <| by
    simpa using mem_complexLinearizer_iff.mp hg (Module.finrank ℂ V) ((conjCLMUnits e).comp ρ)
      (mdifferentiable_conjCLMUnits e hρ)

/-- Universe-polymorphic characterization of `complexLinearizer E G`: `g ∈ complexLinearizer E G`
if and only if `ρ g = 1` for every finite-dimensional complex normed space `V : Type w'` and every
holomorphic representation `ρ : G →* (V →L[ℂ] V)ˣ`. -/
theorem mem_complexLinearizer_iff_forall_normedSpace.{u', v', w'} {E : Type u'} {G : Type v'}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace G] [ChartedSpace E G] [Group G]
    {g : G} :
    g ∈ complexLinearizer E G ↔
      ∀ (V : Type w') [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
        (ρ : G →* (V →L[ℂ] V)ˣ),
        MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, V →L[ℂ] V) (fun x ↦ (ρ x : V →L[ℂ] V)) → ρ g = 1 := by
  refine ⟨fun hg V _ _ _ ρ hρ ↦ apply_eq_one_of_mem_complexLinearizer hg ρ hρ, fun h ↦ ?_⟩
  rw [mem_complexLinearizer_iff]
  intro n ρ hρ
  let V : Type w' := ULift.{w'} (Fin n) → ℂ
  let elin : (Fin n → ℂ) ≃ₗ[ℂ] V :=
    { toFun := fun f i ↦ f i.down
      invFun := fun f j ↦ f (ULift.up j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e : (Fin n → ℂ) ≃L[ℂ] V := elin.toContinuousLinearEquiv
  exact conjCLMUnits_injective e <| by
    simpa using h V ((conjCLMUnits e).comp ρ) (mdifferentiable_conjCLMUnits e hρ)

section LieProperties

variable {E G E' G' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
  [TopologicalSpace G'] [ChartedSpace E' G'] [Group G'] [LieGroup 𝓘(ℂ, E') ω G']

/-- The complex linearizer of a finite-dimensional complex Lie group is a closed complex Lie
subgroup. -/
theorem isComplexLieSubgroup_complexLinearizer :
    IsComplexLieSubgroup E (complexLinearizer E G) := by
  let S : Set (Subgroup G) :=
    {K | ∃ (n : ℕ) (ρ : G →* ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ))ˣ),
      MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))
        (fun x ↦ (ρ x : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))) ∧ K = ρ.ker}
  have hS_eq : complexLinearizer E G = sInf S := by
    ext g; simp only [mem_complexLinearizer_iff, Subgroup.mem_sInf, S]
    exact ⟨fun hg K ⟨n, ρ, hρ, hK⟩ ↦ hK ▸ MonoidHom.mem_ker.mpr (hg n ρ hρ),
      fun hg n ρ hρ ↦ MonoidHom.mem_ker.mp (hg ρ.ker ⟨n, ρ, hρ, rfl⟩)⟩
  rw [hS_eq]
  exact isComplexLieSubgroup_sInf fun K ⟨_, ρ, hρ, hK⟩ ↦
    hK.symm ▸ isComplexLieSubgroup_ker ρ (mdifferentiable_units_val_iff.mpr hρ)

/-- A biholomorphic equivalence `e : ComplexLieEquiv E G E' G'` restricts to a biholomorphic
equivalence between `complexLinearizer E G` and `complexLinearizer E' G'`. -/
def ComplexLieEquiv.complexLinearizerCongr (e : ComplexLieEquiv E G E' G') :
    let hL := isComplexLieSubgroup_complexLinearizer (E := E) (G := G)
    let hL' := isComplexLieSubgroup_complexLinearizer (E := E') (G := G')
    let _ := hL.chartedSpace; let _ := hL'.chartedSpace
    ComplexLieEquiv hL.modelSubmodule (complexLinearizer E G)
      hL'.modelSubmodule (complexLinearizer E' G') :=
  let hL := isComplexLieSubgroup_complexLinearizer (E := E) (G := G)
  let hL' := isComplexLieSubgroup_complexLinearizer (E := E') (G := G')
  let _ := hL.chartedSpace; let _ := hL'.chartedSpace
  { toFun := fun x ↦ ⟨e x.val, e.map_complexLinearizer ▸ Subgroup.mem_map_of_mem _ x.property⟩
    invFun := fun y ↦ ⟨e.symm y.val, e.symm.map_complexLinearizer ▸ Subgroup.mem_map_of_mem _
        y.property⟩
    left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
    right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val)
    map_mul' := fun x₁ x₂ ↦ Subtype.ext (map_mul e x₁.val x₂.val)
    mdifferentiable_toFun := hL'.mdifferentiable_into_iff.mpr
      (e.mdifferentiable.comp hL.mdifferentiable_subtypeVal)
    mdifferentiable_invFun := hL.mdifferentiable_into_iff.mpr
      (e.mdifferentiable_symm.comp hL'.mdifferentiable_subtypeVal) }

/-- On a preconnected finite-dimensional complex Lie group `G`, `complexLinearizer E G` is
contained in `Subgroup.center G`. -/
theorem complexLinearizer_le_center [PreconnectedSpace G] :
    complexLinearizer E G ≤ Subgroup.center G := by
  rw [center_eq_ker_adjointRepComplex (E := E) (G := G)]
  intro g hg
  rw [MonoidHom.mem_ker]
  let _ : CompleteSpace (E →L[ℂ] E) := FiniteDimensional.completeSpace ℂ _
  exact apply_eq_one_of_mem_complexLinearizer hg (adjointRepComplex (E := E) (G := G))
    (mdifferentiable_units_val_iff.mp (mdifferentiable_adjointRepComplex (E := E) (G := G)))

/-- Holomorphic group homomorphism descent: if `H` is a normal closed complex Lie subgroup of `G`,
`f : G →* M` is holomorphic, and `H ≤ f.ker`, then `QuotientGroup.lift H f hh` is holomorphic on
`G ⧸ H`. -/
theorem mdifferentiable_quotientGroup_lift {F M : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace M] [ChartedSpace F M] [Monoid M]
    {H : Subgroup G} [H.Normal] (hH : IsComplexLieSubgroup E H)
    (f : G →* M) (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, F) f) (hh : H ≤ f.ker) :
    let _ := hH.quotientChartedSpace
    MDifferentiable 𝓘(ℂ, E ⧸ hH.modelSubmodule) 𝓘(ℂ, F) (QuotientGroup.lift H f hh) :=
  let _ := hH.quotientChartedSpace
  hH.mdifferentiable_quotient_iff.mpr hf

/-- The quotient `G ⧸ complexLinearizer E G` has trivial complex linearizer. -/
theorem complexLinearizer_quotient_self_eq_bot :
    let hL := isComplexLieSubgroup_complexLinearizer (E := E) (G := G)
    let _ := hL.quotientChartedSpace
    complexLinearizer (E ⧸ hL.modelSubmodule) (G ⧸ complexLinearizer E G) = ⊥ := by
  let hL := isComplexLieSubgroup_complexLinearizer (E := E) (G := G)
  let _ := hL.quotientChartedSpace
  dsimp only; rw [eq_bot_iff]
  intro q hq
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (complexLinearizer E G) q
  rw [Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
    mem_complexLinearizer_iff]
  intro n ρ hρ
  have hker : complexLinearizer E G ≤ ρ.ker := fun x hx ↦
    MonoidHom.mem_ker.mpr (mem_complexLinearizer_iff.mp hx n ρ hρ)
  let ρq := QuotientGroup.lift (complexLinearizer E G) ρ hker
  have hρq := hL.mdifferentiable_quotient_iff
    (f := fun y ↦ (ρq y : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))) |>.mpr hρ
  simpa [ρq] using mem_complexLinearizer_iff.mp hq n ρq hρq

end LieProperties
end ComplexLinearizer

section ComplexLinearLieGroup

/-- A complex charted group `G` modeled on `E` is *complex-linear* (`IsComplexLinearLieGroup E G`)
if it admits an injective holomorphic group homomorphism into `GL_n(ℂ)` for some `n : ℕ`. -/
def IsComplexLinearLieGroup (E G : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] : Prop :=
  ∃ (n : ℕ) (ρ : G →* ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ))ˣ),
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))
      (fun g ↦ (ρ g : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))) ∧
    Function.Injective ρ

section GeneralAPI

variable {E G E' G' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace G] [ChartedSpace E G] [Group G]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [TopologicalSpace G'] [ChartedSpace E' G'] [Group G']

/-- Definitional unfolding of `LieGroup.IsComplexLinearLieGroup`. -/
theorem isComplexLinearLieGroup_def :
    IsComplexLinearLieGroup E G =
      (∃ (n : ℕ) (ρ : G →* ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ))ˣ),
        MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))
          (fun g ↦ (ρ g : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))) ∧
        Function.Injective ρ) := by rfl

@[simp]
theorem isComplexLinearLieGroup_iff :
    IsComplexLinearLieGroup E G ↔
      ∃ (n : ℕ) (ρ : G →* ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ))ˣ),
        MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))
          (fun g ↦ (ρ g : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))) ∧
        Function.Injective ρ := by rfl

/-- Every complex-linear Lie group has trivial complex linearizer. -/
theorem complexLinearizer_eq_bot_of_isComplexLinearLieGroup (hG : IsComplexLinearLieGroup E G) :
    complexLinearizer E G = ⊥ := by
  obtain ⟨n, ρ, hρ, hinj⟩ := hG
  rw [eq_bot_iff]
  exact fun g hg ↦ hinj ((mem_complexLinearizer_iff.mp hg n ρ hρ).trans (map_one ρ).symm)

/-- `IsComplexLinearLieGroup` pulls back along any injective holomorphic group homomorphism. -/
theorem IsComplexLinearLieGroup.of_injective_holomorphic (f : G →* G')
    (hf : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') f) (hinj : Function.Injective f)
    (hG' : IsComplexLinearLieGroup E' G') : IsComplexLinearLieGroup E G := by
  obtain ⟨n, ρ, hρ, hρ_inj⟩ := hG'
  exact ⟨n, ρ.comp f, hρ.comp hf, hρ_inj.comp hinj⟩

/-- `IsComplexLinearLieGroup` is invariant under `ComplexLieEquiv`. -/
theorem ComplexLieEquiv.isComplexLinearLieGroup_iff (e : ComplexLieEquiv E G E' G') :
    IsComplexLinearLieGroup E G ↔ IsComplexLinearLieGroup E' G' :=
  ⟨IsComplexLinearLieGroup.of_injective_holomorphic e.symm.toMulEquiv.toMonoidHom
      e.mdifferentiable_symm e.symm.injective,
   IsComplexLinearLieGroup.of_injective_holomorphic e.toMulEquiv.toMonoidHom
      e.mdifferentiable e.injective⟩

end GeneralAPI

/-- An injective holomorphic representation on any finite-dimensional complex normed space `V`
certifies `IsComplexLinearLieGroup E G`. -/
theorem IsComplexLinearLieGroup.of_normedSpace {E : Type u} {G : Type v} {V : Type w}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : G →* (V →L[ℂ] V)ˣ)
    (hρ : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, V →L[ℂ] V) (fun g ↦ (ρ g : V →L[ℂ] V)))
    (hinj : Function.Injective ρ) : IsComplexLinearLieGroup E G := by
  let e : V ≃L[ℂ] (Fin (Module.finrank ℂ V) → ℂ) :=
    (Module.finBasis ℂ V).equivFun.toContinuousLinearEquiv
  exact ⟨Module.finrank ℂ V, (conjCLMUnits e).comp ρ,
    mdifferentiable_conjCLMUnits e hρ, (conjCLMUnits_injective e).comp hinj⟩

/-- Every closed complex Lie subgroup of a complex-linear Lie group is complex-linear. -/
theorem IsComplexLieSubgroup.isComplexLinearLieGroup {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    {H : Subgroup G} (hH : IsComplexLieSubgroup E H) (hG : IsComplexLinearLieGroup E G) :
    let _ := hH.chartedSpace; IsComplexLinearLieGroup hH.modelSubmodule H :=
  let _ := hH.chartedSpace
  IsComplexLinearLieGroup.of_injective_holomorphic H.subtype hH.mdifferentiable_subtypeVal
    Subtype.val_injective hG

/-- The multiplicative group `ℂˣ` is a complex-linear Lie group. -/
theorem isComplexLinearLieGroup_units_complex : IsComplexLinearLieGroup ℂ ℂˣ := by
  let smulL : ℂ →L[ℂ] (ℂ →L[ℂ] ℂ) := ContinuousLinearMap.lsmul ℂ ℂ
  let ρ : ℂˣ →* (ℂ →L[ℂ] ℂ)ˣ :=
    { toFun := fun u ↦
        { val := smulL (u : ℂ)
          inv := smulL (↑u⁻¹ : ℂ)
          val_inv := ContinuousLinearMap.ext fun z ↦ by simp [smulL]
          inv_val := ContinuousLinearMap.ext fun z ↦ by simp [smulL] }
      map_one' := Units.ext <| ContinuousLinearMap.ext fun z ↦ by simp [smulL]
      map_mul' := fun _ _ ↦ Units.ext <| ContinuousLinearMap.ext fun z ↦ by
        simp [smulL, mul_assoc] }
  have hval : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (Units.val : ℂˣ → ℂ) :=
    (Units.contMDiff_val (𝕜 := ℂ) (R := ℂ) (n := ω)).mdifferentiable (by simp)
  refine IsComplexLinearLieGroup.of_normedSpace ρ
    (smulL.differentiable.mdifferentiable.comp hval) fun u v huv ↦ Units.ext ?_
  simpa [ρ, smulL] using DFunLike.congr_fun (congrArg Units.val huv) (1 : ℂ)

/-- Every complex algebraic torus `(ℂˣ)^k` (`Fin k → ℂˣ` equipped with `piFinChartedSpace`) is a
complex-linear Lie group. -/
theorem isComplexLinearLieGroup_pi_units_complex (k : ℕ) :
    IsComplexLinearLieGroup (Fin k → ℂ) (Fin k → ℂˣ) := by
  let diagL : (Fin k → ℂ) →ₗ[ℂ] ((Fin k → ℂ) →L[ℂ] (Fin k → ℂ)) :=
    { toFun := fun w ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v i ↦ w i * v i
          map_add' := fun _ _ ↦ funext fun _ ↦ mul_add _ _ _
          map_smul' := fun _ _ ↦ funext fun _ ↦ mul_left_comm _ _ _ }
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ funext fun _ ↦ add_mul _ _ _
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ funext fun _ ↦ mul_assoc _ _ _ }
  let ρ : (Fin k → ℂˣ) →* ((Fin k → ℂ) →L[ℂ] (Fin k → ℂ))ˣ :=
    { toFun := fun u ↦
        { val := diagL (fun i ↦ (u i : ℂ))
          inv := diagL (fun i ↦ (↑(u i)⁻¹ : ℂ))
          val_inv := ContinuousLinearMap.ext fun v ↦ funext fun i ↦ by simp [diagL]
          inv_val := ContinuousLinearMap.ext fun v ↦ funext fun i ↦ by simp [diagL] }
      map_one' := Units.ext <| ContinuousLinearMap.ext fun v ↦ funext fun i ↦ by simp [diagL]
      map_mul' := fun _ _ ↦ Units.ext <| ContinuousLinearMap.ext fun v ↦ funext fun i ↦ by
        simp [diagL, mul_assoc] }
  have hval : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (Units.val : ℂˣ → ℂ) :=
    (Units.contMDiff_val (𝕜 := ℂ) (R := ℂ) (n := ω)).mdifferentiable (by simp)
  have hvec : MDifferentiable 𝓘(ℂ, Fin k → ℂ) 𝓘(ℂ, Fin k → ℂ)
      (fun u : Fin k → ℂˣ ↦ fun i ↦ (u i : ℂ)) :=
    mdifferentiable_pi_space_iff.mpr fun i ↦ hval.comp (mdifferentiable_apply_piFin i)
  refine ⟨k, ρ, diagL.toContinuousLinearMap.differentiable.mdifferentiable.comp hvec,
    fun u₁ u₂ h ↦ funext fun i ↦ Units.ext ?_⟩
  classical
  simpa [ρ, diagL] using congrFun (DFunLike.congr_fun (congrArg Units.val h) (Pi.single i 1)) i

/-- The additive group `ℂ` viewed multiplicatively as `Multiplicative ℂ` is a complex-linear Lie
group, realized via upper-triangular `2 × 2` unipotent operators on `ℂ × ℂ`. -/
theorem isComplexLinearLieGroup_multiplicative_complex :
    IsComplexLinearLieGroup ℂ (Multiplicative ℂ) := by
  let N : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
    (ContinuousLinearMap.inl ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ ℂ)
  let unip : ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) := fun w ↦ ContinuousLinearMap.id ℂ (ℂ × ℂ) + w • N
  have hmul (w₁ w₂ : ℂ) : (unip w₁).comp (unip w₂) = unip (w₁ + w₂) :=
    ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext (by simp [unip, N]; ring) (by simp [unip, N])
  have hu0 : unip 0 = 1 := ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp [unip]
  let ρ : Multiplicative ℂ →* ((ℂ × ℂ) →L[ℂ] (ℂ × ℂ))ˣ :=
    { toFun := fun z ↦
        { val := unip (Multiplicative.toAdd z)
          inv := unip (-Multiplicative.toAdd z)
          val_inv := by rw [ContinuousLinearMap.mul_def, hmul, add_neg_cancel, hu0]
          inv_val := by rw [ContinuousLinearMap.mul_def, hmul, neg_add_cancel, hu0] }
      map_one' := Units.ext hu0
      map_mul' := fun z₁ z₂ ↦ Units.ext (hmul (Multiplicative.toAdd z₁)
        (Multiplicative.toAdd z₂)).symm }
  have hdiff : Differentiable ℂ unip :=
    (differentiable_const _).add ((ContinuousLinearMap.id ℂ ℂ).differentiable.smul_const N)
  refine IsComplexLinearLieGroup.of_normedSpace ρ (hdiff.mdifferentiable.comp mdifferentiable_toAdd)
    fun z₁ z₂ h ↦ Multiplicative.toAdd.injective ?_
  simpa [ρ, unip, N] using
    congrArg Prod.fst (DFunLike.congr_fun (congrArg Units.val h) ((0 : ℂ), (1 : ℂ)))

/-- The binary product of two complex-linear Lie groups is complex-linear. -/
theorem isComplexLinearLieGroup_prod {E G E' G' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [TopologicalSpace G'] [ChartedSpace E' G'] [Group G']
    (hG : IsComplexLinearLieGroup E G) (hG' : IsComplexLinearLieGroup E' G') :
    IsComplexLinearLieGroup (E × E') (G × G') := by
  obtain ⟨n, ρ, hρ, hinj⟩ := hG; obtain ⟨n', ρ', hρ', hinj'⟩ := hG'
  let V := (Fin n → ℂ) × (Fin n' → ℂ)
  let blockL : (((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) × ((Fin n' → ℂ) →L[ℂ] (Fin n' → ℂ))) →ₗ[ℂ]
      (V →L[ℂ] V) :=
    { toFun := fun p ↦ p.1.prodMap p.2
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp }
  let σ : G × G' →* (V →L[ℂ] V)ˣ :=
    { toFun := fun g ↦
        { val := ContinuousLinearMap.prodMap (ρ g.1 : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))
            (ρ' g.2 : (Fin n' → ℂ) →L[ℂ] (Fin n' → ℂ))
          inv := ContinuousLinearMap.prodMap (↑(ρ g.1)⁻¹ : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))
            (↑(ρ' g.2)⁻¹ : (Fin n' → ℂ) →L[ℂ] (Fin n' → ℂ))
          val_inv := ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext
            (DFunLike.congr_fun (ρ g.1).val_inv x)
            (DFunLike.congr_fun (ρ' g.2).val_inv y)
          inv_val := ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext
            (DFunLike.congr_fun (ρ g.1).inv_mul x)
            (DFunLike.congr_fun (ρ' g.2).inv_mul y) }
      map_one' := Units.ext <| ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext
        (DFunLike.congr_fun (congrArg Units.val (map_one ρ)) x)
        (DFunLike.congr_fun (congrArg Units.val (map_one ρ')) y)
      map_mul' := fun g₁ g₂ ↦ Units.ext <| ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext
        (DFunLike.congr_fun (congrArg Units.val (map_mul ρ g₁.1 g₂.1)) x)
        (DFunLike.congr_fun (congrArg Units.val (map_mul ρ' g₁.2 g₂.2)) y) }
  have hpair := (hρ.comp (mdifferentiable_fst_prodModel (E := E) (E' := E'))).prodMk_space
    (hρ'.comp (mdifferentiable_snd_prodModel (E := E) (E' := E')))
  refine IsComplexLinearLieGroup.of_normedSpace σ
    (blockL.toContinuousLinearMap.differentiable.mdifferentiable.comp hpair) ?_
  rintro ⟨g₁, g₁'⟩ ⟨g₂, g₂'⟩ h
  have hval := congrArg Units.val h
  exact Prod.ext
    (hinj (Units.ext <| ContinuousLinearMap.ext fun x ↦
      congrArg Prod.fst (DFunLike.congr_fun hval (x, 0))))
    (hinj' (Units.ext <| ContinuousLinearMap.ext fun y ↦
      congrArg Prod.snd (DFunLike.congr_fun hval (0, y))))

/-- Every compact preconnected finite-dimensional complex Lie group has `complexLinearizer = ⊤`. -/
theorem complexLinearizer_eq_top_of_compact_preconnected {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    [CompactSpace G] [PreconnectedSpace G] :
    complexLinearizer E G = ⊤ := by
  rw [eq_top_iff]; intro g _; rw [mem_complexLinearizer_iff]
  intro n ρ hρ
  refine Units.ext <| ContinuousLinearMap.ext fun v ↦ funext fun i ↦ ?_
  let evalL : ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.apply ℂ (Fin n → ℂ) v)
  simpa [evalL] using eq_const_of_mdifferentiable_compact_preconnected
    (evalL.differentiable.mdifferentiable.comp hρ) g

/-- No nontrivial compact preconnected finite-dimensional complex Lie group is complex-linear. -/
theorem not_isComplexLinearLieGroup_of_compact_preconnected_nontrivial {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    [CompactSpace G] [PreconnectedSpace G] [Nontrivial G] :
    ¬ IsComplexLinearLieGroup E G := fun hlin ↦
  bot_ne_top ((complexLinearizer_eq_bot_of_isComplexLinearLieGroup hlin).symm.trans
    (complexLinearizer_eq_top_of_compact_preconnected (E := E) (G := G)))

end ComplexLinearLieGroup

/-! ### 3. Disconnected sharpness counterexample: `InfiniteElemTwoGroup` -/

section InfiniteElemTwoCounterexample

/-- Countably infinite elementary abelian `2`-group `⨁_{n ∈ ℕ} ℤ/2ℤ` written multiplicatively,
equipped with the discrete `0`-dimensional complex Lie group structure over `Fin 0 → ℂ`. -/
abbrev InfiniteElemTwoGroup : Type := Multiplicative (ℕ →₀ ZMod 2)

/-- Discrete topology on `InfiniteElemTwoGroup`. -/
scoped instance instTopologicalSpaceInfiniteElemTwoGroup :
    TopologicalSpace InfiniteElemTwoGroup := ⊥

/-- `InfiniteElemTwoGroup` carries the discrete topology. -/
scoped instance instDiscreteTopologyInfiniteElemTwoGroup :
    DiscreteTopology InfiniteElemTwoGroup := ⟨rfl⟩

/-- Canonical `0`-dimensional complex `ChartedSpace (Fin 0 → ℂ)` on `InfiniteElemTwoGroup`. -/
scoped instance instChartedSpaceInfiniteElemTwoGroup :
    ChartedSpace (Fin 0 → ℂ) InfiniteElemTwoGroup :=
  let c : InfiniteElemTwoGroup → OpenPartialHomeomorph InfiniteElemTwoGroup (Fin 0 → ℂ) :=
    fun x ↦
      { toFun := fun _ ↦ 0
        invFun := fun _ ↦ x
        source := {x}
        target := Set.univ
        map_source' := fun _ _ ↦ Set.mem_univ 0
        map_target' := fun _ _ ↦ Set.mem_singleton x
        left_inv' := fun _ hy ↦ (Set.mem_singleton_iff.mp hy).symm
        right_inv' := fun v _ ↦ Subsingleton.elim 0 v
        open_source := isOpen_discrete {x}
        open_target := isOpen_univ
        continuousOn_toFun := continuous_const.continuousOn
        continuousOn_invFun := continuous_const.continuousOn }
  { atlas := Set.range c
    chartAt := c
    mem_chart_source := fun x ↦ Set.mem_singleton x
    chart_mem_atlas := fun x ↦ ⟨x, rfl⟩ }

private lemma contDiffWithinAt_of_subsingleton {E₀ F : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℂ E₀] [Subsingleton E₀]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (g : E₀ → F) (s : Set E₀) (a : E₀) : ContDiffWithinAt ℂ ω g s a := by
  have hg : g = fun _ ↦ g 0 := funext fun v ↦ congrArg g (Subsingleton.elim v 0)
  rw [hg]
  exact contDiff_const.contDiffWithinAt

/-- `InfiniteElemTwoGroup` is a `0`-dimensional complex analytic manifold. -/
scoped instance instIsManifoldInfiniteElemTwoGroup :
    IsManifold 𝓘(ℂ, Fin 0 → ℂ) ω InfiniteElemTwoGroup :=
  isManifold_of_contDiffOn 𝓘(ℂ, Fin 0 → ℂ) ω InfiniteElemTwoGroup fun _ _ _ _ v _ ↦
    contDiffWithinAt_of_subsingleton _ _ v

private lemma contMDiff_of_subsingleton_model {E₀ M F N : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℂ E₀] [Subsingleton E₀]
    [TopologicalSpace M] [DiscreteTopology M] [ChartedSpace E₀ M]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace N] [ChartedSpace F N]
    (f : M → N) : ContMDiff 𝓘(ℂ, E₀) 𝓘(ℂ, F) ω f := fun _ ↦
  contMDiffAt_iff.mpr ⟨continuous_of_discreteTopology.continuousAt,
    contDiffWithinAt_of_subsingleton _ _ _⟩

/-- `InfiniteElemTwoGroup` is a `0`-dimensional complex analytic Lie group. -/
scoped instance instLieGroupInfiniteElemTwoGroup :
    LieGroup 𝓘(ℂ, Fin 0 → ℂ) ω InfiniteElemTwoGroup where
  contMDiff_mul := fun _ ↦ contMDiffAt_iff.mpr
    ⟨continuous_of_discreteTopology.continuousAt, contDiffWithinAt_of_subsingleton _ _ _⟩
  contMDiff_inv := contMDiff_of_subsingleton_model _

private lemma finite_comm_involutions :
    ∀ (d : ℕ) {V : Type u} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
      Module.finrank ℂ V = d → ∀ (S : Subgroup (V →ₗ[ℂ] V)ˣ),
        (∀ g ∈ S, g ^ 2 = 1) → (∀ g ∈ S, ∀ h ∈ S, g * h = h * g) → _root_.Finite S := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro V _ _ _ hd S hsq hcomm
    classical
    by_cases hscal : ∀ g : S, ((g.val : (V →ₗ[ℂ] V)ˣ) : V →ₗ[ℂ] V) = 1 ∨
        ((g.val : (V →ₗ[ℂ] V)ˣ) : V →ₗ[ℂ] V) = -1
    · let tag : S → Bool := fun g ↦ decide (((g.val : (V →ₗ[ℂ] V)ˣ) : V →ₗ[ℂ] V) = 1)
      refine Finite.of_injective tag fun g₁ g₂ htag ↦ Subtype.ext (Units.ext ?_)
      have htag_iff : (((g₁.val : (V →ₗ[ℂ] V)ˣ) : V →ₗ[ℂ] V) = 1) ↔
          (((g₂.val : (V →ₗ[ℂ] V)ˣ) : V →ₗ[ℂ] V) = 1) := by
        simpa [tag] using htag
      by_cases h1 : ((g₁.val : (V →ₗ[ℂ] V)ˣ) : V →ₗ[ℂ] V) = 1
      · exact h1.trans (htag_iff.mp h1).symm
      · have h2 : ¬ ((g₂.val : (V →ₗ[ℂ] V)ˣ) : V →ₗ[ℂ] V) = 1 := mt htag_iff.mpr h1
        exact ((hscal g₁).resolve_left h1).trans ((hscal g₂).resolve_left h2).symm
    · push Not at hscal
      obtain ⟨g₀, hg₀_one, hg₀_neg⟩ := hscal
      let T : V →ₗ[ℂ] V := (g₀.val : V →ₗ[ℂ] V)
      have hTT (v : V) : T (T v) = v :=
        DFunLike.congr_fun (congrArg Units.val (by simpa [sq] using hsq g₀.val g₀.property)) v
      let Vp : Submodule ℂ V := LinearMap.ker (T - LinearMap.id)
      let Vn : Submodule ℂ V := LinearMap.ker (T + LinearMap.id)
      have hVp (v : V) : v ∈ Vp ↔ T v = v := by simp [Vp, LinearMap.mem_ker, sub_eq_zero]
      have hVn (v : V) : v ∈ Vn ↔ T v = -v := by
        simp [Vn, LinearMap.mem_ker, add_eq_zero_iff_eq_neg]
      have hd_p : Module.finrank ℂ Vp < d := by
        rw [← hd]
        refine Submodule.finrank_lt (fun ht ↦ hg₀_one <| LinearMap.ext fun v ↦
          (hVp v).mp ?_)
        rw [ht]; exact Submodule.mem_top
      have hd_n : Module.finrank ℂ Vn < d := by
        rw [← hd]
        refine Submodule.finrank_lt (fun ht ↦ hg₀_neg <| LinearMap.ext fun v ↦
          (hVn v).mp ?_)
        rw [ht]; exact Submodule.mem_top
      have hinv_p (g : S) (v : Vp) : ((g.val : (V →ₗ[ℂ] V)ˣ) : V →ₗ[ℂ] V) v.val ∈ Vp := by
        have hc := DFunLike.congr_fun (congrArg Units.val
            (hcomm g.val g.property g₀.val g₀.property)) v.val
        exact (hVp _).mpr ((hc.symm).trans (congrArg _ ((hVp v.val).mp v.property)))
      have hinv_n (g : S) (v : Vn) : ((g.val : (V →ₗ[ℂ] V)ˣ) : V →ₗ[ℂ] V) v.val ∈ Vn := by
        have hc := DFunLike.congr_fun (congrArg Units.val
            (hcomm g.val g.property g₀.val g₀.property)) v.val
        exact (hVn _).mpr ((hc.symm).trans
          ((congrArg _ ((hVn v.val).mp v.property)).trans (map_neg (g.val : V →ₗ[ℂ] V) v.val)))
      have hself {W : Submodule ℂ V}
          (hW : ∀ g : S, ∀ w : V, w ∈ W → ((g.val : (V →ₗ[ℂ] V)ˣ) : V →ₗ[ℂ] V) w ∈ W)
          (g : S) : (((g.val : (V →ₗ[ℂ] V)ˣ) : V →ₗ[ℂ] V).restrict (hW g)) *
            (((g.val : (V →ₗ[ℂ] V)ˣ) : V →ₗ[ℂ] V).restrict (hW g)) = 1 :=
        LinearMap.ext fun w ↦ Subtype.ext <|
          DFunLike.congr_fun (congrArg Units.val (by simpa [sq] using hsq g.val g.property)) w.val
      let mkHom {W : Submodule ℂ V}
          (hW : ∀ g : S, ∀ w : V, w ∈ W → ((g.val : (V →ₗ[ℂ] V)ˣ) : V →ₗ[ℂ] V) w ∈ W) :
          S →* (W →ₗ[ℂ] W)ˣ :=
        { toFun := fun g ↦ ⟨_, _, hself hW g, hself hW g⟩
          map_one' := Units.ext (LinearMap.ext fun _ ↦ Subtype.ext rfl)
          map_mul' := fun _ _ ↦ Units.ext (LinearMap.ext fun _ ↦ Subtype.ext rfl) }
      let resP := mkHom fun g v hv ↦ hinv_p g ⟨v, hv⟩
      let resN := mkHom fun g v hv ↦ hinv_n g ⟨v, hv⟩
      have hfinRange {W : Submodule ℂ V} (hdW : Module.finrank ℂ W < d)
          (φ : S →* (W →ₗ[ℂ] W)ˣ) : _root_.Finite φ.range := by
        refine ih _ hdW rfl φ.range ?_ ?_
        · rintro _ ⟨g, rfl⟩; rw [← map_pow, show g ^ 2 =
            1 from Subtype.ext (hsq g.val g.property), map_one]
        · rintro _ ⟨g₁, rfl⟩ _ ⟨g₂, rfl⟩
          rw [← map_mul, ← map_mul]; exact congrArg φ (Subtype.ext
              (hcomm g₁.val g₁.property g₂.val g₂.property))
      have _ := hfinRange hd_p resP; have _ := hfinRange hd_n resN
      let pair : S → resP.range × resN.range := fun g ↦ (resP.rangeRestrict g, resN.rangeRestrict g)
      refine Finite.of_injective pair fun g₁ g₂ hpair ↦ Subtype.ext (Units.ext (LinearMap.ext ?_))
      intro v
      let vp : Vp := ⟨(2⁻¹ : ℂ) • (v + T v), (hVp _).mpr (by rw [map_smul, map_add, hTT, add_comm])⟩
      let vn : Vn := ⟨(2⁻¹ : ℂ) • (v - T v),
        (hVn _).mpr (by rw [map_smul, map_sub, hTT, ← smul_neg, neg_sub])⟩
      have hv : vp.val + vn.val = v := by
        dsimp only [vp, vn]; rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ v, smul_smul]
        norm_num
      have hp := congrArg Subtype.val (DFunLike.congr_fun
        (congrArg (Units.val ∘ Subtype.val) (congrArg Prod.fst hpair)) vp)
      have hn := congrArg Subtype.val (DFunLike.congr_fun
        (congrArg (Units.val ∘ Subtype.val) (congrArg Prod.snd hpair)) vn)
      change ((g₁.val : (V →ₗ[ℂ] V)ˣ) : V →ₗ[ℂ] V) vp.val =
        ((g₂.val : (V →ₗ[ℂ] V)ˣ) : V →ₗ[ℂ] V) vp.val at hp
      change ((g₁.val : (V →ₗ[ℂ] V)ˣ) : V →ₗ[ℂ] V) vn.val =
        ((g₂.val : (V →ₗ[ℂ] V)ˣ) : V →ₗ[ℂ] V) vn.val at hn
      rw [← hv, map_add, map_add, hp, hn]

/-- `InfiniteElemTwoGroup` has trivial complex linearizer, because finite-dimensional coordinate
sign characters separate all nontrivial elements. -/
theorem complexLinearizer_infiniteElemTwoGroup :
    complexLinearizer (Fin 0 → ℂ) InfiniteElemTwoGroup = ⊥ := by
  rw [eq_bot_iff]; intro x hx; rw [Subgroup.mem_bot]
  by_contra hx1
  have hx0 : Multiplicative.toAdd x ≠ 0 := fun h0 ↦ hx1 (Multiplicative.toAdd.injective h0)
  obtain ⟨i, hi⟩ : ∃ i : ℕ, Multiplicative.toAdd x i ≠ 0 := by
    by_contra hall; push Not at hall; exact hx0 (Finsupp.ext hall)
  have hxi : Multiplicative.toAdd x i = 1 := by
    generalize Multiplicative.toAdd x i = c at hi; fin_cases c
    · exact absurd rfl hi
    · rfl
  let signVal : ZMod 2 → ℂ := fun c ↦ if c = 0 then 1 else -1
  have hsign0 : signVal 0 = 1 := rfl
  have hsign1 : signVal 1 = -1 := by
    change (if (1 : ZMod 2) = 0 then (1 : ℂ) else -1) = -1
    rw [ite_eq_right_iff]; intro h; exact absurd h (by decide)
  have hzmod2 (c : ZMod 2) : c = 0 ∨ c = 1 := by
    have hlt : c.val < 2 := ZMod.val_lt c
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0 | h1
    · exact Or.inl <| by
        simpa [ZMod.val_zero] using congrArg ((↑) : ℕ → ZMod 2) (Nat.lt_one_iff.mp h0)
    · exact Or.inr (by simpa using congrArg ((↑) : ℕ → ZMod 2) h1)
  have hsign_mul (a b : ZMod 2) : signVal (a + b) = signVal a * signVal b := by
    rcases hzmod2 a with rfl | rfl <;> rcases hzmod2 b with rfl | rfl
    · rw [add_zero, hsign0]; ring
    · rw [zero_add, hsign0, hsign1]; ring
    · rw [add_zero, hsign0, hsign1]; ring
    · rw [show (1 : ZMod 2) + 1 = 0 from rfl, hsign0, hsign1]; ring
  have hsign_sq (a : ZMod 2) : signVal a * signVal a = 1 := by
    rcases hzmod2 a with rfl | rfl
    · rw [hsign0]; ring
    · rw [hsign1]; ring
  let ρ : InfiniteElemTwoGroup →* ((Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ))ˣ :=
    { toFun := fun y ↦
        { val := signVal (Multiplicative.toAdd y i) • ContinuousLinearMap.id ℂ (Fin 1 → ℂ)
          inv := signVal (Multiplicative.toAdd y i) • ContinuousLinearMap.id ℂ (Fin 1 → ℂ)
          val_inv := ContinuousLinearMap.ext fun v ↦ funext fun j ↦ by
            simp [← mul_assoc, hsign_sq]
          inv_val := ContinuousLinearMap.ext fun v ↦ funext fun j ↦ by
            simp [← mul_assoc, hsign_sq] }
      map_one' := Units.ext <| ContinuousLinearMap.ext fun _ ↦ funext fun _ ↦ by simp [signVal]
      map_mul' := fun y₁ y₂ ↦ Units.ext <| ContinuousLinearMap.ext fun v ↦ funext fun j ↦ by
        change signVal (Multiplicative.toAdd y₁ i + Multiplicative.toAdd y₂ i) * v j =
          signVal (Multiplicative.toAdd y₁ i) * (signVal (Multiplicative.toAdd y₂ i) * v j)
        rw [hsign_mul, mul_assoc] }
  have hρ : MDifferentiable 𝓘(ℂ, Fin 0 → ℂ) 𝓘(ℂ, (Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ))
      (fun y ↦ (ρ y : (Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ))) :=
    (contMDiff_of_subsingleton_model _).mdifferentiable (by simp)
  have heval := congrFun (DFunLike.congr_fun
    (congrArg Units.val (mem_complexLinearizer_iff.mp hx 1 ρ hρ)) (fun _ ↦ 1)) 0
  have hneg1 : (-1 : ℂ) = 1 := by simpa [ρ, hxi, signVal] using heval
  norm_num at hneg1

/-- `InfiniteElemTwoGroup` is not complex-linear: every commutative exponent-two subgroup of
`GL_n(ℂ)` is finite, whereas `InfiniteElemTwoGroup` is infinite. -/
theorem not_isComplexLinearLieGroup_infiniteElemTwoGroup :
    ¬ IsComplexLinearLieGroup (Fin 0 → ℂ) InfiniteElemTwoGroup := by
  rintro ⟨n, ρ, _, hinj⟩
  let toLinUnits : ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ))ˣ →* ((Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))ˣ :=
    { toFun := fun u ↦
        { val := (u : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)).toLinearMap
          inv := (↑u⁻¹ : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)).toLinearMap
          val_inv := LinearMap.ext fun v ↦ DFunLike.congr_fun u.val_inv v
          inv_val := LinearMap.ext fun v ↦ DFunLike.congr_fun u.inv_val v }
      map_one' := Units.ext (LinearMap.ext fun _ ↦ rfl)
      map_mul' := fun _ _ ↦ Units.ext (LinearMap.ext fun _ ↦ rfl) }
  have htoLin_inj : Function.Injective toLinUnits := fun _ _ h ↦
    Units.ext (ContinuousLinearMap.ext fun v ↦ DFunLike.congr_fun (congrArg Units.val h) v)
  let ψ := toLinUnits.comp ρ
  have _ : _root_.Finite ψ.range := by
    refine finite_comm_involutions (Module.finrank ℂ (Fin n → ℂ)) rfl ψ.range ?_ ?_
    · rintro _ ⟨y, rfl⟩; rw [← map_pow]
      have hy2 : y ^ 2 = 1 := Multiplicative.toAdd.injective <| Finsupp.ext fun k ↦ by
        rw [toAdd_pow, two_nsmul, toAdd_one, FunLike.coe_add, Pi.add_apply, FunLike.coe_zero,
          Pi.zero_apply]
        generalize Multiplicative.toAdd y k = c; fin_cases c <;> decide
      rw [hy2, map_one]
    · rintro _ ⟨y₁, rfl⟩ _ ⟨y₂, rfl⟩; rw [← map_mul, ← map_mul, mul_comm]
  have _ : _root_.Finite InfiniteElemTwoGroup :=
    Finite.of_injective ψ.rangeRestrict fun _ _ h ↦ (htoLin_inj.comp hinj) (congrArg Subtype.val h)
  let embNat : ℕ → InfiniteElemTwoGroup :=
    fun k ↦ Multiplicative.ofAdd (Finsupp.single k (1 : ZMod 2))
  have _ : _root_.Finite ℕ := Finite.of_injective embNat fun k₁ k₂ hk ↦ by
    by_contra hne
    have hval := Finsupp.ext_iff.mp (Multiplicative.ofAdd.injective hk) k₁
    simp [hne] at hval
  exact not_finite ℕ

end InfiniteElemTwoCounterexample

/-! ### 4. Morimoto subgroup and compact complex 1-torus `GaussianComplexTorus` -/

section MorimotoSubgroup

/-- The *Morimoto subgroup* `morimotoSubgroup E G` of a finite-dimensional complex Lie group `G`,
defined as the intersection of all normal closed complex Lie subgroups `N ◁ G` whose complex
quotient Lie group `G ⧸ N` is a Stein manifold. -/
def morimotoSubgroup (E G : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [LieGroup 𝓘(ℂ, E) ω G] : Subgroup G :=
  sInf { N : Subgroup G |
    ∃ (_ : N.Normal) (hN : IsComplexLieSubgroup E N),
      let _ := hN.quotientChartedSpace
      AlgebraicGeometry.IsSteinManifold (E ⧸ hN.modelSubmodule) (G ⧸ N) }

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]

/-- Definitional unfolding of `LieGroup.morimotoSubgroup`. -/
theorem morimotoSubgroup_def :
    morimotoSubgroup E G =
      sInf { N : Subgroup G |
        ∃ (_ : N.Normal) (hN : IsComplexLieSubgroup E N),
          let _ := hN.quotientChartedSpace
          AlgebraicGeometry.IsSteinManifold (E ⧸ hN.modelSubmodule) (G ⧸ N) } := by rfl

/-- The Morimoto subgroup `morimotoSubgroup E G` is a normal subgroup of `G`. -/
instance instNormalMorimotoSubgroup : (morimotoSubgroup E G).Normal where
  conj_mem x hx g :=
    Subgroup.mem_sInf.mpr fun N ⟨hnorm, hN, hStein⟩ ↦
      hnorm.conj_mem x (Subgroup.mem_sInf.mp hx N ⟨hnorm, hN, hStein⟩) g

/-- The Morimoto subgroup `morimotoSubgroup E G` is a closed complex Lie subgroup of `G`. -/
theorem isComplexLieSubgroup_morimotoSubgroup :
    IsComplexLieSubgroup E (morimotoSubgroup E G) :=
  isComplexLieSubgroup_sInf fun _ ⟨_, hN, _⟩ ↦ hN

/-- If `N` is a normal closed complex Lie subgroup of `G` with Stein quotient `G ⧸ N`, then
`morimotoSubgroup E G ≤ N`. -/
theorem morimotoSubgroup_le {N : Subgroup G} [hnorm : N.Normal] (hN : IsComplexLieSubgroup E N)
    (hStein : let _ := hN.quotientChartedSpace
      AlgebraicGeometry.IsSteinManifold (E ⧸ hN.modelSubmodule) (G ⧸ N)) :
    morimotoSubgroup E G ≤ N :=
  sInf_le ⟨hnorm, hN, hStein⟩

/-- Canonical biholomorphic equivalence `(G ⧸ (⊥ : Subgroup G)) ≃ G` for a finite-dimensional
complex Lie group `G`. -/
def complexLieEquivQuotientBot :
    let hbot := isComplexLieSubgroup_bot (E := E) (G := G)
    let _ := hbot.quotientChartedSpace
    ComplexLieEquiv (E ⧸ hbot.modelSubmodule) (G ⧸ (⊥ : Subgroup G)) E G :=
  let hbot := isComplexLieSubgroup_bot (E := E) (G := G)
  let _ := hbot.quotientChartedSpace
  { toMulEquiv := QuotientGroup.quotientBot
    mdifferentiable_toFun := hbot.mdifferentiable_quotient_iff.mpr mdifferentiable_id
    mdifferentiable_invFun := hbot.mdifferentiable_quotientMk }

/-- Every compact preconnected finite-dimensional complex Lie group has `morimotoSubgroup = ⊤`. -/
theorem morimotoSubgroup_eq_top_of_compact_preconnected [CompactSpace G] [PreconnectedSpace G] :
    morimotoSubgroup E G = ⊤ := by
  rw [eq_top_iff]; intro g _
  refine Subgroup.mem_sInf.mpr fun N ⟨_, hN, hStein⟩ ↦ ?_
  let _ := hN.quotientChartedSpace; let _ := hN.quotientLieGroup
  have hsurj : Function.Surjective (QuotientGroup.mk' N) := QuotientGroup.mk'_surjective N
  let _ : CompactSpace (G ⧸ N) := hsurj.compactSpace hN.mdifferentiable_quotientMk.continuous
  let _ : PreconnectedSpace (G ⧸ N) :=
    ⟨Set.range_eq_univ.mpr hsurj ▸ isPreconnected_range hN.mdifferentiable_quotientMk.continuous⟩
  rw [← QuotientGroup.eq_one_iff]
  by_contra hne
  obtain ⟨f, hf, hfg⟩ := hStein.separatesPoints hne
  exact hfg (eq_const_of_mdifferentiable_compact_preconnected
    (AlgebraicGeometry.mem_globalHolomorphicFunctions_iff.mp hf) (QuotientGroup.mk g))

end MorimotoSubgroup

/-- Every Stein finite-dimensional complex Lie group has trivial Morimoto subgroup. -/
theorem morimotoSubgroup_eq_bot_of_isSteinManifold (E G : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℂ, E) ω G]
    [AlgebraicGeometry.IsSteinManifold E G] :
    morimotoSubgroup E G = ⊥ := by
  rw [eq_bot_iff]
  refine morimotoSubgroup_le (isComplexLieSubgroup_bot (E := E) (G := G)) ?_
  let _ := (isComplexLieSubgroup_bot (E := E) (G := G)).quotientChartedSpace
  exact AlgebraicGeometry.isSteinManifold_of_complexLieEquiv
    (complexLieEquivQuotientBot (E := E) (G := G))

section GaussianTorus

/-- The Gaussian integer lattice `ℤ + ℤ i` inside `ℂ`. -/
def gaussianLattice : Submodule ℤ ℂ := Submodule.span ℤ ({1, Complex.I} : Set ℂ)

private lemma gaussianLattice_eq_span_basisOneI :
    gaussianLattice = Submodule.span ℤ (Set.range Complex.basisOneI) := by
  unfold gaussianLattice; congr 1; ext z
  have hb0 : Complex.basisOneI 0 = 1 := Complex.coe_basisOneI ▸ rfl
  have hb1 : Complex.basisOneI 1 = Complex.I := Complex.coe_basisOneI ▸ rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
    hb0, hb1]
  constructor
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm

/-- `gaussianLattice` carries the discrete subspace topology inside `ℂ`. -/
instance instDiscreteTopologyGaussianLattice : DiscreteTopology gaussianLattice := by
  rw [gaussianLattice_eq_span_basisOneI]; infer_instance

private lemma isZLattice_of_eq_span {L : Submodule ℤ ℂ} [DiscreteTopology L]
    (h : L = Submodule.span ℤ (Set.range Complex.basisOneI)) : IsZLattice ℝ L := by
  subst h
  convert (inferInstance : IsZLattice ℝ (Submodule.span ℤ (Set.range Complex.basisOneI)))

/-- `gaussianLattice` is a full `ℝ`-lattice inside `ℂ`. -/
instance instIsZLatticeGaussianLattice : IsZLattice ℝ gaussianLattice :=
  isZLattice_of_eq_span gaussianLattice_eq_span_basisOneI

/-- The compact complex `1`-torus `ℂ / ℤ[i]` written multiplicatively via `Multiplicative`, carrying
the canonical `1`-dimensional complex analytic Lie group structure `LieGroup 𝓘(ℂ, ℂ) ω` from
`Submodule.instLieAddGroupOrbitRelQuotient`. -/
abbrev GaussianComplexTorus : Type :=
  Multiplicative (AddAction.orbitRel.Quotient gaussianLattice ℂ)

private lemma mem_gaussianLattice_re_int {z : ℂ} (hz : z ∈ gaussianLattice) :
    ∃ m : ℤ, z.re = m := by
  induction hz using Submodule.span_induction with
  | mem _ hx => rcases hx with rfl | rfl <;> [exact ⟨1, by simp⟩; exact ⟨0, by simp⟩]
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx; obtain ⟨n, hn⟩ := hy; exact ⟨m + n, by simp [hm, hn]⟩
  | smul k _ _ hw => obtain ⟨m, hm⟩ := hw; exact ⟨k * m, by simp [hm]⟩

/-- `GaussianComplexTorus` is connected. -/
theorem connectedSpace_gaussianComplexTorus : ConnectedSpace GaussianComplexTorus :=
  Multiplicative.ofAdd.surjective.connectedSpace continuous_ofAdd

/-- `GaussianComplexTorus` is compact. -/
theorem compactSpace_gaussianComplexTorus : CompactSpace GaussianComplexTorus :=
  Multiplicative.ofAdd.surjective.compactSpace continuous_ofAdd

/-- `GaussianComplexTorus` is nontrivial (`1 / 2 ∉ ℤ[i]`). -/
theorem nontrivial_gaussianComplexTorus : Nontrivial GaussianComplexTorus := by
  refine ⟨Multiplicative.ofAdd (_root_.Quotient.mk (AddAction.orbitRel gaussianLattice ℂ)
    (2⁻¹ : ℂ)), 1, fun h ↦ ?_⟩
  have hmem : (2⁻¹ : ℂ) ∈ gaussianLattice :=
    gaussianLattice.orbitRelQuotient_mk_eq_zero_iff.mp (Multiplicative.ofAdd.injective h)
  obtain ⟨m, hm⟩ := mem_gaussianLattice_re_int hmem
  have h2m : ((2 * m : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
    push_cast; linarith [(show (2⁻¹ : ℂ).re = 2⁻¹ by simp).symm.trans hm]
  have hm_int : 2 * m = 1 := Int.cast_injective h2m
  omega

/-- Scoped `ConnectedSpace` instance on `GaussianComplexTorus`. -/
scoped instance instConnectedSpaceGaussianComplexTorus : ConnectedSpace GaussianComplexTorus :=
  connectedSpace_gaussianComplexTorus

/-- Scoped `CompactSpace` instance on `GaussianComplexTorus`. -/
scoped instance instCompactSpaceGaussianComplexTorus : CompactSpace GaussianComplexTorus :=
  compactSpace_gaussianComplexTorus

/-- Scoped `Nontrivial` instance on `GaussianComplexTorus`. -/
scoped instance instNontrivialGaussianComplexTorus : Nontrivial GaussianComplexTorus :=
  nontrivial_gaussianComplexTorus

/-- `GaussianComplexTorus` is a commutative group (`IsMulCommutative`). -/
theorem isMulCommutative_gaussianComplexTorus : IsMulCommutative GaussianComplexTorus :=
  inferInstance

/-- The Morimoto subgroup of the compact complex `1`-torus `GaussianComplexTorus` is `⊤`. -/
theorem morimotoSubgroup_gaussianComplexTorus :
    morimotoSubgroup ℂ GaussianComplexTorus = ⊤ :=
  morimotoSubgroup_eq_top_of_compact_preconnected

/-- The compact complex `1`-torus `GaussianComplexTorus` is not a complex-linear Lie group. -/
theorem not_isComplexLinearLieGroup_gaussianComplexTorus :
    ¬ IsComplexLinearLieGroup ℂ GaussianComplexTorus :=
  not_isComplexLinearLieGroup_of_compact_preconnected_nontrivial

end GaussianTorus

end LieGroup
