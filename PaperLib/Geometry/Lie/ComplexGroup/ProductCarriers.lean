/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.AnalyticMinimalModel.SteinGermRing
public import PaperLib.Geometry.Lie.ComplexGroup.Basic

import Mathlib.Topology.Algebra.Constructions

/-!
# Biholomorphic Equivalences, Product Complex Lie Carriers, and Complex Tori

This module develops bundled biholomorphic equivalences of complex Lie groups, canonical scoped
product and additive-vector complex Lie group carriers, and Stein manifold permanence under closed
holomorphic immersions, products, and complex algebraic tori `(ℂˣ)^k` under standard Lean axioms.

## Main declarations

* `LieGroup.ComplexLieEquiv`, `LieGroup.ComplexLieEquiv.refl`, `LieGroup.ComplexLieEquiv.symm`,
  `LieGroup.ComplexLieEquiv.trans`, `LieGroup.ComplexLieEquiv.prodCongr`,
  `LieGroup.ComplexLieEquiv.isSteinManifold_iff`.
* `LieGroup.multiplicativeChartedSpace`, `LieGroup.instLieGroupMultiplicative`,
  `LieGroup.complexLieEquivMultiplicativeFinSucc`, `LieGroup.complexLieEquivOfSubsingleton`.
* `LieGroup.prodModelChartedSpace`, `LieGroup.instLieGroupProdModel`,
  `LieGroup.piFinChartedSpace`, `LieGroup.instLieGroupPiFin`.
* `AlgebraicGeometry.isSteinManifold_closed_holomorphic_immersion`,
  `AlgebraicGeometry.isSteinManifold_of_complexLieEquiv`,
  `AlgebraicGeometry.isSteinManifold_units_complex`, `AlgebraicGeometry.isSteinManifold_pi`,
  `AlgebraicGeometry.isSteinManifold_pi_units_complex`.

## References

* Oleg Aristov, *The structure of the linearizer of a connected complex Lie group*,
  arXiv:2203.04145 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Manifold Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

namespace LieGroup

/-! ### 1. Biholomorphic equivalences of complex Lie groups -/

/-- A biholomorphic group isomorphism between complex charted groups `G` (modeled on `E`) and `G'`
(modeled on `E'`). -/
structure ComplexLieEquiv (E G E' G' : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace G] [ChartedSpace E G] [Mul G]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [TopologicalSpace G'] [ChartedSpace E' G']
    [Mul G'] extends G ≃* G' where
  /-- The forward group isomorphism is holomorphic. -/
  mdifferentiable_toFun : MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') toFun
  /-- The inverse group isomorphism is holomorphic. -/
  mdifferentiable_invFun : MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) invFun

namespace ComplexLieEquiv

section Basic

variable {E G E' G' E'' G'' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace G] [ChartedSpace E G] [Mul G]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [TopologicalSpace G'] [ChartedSpace E' G'] [Mul G']
  [NormedAddCommGroup E''] [NormedSpace ℂ E''] [TopologicalSpace G''] [ChartedSpace E'' G'']
  [Mul G'']

/-- Equivalence-like coercion for `ComplexLieEquiv`. -/
instance instEquivLike : EquivLike (ComplexLieEquiv E G E' G') G G' where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact DFunLike.coe_injective h₁

/-- Multiplicative equivalence class instance for `ComplexLieEquiv`. -/
instance instMulEquivClass : MulEquivClass (ComplexLieEquiv E G E' G') G G' where
  map_mul e := e.map_mul'

@[ext] theorem ext {e₁ e₂ : ComplexLieEquiv E G E' G'} (h : ∀ x : G, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp] theorem coe_toMulEquiv (e : ComplexLieEquiv E G E' G') : (e.toMulEquiv : G → G') = e := by
  rfl

theorem apply_eq_toFun (e : ComplexLieEquiv E G E' G') (x : G) : e.toFun x = e x := by rfl

/-- Forward holomorphicity of a `ComplexLieEquiv`. -/
protected theorem mdifferentiable (e : ComplexLieEquiv E G E' G') :
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E') e := e.mdifferentiable_toFun

/-- The identity biholomorphic equivalence on a complex charted group `G`. -/
def refl : ComplexLieEquiv E G E G := ⟨MulEquiv.refl G, mdifferentiable_id, mdifferentiable_id⟩

@[simp] theorem refl_apply (x : G) : refl (E := E) (G := G) x = x := by rfl

@[simp] theorem toMulEquiv_refl : (refl (E := E) (G := G)).toMulEquiv = MulEquiv.refl G := by rfl

/-- Inverse of a biholomorphic equivalence of complex Lie groups. -/
def symm (e : ComplexLieEquiv E G E' G') : ComplexLieEquiv E' G' E G :=
  ⟨e.toMulEquiv.symm, e.mdifferentiable_invFun, e.mdifferentiable_toFun⟩

@[simp] theorem symm_symm (e : ComplexLieEquiv E G E' G') : e.symm.symm = e := by ext; rfl

@[simp] theorem symm_apply_apply (e : ComplexLieEquiv E G E' G') (x : G) : e.symm (e x) = x :=
  e.left_inv x

@[simp] theorem apply_symm_apply (e : ComplexLieEquiv E G E' G') (y : G') : e (e.symm y) = y :=
  e.right_inv y

@[simp] theorem toMulEquiv_symm (e : ComplexLieEquiv E G E' G') :
    e.symm.toMulEquiv = e.toMulEquiv.symm := by rfl

/-- Inverse holomorphicity of a `ComplexLieEquiv`. -/
theorem mdifferentiable_symm (e : ComplexLieEquiv E G E' G') :
    MDifferentiable 𝓘(ℂ, E') 𝓘(ℂ, E) e.symm := e.mdifferentiable_invFun

/-- Composition of two biholomorphic equivalences of complex Lie groups. -/
def trans (e₁ : ComplexLieEquiv E G E' G') (e₂ : ComplexLieEquiv E' G' E'' G'') :
    ComplexLieEquiv E G E'' G'' :=
  ⟨e₁.toMulEquiv.trans e₂.toMulEquiv, e₂.mdifferentiable.comp e₁.mdifferentiable,
    e₁.mdifferentiable_symm.comp e₂.mdifferentiable_symm⟩

@[simp] theorem trans_apply (e₁ : ComplexLieEquiv E G E' G') (e₂ : ComplexLieEquiv E' G' E'' G'')
    (x : G) : e₁.trans e₂ x = e₂ (e₁ x) := by rfl

/-- Underlying homeomorphism of a `ComplexLieEquiv`. -/
def toHomeomorph (e : ComplexLieEquiv E G E' G') : G ≃ₜ G' :=
  ⟨e.toEquiv, e.mdifferentiable.continuous, e.mdifferentiable_symm.continuous⟩

@[simp] theorem coe_toHomeomorph (e : ComplexLieEquiv E G E' G') :
    (e.toHomeomorph : G → G') = e := by rfl

@[simp] theorem coe_toHomeomorph_symm (e : ComplexLieEquiv E G E' G') :
    (e.toHomeomorph.symm : G' → G) = e.symm := by rfl

/-- Underlying topological group isomorphism of a `ComplexLieEquiv`. -/
def toContinuousMulEquiv (e : ComplexLieEquiv E G E' G') : G ≃ₜ* G' :=
  { e.toMulEquiv, e.toHomeomorph with }

@[simp] theorem coe_toContinuousMulEquiv (e : ComplexLieEquiv E G E' G') :
    (e.toContinuousMulEquiv : G → G') = e := by rfl

@[simp] theorem toHomeomorph_toContinuousMulEquiv (e : ComplexLieEquiv E G E' G') :
    e.toContinuousMulEquiv.toHomeomorph = e.toHomeomorph := by rfl

/-- The complex manifold differential of a `ComplexLieEquiv` is injective at every point. -/
theorem injective_mfderiv (e : ComplexLieEquiv E G E' G') (x : G) :
    Function.Injective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E') e x) := by
  intro v w hvw
  have h1 := mfderiv_comp_apply x (e.mdifferentiable_symm (e x)) (e.mdifferentiable x) v
  have h2 := mfderiv_comp_apply x (e.mdifferentiable_symm (e x)) (e.mdifferentiable x) w
  have heq : (e.symm : G' → G) ∘ (e : G → G') = id := funext e.symm_apply_apply
  have hc (u : TangentSpace 𝓘(ℂ, E) x) : tangentSpaceCastModel 𝓘(ℂ, E) _
      (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) ((e.symm : G' → G) ∘ (e : G → G')) x u) =
      tangentSpaceCastModel 𝓘(ℂ, E) x u := by rw [heq, mfderiv_id]; rfl
  exact (tangentSpaceCastModel 𝓘(ℂ, E) x).injective
    ((hc v).symm.trans (h1.trans ((congrArg _ hvw).trans (h2.symm.trans (hc w)))))

end Basic
end ComplexLieEquiv

/-! ### 2. Scoped complex Lie group carriers -/

section MultiplicativeCarrier

/-- Homeomorphism `Multiplicative E ≃ₜ E` given by `Multiplicative.toAdd`. -/
@[expose]
def multiplicativeToAddHomeomorph (E : Type*) [TopologicalSpace E] : Multiplicative E ≃ₜ E :=
  ⟨Multiplicative.toAdd, continuous_toAdd, continuous_ofAdd⟩

/-- Canonical `ChartedSpace E (Multiplicative E)` induced by `Multiplicative.toAdd`. -/
@[expose, instance_reducible]
def multiplicativeChartedSpace (E : Type*) [NormedAddCommGroup E] :
    ChartedSpace E (Multiplicative E) :=
  (multiplicativeToAddHomeomorph E).isOpenEmbedding.singletonChartedSpace

attribute [scoped instance] multiplicativeChartedSpace

/-- `Multiplicative E` is a complex analytic manifold over `E`. -/
scoped instance instIsManifoldMultiplicative (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℂ E] (n : ℕ∞ω) : IsManifold 𝓘(ℂ, E) n (Multiplicative E) :=
  (multiplicativeToAddHomeomorph E).isOpenEmbedding.isManifold_singleton

/-- `Multiplicative.toAdd : Multiplicative E → E` is complex `C^n`. -/
theorem contMDiff_toAdd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ∞ω} :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) n (Multiplicative.toAdd : Multiplicative E → E) :=
  contMDiff_isOpenEmbedding (multiplicativeToAddHomeomorph E).isOpenEmbedding

/-- `Multiplicative.ofAdd : E → Multiplicative E` is complex `C^n`. -/
theorem contMDiff_ofAdd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ∞ω} :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) n (Multiplicative.ofAdd : E → Multiplicative E) :=
  ContMDiff.of_comp_isOpenEmbedding (multiplicativeToAddHomeomorph E).isOpenEmbedding contMDiff_id

/-- `Multiplicative.toAdd : Multiplicative E → E` is holomorphic. -/
theorem mdifferentiable_toAdd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) (Multiplicative.toAdd : Multiplicative E → E) :=
  (contMDiff_toAdd (n := ω)).mdifferentiable (by simp)

/-- `Multiplicative.ofAdd : E → Multiplicative E` is holomorphic. -/
theorem mdifferentiable_ofAdd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) (Multiplicative.ofAdd : E → Multiplicative E) :=
  (contMDiff_ofAdd (n := ω)).mdifferentiable (by simp)

/-- Every complex normed space `E` viewed multiplicatively as `Multiplicative E` is a complex
analytic Lie group. -/
scoped instance instLieGroupMultiplicative (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℂ E] : LieGroup 𝓘(ℂ, E) ω (Multiplicative E) where
  contMDiff_mul := ContMDiff.of_comp_isOpenEmbedding
    (multiplicativeToAddHomeomorph E).isOpenEmbedding <| by
      change ContMDiff _ _ _ ((fun p : E × E ↦ p.1 + p.2) ∘ fun p : Multiplicative E ×
        Multiplicative E ↦ (Multiplicative.toAdd p.1, Multiplicative.toAdd p.2))
      exact contDiff_add.contMDiff.comp
        ((contMDiff_toAdd.comp contMDiff_fst).prodMk_space (contMDiff_toAdd.comp contMDiff_snd))
  contMDiff_inv := ContMDiff.of_comp_isOpenEmbedding
    (multiplicativeToAddHomeomorph E).isOpenEmbedding
    (contDiff_neg.contMDiff.comp contMDiff_toAdd)

/-- Any two subsingleton complex charted groups are biholomorphically isomorphic. -/
def complexLieEquivOfSubsingleton {E G E' G' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [Group G] [Subsingleton G]
    [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [TopologicalSpace G'] [ChartedSpace E' G'] [Group G'] [Subsingleton G'] :
    ComplexLieEquiv E G E' G' :=
  ⟨⟨⟨fun _ ↦ 1, fun _ ↦ 1, fun x ↦ Subsingleton.elim _ x, fun y ↦ Subsingleton.elim _ y⟩,
    fun _ _ ↦ (mul_one 1).symm⟩, mdifferentiable_const, mdifferentiable_const⟩

/-- `Multiplicative (Fin 0 → ℂ)` is a subsingleton complex Lie group. -/
theorem subsingleton_multiplicative_fin_zero : Subsingleton (Multiplicative (Fin 0 → ℂ)) :=
  inferInstance

end MultiplicativeCarrier

section ProdModelCarrier

/-- Canonical `ChartedSpace (E × E') (G × G')` modeled directly on `E × E'` (priority `900` so
`chartedSpaceSelf (E × E')` takes precedence on normed spaces). -/
@[expose, instance_reducible]
def prodModelChartedSpace (E G E' G' : Type*) [TopologicalSpace E] [TopologicalSpace G]
    [ChartedSpace E G] [TopologicalSpace E'] [TopologicalSpace G'] [ChartedSpace E' G'] :
    ChartedSpace (E × E') (G × G') where
  atlas := Set.image2 OpenPartialHomeomorph.prod (atlas E G) (atlas E' G')
  chartAt x := (chartAt E x.1).prod (chartAt E' x.2)
  mem_chart_source x := ⟨mem_chart_source E x.1, mem_chart_source E' x.2⟩
  chart_mem_atlas x := Set.mem_image2_of_mem (chart_mem_atlas E x.1) (chart_mem_atlas E' x.2)

attribute [scoped instance 900] prodModelChartedSpace

@[simp]
theorem prodModelChartedSpace_chartAt {E G E' G' : Type*} [TopologicalSpace E]
    [TopologicalSpace G] [ChartedSpace E G] [TopologicalSpace E'] [TopologicalSpace G']
    [ChartedSpace E' G'] (x : G × G') :
    @chartAt (E × E') _ (G × G') _ (prodModelChartedSpace E G E' G') x =
      (chartAt E x.1).prod (chartAt E' x.2) := by rfl

section ProdMaps

variable {E G E' G' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace G] [ChartedSpace E G]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [TopologicalSpace G'] [ChartedSpace E' G']

/-- Binary product of complex `C^n` manifolds under `prodModelChartedSpace`. -/
scoped instance instIsManifoldProdModel {n : ℕ∞ω} [IsManifold 𝓘(ℂ, E) n G]
    [IsManifold 𝓘(ℂ, E') n G'] : IsManifold 𝓘(ℂ, E × E') n (G × G') where
  compatible := by
    rintro _ _ ⟨e₁, he₁, e₂, he₂, rfl⟩ ⟨f₁, hf₁, f₂, hf₂, rfl⟩
    rw [OpenPartialHomeomorph.prod_symm, OpenPartialHomeomorph.prod_trans]
    obtain ⟨h1, h1s⟩ := (contDiffGroupoid n 𝓘(ℂ, E)).compatible he₁ hf₁
    obtain ⟨h2, h2s⟩ := (contDiffGroupoid n 𝓘(ℂ, E')).compatible he₂ hf₂
    constructor <;> simp only [OpenPartialHomeomorph.prod_toPartialHomeomorph,
      contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.comp_def, id_eq, preimage_id_eq, range_id, inter_univ] at h1 h1s h2 h2s ⊢
    · exact h1.prodMap h2
    · exact h1s.prodMap h2s

/-- First projection from `G × G'` under `prodModelChartedSpace` is `C^n`. -/
theorem contMDiff_fst_prodModel {n : ℕ∞ω} :
    ContMDiff 𝓘(ℂ, E × E') 𝓘(ℂ, E) n (Prod.fst : G × G' → G) := by
  intro p; rw [contMDiffAt_iff]; refine ⟨continuous_fst.continuousAt, ?_⟩
  have hmem : ((chartAt E p.1 p.1, chartAt E' p.2 p.2) : E × E') ∈
      (chartAt E p.1).target ×ˢ (chartAt E' p.2).target :=
    ⟨(chartAt E p.1).map_source (mem_chart_source E p.1),
      (chartAt E' p.2).map_source (mem_chart_source E' p.2)⟩
  have heq : writtenInExtChartAt 𝓘(ℂ, E × E') 𝓘(ℂ, E) p (Prod.fst : G × G' → G) =ᶠ[
      𝓝 (extChartAt 𝓘(ℂ, E × E') p p)] (Prod.fst : E × E' → E) := by
    filter_upwards [((chartAt E p.1).open_target.prod (chartAt E' p.2).open_target).mem_nhds hmem]
      with q hq
    simp [writtenInExtChartAt, extChartAt, (chartAt E p.1).right_inv hq.1]
  exact (contDiff_fst.contDiffAt.congr_of_eventuallyEq heq).contDiffWithinAt

/-- Second projection from `G × G'` under `prodModelChartedSpace` is `C^n`. -/
theorem contMDiff_snd_prodModel {n : ℕ∞ω} :
    ContMDiff 𝓘(ℂ, E × E') 𝓘(ℂ, E') n (Prod.snd : G × G' → G') := by
  intro p; rw [contMDiffAt_iff]; refine ⟨continuous_snd.continuousAt, ?_⟩
  have hmem : ((chartAt E p.1 p.1, chartAt E' p.2 p.2) : E × E') ∈
      (chartAt E p.1).target ×ˢ (chartAt E' p.2).target :=
    ⟨(chartAt E p.1).map_source (mem_chart_source E p.1),
      (chartAt E' p.2).map_source (mem_chart_source E' p.2)⟩
  have heq : writtenInExtChartAt 𝓘(ℂ, E × E') 𝓘(ℂ, E') p (Prod.snd : G × G' → G') =ᶠ[
      𝓝 (extChartAt 𝓘(ℂ, E × E') p p)] (Prod.snd : E × E' → E') := by
    filter_upwards [((chartAt E p.1).open_target.prod (chartAt E' p.2).open_target).mem_nhds hmem]
      with q hq
    simp [writtenInExtChartAt, extChartAt, (chartAt E' p.2).right_inv hq.2]
  exact (contDiff_snd.contDiffAt.congr_of_eventuallyEq heq).contDiffWithinAt

/-- Pairing into `G × G'` under `prodModelChartedSpace` is `C^n`. -/
theorem contMDiff_prodMk_prodModel {E₀ H₀ M : Type*} {n : ℕ∞ω}
    [NormedAddCommGroup E₀] [NormedSpace ℂ E₀] [TopologicalSpace H₀]
    {J : ModelWithCorners ℂ E₀ H₀} [TopologicalSpace M] [ChartedSpace H₀ M]
    {f : M → G} {g : M → G'}
    (hf : ContMDiff J 𝓘(ℂ, E) n f) (hg : ContMDiff J 𝓘(ℂ, E') n g) :
    ContMDiff J 𝓘(ℂ, E × E') n (fun x ↦ (f x, g x)) := by
  intro x; rw [contMDiffAt_iff]
  refine ⟨(hf x).continuousAt.prodMk (hg x).continuousAt, ?_⟩
  have heq : (extChartAt 𝓘(ℂ, E × E') (f x, g x) ∘ (fun y ↦ (f y, g y)) ∘
      (extChartAt J x).symm) = fun y ↦
      (writtenInExtChartAt J 𝓘(ℂ, E) x f y, writtenInExtChartAt J 𝓘(ℂ, E') x g y) := by
    ext1 y; simp [writtenInExtChartAt, extChartAt]
  rw [heq]
  exact ((contMDiffAt_iff.mp (hf x)).2).prodMk ((contMDiffAt_iff.mp (hg x)).2)

/-- First projection from `G × G'` under `prodModelChartedSpace` is holomorphic. -/
theorem mdifferentiable_fst_prodModel :
    MDifferentiable 𝓘(ℂ, E × E') 𝓘(ℂ, E) (Prod.fst : G × G' → G) :=
  (contMDiff_fst_prodModel (n := ω)).mdifferentiable (by simp)

/-- Second projection from `G × G'` under `prodModelChartedSpace` is holomorphic. -/
theorem mdifferentiable_snd_prodModel :
    MDifferentiable 𝓘(ℂ, E × E') 𝓘(ℂ, E') (Prod.snd : G × G' → G') :=
  (contMDiff_snd_prodModel (n := ω)).mdifferentiable (by simp)

/-- Pairing into `G × G'` under `prodModelChartedSpace` is holomorphic. -/
theorem mdifferentiable_prodMk_prodModel {E₀ H₀ M : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℂ E₀] [TopologicalSpace H₀]
    {J : ModelWithCorners ℂ E₀ H₀} [TopologicalSpace M] [ChartedSpace H₀ M]
    {f : M → G} {g : M → G'}
    (hf : MDifferentiable J 𝓘(ℂ, E) f) (hg : MDifferentiable J 𝓘(ℂ, E') g) :
    MDifferentiable J 𝓘(ℂ, E × E') (fun x ↦ (f x, g x)) := by
  intro x; rw [mdifferentiableAt_iff]
  refine ⟨(hf x).continuousAt.prodMk (hg x).continuousAt, ?_⟩
  have heq : writtenInExtChartAt J 𝓘(ℂ, E × E') x (fun y ↦ (f y, g y)) =
      fun y ↦ (writtenInExtChartAt J 𝓘(ℂ, E) x f y,
        writtenInExtChartAt J 𝓘(ℂ, E') x g y) := by
    ext1 y; simp [writtenInExtChartAt, extChartAt]
  rw [heq]
  exact (hf x).differentiableWithinAt_writtenInExtChartAt.prodMk
    (hg x).differentiableWithinAt_writtenInExtChartAt

/-- Binary product of complex analytic Lie groups under `prodModelChartedSpace`. -/
scoped instance instLieGroupProdModel [Group G] [LieGroup 𝓘(ℂ, E) ω G] [Group G']
    [LieGroup 𝓘(ℂ, E') ω G'] : LieGroup 𝓘(ℂ, E × E') ω (G × G') where
  contMDiff_mul :=
    contMDiff_prodMk_prodModel
      ((contMDiff_fst_prodModel.comp contMDiff_fst).mul
        (contMDiff_fst_prodModel.comp contMDiff_snd))
      ((contMDiff_snd_prodModel.comp contMDiff_fst).mul
        (contMDiff_snd_prodModel.comp contMDiff_snd))
  contMDiff_inv :=
    contMDiff_prodMk_prodModel contMDiff_fst_prodModel.inv contMDiff_snd_prodModel.inv

end ProdMaps

section ProdEquiv

variable {E₁ G₁ E₂ G₂ E₁' G₁' E₂' G₂' : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [TopologicalSpace G₁] [ChartedSpace E₁ G₁] [Mul G₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [TopologicalSpace G₂] [ChartedSpace E₂ G₂] [Mul G₂]
  [NormedAddCommGroup E₁'] [NormedSpace ℂ E₁'] [TopologicalSpace G₁'] [ChartedSpace E₁' G₁']
  [Mul G₁']
  [NormedAddCommGroup E₂'] [NormedSpace ℂ E₂'] [TopologicalSpace G₂'] [ChartedSpace E₂' G₂']
  [Mul G₂']

/-- Product of two biholomorphic equivalences of complex Lie groups. -/
def ComplexLieEquiv.prodCongr
    (e₁ : ComplexLieEquiv E₁ G₁ E₁' G₁') (e₂ : ComplexLieEquiv E₂ G₂ E₂' G₂') :
    ComplexLieEquiv (E₁ × E₂) (G₁ × G₂) (E₁' × E₂') (G₁' × G₂') where
  toFun p := (e₁ p.1, e₂ p.2)
  invFun q := (e₁.symm q.1, e₂.symm q.2)
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp
  map_mul' _ _ := by ext <;> simp [map_mul]
  mdifferentiable_toFun :=
    mdifferentiable_prodMk_prodModel
      (e₁.mdifferentiable.comp mdifferentiable_fst_prodModel)
      (e₂.mdifferentiable.comp mdifferentiable_snd_prodModel)
  mdifferentiable_invFun :=
    mdifferentiable_prodMk_prodModel
      (e₁.mdifferentiable_symm.comp mdifferentiable_fst_prodModel)
      (e₂.mdifferentiable_symm.comp mdifferentiable_snd_prodModel)

@[simp]
theorem ComplexLieEquiv.prodCongr_apply
    (e₁ : ComplexLieEquiv E₁ G₁ E₁' G₁') (e₂ : ComplexLieEquiv E₂ G₂ E₂' G₂') (p : G₁ × G₂) :
    e₁.prodCongr e₂ p = (e₁ p.1, e₂ p.2) := by rfl

end ProdEquiv

/-- Inductive splitting `Multiplicative (Fin (m + 1) → ℂ) ≃* Multiplicative (Fin m → ℂ) ×
Multiplicative ℂ` via `(f ∘ Fin.castSucc, f (Fin.last m))` as a `ComplexLieEquiv`. -/
def complexLieEquivMultiplicativeFinSucc (m : ℕ) :
    ComplexLieEquiv (Fin (m + 1) → ℂ) (Multiplicative (Fin (m + 1) → ℂ))
      ((Fin m → ℂ) × ℂ) (Multiplicative (Fin m → ℂ) × Multiplicative ℂ) where
  toFun x :=
    (Multiplicative.ofAdd (fun i : Fin m ↦ Multiplicative.toAdd x i.castSucc),
      Multiplicative.ofAdd (Multiplicative.toAdd x (Fin.last m)))
  invFun p :=
    Multiplicative.ofAdd
      (Fin.snoc (α := fun _ ↦ ℂ) (Multiplicative.toAdd p.1) (Multiplicative.toAdd p.2))
  left_inv x := Multiplicative.toAdd.injective (Fin.snoc_init_self (Multiplicative.toAdd x))
  right_inv p := by
    ext1
    · apply Multiplicative.toAdd.injective; ext i; simp [Fin.snoc_castSucc]
    · apply Multiplicative.toAdd.injective; simp [Fin.snoc_last]
  map_mul' _ _ := by ext1 <;> rfl
  mdifferentiable_toFun := by
    have hinit : Differentiable ℂ (fun f : Fin (m + 1) → ℂ ↦ fun i : Fin m ↦ f i.castSucc) :=
      differentiable_pi.mpr fun i ↦ differentiable_apply i.castSucc
    have hlast : Differentiable ℂ (fun f : Fin (m + 1) → ℂ ↦ f (Fin.last m)) :=
      differentiable_apply (Fin.last m)
    exact mdifferentiable_prodMk_prodModel
      (mdifferentiable_ofAdd.comp (hinit.mdifferentiable.comp mdifferentiable_toAdd))
      (mdifferentiable_ofAdd.comp (hlast.mdifferentiable.comp mdifferentiable_toAdd))
  mdifferentiable_invFun := by
    have hsnoc : Differentiable ℂ (fun q : (Fin m → ℂ) × ℂ ↦
        Fin.snoc (α := fun _ ↦ ℂ) q.1 q.2) := by
      rw [differentiable_pi]
      refine Fin.lastCases ?_ (fun i ↦ ?_)
      · simp only [Fin.snoc_last]; exact differentiable_snd
      · simp only [Fin.snoc_castSucc]
        exact (differentiable_apply i).comp
          (ContinuousLinearMap.fst ℂ (Fin m → ℂ) ℂ).differentiable
    exact mdifferentiable_ofAdd.comp (hsnoc.mdifferentiable.comp
      ((mdifferentiable_toAdd.comp mdifferentiable_fst_prodModel).prodMk_space
        (mdifferentiable_toAdd.comp mdifferentiable_snd_prodModel)))

end ProdModelCarrier

section PiFinCarrier

/-- Canonical `ChartedSpace (∀ i : ι, E i) (∀ i : ι, G i)` on finite products (priority `900` so
`chartedSpaceSelf (∀ i, E i)` takes precedence on normed spaces). -/
@[expose, instance_reducible]
def piFinChartedSpace {ι : Type*} [Fintype ι] (E : ι → Type*) (G : ι → Type*)
    [∀ i, TopologicalSpace (E i)] [∀ i, TopologicalSpace (G i)] [∀ i, ChartedSpace (E i) (G i)] :
    ChartedSpace (∀ i, E i) (∀ i, G i) where
  atlas := OpenPartialHomeomorph.pi '' Set.pi Set.univ fun i ↦ atlas (E i) (G i)
  chartAt f := OpenPartialHomeomorph.pi fun i ↦ chartAt (E i) (f i)
  mem_chart_source f i _ := mem_chart_source (E i) (f i)
  chart_mem_atlas f := Set.mem_image_of_mem _ fun i _ ↦ chart_mem_atlas (E i) (f i)

attribute [scoped instance 900] piFinChartedSpace

@[simp]
theorem piFinChartedSpace_chartAt {ι : Type*} [Fintype ι] (E : ι → Type*) (G : ι → Type*)
    [∀ i, TopologicalSpace (E i)] [∀ i, TopologicalSpace (G i)] [∀ i, ChartedSpace (E i) (G i)]
    (f : ∀ i, G i) :
    @chartAt (∀ i, E i) _ (∀ i, G i) _ (piFinChartedSpace E G) f =
      OpenPartialHomeomorph.pi fun i ↦ chartAt (E i) (f i) := by rfl

section PiMaps

variable {ι : Type*} [Fintype ι] {E : ι → Type*} {G : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
  [∀ i, TopologicalSpace (G i)] [∀ i, ChartedSpace (E i) (G i)]

/-- Evaluation at `i : ι` on a finite product `∀ i, G i` is `C^n`. -/
theorem contMDiff_apply_piFin {n : ℕ∞ω} (i : ι) :
    ContMDiff 𝓘(ℂ, ∀ j, E j) 𝓘(ℂ, E i) n (fun g : ∀ j, G j ↦ g i) := by
  intro g; rw [contMDiffAt_iff]; refine ⟨(continuous_apply i).continuousAt, ?_⟩
  have hmem : (fun j ↦ chartAt (E j) (g j) (g j)) ∈
      Set.pi Set.univ (fun j ↦ (chartAt (E j) (g j)).target) :=
    fun j _ ↦ (chartAt (E j) (g j)).map_source (mem_chart_source (E j) (g j))
  have hopen : IsOpen (Set.pi Set.univ (fun j ↦ (chartAt (E j) (g j)).target)) :=
    isOpen_set_pi Set.finite_univ fun j _ ↦ (chartAt (E j) (g j)).open_target
  have heq : writtenInExtChartAt 𝓘(ℂ, ∀ j, E j) 𝓘(ℂ, E i) g (fun x : ∀ j, G j ↦ x i) =ᶠ[
      𝓝 (extChartAt 𝓘(ℂ, ∀ j, E j) g g)] (fun v : ∀ j, E j ↦ v i) := by
    filter_upwards [hopen.mem_nhds hmem] with v hv
    simp [writtenInExtChartAt, extChartAt, (chartAt (E i) (g i)).right_inv (hv i trivial)]
  exact (((ContinuousLinearMap.proj (R := ℂ) (φ := E) i).contDiff.contDiffAt
    |>.congr_of_eventuallyEq heq)).contDiffWithinAt

/-- Tupling into a finite product `∀ i, G i` is `C^n` when each coordinate is `C^n`. -/
theorem contMDiff_pi_piFin {E₀ H₀ M : Type*} {n : ℕ∞ω}
    [NormedAddCommGroup E₀] [NormedSpace ℂ E₀] [TopologicalSpace H₀]
    {J : ModelWithCorners ℂ E₀ H₀} [TopologicalSpace M] [ChartedSpace H₀ M]
    {f : ∀ i, M → G i} (hf : ∀ i, ContMDiff J 𝓘(ℂ, E i) n (f i)) :
    ContMDiff J 𝓘(ℂ, ∀ i, E i) n (fun x i ↦ f i x) := by
  intro x; rw [contMDiffAt_iff]
  refine ⟨continuousAt_pi.mpr fun i ↦ (hf i x).continuousAt, contDiffWithinAt_pi.mpr fun i ↦ ?_⟩
  have heq : (fun y ↦ (extChartAt 𝓘(ℂ, ∀ j, E j) (fun j ↦ f j x) ∘
      (fun z j ↦ f j z) ∘ (extChartAt J x).symm) y i) =
      writtenInExtChartAt J 𝓘(ℂ, E i) x (f i) := by
    ext1 y; simp [writtenInExtChartAt, extChartAt, piFinChartedSpace_chartAt]
  rw [heq]
  exact (contMDiffAt_iff.mp (hf i x)).2

/-- Evaluation at `i : ι` on a finite product `∀ i, G i` is holomorphic. -/
theorem mdifferentiable_apply_piFin (i : ι) :
    MDifferentiable 𝓘(ℂ, ∀ j, E j) 𝓘(ℂ, E i) (fun g : ∀ j, G j ↦ g i) :=
  (contMDiff_apply_piFin (n := ω) i).mdifferentiable (by simp)

/-- Tupling into `∀ i, G i` is holomorphic when each coordinate is holomorphic. -/
theorem mdifferentiable_pi_piFin {E₀ H₀ M : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℂ E₀] [TopologicalSpace H₀]
    {J : ModelWithCorners ℂ E₀ H₀} [TopologicalSpace M] [ChartedSpace H₀ M]
    {f : ∀ i, M → G i} (hf : ∀ i, MDifferentiable J 𝓘(ℂ, E i) (f i)) :
    MDifferentiable J 𝓘(ℂ, ∀ i, E i) (fun x i ↦ f i x) := by
  intro x; rw [mdifferentiableAt_iff]
  refine ⟨continuousAt_pi.mpr fun i ↦ (hf i x).continuousAt,
    differentiableWithinAt_pi.mpr fun i ↦ ?_⟩
  have heq : (fun y ↦ writtenInExtChartAt J 𝓘(ℂ, ∀ j, E j) x (fun z j ↦ f j z) y i) =
      writtenInExtChartAt J 𝓘(ℂ, E i) x (f i) := by
    ext1 y; simp [writtenInExtChartAt, extChartAt, piFinChartedSpace_chartAt]
  rw [heq]
  exact (hf i x).differentiableWithinAt_writtenInExtChartAt

/-- Finite product of complex `C^n` manifolds under `piFinChartedSpace`. -/
scoped instance instIsManifoldPiFin {n : ℕ∞ω} [∀ i, IsManifold 𝓘(ℂ, E i) n (G i)] :
    IsManifold 𝓘(ℂ, ∀ i, E i) n (∀ i, G i) := by
  refine isManifold_of_contDiffOn 𝓘(ℂ, ∀ i, E i) n (∀ i, G i) ?_
  rintro _ _ ⟨e, he, rfl⟩ ⟨f, hf, rfl⟩
  rw [contDiffOn_pi]
  intro i v hv
  have hmem_i : v i ∈ ((e i).symm.trans (f i)).source := ⟨hv.1.1 i trivial, hv.1.2 i trivial⟩
  have hcompat := ((contDiffGroupoid n 𝓘(ℂ, E i)).compatible (he i trivial) (hf i trivial)).1
  simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.comp_def, id_eq, preimage_id_eq, range_id, inter_univ] at hcompat
  have hcoord := (hcompat (v i) hmem_i).contDiffAt (((e i).symm.trans (f i)).open_source.mem_nhds
    hmem_i)
  exact (hcoord.comp v
    (ContinuousLinearMap.proj (R := ℂ) (φ := E) i).contDiff.contDiffAt).contDiffWithinAt

/-- Finite product of complex analytic Lie groups under `piFinChartedSpace`. -/
scoped instance instLieGroupPiFin [∀ i, Group (G i)] [∀ i, LieGroup 𝓘(ℂ, E i) ω (G i)] :
    LieGroup 𝓘(ℂ, ∀ i, E i) ω (∀ i, G i) where
  contMDiff_mul :=
    contMDiff_pi_piFin fun i ↦
      ((contMDiff_apply_piFin i).comp contMDiff_fst).mul
        ((contMDiff_apply_piFin i).comp contMDiff_snd)
  contMDiff_inv :=
    contMDiff_pi_piFin fun i ↦ (contMDiff_apply_piFin i).inv

end PiMaps

end PiFinCarrier

end LieGroup

/-! ### 3. Stein manifold transfer, products, and complex algebraic tori `(ℂˣ)^k` -/

namespace AlgebraicGeometry

open scoped LieGroup

/-- **Closed holomorphic immersions into Stein manifolds are Stein**: if `N` is a Stein manifold
modeled on `E` and `ι : M → N` is a holomorphic closed topological embedding whose differential is
injective at every point of `M`, then `M` is a Stein manifold. -/
theorem isSteinManifold_closed_holomorphic_immersion {F M E N : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace M] [ChartedSpace F M]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace N] [ChartedSpace E N]
    {ι : M → N} (hι_holo : MDifferentiable 𝓘(ℂ, F) 𝓘(ℂ, E) ι) [hN : IsSteinManifold E N]
    (hι_closed : Topology.IsClosedEmbedding ι)
    (hι_inj : ∀ x : M, Function.Injective (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, E) ι x)) :
    IsSteinManifold F M where
  t2 :=
    let _ : T2Space N := hN.t2
    hι_closed.isEmbedding.t2Space
  secondCountable :=
    let _ : SecondCountableTopology N := hN.secondCountable
    hι_closed.isInducing.secondCountableTopology
  isCompact_uniformHolomorphicHull K hK := by
    have hH_N : IsCompact (uniformHolomorphicHull (globalHolomorphicFunctions E N) (ι '' K)) :=
      hN.isCompact_uniformHolomorphicHull (ι '' K) (hK.image hι_closed.continuous)
    have hclosed : IsClosed (uniformHolomorphicHull (globalHolomorphicFunctions F M) K) :=
      isClosed_uniformHolomorphicHull
        (fun _ hf ↦ (mem_globalHolomorphicFunctions_iff.mp hf).continuous) K
    refine (hι_closed.isCompact_preimage hH_N).of_isClosed_subset hclosed fun x hx g hg C hC ↦ ?_
    exact hx (g ∘ ι) ((mem_globalHolomorphicFunctions_iff.mp hg).comp hι_holo) C
      fun y hy ↦ hC (ι y) (Set.mem_image_of_mem ι hy)
  separatesPoints _ _ hxy := by
    obtain ⟨g, hg, hgxy⟩ := hN.separatesPoints (hι_closed.injective.ne hxy)
    exact ⟨g ∘ ι, (mem_globalHolomorphicFunctions_iff.mp hg).comp hι_holo, hgxy⟩
  exists_immersive_coords x := by
    obtain ⟨n, Φ, hΦ, hΦ_inj⟩ := hN.exists_immersive_coords (ι x)
    refine ⟨n, Φ ∘ ι, hΦ.comp hι_holo, ?_⟩
    rw [mfderiv_comp x (hΦ (ι x)) (hι_holo x)]
    exact hΦ_inj.comp (hι_inj x)

/-- `IsSteinManifold` transfers backward along a `LieGroup.ComplexLieEquiv`. -/
theorem isSteinManifold_of_complexLieEquiv {E G E' G' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace G] [ChartedSpace E G] [Mul G]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [TopologicalSpace G'] [ChartedSpace E' G'] [Mul G']
    (e : LieGroup.ComplexLieEquiv E G E' G') [IsSteinManifold E' G'] : IsSteinManifold E G :=
  isSteinManifold_closed_holomorphic_immersion e.mdifferentiable
    e.toHomeomorph.isClosedEmbedding e.injective_mfderiv

end AlgebraicGeometry

namespace LieGroup.ComplexLieEquiv

/-- A biholomorphic equivalence of complex Lie groups preserves the `IsSteinManifold` property. -/
theorem isSteinManifold_iff {E G E' G' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace G] [ChartedSpace E G] [Mul G]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [TopologicalSpace G'] [ChartedSpace E' G'] [Mul G']
    (e : ComplexLieEquiv E G E' G') :
    AlgebraicGeometry.IsSteinManifold E G ↔ AlgebraicGeometry.IsSteinManifold E' G' :=
  ⟨fun _ ↦ AlgebraicGeometry.isSteinManifold_of_complexLieEquiv e.symm,
    fun _ ↦ AlgebraicGeometry.isSteinManifold_of_complexLieEquiv e⟩

end LieGroup.ComplexLieEquiv

namespace AlgebraicGeometry

open scoped LieGroup

/-- The multiplicative group `ℂˣ` of nonzero complex numbers is a Stein manifold, realized via the
closed holomorphic immersion `u ↦ ![(u : ℂ), ((u⁻¹ : ℂˣ) : ℂ)]` into `Fin 2 → ℂ`. -/
theorem isSteinManifold_units_complex : IsSteinManifold ℂ ℂˣ := by
  let _ : IsSteinManifold (Fin 2 → ℂ) (Fin 2 → ℂ) := isSteinManifold_pi_complex 2
  let ι : ℂˣ → (Fin 2 → ℂ) := fun u ↦ ![(u : ℂ), ((u⁻¹ : ℂˣ) : ℂ)]
  have hval : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (Units.val : ℂˣ → ℂ) :=
    (Units.contMDiff_val (𝕜 := ℂ) (R := ℂ) (n := ω)).mdifferentiable (by simp)
  have hinv : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun u : ℂˣ ↦ ((u⁻¹ : ℂˣ) : ℂ)) :=
    hval.comp ((_root_.contMDiff_inv 𝓘(ℂ, ℂ) ω (G := ℂˣ)).mdifferentiable (by simp))
  have hι_holo : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, Fin 2 → ℂ) ι :=
    mdifferentiable_pi_space_iff.mpr fun i ↦ by
      fin_cases i
      · simpa [ι] using hval
      · simpa [ι] using hinv
  have hcomp_val : (fun z : Fin 2 → ℂ ↦ z 0) ∘ ι = Units.val := by ext; simp [ι]
  have hι_emb : Topology.IsEmbedding ι :=
    Topology.IsEmbedding.of_comp hι_holo.continuous (continuous_apply 0)
      (hcomp_val ▸ (Units.isOpenEmbedding_val (R := ℂ)).isEmbedding)
  have hrange : Set.range ι = {z : Fin 2 → ℂ | z 0 * z 1 = 1} := by
    ext z; simp only [ι, Set.mem_range, Set.mem_ofPred_eq]
    exact ⟨by rintro ⟨u, rfl⟩; simp, fun hz ↦
      ⟨⟨z 0, z 1, hz, mul_comm (z 1) (z 0) ▸ hz⟩, by ext i; fin_cases i <;> rfl⟩⟩
  have hclosed_range : IsClosed (Set.range ι) :=
    hrange ▸ isClosed_eq ((continuous_apply 0).mul (continuous_apply 1)) continuous_const
  refine isSteinManifold_closed_holomorphic_immersion hι_holo ⟨hι_emb, hclosed_range⟩
    fun u v w hvw ↦ ?_
  have hev : writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) u (Units.val : ℂˣ → ℂ) =ᶠ[
      𝓝 (extChartAt 𝓘(ℂ, ℂ) u u)] id := by
    filter_upwards [(chartAt ℂ u).open_target.mem_nhds
        ((chartAt ℂ u).map_source (mem_chart_source ℂ u))] with z hz
    exact (chartAt ℂ u).right_inv hz
  let L : TangentSpace 𝓘(ℂ, ℂ) u →L[ℂ] TangentSpace 𝓘(ℂ, ℂ) (u : ℂ) :=
    (tangentSpaceCastModel 𝓘(ℂ, ℂ) (u : ℂ)).symm.toContinuousLinearMap ∘L
      (tangentSpaceCastModel 𝓘(ℂ, ℂ) u).toContinuousLinearMap
  have hL : (tangentSpaceCastModel 𝓘(ℂ, ℂ) (u : ℂ)).toContinuousLinearMap ∘L L ∘L
      (tangentSpaceCastModel 𝓘(ℂ, ℂ) u).symm.toContinuousLinearMap =
      ContinuousLinearMap.id ℂ ℂ := by ext; simp [L]
  have hhas : HasMFDerivAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (Units.val : ℂˣ → ℂ) u L :=
    ⟨(hval u).continuousAt, hL ▸ ((hasFDerivAt_id _).congr_of_eventuallyEq hev).hasFDerivWithinAt⟩
  have hmf := mfderiv_comp u ((differentiable_apply 0).mdifferentiable (ι u)) (hι_holo u)
  rw [hcomp_val, hhas.mfderiv] at hmf
  have heq := (DFunLike.congr_fun hmf v).trans
    ((congrArg _ hvw).trans (DFunLike.congr_fun hmf w).symm)
  exact (tangentSpaceCastModel 𝓘(ℂ, ℂ) u).injective
    ((tangentSpaceCastModel 𝓘(ℂ, ℂ) (u : ℂ)).symm.injective heq)

private lemma mfderiv_apply_piFin_eq {ι : Type*} [Fintype ι] {E : ι → Type*} {M : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (E i) (M i)]
    (x : ∀ k, M k) (i : ι) (u : TangentSpace 𝓘(ℂ, ∀ k, E k) x) :
    tangentSpaceCastModel 𝓘(ℂ, E i) (x i)
      (mfderiv 𝓘(ℂ, ∀ k, E k) 𝓘(ℂ, E i) (fun y : ∀ k, M k ↦ y i) x u) =
      (tangentSpaceCastModel 𝓘(ℂ, ∀ k, E k) x u) i := by
  let L_i : TangentSpace 𝓘(ℂ, ∀ k, E k) x →L[ℂ] TangentSpace 𝓘(ℂ, E i) (x i) :=
    (tangentSpaceCastModel 𝓘(ℂ, E i) (x i)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.proj (R := ℂ) (φ := E) i ∘L
      (tangentSpaceCastModel 𝓘(ℂ, ∀ k, E k) x).toContinuousLinearMap
  have hopen : IsOpen (Set.pi Set.univ (fun k ↦ (chartAt (E k) (x k)).target)) :=
    isOpen_set_pi Set.finite_univ fun k _ ↦ (chartAt (E k) (x k)).open_target
  have hev : writtenInExtChartAt 𝓘(ℂ, ∀ k, E k) 𝓘(ℂ, E i) x (fun y : ∀ k, M k ↦ y i) =ᶠ[
      𝓝 (extChartAt 𝓘(ℂ, ∀ k, E k) x x)] (fun z : ∀ k, E k ↦ z i) := by
    filter_upwards [hopen.mem_nhds fun k _ ↦
        (chartAt (E k) (x k)).map_source (mem_chart_source (E k) (x k))] with z hz
    simp [writtenInExtChartAt, extChartAt, (chartAt (E i) (x i)).right_inv (hz i trivial)]
  have hL_eq : (tangentSpaceCastModel 𝓘(ℂ, E i) (x i)).toContinuousLinearMap ∘L L_i ∘L
      (tangentSpaceCastModel 𝓘(ℂ, ∀ k, E k) x).symm.toContinuousLinearMap =
      ContinuousLinearMap.proj (R := ℂ) (φ := E) i := by ext; simp [L_i]
  have hhas : HasMFDerivAt 𝓘(ℂ, ∀ k, E k) 𝓘(ℂ, E i) (fun y : ∀ k, M k ↦ y i) x L_i :=
    ⟨(continuous_apply i).continuousAt, hL_eq ▸
      ((ContinuousLinearMap.proj (R := ℂ) (φ := E) i).hasFDerivAt.congr_of_eventuallyEq
        hev).hasFDerivWithinAt⟩
  rw [hhas.mfderiv]; simp [L_i]

/-- A finite product of Stein manifolds equipped with `LieGroup.piFinChartedSpace` is a Stein
manifold. -/
theorem isSteinManifold_pi {ι : Type*} [Fintype ι] {E : ι → Type*} {M : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (E i) (M i)]
    (hM : ∀ i, IsSteinManifold (E i) (M i)) : IsSteinManifold (∀ i, E i) (∀ i, M i) := by
  have _ : ∀ i, T2Space (M i) := fun i ↦ (hM i).t2
  have _ : ∀ i, SecondCountableTopology (M i) := fun i ↦ (hM i).secondCountable
  refine ⟨inferInstance, inferInstance, fun K hK ↦ ?_, fun x y hxy ↦ ?_, fun x ↦ ?_⟩
  · have hpi_compact : IsCompact (Set.pi Set.univ fun i ↦
        uniformHolomorphicHull (globalHolomorphicFunctions (E i) (M i))
          ((fun z : ∀ j, M j ↦ z i) '' K)) :=
      isCompact_univ_pi fun i ↦ (hM i).isCompact_uniformHolomorphicHull _
        (hK.image (continuous_apply i))
    have hclosed :
        IsClosed (uniformHolomorphicHull (globalHolomorphicFunctions (∀ i, E i) (∀ i, M i)) K) :=
      isClosed_uniformHolomorphicHull
        (fun _ hf ↦ (mem_globalHolomorphicFunctions_iff.mp hf).continuous) K
    refine hpi_compact.of_isClosed_subset hclosed fun x hx i _ f hf C hC ↦
      hx (fun z ↦ f (z i))
        ((mem_globalHolomorphicFunctions_iff.mp hf).comp (LieGroup.mdifferentiable_apply_piFin i))
        C fun y hy ↦ hC (y i) (Set.mem_image_of_mem _ hy)
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    obtain ⟨f, hf, hfi⟩ := (hM i).separatesPoints hi
    exact ⟨fun z ↦ f (z i),
      (mem_globalHolomorphicFunctions_iff.mp hf).comp (LieGroup.mdifferentiable_apply_piFin i),
      hfi⟩
  · choose n Φ hΦ_holo hΦ_inj using fun i ↦ (hM i).exists_immersive_coords (x i)
    let e := Fintype.equivFin (Σ i : ι, Fin (n i))
    let Ψ : (∀ i, M i) → (Fin (Fintype.card (Σ i : ι, Fin (n i))) → ℂ) :=
      fun y k ↦ Φ (e.symm k).1 (y (e.symm k).1) (e.symm k).2
    have hΨ_holo : MDifferentiable 𝓘(ℂ, ∀ i, E i)
        𝓘(ℂ, Fin (Fintype.card (Σ i : ι, Fin (n i))) → ℂ) Ψ :=
      mdifferentiable_pi_space_iff.mpr fun k ↦
        ((differentiable_apply (e.symm k).2).mdifferentiable).comp
          ((hΦ_holo (e.symm k).1).comp (LieGroup.mdifferentiable_apply_piFin (e.symm k).1))
    refine ⟨Fintype.card (Σ i : ι, Fin (n i)), Ψ, hΨ_holo, fun v w hvw ↦ ?_⟩
    apply (tangentSpaceCastModel 𝓘(ℂ, ∀ j, E j) x).injective; ext i
    let π_i : (Fin (Fintype.card (Σ i : ι, Fin (n i))) → ℂ) →L[ℂ] (Fin (n i) → ℂ) :=
      ContinuousLinearMap.pi fun j : Fin (n i) ↦ ContinuousLinearMap.proj (R := ℂ) (e ⟨i, j⟩)
    have hcomp_i : (fun y : ∀ k, M k ↦ π_i (Ψ y)) = fun y ↦ Φ i (y i) := by
      ext y j; simp only [π_i, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, Ψ]
      rw [Equiv.symm_apply_apply]
    have h1L := mfderiv_comp_apply x (π_i.differentiable.mdifferentiable (Ψ x)) (hΨ_holo x) v
    have h2L := mfderiv_comp_apply x (π_i.differentiable.mdifferentiable (Ψ x)) (hΨ_holo x) w
    have h1R := mfderiv_comp_apply x (hΦ_holo i (x i))
      (LieGroup.mdifferentiable_apply_piFin i x) v
    have h2R := mfderiv_comp_apply x (hΦ_holo i (x i))
      (LieGroup.mdifferentiable_apply_piFin i x) w
    have hcL : tangentSpaceCastModel 𝓘(ℂ, Fin (n i) → ℂ) _
        (mfderiv 𝓘(ℂ, ∀ k, E k) 𝓘(ℂ, Fin (n i) → ℂ) (fun y ↦ π_i (Ψ y)) x v) =
        tangentSpaceCastModel 𝓘(ℂ, Fin (n i) → ℂ) _
        (mfderiv 𝓘(ℂ, ∀ k, E k) 𝓘(ℂ, Fin (n i) → ℂ) (fun y ↦ π_i (Ψ y)) x w) := by
      change tangentSpaceCastModel 𝓘(ℂ, Fin (n i) → ℂ) _
          (mfderiv 𝓘(ℂ, ∀ k, E k) 𝓘(ℂ, Fin (n i) → ℂ) (π_i ∘ Ψ) x v) =
        tangentSpaceCastModel 𝓘(ℂ, Fin (n i) → ℂ) _
          (mfderiv 𝓘(ℂ, ∀ k, E k) 𝓘(ℂ, Fin (n i) → ℂ) (π_i ∘ Ψ) x w)
      rw [h1L, h2L, hvw]
    have hcast_eq : tangentSpaceCastModel 𝓘(ℂ, Fin (n i) → ℂ) _
        (mfderiv 𝓘(ℂ, E i) 𝓘(ℂ, Fin (n i) → ℂ) (Φ i) (x i)
          (mfderiv 𝓘(ℂ, ∀ k, E k) 𝓘(ℂ, E i) (fun y : ∀ k, M k ↦ y i) x v)) =
        tangentSpaceCastModel 𝓘(ℂ, Fin (n i) → ℂ) _
        (mfderiv 𝓘(ℂ, E i) 𝓘(ℂ, Fin (n i) → ℂ) (Φ i) (x i)
          (mfderiv 𝓘(ℂ, ∀ k, E k) 𝓘(ℂ, E i) (fun y : ∀ k, M k ↦ y i) x w)) := by
      rw [← h1R, ← h2R]
      exact Eq.rec (motive := fun f _ ↦
        tangentSpaceCastModel 𝓘(ℂ, Fin (n i) → ℂ) _
          (mfderiv 𝓘(ℂ, ∀ k, E k) 𝓘(ℂ, Fin (n i) → ℂ) f x v) =
        tangentSpaceCastModel 𝓘(ℂ, Fin (n i) → ℂ) _
          (mfderiv 𝓘(ℂ, ∀ k, E k) 𝓘(ℂ, Fin (n i) → ℂ) f x w)) hcL hcomp_i
    have hproj_eq := hΦ_inj i ((tangentSpaceCastModel 𝓘(ℂ, Fin (n i) → ℂ) _).injective hcast_eq)
    rw [← mfderiv_apply_piFin_eq x i v, ← mfderiv_apply_piFin_eq x i w, hproj_eq]

/-- Every complex algebraic torus `(ℂˣ)^k` (`Fin k → ℂˣ` equipped with
`LieGroup.piFinChartedSpace`) is a Stein manifold. -/
theorem isSteinManifold_pi_units_complex (k : ℕ) : IsSteinManifold (Fin k → ℂ) (Fin k → ℂˣ) :=
  isSteinManifold_pi (fun _ ↦ isSteinManifold_units_complex)

end AlgebraicGeometry
