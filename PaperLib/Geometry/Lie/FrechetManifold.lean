/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Calculus.BastianiCalculus
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Geometry.Manifold.HasGroupoid

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.StdBasis

/-!
# Smooth Fréchet Manifolds, Fréchet Lie Algebras, and Fréchet Lie Groups

Universe-polymorphic Michal–Bastiani smooth Fréchet manifolds (modeled on real Fréchet spaces
`IsFrechetSpace ℝ E` via `ChartedSpace E M`), Fréchet Lie algebras, abelian Fréchet Lie algebras,
and Fréchet Lie groups, proved under standard Lean axioms.

## Main declarations

- `FrechetLie.bastianiSmoothPregroupoid`, `FrechetLie.bastianiSmoothGroupoid`,
  `FrechetLie.mem_bastianiSmoothGroupoid_iff`,
  `FrechetLie.instClosedUnderRestrictionBastianiSmoothGroupoid`,
  `FrechetLie.IsSmoothFrechetManifold`, `FrechetLie.instIsSmoothFrechetManifoldSelf`,
  `FrechetLie.prodChartedSpaceDirect`, `FrechetLie.prodChartedSpaceDirect_chartAt`,
  `FrechetLie.prodChartedSpaceDirect_atlas`, `FrechetLie.isSmoothFrechetManifold_prod`.
- `FrechetLie.IsSmooth`, `FrechetLie.isSmooth_def`, `FrechetLie.isSmooth_iff`,
  `FrechetLie.IsSmooth.continuous`, `FrechetLie.IsSmooth.contDiffOn_of_mem_atlas`,
  `FrechetLie.isSmooth_vectorSpace_iff`, `FrechetLie.IsSmooth.id`, `FrechetLie.IsSmooth.const`,
  `FrechetLie.IsSmooth.comp`, `FrechetLie.IsSmooth.prodMk`, `FrechetLie.IsSmooth.fst`,
  `FrechetLie.IsSmooth.snd`, `FrechetLie.isSmooth_prod_iff`.
- `FrechetLie.IsFrechetLieAlgebra`, `FrechetLie.IsFrechetLieAlgebra.contDiff_bracket`,
  `FrechetLie.AbelianFrechetLie`, `FrechetLie.AbelianFrechetLie.toVecCLE`,
  `FrechetLie.AbelianFrechetLie.instIsFrechetLieAlgebra`.
- `FrechetLie.IsFrechetLieGroup`, `FrechetLie.IsFrechetLieGroup.isSmooth_inv`,
  `FrechetLie.IsFrechetLieGroup.isSmooth_mul`, `FrechetLie.IsFrechetLieGroup.isSmooth_mul_left`,
  `FrechetLie.IsFrechetLieGroup.isSmooth_mul_right`,
  `FrechetLie.IsFrechetLieGroup.isTopologicalGroup`.
- `FrechetLie.isFrechetLieGroup_natPi_additive`, `FrechetLie.not_isSmooth_abs_real`.

## References

* Philipp J. di Dio, *Linear Operators $T:\mathbb{R}[x_1,\dots,x_n]\to\mathbb{R}[x_1,\dots,x_n]$
  and $K$-Positivity Preserver: A Short Review*, arXiv:2602.00967 (2026) (source licensed under
  CC BY 4.0).
-/

public section

open Filter Set Topology OpenPartialHomeomorph
open scoped Manifold

namespace FrechetLie

/-! ### Bastiani-smooth Fréchet manifolds and smooth maps -/

section OpenCover

private theorem bastiani_contDiffOnNat_of_open_cover {H₂ : Type*}
    [AddCommGroup H₂] [Module ℝ H₂] [TopologicalSpace H₂]
    [IsTopologicalAddGroup H₂] [ContinuousSMul ℝ H₂] [T2Space H₂] {m : ℕ} :
    ∀ {E₁ : Type*} [AddCommGroup E₁] [Module ℝ E₁] [TopologicalSpace E₁]
      [IsTopologicalAddGroup E₁] [ContinuousSMul ℝ E₁] {f : E₁ → H₂} {u : Set E₁},
      IsOpen u →
        (∀ x ∈ u, ∃ v, IsOpen v ∧ x ∈ v ∧ BastianiDiff.ContDiffOnNat m f (u ∩ v)) →
          BastianiDiff.ContDiffOnNat m f u := by
  induction m with
  | zero =>
    intro E₁ _ _ _ _ _ f u hu hloc
    rw [BastianiDiff.contDiffOnNat_zero, continuousOn_iff_continuous_domRestrict,
      continuous_iff_continuousAt]
    intro ⟨x, hx⟩
    obtain ⟨v, hv_open, hxv, hf_uv⟩ := hloc x hx
    exact ((BastianiDiff.contDiffOnNat_zero.mp hf_uv).continuousAt
      ((hu.inter hv_open).mem_nhds ⟨hx, hxv⟩)).comp continuousAt_subtypeVal
  | succ m ih =>
    intro E₁ _ _ _ _ _ f u hu hloc
    have hcont : ContinuousOn f u := by
      rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
      intro ⟨x, hx⟩
      obtain ⟨v, hv_open, hxv, hf_uv⟩ := hloc x hx
      exact ((BastianiDiff.contDiffOnNat_succ.mp hf_uv).1.continuousAt
        ((hu.inter hv_open).mem_nhds ⟨hx, hxv⟩)).comp continuousAt_subtypeVal
    classical
    have hex : ∀ x : E₁, x ∈ u →
        ∃ (v : Set E₁) (dfx : E₁ → E₁ →L[ℝ] H₂),
          IsOpen v ∧ x ∈ v ∧
          (∀ y ∈ u ∩ v, BastianiDiff.HasDirectionalDerivAt f (dfx y) y) ∧
          BastianiDiff.ContDiffOnNat m (fun p : E₁ × E₁ ↦ dfx p.1 p.2)
            ((u ∩ v) ×ˢ Set.univ) := by
      intro x hx
      obtain ⟨v, hv_open, hxv, hf_uv⟩ := hloc x hx
      obtain ⟨_, dfx, hdfx, hsx⟩ := BastianiDiff.contDiffOnNat_succ.mp hf_uv
      exact ⟨v, dfx, hv_open, hxv, hdfx, hsx⟩
    let df : E₁ → E₁ →L[ℝ] H₂ := fun x ↦
      if hx : x ∈ u then (hex x hx).choose_spec.choose x else 0
    have hdf_at : ∀ {x : E₁} (hx : x ∈ u),
        BastianiDiff.HasDirectionalDerivAt f (df x) x := by
      intro x hx
      have hv_spec := (hex x hx).choose_spec.choose_spec
      have hdf_eq_x : df x = (hex x hx).choose_spec.choose x := by
        dsimp only [df]; rw [dite_eq_left hx]
      rw [hdf_eq_x]
      exact hv_spec.2.2.1 x ⟨hx, hv_spec.2.1⟩
    have hdf_eq : ∀ {x : E₁}, x ∈ u → ∀ {df₁ : E₁ →L[ℝ] H₂},
        BastianiDiff.HasDirectionalDerivAt f df₁ x → df x = df₁ := by
      intro x hx df₁ h1
      exact (hdf_at hx).unique h1
    rw [BastianiDiff.contDiffOnNat_succ]
    refine ⟨hcont, df, fun x hx ↦ hdf_at hx, ?_⟩
    refine ih (hu.prod isOpen_univ) fun p hp ↦ ?_
    obtain ⟨v, dfx, hv_open, hp1v, hdfx, hsx⟩ := hex p.1 hp.1
    refine ⟨v ×ˢ Set.univ, hv_open.prod isOpen_univ, ⟨hp1v, trivial⟩, ?_⟩
    have hset : (u ×ˢ (Set.univ : Set E₁)) ∩ (v ×ˢ (Set.univ : Set E₁)) =
        (u ∩ v) ×ˢ (Set.univ : Set E₁) := by
      ext ⟨a, b⟩; simp
    rw [hset]
    have hcongr_nat : ∀ {k : ℕ} {g₁ g₂ : E₁ × E₁ → H₂} {w : Set (E₁ × E₁)},
        IsOpen w → BastianiDiff.ContDiffOnNat k g₁ w → (∀ q ∈ w, g₂ q = g₁ q) →
          BastianiDiff.ContDiffOnNat k g₂ w := fun hw hg₁ hEq ↦
      BastianiDiff.contDiffOn_nat_iff.mp
        ((BastianiDiff.contDiffOn_nat_iff.mpr hg₁).congr hw hEq)
    refine hcongr_nat ((hu.inter hv_open).prod isOpen_univ) hsx fun q hq ↦ ?_
    rw [hdf_eq hq.1.1 (hdfx q.1 hq.1)]

private theorem bastiani_contDiffOn_of_open_cover {H₁ H₂ : Type*}
    [AddCommGroup H₁] [Module ℝ H₁] [TopologicalSpace H₁] [IsTopologicalAddGroup H₁]
    [ContinuousSMul ℝ H₁] [AddCommGroup H₂] [Module ℝ H₂] [TopologicalSpace H₂]
    [IsTopologicalAddGroup H₂] [ContinuousSMul ℝ H₂] [T2Space H₂]
    {f : H₁ → H₂} {u : Set H₁} (hu : IsOpen u)
    (hloc : ∀ x ∈ u, ∃ v, IsOpen v ∧ x ∈ v ∧ BastianiDiff.ContDiffOn ⊤ f (u ∩ v)) :
    BastianiDiff.ContDiffOn ⊤ f u :=
  BastianiDiff.contDiffOn_top_iff.mpr fun m ↦
    bastiani_contDiffOnNat_of_open_cover hu fun x hx ↦ by
      obtain ⟨v, hv, hxv, hf⟩ := hloc x hx
      exact ⟨v, hv, hxv, BastianiDiff.contDiffOn_top_iff.mp hf m⟩

end OpenCover

section Groupoids

/-- The `Pregroupoid` of Michal–Bastiani $C^\infty$ maps on a real Fréchet space `E`. -/
def bastianiSmoothPregroupoid (E : Type*) [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [hE : IsFrechetSpace ℝ E] : Pregroupoid E where
  property f s := BastianiDiff.ContDiffOn ⊤ f s
  comp := by
    have := hE.isUniformAddGroup
    intro f g u v hf hg hu hv huv
    exact hg.comp (hf.mono inter_subset_left) huv hv fun _ hx ↦ hx.2
  id_mem := by
    have := hE.isUniformAddGroup
    exact (BastianiDiff.ContDiff.id (F := E)).contDiffOn
  locality := by
    have := hE.isUniformAddGroup; have := hE.t2Space
    intro f u hu hloc; exact bastiani_contDiffOn_of_open_cover hu hloc
  congr := by
    have := hE.isUniformAddGroup
    intro f g u hu hgf hf; exact hf.congr hu hgf

/-- The `StructureGroupoid` of Michal–Bastiani $C^\infty$ local diffeomorphisms on a real
Fréchet space `E`. -/
def bastianiSmoothGroupoid (E : Type*) [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [IsFrechetSpace ℝ E] : StructureGroupoid E :=
  (bastianiSmoothPregroupoid E).groupoid

section GroupoidAPI

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E] [IsFrechetSpace ℝ E]

/-- Definitional characterization of membership in `bastianiSmoothGroupoid E`. -/
@[simp, grind =]
theorem mem_bastianiSmoothGroupoid_iff {e : OpenPartialHomeomorph E E} :
    e ∈ bastianiSmoothGroupoid E ↔
      BastianiDiff.ContDiffOn ⊤ e e.source ∧ BastianiDiff.ContDiffOn ⊤ e.symm e.target :=
  Iff.rfl

/-- `bastianiSmoothGroupoid E` is closed under restriction to open subsets. -/
instance instClosedUnderRestrictionBastianiSmoothGroupoid :
    ClosedUnderRestriction (bastianiSmoothGroupoid E) := by
  refine ⟨fun {e} he s hs ↦ ?_⟩
  rw [mem_bastianiSmoothGroupoid_iff] at he ⊢
  rw [OpenPartialHomeomorph.restr_source, OpenPartialHomeomorph.restr_target]
  exact ⟨he.1.mono inter_subset_left, he.2.mono inter_subset_left⟩

end GroupoidAPI

/-- A **smooth Fréchet manifold** modeled on a real Fréchet space `E` is a `ChartedSpace E M`
whose chart transitions lie in `bastianiSmoothGroupoid E`. -/
class IsSmoothFrechetManifold (E : Type*) [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [IsFrechetSpace ℝ E] (M : Type*) [TopologicalSpace M] [ChartedSpace E M] : Prop where
  /-- All chart transition maps belong to `bastianiSmoothGroupoid E`. -/
  hasGroupoid : HasGroupoid M (bastianiSmoothGroupoid E)

attribute [instance 100] IsSmoothFrechetManifold.hasGroupoid

/-- Every real Fréchet space `E` is a smooth Fréchet manifold modeled on itself. -/
instance instIsSmoothFrechetManifoldSelf {E : Type*} [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [IsFrechetSpace ℝ E] : IsSmoothFrechetManifold E E where
  hasGroupoid := inferInstance

end Groupoids

section ProdChartedSpace

variable {E : Type*} [TopologicalSpace E] {F : Type*} [TopologicalSpace F]

/-- Product charted-space structure on `M × N` modeled directly on `E × F` (canonical product of
charts on `M` and `N`). -/
@[instance_reducible]
def prodChartedSpaceDirect (M N : Type*) [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace F N] : ChartedSpace (E × F) (M × N) where
  atlas := image2 OpenPartialHomeomorph.prod (atlas E M) (atlas F N)
  chartAt x := (chartAt E x.1).prod (chartAt F x.2)
  mem_chart_source x := ⟨mem_chart_source E x.1, mem_chart_source F x.2⟩
  chart_mem_atlas x := mem_image2_of_mem (chart_mem_atlas E x.1) (chart_mem_atlas F x.2)

/-- Preferred chart evaluation on `prodChartedSpaceDirect`. -/
@[simp]
theorem prodChartedSpaceDirect_chartAt {M N : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace F N] (x : M × N) :
    @chartAt (E × F) _ (M × N) _ (prodChartedSpaceDirect (E := E) (F := F) M N) x =
      (chartAt E x.1).prod (chartAt F x.2) := by
  rfl

/-- Atlas characterization for `prodChartedSpaceDirect`. -/
@[simp]
theorem prodChartedSpaceDirect_atlas {M N : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace F N] :
    @atlas (E × F) _ (M × N) _ (prodChartedSpaceDirect (E := E) (F := F) M N) =
      image2 OpenPartialHomeomorph.prod (atlas E M) (atlas F N) := by
  rfl

end ProdChartedSpace

section ProdManifold

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E] [hE : IsFrechetSpace ℝ E]
variable {F : Type*} [AddCommGroup F] [Module ℝ F] [UniformSpace F] [hF : IsFrechetSpace ℝ F]

private theorem isSmoothFrechetManifold_prod_aux {M N : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsSmoothFrechetManifold E M] [TopologicalSpace N] [ChartedSpace F N]
    [IsSmoothFrechetManifold F N] :
    @HasGroupoid (E × F) _ (M × N) _ (prodChartedSpaceDirect (E := E) (F := F) M N)
      (@bastianiSmoothGroupoid (E × F) _ _ _ IsFrechetSpace.prod) := by
  have := hE.isUniformAddGroup; have := hF.isUniformAddGroup
  have instEF : IsFrechetSpace ℝ (E × F) := IsFrechetSpace.prod
  let instCS : ChartedSpace (E × F) (M × N) := prodChartedSpaceDirect (E := E) (F := F) M N
  refine ⟨fun {e e'} he he' ↦ ?_⟩
  rcases he with ⟨e₁, he₁, e₂, he₂, rfl⟩
  rcases he' with ⟨e₁', he₁', e₂', he₂', rfl⟩
  have h1 := mem_bastianiSmoothGroupoid_iff.mp ((bastianiSmoothGroupoid E).compatible he₁ he₁')
  have h2 := mem_bastianiSmoothGroupoid_iff.mp ((bastianiSmoothGroupoid F).compatible he₂ he₂')
  rw [mem_bastianiSmoothGroupoid_iff]
  have hfst1 : BastianiDiff.ContDiffOn ⊤ (fun p : E × F ↦ (e₁.symm ≫ₕ e₁') p.1)
      ((e₁.symm ≫ₕ e₁').source ×ˢ (e₂.symm ≫ₕ e₂').source) :=
    h1.1.comp_clm (ContinuousLinearMap.fst ℝ E F) fun _ hp ↦ hp.1
  have hsnd1 : BastianiDiff.ContDiffOn ⊤ (fun p : E × F ↦ (e₂.symm ≫ₕ e₂') p.2)
      ((e₁.symm ≫ₕ e₁').source ×ˢ (e₂.symm ≫ₕ e₂').source) :=
    h2.1.comp_clm (ContinuousLinearMap.snd ℝ E F) fun _ hp ↦ hp.2
  have hfst2 : BastianiDiff.ContDiffOn ⊤ (fun p : E × F ↦ (e₁'.symm ≫ₕ e₁) p.1)
      ((e₁.symm ≫ₕ e₁').target ×ˢ (e₂.symm ≫ₕ e₂').target) := by
    have h := h1.2.comp_clm (ContinuousLinearMap.fst ℝ E F)
      (s₀ := (e₁.symm ≫ₕ e₁').target ×ˢ (e₂.symm ≫ₕ e₂').target) fun _ hp ↦ hp.1
    simpa [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm] using h
  have hsnd2 : BastianiDiff.ContDiffOn ⊤ (fun p : E × F ↦ (e₂'.symm ≫ₕ e₂) p.2)
      ((e₁.symm ≫ₕ e₁').target ×ˢ (e₂.symm ≫ₕ e₂').target) := by
    have h := h2.2.comp_clm (ContinuousLinearMap.snd ℝ E F)
      (s₀ := (e₁.symm ≫ₕ e₁').target ×ˢ (e₂.symm ≫ₕ e₂').target) fun _ hp ↦ hp.2
    simpa [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm] using h
  exact ⟨by simpa [OpenPartialHomeomorph.prod_symm, OpenPartialHomeomorph.prod_trans] using
      hfst1.prodMk hsnd1,
    by simpa [OpenPartialHomeomorph.prod_symm, OpenPartialHomeomorph.prod_trans] using
      hfst2.prodMk hsnd2⟩

/-- The product `M × N` of two smooth Fréchet manifolds (endowed with `prodChartedSpaceDirect`) is
a smooth Fréchet manifold modeled on `E × F`. -/
theorem isSmoothFrechetManifold_prod {M N : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsSmoothFrechetManifold E M] [TopologicalSpace N] [ChartedSpace F N]
    [IsSmoothFrechetManifold F N] :
    @IsSmoothFrechetManifold (E × F) _ _ _ IsFrechetSpace.prod (M × N) _
      (prodChartedSpaceDirect (E := E) (F := F) M N) := by
  have instEF : IsFrechetSpace ℝ (E × F) := IsFrechetSpace.prod
  let instCS : ChartedSpace (E × F) (M × N) := prodChartedSpaceDirect (E := E) (F := F) M N
  exact ⟨isSmoothFrechetManifold_prod_aux⟩

end ProdManifold

section IsSmoothDef

/-- A map `f : M → N` between smooth Fréchet manifolds is **Michal–Bastiani smooth**
(`FrechetLie.IsSmooth E F f`) if it is continuous at every point `x : M` and in preferred charts
around `x` and `f x`, the coordinate representation `e' ∘ f ∘ e.symm` is `BastianiDiff.ContDiffOn ⊤`
on an open neighborhood `e '' U` of `e x`. -/
def IsSmooth (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (F : Type*) [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousSMul ℝ F]
    {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
    (f : M → N) : Prop :=
  ∀ x : M, ContinuousAt f x ∧
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      U ⊆ (chartAt E x).source ∩ f ⁻¹' (chartAt F (f x)).source ∧
      BastianiDiff.ContDiffOn ⊤ ((chartAt F (f x)) ∘ f ∘ (chartAt E x).symm) ((chartAt E x) '' U)

end IsSmoothDef

section IsSmoothBasic

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
variable {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousSMul ℝ F]

/-- Definitional characterization of `FrechetLie.IsSmooth`. -/
theorem isSmooth_def {M N : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace F N] (f : M → N) :
    IsSmooth E F f = (∀ x : M, ContinuousAt f x ∧
      ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
        U ⊆ (chartAt E x).source ∩ f ⁻¹' (chartAt F (f x)).source ∧
        BastianiDiff.ContDiffOn ⊤ ((chartAt F (f x)) ∘ f ∘ (chartAt E x).symm)
          ((chartAt E x) '' U)) :=
  propext Iff.rfl

/-- Equivalence characterization of `FrechetLie.IsSmooth`. -/
@[simp, grind =]
theorem isSmooth_iff {M N : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace F N] {f : M → N} :
    IsSmooth E F f ↔ ∀ x : M, ContinuousAt f x ∧
      ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
        U ⊆ (chartAt E x).source ∩ f ⁻¹' (chartAt F (f x)).source ∧
        BastianiDiff.ContDiffOn ⊤ ((chartAt F (f x)) ∘ f ∘ (chartAt E x).symm)
          ((chartAt E x) '' U) :=
  Iff.rfl

/-- Every `IsSmooth E F f` map is globally continuous. -/
theorem IsSmooth.continuous {M N : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace F N] {f : M → N} (hf : IsSmooth E F f) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x ↦ (hf x).1

end IsSmoothBasic

section IsSmoothAtlas

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E] [hE : IsFrechetSpace ℝ E]
variable {F : Type*} [AddCommGroup F] [Module ℝ F] [UniformSpace F] [hF : IsFrechetSpace ℝ F]

/-- Smoothness in arbitrary charts `e ∈ atlas E M` and `e' ∈ atlas F N` around `x` and `f x`. -/
theorem IsSmooth.contDiffOn_of_mem_atlas {M N : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsSmoothFrechetManifold E M] [TopologicalSpace N] [ChartedSpace F N]
    [IsSmoothFrechetManifold F N] {f : M → N} (hf : IsSmooth E F f)
    {e : OpenPartialHomeomorph M E} {e' : OpenPartialHomeomorph N F}
    (he : e ∈ atlas E M) (he' : e' ∈ atlas F N) {x : M} (hx : x ∈ e.source)
    (hfx : f x ∈ e'.source) :
    ∃ W : Set E, IsOpen W ∧ e x ∈ W ∧ W ⊆ e.target ∩ e.symm ⁻¹' (f ⁻¹' e'.source) ∧
      BastianiDiff.ContDiffOn ⊤ (e' ∘ f ∘ e.symm) W := by
  have := hE.isUniformAddGroup; have := hF.isUniformAddGroup
  obtain ⟨_, U, hU_open, hxU, hU_sub, hU_cd⟩ := hf x
  let e₀ := chartAt E x; let e₀' := chartAt F (f x)
  let V : Set M := U ∩ e.source ∩ f ⁻¹' e'.source
  have hV_open : IsOpen V :=
    (hU_open.inter e.open_source).inter (hf.continuous.isOpen_preimage _ e'.open_source)
  have hxV : x ∈ V := ⟨⟨hxU, hx⟩, hfx⟩
  have hV_sub_e : V ⊆ e.source := fun _ hy ↦ hy.1.2
  have hV_sub_U : V ⊆ U := fun _ hy ↦ hy.1.1
  let W : Set E := e '' V
  have hW_open : IsOpen W := (e.isOpen_image_iff_of_subset_source hV_sub_e).mpr hV_open
  have hW_sub : W ⊆ e.target ∩ e.symm ⁻¹' (f ⁻¹' e'.source) := by
    rintro y ⟨z, hz, rfl⟩
    exact ⟨e.map_source (hV_sub_e hz),
      by simpa only [mem_preimage, e.left_inv (hV_sub_e hz)] using hz.2⟩
  have htr1 := (mem_bastianiSmoothGroupoid_iff.mp
    ((bastianiSmoothGroupoid E).compatible he (chart_mem_atlas E x))).1
  have htr2 := (mem_bastianiSmoothGroupoid_iff.mp
    ((bastianiSmoothGroupoid F).compatible (chart_mem_atlas F (f x)) he')).1
  have hW_maps1 : MapsTo (e.symm ≫ₕ e₀) W (e₀ '' U) := by
    rintro y ⟨z, hz, rfl⟩
    change e₀ (e.symm (e z)) ∈ e₀ '' U
    rw [e.left_inv (hV_sub_e hz)]; exact mem_image_of_mem e₀ (hV_sub_U hz)
  have hW_sub_tr1 : W ⊆ (e.symm ≫ₕ e₀).source := by
    rintro y ⟨z, hz, rfl⟩
    exact ⟨e.map_source (hV_sub_e hz),
      by simpa [e.left_inv (hV_sub_e hz)] using (hU_sub (hV_sub_U hz)).1⟩
  have he₀U_open : IsOpen (e₀ '' U) :=
    (e₀.isOpen_image_iff_of_subset_source (hU_sub.trans inter_subset_left)).mpr hU_open
  have hcomp1 : BastianiDiff.ContDiffOn ⊤ ((e₀' ∘ f ∘ e₀.symm) ∘ (e.symm ≫ₕ e₀)) W :=
    hU_cd.comp (htr1.mono hW_sub_tr1) hW_open he₀U_open hW_maps1
  have hmaps2 :
      MapsTo ((e₀' ∘ f ∘ e₀.symm) ∘ (e.symm ≫ₕ e₀)) W (e₀'.symm ≫ₕ e').source := by
    rintro y ⟨z, hz, rfl⟩
    have hz_e := hV_sub_e hz; have hz_U := hV_sub_U hz
    have hz_e₀ := (hU_sub hz_U).1; have hfz_e₀' := (hU_sub hz_U).2
    change e₀' (f (e₀.symm (e₀ (e.symm (e z))))) ∈ (e₀'.symm ≫ₕ e').source
    rw [e.left_inv hz_e, e₀.left_inv hz_e₀]
    exact ⟨e₀'.map_source hfz_e₀', by simpa [e₀'.left_inv hfz_e₀'] using hz.2⟩
  have hcomp2 : BastianiDiff.ContDiffOn ⊤
      ((e₀'.symm ≫ₕ e') ∘ ((e₀' ∘ f ∘ e₀.symm) ∘ (e.symm ≫ₕ e₀))) W :=
    htr2.comp hcomp1 hW_open (e₀'.symm ≫ₕ e').open_source hmaps2
  refine ⟨W, hW_open, mem_image_of_mem e hxV, hW_sub, hcomp2.congr hW_open ?_⟩
  rintro y ⟨z, hz, rfl⟩
  have hz_e := hV_sub_e hz; have hz_U := hV_sub_U hz
  change e' (f (e.symm (e z))) = e' (e₀'.symm (e₀' (f (e₀.symm (e₀ (e.symm (e z)))))))
  rw [e.left_inv hz_e, e₀.left_inv (hU_sub hz_U).1, e₀'.left_inv (hU_sub hz_U).2]

end IsSmoothAtlas

section IsSmoothOperations

/-- On topological vector spaces endowed with their canonical self-charts, `IsSmooth E F f` is
equivalent to global `BastianiDiff.ContDiff ⊤ f`. -/
theorem isSmooth_vectorSpace_iff {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [T2Space F] {f : E → F} :
    IsSmooth E F f ↔ BastianiDiff.ContDiff ⊤ f := by
  constructor
  · intro hf
    rw [BastianiDiff.contDiff_iff_contDiffOn_univ]
    refine bastiani_contDiffOn_of_open_cover isOpen_univ fun x _ ↦ ?_
    obtain ⟨_, U, hU_open, hxU, _, hU_cd⟩ := hf x
    exact ⟨U, hU_open, hxU, by simpa [chartAt_self_eq, Set.univ_inter] using hU_cd⟩
  · intro hf x
    exact ⟨hf.continuous.continuousAt, Set.univ, isOpen_univ, trivial, by simp, by
      simpa [chartAt_self_eq, BastianiDiff.contDiff_iff_contDiffOn_univ] using hf⟩

/-- The identity map on a smooth Fréchet manifold is smooth. -/
theorem IsSmooth.id {E M : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [TopologicalSpace M] [ChartedSpace E M] :
    IsSmooth E E (id : M → M) := by
  intro x; let e := chartAt E x
  refine ⟨continuousAt_id, e.source, e.open_source, mem_chart_source E x, by simp [e], ?_⟩
  have hopen : IsOpen (e '' e.source) := by rw [e.image_source_eq_target]; exact e.open_target
  exact (BastianiDiff.ContDiff.id (F := E)).contDiffOn.congr hopen fun y hy ↦ by
    rw [e.image_source_eq_target] at hy; exact e.right_inv hy

/-- Every constant map between smooth Fréchet manifolds is smooth. -/
theorem IsSmooth.const {E F M N : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N]
    [ChartedSpace F N] (c : N) : IsSmooth E F (fun _ : M ↦ c) := by
  intro x; let e := chartAt E x
  refine ⟨continuousAt_const, e.source, e.open_source, mem_chart_source E x,
    fun _ hy ↦ ⟨hy, mem_chart_source F c⟩, BastianiDiff.ContDiffOn.const (chartAt F c c)⟩

/-- Composition of two smooth maps between smooth Fréchet manifolds is smooth. -/
theorem IsSmooth.comp {E F G M N P : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [AddCommGroup G] [Module ℝ G]
    [TopologicalSpace G] [PolynormableSpace ℝ G] [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace F N] [TopologicalSpace P] [ChartedSpace G P]
    {f : M → N} {g : N → P} (hg : IsSmooth F G g) (hf : IsSmooth E F f) :
    IsSmooth E G (g ∘ f) := by
  have := PolynormableSpace.isTopologicalAddGroup ℝ G
  intro x
  obtain ⟨hf_cont, U, hU_open, hxU, hU_sub, hU_cd⟩ := hf x
  obtain ⟨hg_cont, V, hV_open, hfxV, hV_sub, hV_cd⟩ := hg (f x)
  let e := chartAt E x; let e' := chartAt F (f x); let e'' := chartAt G (g (f x))
  let U₀ : Set M := U ∩ f ⁻¹' V
  have hU₀_open : IsOpen U₀ := hU_open.inter (hf.continuous.isOpen_preimage _ hV_open)
  have hU₀_sub_e : U₀ ⊆ e.source := inter_subset_left.trans (hU_sub.trans inter_subset_left)
  refine ⟨hg_cont.comp hf_cont, U₀, hU₀_open, ⟨hxU, hfxV⟩,
    fun y hy ↦ ⟨hU₀_sub_e hy, (hV_sub hy.2).2⟩, ?_⟩
  have heU₀_open : IsOpen (e '' U₀) := (e.isOpen_image_iff_of_subset_source hU₀_sub_e).mpr hU₀_open
  have he'V_open : IsOpen (e' '' V) :=
    (e'.isOpen_image_iff_of_subset_source (hV_sub.trans inter_subset_left)).mpr hV_open
  have hmaps : MapsTo (e' ∘ f ∘ e.symm) (e '' U₀) (e' '' V) := by
    rintro y ⟨z, hz, rfl⟩
    change e' (f (e.symm (e z))) ∈ e' '' V
    rw [e.left_inv (hU₀_sub_e hz)]; exact mem_image_of_mem e' hz.2
  have hcomp := hV_cd.comp (hU_cd.mono (image_mono inter_subset_left)) heU₀_open he'V_open hmaps
  refine hcomp.congr heU₀_open ?_
  rintro y ⟨z, hz, rfl⟩
  change e'' (g (f (e.symm (e z)))) = e'' (g (e'.symm (e' (f (e.symm (e z))))))
  rw [e.left_inv (hU₀_sub_e hz), e'.left_inv (hU_sub hz.1).2]

/-- Binary product `(f, g) : M → N × P` of two smooth maps is smooth (into
`prodChartedSpaceDirect`). -/
theorem IsSmooth.prodMk {E F G M N P : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [ContinuousSMul ℝ G] [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace F N] [TopologicalSpace P] [ChartedSpace G P]
    {f : M → N} {g : M → P} (hf : IsSmooth E F f) (hg : IsSmooth E G g) :
    @IsSmooth E _ _ _ (F × G) _ _ _ _ M (N × P) _ _ _
      (prodChartedSpaceDirect (E := F) (F := G) N P) (fun x ↦ (f x, g x)) := by
  let instCS : ChartedSpace (F × G) (N × P) := prodChartedSpaceDirect (E := F) (F := G) N P
  intro x
  obtain ⟨hf_cont, U, hU_open, hxU, hU_sub, hU_cd⟩ := hf x
  obtain ⟨hg_cont, V, hV_open, hxV, hV_sub, hV_cd⟩ := hg x
  refine ⟨hf_cont.prodMk hg_cont, U ∩ V, hU_open.inter hV_open, ⟨hxU, hxV⟩,
    fun y hy ↦ ⟨(hU_sub hy.1).1, ⟨(hU_sub hy.1).2, (hV_sub hy.2).2⟩⟩, ?_⟩
  exact (hU_cd.mono (image_mono inter_subset_left)).prodMk
    (hV_cd.mono (image_mono inter_subset_right))

/-- First projection `Prod.fst : M × N → M` is smooth between product Fréchet manifolds. -/
theorem IsSmooth.fst {E F M N : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace F N] :
    @IsSmooth (E × F) _ _ _ E _ _ _ _ (M × N) M _
      (prodChartedSpaceDirect (E := E) (F := F) M N) _ _ (Prod.fst : M × N → M) := by
  let instCS : ChartedSpace (E × F) (M × N) := prodChartedSpaceDirect (E := E) (F := F) M N
  intro p; let e := chartAt E p.1; let e' := chartAt F p.2
  have hchart : chartAt (E × F) p = e.prod e' := rfl
  refine ⟨continuousAt_fst, e.source ×ˢ e'.source, e.open_source.prod e'.open_source,
    ⟨mem_chart_source E p.1, mem_chart_source F p.2⟩, fun q hq ↦ ⟨hq, hq.1⟩, ?_⟩
  have himg : (e.prod e') '' (e.source ×ˢ e'.source) = e.target ×ˢ e'.target := by
    rw [← OpenPartialHomeomorph.prod_source, (e.prod e').image_source_eq_target]; rfl
  have hopen : IsOpen ((e.prod e') '' (e.source ×ˢ e'.source)) := by
    rw [himg]; exact e.open_target.prod e'.open_target
  rw [hchart]
  exact (BastianiDiff.ContDiff.fst (F := E) (E := F)).contDiffOn.congr hopen fun y hy ↦ by
    rw [himg] at hy; exact e.right_inv hy.1

/-- Second projection `Prod.snd : M × N → N` is smooth between product Fréchet manifolds. -/
theorem IsSmooth.snd {E F M N : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace F N] :
    @IsSmooth (E × F) _ _ _ F _ _ _ _ (M × N) N _
      (prodChartedSpaceDirect (E := E) (F := F) M N) _ _ (Prod.snd : M × N → N) := by
  let instCS : ChartedSpace (E × F) (M × N) := prodChartedSpaceDirect (E := E) (F := F) M N
  intro p; let e := chartAt E p.1; let e' := chartAt F p.2
  have hchart : chartAt (E × F) p = e.prod e' := rfl
  refine ⟨continuousAt_snd, e.source ×ˢ e'.source, e.open_source.prod e'.open_source,
    ⟨mem_chart_source E p.1, mem_chart_source F p.2⟩, fun q hq ↦ ⟨hq, hq.2⟩, ?_⟩
  have himg : (e.prod e') '' (e.source ×ˢ e'.source) = e.target ×ˢ e'.target := by
    rw [← OpenPartialHomeomorph.prod_source, (e.prod e').image_source_eq_target]; rfl
  have hopen : IsOpen ((e.prod e') '' (e.source ×ˢ e'.source)) := by
    rw [himg]; exact e.open_target.prod e'.open_target
  rw [hchart]
  exact (BastianiDiff.ContDiff.snd (E := E) (F := F)).contDiffOn.congr hopen fun y hy ↦ by
    rw [himg] at hy; exact e'.right_inv hy.2

/-- Smoothness of a map into `M × N` is equivalent to smoothness of both projections. -/
theorem isSmooth_prod_iff {E F G M N P : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [PolynormableSpace ℝ F]
    [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] [PolynormableSpace ℝ G]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
    [TopologicalSpace P] [ChartedSpace G P] {h : M → N × P} :
    @IsSmooth E _ _ _ (F × G) _ _ _ _ M (N × P) _ _ _
        (prodChartedSpaceDirect (E := F) (F := G) N P) h ↔
      IsSmooth E F (fun x ↦ (h x).1) ∧ IsSmooth E G (fun x ↦ (h x).2) := by
  have := PolynormableSpace.isTopologicalAddGroup ℝ F
  have := PolynormableSpace.isTopologicalAddGroup ℝ G
  let instCS : ChartedSpace (F × G) (N × P) := prodChartedSpaceDirect (E := F) (F := G) N P
  refine ⟨fun hh ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ h1.prodMk h2⟩
  · exact IsSmooth.comp (IsSmooth.fst (E := F) (F := G) (M := N) (N := P)) hh
  · exact IsSmooth.comp (IsSmooth.snd (E := F) (F := G) (M := N) (N := P)) hh

end IsSmoothOperations

/-! ### Fréchet Lie algebras and Fréchet Lie groups -/

section FrechetLieAlgebraAndGroup

/-- A **Fréchet Lie algebra** over `ℝ` is a real Lie algebra equipped with a Fréchet uniform
structure whose Lie bracket `(x, y) ↦ ⁅x, y⁆` is jointly continuous. -/
class IsFrechetLieAlgebra (L : Type*) [LieRing L] [LieAlgebra ℝ L] [UniformSpace L] : Prop extends
    IsFrechetSpace ℝ L where
  /-- Joint continuity of the Lie bracket `L × L → L`. -/
  continuous_bracket : Continuous (fun p : L × L ↦ ⁅p.1, p.2⁆)

private noncomputable def bilinearDerivCLM {E₁ F₁ G₁ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [TopologicalSpace E₁]
    [AddCommGroup F₁] [Module ℝ F₁] [TopologicalSpace F₁]
    [AddCommGroup G₁] [Module ℝ G₁] [TopologicalSpace G₁] [IsTopologicalAddGroup G₁]
    (B : E₁ →ₗ[ℝ] F₁ →ₗ[ℝ] G₁) (hB : Continuous (fun p : E₁ × F₁ ↦ B p.1 p.2))
    (p : E₁ × F₁) : E₁ × F₁ →L[ℝ] G₁ where
  toLinearMap :=
    ((B.flip p.2).comp (LinearMap.fst ℝ E₁ F₁)) + ((B p.1).comp (LinearMap.snd ℝ E₁ F₁))
  cont :=
    (hB.comp (continuous_fst.prodMk continuous_const)).add
      (hB.comp (continuous_const.prodMk continuous_snd))

private theorem bilinearDerivCLM_apply {E₁ F₁ G₁ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [TopologicalSpace E₁]
    [AddCommGroup F₁] [Module ℝ F₁] [TopologicalSpace F₁]
    [AddCommGroup G₁] [Module ℝ G₁] [TopologicalSpace G₁] [IsTopologicalAddGroup G₁]
    (B : E₁ →ₗ[ℝ] F₁ →ₗ[ℝ] G₁) (hB : Continuous (fun p : E₁ × F₁ ↦ B p.1 p.2))
    (p v : E₁ × F₁) :
    bilinearDerivCLM B hB p v = B v.1 p.2 + B p.1 v.2 :=
  rfl

private theorem hasDirectionalDerivAt_continuous_bilinear {E₁ F₁ G₁ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [TopologicalSpace E₁]
    [AddCommGroup F₁] [Module ℝ F₁] [TopologicalSpace F₁]
    [AddCommGroup G₁] [Module ℝ G₁] [TopologicalSpace G₁] [IsTopologicalAddGroup G₁]
    [ContinuousSMul ℝ G₁]
    (B : E₁ →ₗ[ℝ] F₁ →ₗ[ℝ] G₁) (hB : Continuous (fun p : E₁ × F₁ ↦ B p.1 p.2)) (p : E₁ × F₁) :
    BastianiDiff.HasDirectionalDerivAt (fun q : E₁ × F₁ ↦ B q.1 q.2)
      (bilinearDerivCLM B hB p) p := by
  rw [BastianiDiff.hasDirectionalDerivAt_iff_tendsto]; intro v
  have hlin : (fun t : ℝ ↦ t⁻¹ • (B (p.1 + t • v.1) (p.2 + t • v.2) - B p.1 p.2)) =ᶠ[𝓝[≠] 0]
      (fun t : ℝ ↦ B v.1 p.2 + B p.1 v.2 + t • B v.1 v.2) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht0 : t ≠ 0)
    have h1 : B (p.1 + t • v.1) (p.2 + t • v.2) - B p.1 p.2 =
        t • (B v.1 p.2 + B p.1 v.2 + t • B v.1 v.2) := by
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_add]; abel
    rw [h1, inv_smul_smul₀ ht0]
  refine Tendsto.congr' hlin.symm ?_
  have hlim : Tendsto (fun t : ℝ ↦ B v.1 p.2 + B p.1 v.2 + t • B v.1 v.2) (𝓝[≠] 0)
      (𝓝 (B v.1 p.2 + B p.1 v.2 + (0 : ℝ) • B v.1 v.2)) :=
    tendsto_const_nhds.add ((tendsto_id.mono_left nhdsWithin_le_nhds).smul tendsto_const_nhds)
  rw [bilinearDerivCLM_apply]
  simpa only [zero_smul, add_zero] using hlim

private theorem contDiffOnNat_of_continuous_bilinear {E₁ F₁ G₁ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [TopologicalSpace E₁] [IsTopologicalAddGroup E₁]
    [ContinuousSMul ℝ E₁] [AddCommGroup F₁] [Module ℝ F₁] [TopologicalSpace F₁]
    [IsTopologicalAddGroup F₁] [ContinuousSMul ℝ F₁] [AddCommGroup G₁] [Module ℝ G₁]
    [TopologicalSpace G₁] [IsTopologicalAddGroup G₁] [ContinuousSMul ℝ G₁]
    (B : E₁ →ₗ[ℝ] F₁ →ₗ[ℝ] G₁) (hB : Continuous (fun p : E₁ × F₁ ↦ B p.1 p.2)) :
    ∀ m : ℕ, BastianiDiff.ContDiffOnNat m (fun p : E₁ × F₁ ↦ B p.1 p.2) Set.univ
  | 0 => BastianiDiff.contDiffOnNat_zero.mpr hB.continuousOn
  | m + 1 => by
    rw [BastianiDiff.contDiffOnNat_succ]
    refine ⟨hB.continuousOn, bilinearDerivCLM B hB,
      fun p _ ↦ hasDirectionalDerivAt_continuous_bilinear B hB p, ?_⟩
    have hB_cd : BastianiDiff.ContDiffOn (m : ℕ) (fun p : E₁ × F₁ ↦ B p.1 p.2) Set.univ :=
      BastianiDiff.contDiffOn_nat_iff.mpr (contDiffOnNat_of_continuous_bilinear B hB m)
    let A₁ : (E₁ × F₁) × (E₁ × F₁) →L[ℝ] E₁ × F₁ :=
      ((ContinuousLinearMap.fst ℝ E₁ F₁).comp
          (ContinuousLinearMap.snd ℝ (E₁ × F₁) (E₁ × F₁))).prod
        ((ContinuousLinearMap.snd ℝ E₁ F₁).comp
          (ContinuousLinearMap.fst ℝ (E₁ × F₁) (E₁ × F₁)))
    let A₂ : (E₁ × F₁) × (E₁ × F₁) →L[ℝ] E₁ × F₁ :=
      ((ContinuousLinearMap.fst ℝ E₁ F₁).comp
          (ContinuousLinearMap.fst ℝ (E₁ × F₁) (E₁ × F₁))).prod
        ((ContinuousLinearMap.snd ℝ E₁ F₁).comp
          (ContinuousLinearMap.snd ℝ (E₁ × F₁) (E₁ × F₁)))
    have hsum : BastianiDiff.ContDiffOn (m : ℕ)
        (fun x : (E₁ × F₁) × (E₁ × F₁) ↦ B (A₁ x).1 (A₁ x).2 + B (A₂ x).1 (A₂ x).2)
        Set.univ :=
      (hB_cd.comp_clm A₁ (mapsTo_univ _ _)).add (hB_cd.comp_clm A₂ (mapsTo_univ _ _))
    have hnat := BastianiDiff.contDiffOn_nat_iff.mp hsum
    have hfun_eq : (fun x : (E₁ × F₁) × (E₁ × F₁) ↦
        B (A₁ x).1 (A₁ x).2 + B (A₂ x).1 (A₂ x).2) =
        fun p : (E₁ × F₁) × (E₁ × F₁) ↦ bilinearDerivCLM B hB p.1 p.2 := rfl
    rw [hfun_eq, ← Set.univ_prod_univ] at hnat
    exact hnat

/-- The Lie bracket of every Fréchet Lie algebra is globally Bastiani $C^\infty$. -/
theorem IsFrechetLieAlgebra.contDiff_bracket {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [UniformSpace L] [hL : IsFrechetLieAlgebra L] :
    BastianiDiff.ContDiff ⊤ (fun p : L × L ↦ ⁅p.1, p.2⁆) := by
  have := hL.isUniformAddGroup
  rw [BastianiDiff.contDiff_iff_contDiffOn_univ, BastianiDiff.contDiffOn_top_iff]
  let B : L →ₗ[ℝ] L →ₗ[ℝ] L :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ⁅x, y⁆
          map_add' := fun y z ↦ lie_add x y z
          map_smul' := fun r y ↦ lie_smul r x y }
      map_add' := fun x₁ x₂ ↦ by ext y; exact add_lie x₁ x₂ y
      map_smul' := fun r x ↦ by ext y; exact smul_lie r x y }
  have hB : (fun p : L × L ↦ B p.1 p.2) = fun p : L × L ↦ ⁅p.1, p.2⁆ := rfl
  rw [← hB]
  exact contDiffOnNat_of_continuous_bilinear B hL.continuous_bracket

/-- Type synonym equipping any real Fréchet space `E` with the trivial (abelian) Lie bracket
`⁅x, y⁆ = 0`. -/
@[ext]
structure AbelianFrechetLie (E : Type*) where
  /-- Underlying vector in `E`. -/
  toVec : E

namespace AbelianFrechetLie

instance instZero {E : Type*} [Zero E] : Zero (AbelianFrechetLie E) := ⟨⟨0⟩⟩

instance instAdd {E : Type*} [Add E] : Add (AbelianFrechetLie E) :=
  ⟨fun x y ↦ ⟨x.toVec + y.toVec⟩⟩

instance instNeg {E : Type*} [Neg E] : Neg (AbelianFrechetLie E) := ⟨fun x ↦ ⟨-x.toVec⟩⟩

instance instSub {E : Type*} [Sub E] : Sub (AbelianFrechetLie E) :=
  ⟨fun x y ↦ ⟨x.toVec - y.toVec⟩⟩

instance instSMulNat {E : Type*} [SMul ℕ E] : SMul ℕ (AbelianFrechetLie E) :=
  ⟨fun n x ↦ ⟨n • x.toVec⟩⟩

instance instSMulInt {E : Type*} [SMul ℤ E] : SMul ℤ (AbelianFrechetLie E) :=
  ⟨fun n x ↦ ⟨n • x.toVec⟩⟩

@[simp] theorem toVec_zero {E : Type*} [Zero E] : (0 : AbelianFrechetLie E).toVec = 0 := rfl

@[simp] theorem toVec_add {E : Type*} [Add E] (x y : AbelianFrechetLie E) :
    (x + y).toVec = x.toVec + y.toVec := rfl

@[simp] theorem toVec_neg {E : Type*} [Neg E] (x : AbelianFrechetLie E) :
    (-x).toVec = -x.toVec := rfl

@[simp] theorem toVec_sub {E : Type*} [Sub E] (x y : AbelianFrechetLie E) :
    (x - y).toVec = x.toVec - y.toVec := rfl

instance instAddCommGroup {E : Type*} [AddCommGroup E] :
    AddCommGroup (AbelianFrechetLie E) :=
  Function.Injective.addCommGroup toVec (fun ⟨_⟩ ⟨_⟩ h ↦ congrArg mk h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule {E : Type*} [AddCommGroup E] [Module ℝ E] :
    Module ℝ (AbelianFrechetLie E) where
  smul r x := ⟨r • x.toVec⟩
  one_smul := fun ⟨_⟩ ↦ congrArg mk (one_smul ℝ _)
  mul_smul := fun r s ⟨_⟩ ↦ congrArg mk (mul_smul r s _)
  smul_zero r := by ext; exact smul_zero r
  smul_add := fun r ⟨_⟩ ⟨_⟩ ↦ congrArg mk (smul_add r _ _)
  add_smul := fun r s ⟨_⟩ ↦ congrArg mk (add_smul r s _)
  zero_smul := fun ⟨_⟩ ↦ by ext; exact zero_smul ℝ _

@[simp] theorem toVec_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    (r : ℝ) (x : AbelianFrechetLie E) : (r • x).toVec = r • x.toVec := rfl

instance instUniformSpace {E : Type*} [UniformSpace E] :
    UniformSpace (AbelianFrechetLie E) :=
  UniformSpace.comap AbelianFrechetLie.toVec inferInstance

instance instBracket {E : Type*} [AddCommGroup E] :
    Bracket (AbelianFrechetLie E) (AbelianFrechetLie E) := ⟨fun _ _ ↦ 0⟩

@[simp] theorem lie_eq {E : Type*} [AddCommGroup E] (x y : AbelianFrechetLie E) :
    ⁅x, y⁆ = 0 := rfl

instance instLieRing {E : Type*} [AddCommGroup E] : LieRing (AbelianFrechetLie E) where
  add_lie _ _ _ := (add_zero 0).symm
  lie_add _ _ _ := (add_zero 0).symm
  lie_self _ := rfl
  leibniz_lie _ _ _ := (add_zero 0).symm

instance instLieAlgebra {E : Type*} [AddCommGroup E] [Module ℝ E] :
    LieAlgebra ℝ (AbelianFrechetLie E) where
  lie_smul r _ _ := (smul_zero r).symm

instance instIsLieAbelian {E : Type*} [AddCommGroup E] :
    IsLieAbelian (AbelianFrechetLie E) where
  trivial _ _ := rfl

/-- Canonical continuous linear equivalence `AbelianFrechetLie E ≃L[ℝ] E`. -/
@[expose]
def toVecCLE (E : Type*) [AddCommGroup E] [Module ℝ E] [UniformSpace E] :
    AbelianFrechetLie E ≃L[ℝ] E where
  toFun := toVec
  invFun := mk
  left_inv := fun ⟨_⟩ ↦ rfl
  right_inv := fun _ ↦ rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

/-- Definitional evaluation of `AbelianFrechetLie.toVecCLE`. -/
@[simp, grind =]
theorem toVecCLE_apply {E : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    (x : AbelianFrechetLie E) : toVecCLE E x = x.toVec := rfl

/-- Definitional evaluation of `(AbelianFrechetLie.toVecCLE E).symm`. -/
@[simp, grind =]
theorem toVecCLE_symm_apply {E : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    (x : E) : (toVecCLE E).symm x = ⟨x⟩ := rfl

/-- Every real Fréchet space equipped with the trivial bracket is an abelian Fréchet Lie algebra. -/
instance instIsFrechetLieAlgebra {E : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [hE : IsFrechetSpace ℝ E] : IsFrechetLieAlgebra (AbelianFrechetLie E) := by
  have hind : IsUniformInducing (toVec : AbelianFrechetLie E → E) := ⟨rfl⟩
  have hequiv : AbelianFrechetLie E ≃ᵤ E :=
    { toFun := toVec, invFun := mk, left_inv := fun ⟨_⟩ ↦ rfl, right_inv := fun _ ↦ rfl,
      uniformContinuous_toFun := hind.uniformContinuous,
      uniformContinuous_invFun := hind.uniformContinuous_iff.mpr uniformContinuous_id }
  have hpol : PolynormableSpace ℝ (AbelianFrechetLie E) := (toVecCLE E).PolynormableSpace
  have huag : IsUniformAddGroup (AbelianFrechetLie E) := by
    have := hE.isUniformAddGroup
    exact ⟨hind.uniformContinuous_iff.mpr
      (uniformContinuous_sub.comp (hind.uniformContinuous.prodMap hind.uniformContinuous))⟩
  have hfc : FirstCountableTopology (AbelianFrechetLie E) := by
    have := hE.firstCountableTopology
    exact hequiv.toHomeomorph.isInducing.firstCountableTopology
  have ht2 : T2Space (AbelianFrechetLie E) := by
    have := hE.t2Space; exact hequiv.toHomeomorph.isEmbedding.t2Space
  have hcomp : CompleteSpace (AbelianFrechetLie E) := by
    have := hE.completeSpace; exact hequiv.completeSpace_iff.mpr this
  have hF : IsFrechetSpace ℝ (AbelianFrechetLie E) := ⟨hpol, huag, hfc, ht2, hcomp⟩
  exact ⟨continuous_const⟩

end AbelianFrechetLie

/-- A **Fréchet Lie group** modeled on a real Fréchet space `E` is a group `G` carrying a smooth
Fréchet manifold structure `IsSmoothFrechetManifold E G` such that the division map
`(a, b) ↦ a * b⁻¹` is Bastiani-smooth. -/
class IsFrechetLieGroup (E : Type*) [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [IsFrechetSpace ℝ E] (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace E G] : Prop
    extends IsSmoothFrechetManifold E G where
  /-- The group division map `(a, b) ↦ a * b⁻¹` is Bastiani-smooth on `G × G`. -/
  isSmooth_div :
    @IsSmooth (E × E) _ _ _ E _ _ _ _ (G × G) G _
      (prodChartedSpaceDirect (E := E) (F := E) G G) _ _ (fun p : G × G ↦ p.1 * p.2⁻¹)

section LieGroupOps

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E] [hE : IsFrechetSpace ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [hG : IsFrechetLieGroup E G]

/-- Inversion `g ↦ g⁻¹` on a Fréchet Lie group is Bastiani-smooth. -/
theorem IsFrechetLieGroup.isSmooth_inv : IsSmooth E E (fun g : G ↦ g⁻¹) := by
  have := hE.isUniformAddGroup
  let instCS : ChartedSpace (E × E) (G × G) := prodChartedSpaceDirect (E := E) (F := E) G G
  have h1 := (IsSmooth.const (E := E) (F := E) (M := G) (1 : G)).prodMk (IsSmooth.id (E := E))
  have hcomp := IsSmooth.comp hG.isSmooth_div h1
  simpa only [Function.comp_def, id_eq, one_mul] using hcomp

/-- Multiplication `(a, b) ↦ a * b` on a Fréchet Lie group is Bastiani-smooth. -/
theorem IsFrechetLieGroup.isSmooth_mul :
    @IsSmooth (E × E) _ _ _ E _ _ _ _ (G × G) G _
      (prodChartedSpaceDirect (E := E) (F := E) G G) _ _ (fun p : G × G ↦ p.1 * p.2) := by
  have := hE.isUniformAddGroup
  let instCS : ChartedSpace (E × E) (G × G) := prodChartedSpaceDirect (E := E) (F := E) G G
  have hinv_snd := IsSmooth.comp (IsFrechetLieGroup.isSmooth_inv (E := E) (G := G))
    (IsSmooth.snd (E := E) (F := E) (M := G) (N := G))
  have h1 := (IsSmooth.fst (E := E) (F := E) (M := G) (N := G)).prodMk hinv_snd
  have hcomp := IsSmooth.comp hG.isSmooth_div h1
  simpa only [Function.comp_def, inv_inv] using hcomp

/-- Left translation `x ↦ a * x` on a Fréchet Lie group is Bastiani-smooth. -/
theorem IsFrechetLieGroup.isSmooth_mul_left (a : G) : IsSmooth E E (fun x : G ↦ a * x) := by
  have := hE.isUniformAddGroup
  let instCS : ChartedSpace (E × E) (G × G) := prodChartedSpaceDirect (E := E) (F := E) G G
  have hcomp := IsSmooth.comp (F := E × E) (IsFrechetLieGroup.isSmooth_mul (E := E) (G := G))
    ((IsSmooth.const (E := E) (F := E) a).prodMk (IsSmooth.id (E := E)))
  simpa only [Function.comp_def, id_eq] using hcomp

/-- Right translation `x ↦ x * a` on a Fréchet Lie group is Bastiani-smooth. -/
theorem IsFrechetLieGroup.isSmooth_mul_right (a : G) : IsSmooth E E (fun x : G ↦ x * a) := by
  have := hE.isUniformAddGroup
  let instCS : ChartedSpace (E × E) (G × G) := prodChartedSpaceDirect (E := E) (F := E) G G
  have hcomp := IsSmooth.comp (F := E × E) (IsFrechetLieGroup.isSmooth_mul (E := E) (G := G))
    ((IsSmooth.id (E := E)).prodMk (IsSmooth.const (E := E) (F := E) a))
  simpa only [Function.comp_def, id_eq] using hcomp

include hG in
/-- Every Fréchet Lie group is a topological group. -/
theorem IsFrechetLieGroup.isTopologicalGroup : IsTopologicalGroup G where
  continuous_mul := by
    let instCS : ChartedSpace (E × E) (G × G) := prodChartedSpaceDirect (E := E) (F := E) G G
    exact (IsFrechetLieGroup.isSmooth_mul (E := E) (G := G)).continuous
  continuous_inv := (IsFrechetLieGroup.isSmooth_inv (E := E) (G := G)).continuous

end LieGroupOps

end FrechetLieAlgebraAndGroup

/-! ### Non-degenerate infinite-dimensional witness and sharpness counterexample -/

section Witnesses

/-- Infinite-dimensional non-normed positive witness: the additive Fréchet sequence space
`ℕ → ℝ` viewed multiplicatively as `Multiplicative (ℕ → ℝ)` (endowed with the induced product
topology) is a Fréchet Lie group modeled on the infinite-dimensional non-normed Fréchet space
`ℕ → ℝ`. -/
theorem isFrechetLieGroup_natPi_additive :
    let tG : TopologicalSpace (Multiplicative (ℕ → ℝ)) :=
      TopologicalSpace.induced Multiplicative.toAdd inferInstance
    let chart : @Homeomorph (Multiplicative (ℕ → ℝ)) (ℕ → ℝ) tG _ :=
      { toFun := Multiplicative.toAdd, invFun := Multiplicative.ofAdd,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        continuous_toFun := continuous_induced_dom,
        continuous_invFun := continuous_induced_rng.mpr continuous_id }
    let csG : @ChartedSpace (ℕ → ℝ) _ (Multiplicative (ℕ → ℝ)) tG :=
      chart.toOpenPartialHomeomorph.singletonChartedSpace rfl
    have : IsFrechetSpace ℝ ℝ := IsFrechetSpace.of_normed
    have hNat : IsFrechetSpace ℝ (ℕ → ℝ) := IsFrechetSpace.pi (𝕜 := ℝ) (E := fun _ : ℕ ↦ ℝ)
    @IsFrechetLieGroup (ℕ → ℝ) _ _ _ hNat (Multiplicative (ℕ → ℝ)) _ tG csG ∧
      ¬ Module.Finite ℝ (ℕ → ℝ) := by
  let tG : TopologicalSpace (Multiplicative (ℕ → ℝ)) :=
    TopologicalSpace.induced Multiplicative.toAdd inferInstance
  let chart : @Homeomorph (Multiplicative (ℕ → ℝ)) (ℕ → ℝ) tG _ :=
    { toFun := Multiplicative.toAdd, invFun := Multiplicative.ofAdd,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      continuous_toFun := continuous_induced_dom,
      continuous_invFun := continuous_induced_rng.mpr continuous_id }
  let csG : @ChartedSpace (ℕ → ℝ) _ (Multiplicative (ℕ → ℝ)) tG :=
    chart.toOpenPartialHomeomorph.singletonChartedSpace rfl
  have : IsFrechetSpace ℝ ℝ := IsFrechetSpace.of_normed
  have hNat : IsFrechetSpace ℝ (ℕ → ℝ) := IsFrechetSpace.pi (𝕜 := ℝ) (E := fun _ : ℕ ↦ ℝ)
  have huagNat := hNat.isUniformAddGroup
  have hmfld : @IsSmoothFrechetManifold (ℕ → ℝ) _ _ _ hNat (Multiplicative (ℕ → ℝ)) tG csG := by
    refine ⟨⟨fun {e e'} he he' ↦ ?_⟩⟩
    change e ∈ ({chart.toOpenPartialHomeomorph} : Set _) at he
    change e' ∈ ({chart.toOpenPartialHomeomorph} : Set _) at he'
    rw [mem_singleton_iff] at he he'; subst he; subst he'
    rw [mem_bastianiSmoothGroupoid_iff]
    have heq_id : (chart.toOpenPartialHomeomorph.symm ≫ₕ
        chart.toOpenPartialHomeomorph : (ℕ → ℝ) → (ℕ → ℝ)) = id :=
      funext fun x ↦ chart.apply_symm_apply x
    have hsymm_id : ((chart.toOpenPartialHomeomorph.symm ≫ₕ
        chart.toOpenPartialHomeomorph).symm : (ℕ → ℝ) → (ℕ → ℝ)) = id :=
      funext fun x ↦ chart.apply_symm_apply x
    simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      Homeomorph.toOpenPartialHomeomorph_target, OpenPartialHomeomorph.trans_target,
      OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.symm_target,
      preimage_univ, inter_self]
    rw [heq_id, hsymm_id]
    exact ⟨BastianiDiff.ContDiff.id.contDiffOn, BastianiDiff.ContDiff.id.contDiffOn⟩
  refine ⟨{ toIsSmoothFrechetManifold := hmfld, isSmooth_div := fun p ↦ ?_ }, fun _ ↦ ?_⟩
  · let instCS : ChartedSpace ((ℕ → ℝ) × (ℕ → ℝ))
        (Multiplicative (ℕ → ℝ) × Multiplicative (ℕ → ℝ)) :=
      prodChartedSpaceDirect (E := ℕ → ℝ) (F := ℕ → ℝ)
        (Multiplicative (ℕ → ℝ)) (Multiplicative (ℕ → ℝ))
    have hdiv_cont : @Continuous (Multiplicative (ℕ → ℝ) × Multiplicative (ℕ → ℝ))
        (Multiplicative (ℕ → ℝ)) (@instTopologicalSpaceProd _ _ tG tG) tG
        (fun q : Multiplicative (ℕ → ℝ) × Multiplicative (ℕ → ℝ) ↦ q.1 * q.2⁻¹) :=
      chart.symm.continuous.comp
        ((chart.continuous.comp continuous_fst).sub (chart.continuous.comp continuous_snd))
    have hchart_at : ∀ g : Multiplicative (ℕ → ℝ),
        @chartAt (ℕ → ℝ) _ (Multiplicative (ℕ → ℝ)) tG csG g = chart.toOpenPartialHomeomorph :=
      fun _ ↦ rfl
    refine ⟨hdiv_cont.continuousAt, Set.univ, isOpen_univ, trivial,
      by simp [prodChartedSpaceDirect_chartAt], ?_⟩
    have himg :
        @chartAt ((ℕ → ℝ) × (ℕ → ℝ)) _ (Multiplicative (ℕ → ℝ) × Multiplicative (ℕ → ℝ))
            (@instTopologicalSpaceProd _ _ tG tG) instCS p '' Set.univ = Set.univ := by
      rw [prodChartedSpaceDirect_chartAt, hchart_at, hchart_at]
      ext ⟨a, b⟩
      exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨(chart.symm a, chart.symm b), trivial, by simp⟩⟩
    rw [himg]
    have hfun_eq :
        (@chartAt (ℕ → ℝ) _ (Multiplicative (ℕ → ℝ)) tG csG (p.1 * p.2⁻¹) ∘
            (fun q : Multiplicative (ℕ → ℝ) × Multiplicative (ℕ → ℝ) ↦ q.1 * q.2⁻¹) ∘
            (@chartAt ((ℕ → ℝ) × (ℕ → ℝ)) _
              (Multiplicative (ℕ → ℝ) × Multiplicative (ℕ → ℝ))
              (@instTopologicalSpaceProd _ _ tG tG) instCS p).symm) =
          fun xy : (ℕ → ℝ) × (ℕ → ℝ) ↦ xy.1 - xy.2 := by
      rw [prodChartedSpaceDirect_chartAt, hchart_at, hchart_at]; funext xy; rfl
    rw [hfun_eq]
    exact (BastianiDiff.ContDiff.fst (F := ℕ → ℝ) (E := ℕ → ℝ)).contDiffOn.sub
      (BastianiDiff.ContDiff.snd (E := ℕ → ℝ) (F := ℕ → ℝ)).contDiffOn
  · exact Module.Finite.not_linearIndependent_of_infinite _ (Pi.linearIndependent_single_one ℕ ℝ)

/-- Sharpness separation: `abs : ℝ → ℝ` is continuous yet not `FrechetLie.IsSmooth ℝ ℝ`. -/
theorem not_isSmooth_abs_real :
    Continuous (abs : ℝ → ℝ) ∧ ¬ IsSmooth ℝ ℝ (abs : ℝ → ℝ) := by
  refine ⟨continuous_abs, fun h ↦ ?_⟩
  have htop : BastianiDiff.ContDiff ⊤ (abs : ℝ → ℝ) := isSmooth_vectorSpace_iff.mp h
  exact BastianiDiff.not_contDiff_one_abs.2
    (BastianiDiff.contDiff_iff_contDiffOn_univ.mpr
      ((BastianiDiff.contDiff_iff_contDiffOn_univ.mp htop).of_le le_top))

end Witnesses

end FrechetLie
