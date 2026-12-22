module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

import PaperLib.Topology.FixedPoint.AcuteAngleZero

/-!
# Carathéodory Maps and Measurable Implicit Root Selection

This module develops the theory of Carathéodory maps $g: \Omega \to X \to Y$ over arbitrary
(not necessarily complete) measurable spaces $(\Omega, \mathcal{F})$, establishing their
structural, algebraic, metric, and bilinear/inner-product closure properties; measurability of
compact attainment events $\{\omega \mid \exists x \in K,\; g(\omega, x) = y_0(\omega)\}$ without
completeness assumptions on $\mathcal{F}$; Borel and strong measurability of unique implicit roots
on $\sigma$-compact metric spaces and finite-dimensional real normed spaces; and global existence,
uniqueness, and measurability of roots of coercive strictly monotone Carathéodory operators on
finite-dimensional real inner product spaces.

## Main declarations

- `MeasureTheory.IsCaratheodoryMap`, `MeasureTheory.isCaratheodoryMap_def`,
  `MeasureTheory.isCaratheodoryMap_iff`: Carathéodory maps (continuous in the spatial argument for
  each $\omega$, measurable in $\omega$ for each spatial point) and their algebraic, metric,
  linear, bilinear, and inner-product closure properties.
- `MeasureTheory.IsCaratheodoryMap.measurableSet_exists_mem_eq_const`,
  `MeasureTheory.IsCaratheodoryMap.measurableSet_exists_mem_eq_zero`,
  `MeasureTheory.IsCaratheodoryMap.measurableSet_exists_mem_eq`: measurability of compact
  attainment events without completeness assumptions on the base measurable space.
- `MeasureTheory.uniqueRootSelector`, `MeasureTheory.uniqueRootSelector_def`,
  `MeasureTheory.IsCaratheodoryMap.measurable_of_eq_const_unique`,
  `MeasureTheory.IsCaratheodoryMap.measurable_of_eq_zero_unique`,
  `MeasureTheory.IsCaratheodoryMap.measurable_uniqueRootSelector`,
  `MeasureTheory.IsCaratheodoryMap.measurable_of_eq_unique`: measurability and strong
  measurability of unique implicit roots on $\sigma$-compact metric spaces and finite-dimensional
  real normed spaces.
- `MeasureTheory.exists_zero_of_inner_nonneg_on_sphere`,
  `MeasureTheory.existsUnique_zero_of_strictMono_of_inner_nonneg`,
  `MeasureTheory.IsCaratheodoryMap.existsUnique_zero_of_strictMono_coercive`,
  `MeasureTheory.IsCaratheodoryMap.measurable_root_of_strictMono_coercive`,
  `MeasureTheory.IsCaratheodoryMap.existsUnique_zero_of_quadratic_linear`,
  `MeasureTheory.IsCaratheodoryMap.measurable_root_of_quadratic_linear`,
  `MeasureTheory.IsCaratheodoryMap.existsUnique_zero_of_quadratic_bound`,
  `MeasureTheory.IsCaratheodoryMap.measurable_root_of_quadratic_bound`: existence, uniqueness, and
  measurability of roots of coercive strictly monotone Carathéodory maps on finite-dimensional
  real inner product spaces.

## Source correspondence

- module overview of Carathéodory operators and
  completeness-free implicit root selection.
- `MeasureTheory.IsCaratheodoryMap`,
  `MeasureTheory.isCaratheodoryMap_def`, `MeasureTheory.isCaratheodoryMap_iff`,
  `MeasureTheory.IsCaratheodoryMap.continuous_apply`,
  `MeasureTheory.IsCaratheodoryMap.measurable_apply`.
- `MeasureTheory.IsCaratheodoryMap.mono`,
  `MeasureTheory.IsCaratheodoryMap.comp_measurable`,
  `MeasureTheory.IsCaratheodoryMap.comp_continuous_right`,
  `MeasureTheory.IsCaratheodoryMap.comp_continuous_measurable`,
  `MeasureTheory.IsCaratheodoryMap.comp_continuous`,
  `MeasureTheory.IsCaratheodoryMap.comp₂_continuous`,
  `MeasureTheory.isCaratheodoryMap_of_measurable`,
  `MeasureTheory.isCaratheodoryMap_of_continuous`,
  `MeasureTheory.isCaratheodoryMap_const`, `MeasureTheory.isCaratheodoryMap_zero`,
  `MeasureTheory.IsCaratheodoryMap.add`, `MeasureTheory.IsCaratheodoryMap.neg`,
  `MeasureTheory.IsCaratheodoryMap.sub`, `MeasureTheory.IsCaratheodoryMap.smul`,
  `MeasureTheory.IsCaratheodoryMap.const_smul`, `MeasureTheory.isCaratheodoryMap_sum`,
  `MeasureTheory.IsCaratheodoryMap.dist_const`, `MeasureTheory.IsCaratheodoryMap.dist`,
  `MeasureTheory.IsCaratheodoryMap.norm`, `MeasureTheory.IsCaratheodoryMap.clm_comp`,
  `MeasureTheory.IsCaratheodoryMap.clm_eval`, `MeasureTheory.IsCaratheodoryMap.clm_apply₂`,
  `MeasureTheory.IsCaratheodoryMap.inner`, `MeasureTheory.IsCaratheodoryMap.measurable_uncurry`,
  `MeasureTheory.IsCaratheodoryMap.measurable_comp`.
- `MeasureTheory.isCaratheodoryMap_add_real`,
  `MeasureTheory.exists_isCaratheodoryMap`, `MeasureTheory.not_isCaratheodoryMap_indicator_zero`,
  `MeasureTheory.exists_not_isCaratheodoryMap`.
-
  `MeasureTheory.IsCaratheodoryMap.measurableSet_exists_mem_eq_const`,
  `MeasureTheory.IsCaratheodoryMap.measurableSet_exists_mem_eq_zero`,
  `MeasureTheory.IsCaratheodoryMap.measurableSet_exists_mem_eq`.
- `MeasureTheory.uniqueRootSelector`,
  `MeasureTheory.uniqueRootSelector_def`, `MeasureTheory.apply_uniqueRootSelector_eq_zero`,
  `MeasureTheory.eq_uniqueRootSelector_of_eq_zero`, `MeasureTheory.uniqueRootSelector_eq_iff`.
-
  `MeasureTheory.IsCaratheodoryMap.measurable_of_eq_const_unique`,
  `MeasureTheory.IsCaratheodoryMap.stronglyMeasurable_of_eq_const_unique`,
  `MeasureTheory.IsCaratheodoryMap.measurable_of_eq_zero_unique`,
  `MeasureTheory.IsCaratheodoryMap.stronglyMeasurable_of_eq_zero_unique`,
  `MeasureTheory.IsCaratheodoryMap.measurable_uniqueRootSelector`,
  `MeasureTheory.IsCaratheodoryMap.stronglyMeasurable_uniqueRootSelector`,
  `MeasureTheory.IsCaratheodoryMap.measurable_of_eq_unique`,
  `MeasureTheory.IsCaratheodoryMap.stronglyMeasurable_of_eq_unique`.
-
  `MeasureTheory.measurable_of_eq_zero_unique_of_finiteDimensional`,
  `MeasureTheory.stronglyMeasurable_of_eq_zero_unique_of_finiteDimensional`,
  `MeasureTheory.measurable_uniqueRootSelector_of_finiteDimensional`,
  `MeasureTheory.stronglyMeasurable_uniqueRootSelector_of_finiteDimensional`,
  `MeasureTheory.measurable_of_eq_unique_of_finiteDimensional`,
  `MeasureTheory.stronglyMeasurable_of_eq_unique_of_finiteDimensional`.
-
  `MeasureTheory.exists_zero_of_inner_nonneg_on_sphere`,
  `MeasureTheory.eq_of_strictMono_inner_of_eq_zero`,
  `MeasureTheory.existsUnique_zero_of_strictMono_of_inner_nonneg`.
-
  `MeasureTheory.IsCaratheodoryMap.existsUnique_zero_of_strictMono_coercive`,
  `MeasureTheory.IsCaratheodoryMap.measurable_root_of_strictMono_coercive`,
  `MeasureTheory.IsCaratheodoryMap.stronglyMeasurable_root_of_strictMono_coercive`,
  `MeasureTheory.norm_uniqueRootSelector_le_of_strictMono_of_inner_nonneg`,
  `MeasureTheory.exists_sphere_inner_nonneg_of_quadratic_linear_bound`,
  `MeasureTheory.exists_sphere_inner_nonneg_of_quadratic_bound`,
  `MeasureTheory.IsCaratheodoryMap.existsUnique_zero_of_quadratic_linear`,
  `MeasureTheory.IsCaratheodoryMap.measurable_root_of_quadratic_linear`,
  `MeasureTheory.IsCaratheodoryMap.stronglyMeasurable_root_of_quadratic_linear`,
  `MeasureTheory.IsCaratheodoryMap.existsUnique_zero_of_quadratic_bound`,
  `MeasureTheory.IsCaratheodoryMap.measurable_root_of_quadratic_bound`,
  `MeasureTheory.IsCaratheodoryMap.stronglyMeasurable_root_of_quadratic_bound`,
  `MeasureTheory.isCaratheodoryMap_sub_real`, `MeasureTheory.inner_sub_real_pos`,
  `MeasureTheory.quadratic_linear_le_inner_sub_real`, `MeasureTheory.existsUnique_sub_real`,
  `MeasureTheory.uniqueRootSelector_sub_real`,
  `MeasureTheory.measurable_uniqueRootSelector_sub_real`,
  `MeasureTheory.exists_coercive_strictMono_isCaratheodoryMap`.
-/

@[expose] public section

open Filter Set TopologicalSpace
open scoped Topology

namespace MeasureTheory

section CaratheodoryMap

/-- Let $(\Omega, \mathcal{F})$ be a measurable space, let $X$ be a topological space, and let $Y$
be a topological measurable space. A map $g : \Omega \to X \to Y$ is a Carathéodory map if
$x \mapsto g(\omega, x)$ is continuous for every $\omega \in \Omega$ and
$\omega \mapsto g(\omega, x)$ is measurable for every $x \in X$. -/
def IsCaratheodoryMap {Ω X Y : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] (g : Ω → X → Y) : Prop :=
  (∀ ω, Continuous (g ω)) ∧ ∀ x, Measurable (fun ω ↦ g ω x)

/-- Definitional formula for `MeasureTheory.IsCaratheodoryMap`. -/
lemma isCaratheodoryMap_def {Ω X Y : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] (g : Ω → X → Y) :
    IsCaratheodoryMap g = ((∀ ω, Continuous (g ω)) ∧ ∀ x, Measurable (fun ω ↦ g ω x)) :=
  rfl

/-- A map $g : \Omega \to X \to Y$ is Carathéodory if and only if every spatial section
$x \mapsto g(\omega, x)$ is continuous and every parameter section $\omega \mapsto g(\omega, x)$
is measurable. -/
@[simp, grind =]
lemma isCaratheodoryMap_iff {Ω X Y : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] {g : Ω → X → Y} :
    IsCaratheodoryMap g ↔ (∀ ω, Continuous (g ω)) ∧ ∀ x, Measurable (fun ω ↦ g ω x) :=
  Iff.rfl

/-- For a Carathéodory map $g : \Omega \to X \to Y$, every spatial section $x \mapsto g(\omega, x)$
is continuous. -/
lemma IsCaratheodoryMap.continuous_apply {Ω X Y : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] {g : Ω → X → Y} (hg : IsCaratheodoryMap g)
    (ω : Ω) : Continuous (g ω) :=
  hg.1 ω

/-- For a Carathéodory map $g : \Omega \to X \to Y$, every parameter section
$\omega \mapsto g(\omega, x)$ is measurable. -/
lemma IsCaratheodoryMap.measurable_apply {Ω X Y : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] {g : Ω → X → Y} (hg : IsCaratheodoryMap g)
    (x : X) : Measurable (fun ω ↦ g ω x) :=
  hg.2 x

/-- Monotonicity of `IsCaratheodoryMap` with respect to $\sigma$-algebras on $\Omega$. -/
protected lemma IsCaratheodoryMap.mono {Ω X Y : Type*} {m₁ m₂ : MeasurableSpace Ω}
    [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace Y] {g : Ω → X → Y}
    (hg : @IsCaratheodoryMap Ω X Y m₁ _ _ _ g) (hm : m₁ ≤ m₂) :
    @IsCaratheodoryMap Ω X Y m₂ _ _ _ g :=
  ⟨hg.1, fun x ↦ (hg.2 x).mono hm le_rfl⟩

/-- Precomposing a Carathéodory map in the parameter argument with a measurable map yields a
Carathéodory map. -/
lemma IsCaratheodoryMap.comp_measurable {Ω Ω' X Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    {g : Ω → X → Y} (hg : IsCaratheodoryMap g) {φ : Ω' → Ω} (hφ : Measurable φ) :
    IsCaratheodoryMap (fun ω' x ↦ g (φ ω') x) :=
  ⟨fun ω' ↦ hg.1 (φ ω'), fun x ↦ (hg.2 x).comp hφ⟩

/-- Precomposing a Carathéodory map in the spatial argument with a continuous map yields a
Carathéodory map. -/
lemma IsCaratheodoryMap.comp_continuous_right {Ω X X' Y : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y] [MeasurableSpace Y]
    {g : Ω → X → Y} (hg : IsCaratheodoryMap g) {ψ : X' → X} (hψ : Continuous ψ) :
    IsCaratheodoryMap (fun ω x' ↦ g ω (ψ x')) :=
  ⟨fun ω ↦ (hg.1 ω).comp hψ, fun x' ↦ hg.2 (ψ x')⟩

/-- Postcomposing a Carathéodory map with a continuous measurable map yields a Carathéodory map. -/
lemma IsCaratheodoryMap.comp_continuous_measurable {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [TopologicalSpace Z]
    [MeasurableSpace Z] {g : Ω → X → Y} (hg : IsCaratheodoryMap g) {Φ : Y → Z}
    (hΦ_cont : Continuous Φ) (hΦ_meas : Measurable Φ) :
    IsCaratheodoryMap (fun ω x ↦ Φ (g ω x)) :=
  ⟨fun ω ↦ hΦ_cont.comp (hg.1 ω), fun x ↦ hΦ_meas.comp (hg.2 x)⟩

/-- Postcomposing a Carathéodory map (where open sets of $Y$ are measurable) with a continuous map
into a Borel space $Z$ yields a Carathéodory map. -/
lemma IsCaratheodoryMap.comp_continuous {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z] {g : Ω → X → Y}
    (hg : IsCaratheodoryMap g) {Φ : Y → Z} (hΦ : Continuous Φ) :
    IsCaratheodoryMap (fun ω x ↦ Φ (g ω x)) :=
  hg.comp_continuous_measurable hΦ hΦ.measurable

/-- Composing two Carathéodory maps with a jointly continuous map $\Psi : Y_1 \to Y_2 \to Z$ into a
Borel space $Z$ yields a Carathéodory map whenever open sets in $Y_1, Y_2$ are measurable and either
$Y_1$ or $Y_2$ is second countable. -/
lemma IsCaratheodoryMap.comp₂_continuous {Ω X Y₁ Y₂ Z : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [TopologicalSpace Y₁] [MeasurableSpace Y₁] [OpensMeasurableSpace Y₁]
    [TopologicalSpace Y₂] [MeasurableSpace Y₂] [OpensMeasurableSpace Y₂]
    [SecondCountableTopologyEither Y₁ Y₂] [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {g₁ : Ω → X → Y₁} {g₂ : Ω → X → Y₂} (hg₁ : IsCaratheodoryMap g₁)
    (hg₂ : IsCaratheodoryMap g₂) {Ψ : Y₁ → Y₂ → Z}
    (hΨ : Continuous (fun p : Y₁ × Y₂ ↦ Ψ p.1 p.2)) :
    IsCaratheodoryMap (fun ω x ↦ Ψ (g₁ ω x) (g₂ ω x)) :=
  ⟨fun ω ↦ hΨ.comp ((hg₁.1 ω).prodMk (hg₂.1 ω)),
    fun x ↦ hΨ.measurable2 (hg₁.2 x) (hg₂.2 x)⟩

/-- Every spatially constant measurable map $(\omega, x) \mapsto f(\omega)$ is Carathéodory. -/
lemma isCaratheodoryMap_of_measurable {Ω X Y : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] {f : Ω → Y} (hf : Measurable f) :
    IsCaratheodoryMap (fun ω (_ : X) ↦ f ω) :=
  ⟨fun _ ↦ continuous_const, fun _ ↦ hf⟩

/-- Every parameter-independent continuous map $(\omega, x) \mapsto \psi(x)$ is Carathéodory. -/
lemma isCaratheodoryMap_of_continuous {Ω X Y : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] {ψ : X → Y} (hψ : Continuous ψ) :
    IsCaratheodoryMap (fun (_ : Ω) x ↦ ψ x) :=
  ⟨fun _ ↦ hψ, fun _ ↦ measurable_const⟩

/-- Every constant map $(\omega, x) \mapsto y_0$ is Carathéodory. -/
lemma isCaratheodoryMap_const {Ω X Y : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] (y₀ : Y) :
    IsCaratheodoryMap (fun (_ : Ω) (_ : X) ↦ y₀) :=
  isCaratheodoryMap_of_continuous continuous_const

/-- The identically zero map $(\omega, x) \mapsto 0$ is Carathéodory. -/
lemma isCaratheodoryMap_zero {Ω X Y : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [Zero Y] :
    IsCaratheodoryMap (fun (_ : Ω) (_ : X) ↦ (0 : Y)) :=
  isCaratheodoryMap_const 0

/-- Pointwise sum of two Carathéodory maps is Carathéodory. -/
protected lemma IsCaratheodoryMap.add {Ω X Y : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [Add Y] [ContinuousAdd Y] [MeasurableAdd₂ Y]
    {g₁ g₂ : Ω → X → Y} (hg₁ : IsCaratheodoryMap g₁) (hg₂ : IsCaratheodoryMap g₂) :
    IsCaratheodoryMap (fun ω x ↦ g₁ ω x + g₂ ω x) :=
  ⟨fun ω ↦ (hg₁.1 ω).add (hg₂.1 ω), fun x ↦ (hg₁.2 x).add (hg₂.2 x)⟩

/-- Pointwise negation of a Carathéodory map is Carathéodory. -/
protected lemma IsCaratheodoryMap.neg {Ω X Y : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [Neg Y] [ContinuousNeg Y] [MeasurableNeg Y]
    {g : Ω → X → Y} (hg : IsCaratheodoryMap g) :
    IsCaratheodoryMap (fun ω x ↦ -g ω x) :=
  ⟨fun ω ↦ (hg.1 ω).neg, fun x ↦ (hg.2 x).neg⟩

/-- Pointwise difference of two Carathéodory maps is Carathéodory. -/
protected lemma IsCaratheodoryMap.sub {Ω X Y : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [Sub Y] [ContinuousSub Y] [MeasurableSub₂ Y]
    {g₁ g₂ : Ω → X → Y} (hg₁ : IsCaratheodoryMap g₁) (hg₂ : IsCaratheodoryMap g₂) :
    IsCaratheodoryMap (fun ω x ↦ g₁ ω x - g₂ ω x) :=
  ⟨fun ω ↦ (hg₁.1 ω).sub (hg₂.1 ω), fun x ↦ (hg₁.2 x).sub (hg₂.2 x)⟩

/-- Pointwise scalar multiplication of a Carathéodory map by a measurable scalar function is
Carathéodory. -/
protected lemma IsCaratheodoryMap.smul {Ω X M Y : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    [TopologicalSpace M] [MeasurableSpace M] [TopologicalSpace Y] [MeasurableSpace Y]
    [SMul M Y] [ContinuousSMul M Y] [MeasurableSMul₂ M Y] {c : Ω → M} (hc : Measurable c)
    {g : Ω → X → Y} (hg : IsCaratheodoryMap g) :
    IsCaratheodoryMap (fun ω x ↦ c ω • g ω x) :=
  ⟨fun ω ↦ continuous_const.smul (hg.1 ω), fun x ↦ hc.smul (hg.2 x)⟩

/-- Pointwise scalar multiplication of a Carathéodory map by a constant scalar is Carathéodory. -/
protected lemma IsCaratheodoryMap.const_smul {Ω X M Y : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [TopologicalSpace M] [MeasurableSpace M] [TopologicalSpace Y]
    [MeasurableSpace Y] [SMul M Y] [ContinuousSMul M Y] [MeasurableSMul₂ M Y] (c₀ : M)
    {g : Ω → X → Y} (hg : IsCaratheodoryMap g) :
    IsCaratheodoryMap (fun ω x ↦ c₀ • g ω x) :=
  hg.smul measurable_const

/-- Finite sum of Carathéodory maps into an additive commutative monoid is Carathéodory. -/
lemma isCaratheodoryMap_sum {Ω X Y ι : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [AddCommMonoid Y] [ContinuousAdd Y]
    [MeasurableAdd₂ Y] {s : Finset ι} {g : ι → Ω → X → Y}
    (hg : ∀ i ∈ s, IsCaratheodoryMap (g i)) :
    IsCaratheodoryMap (fun ω x ↦ ∑ i ∈ s, g i ω x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (isCaratheodoryMap_zero : IsCaratheodoryMap (fun (_ : Ω) (_ : X) ↦ (0 : Y)))
  | @insert a s ha ih =>
    have ha_map : IsCaratheodoryMap (g a) := hg a (Finset.mem_insert_self a s)
    have hs_map : IsCaratheodoryMap (fun ω x ↦ ∑ i ∈ s, g i ω x) :=
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hsum : (fun ω x ↦ ∑ i ∈ insert a s, g i ω x) =
        fun ω x ↦ g a ω x + ∑ i ∈ s, g i ω x := by
      ext ω x
      exact Finset.sum_insert ha
    rw [hsum]
    exact ha_map.add hs_map

/-- Distance to a fixed point $(\omega, x) \mapsto d_Y(g(\omega, x), y_0)$ is Carathéodory. -/
protected lemma IsCaratheodoryMap.dist_const {Ω X Y : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {g : Ω → X → Y} (hg : IsCaratheodoryMap g) (y₀ : Y) :
    IsCaratheodoryMap (fun ω x ↦ dist (g ω x) y₀) :=
  hg.comp_continuous (continuous_id.dist continuous_const)

/-- Pairwise distance $(\omega, x) \mapsto d_Y(g_1(\omega, x), g_2(\omega, x))$ into a
second-countable pseudometric space is Carathéodory. -/
protected lemma IsCaratheodoryMap.dist {Ω X Y : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    [PseudoMetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {g₁ g₂ : Ω → X → Y} (hg₁ : IsCaratheodoryMap g₁) (hg₂ : IsCaratheodoryMap g₂) :
    IsCaratheodoryMap (fun ω x ↦ dist (g₁ ω x) (g₂ ω x)) :=
  hg₁.comp₂_continuous hg₂ continuous_dist

/-- Pointwise norm $(\omega, x) \mapsto \lVert g(\omega, x) \rVert$ is Carathéodory. -/
protected lemma IsCaratheodoryMap.norm {Ω X E : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    [SeminormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] {g : Ω → X → E}
    (hg : IsCaratheodoryMap g) :
    IsCaratheodoryMap (fun ω x ↦ ‖g ω x‖) :=
  hg.comp_continuous continuous_norm

/-- Postcomposition with a continuous linear map $T : E \toL[\mathbb{K}] F$ is Carathéodory. -/
protected lemma IsCaratheodoryMap.clm_comp {Ω X 𝕜 E F : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    [MeasurableSpace F] [BorelSpace F] {g : Ω → X → E} (hg : IsCaratheodoryMap g)
    (T : E →L[𝕜] F) :
    IsCaratheodoryMap (fun ω x ↦ T (g ω x)) :=
  hg.comp_continuous T.continuous

/-- Evaluation of a continuous-linear-operator-valued Carathéodory map on a Carathéodory map is
Carathéodory whenever either $E \toL[\mathbb{K}] F$ or $E$ is second countable. -/
protected lemma IsCaratheodoryMap.clm_eval {Ω X 𝕜 E F : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    [MeasurableSpace F] [BorelSpace F] [MeasurableSpace (E →L[𝕜] F)]
    [OpensMeasurableSpace (E →L[𝕜] F)] [SecondCountableTopologyEither (E →L[𝕜] F) E]
    {L : Ω → X → E →L[𝕜] F} {g : Ω → X → E} (hL : IsCaratheodoryMap L)
    (hg : IsCaratheodoryMap g) :
    IsCaratheodoryMap (fun ω x ↦ L ω x (g ω x)) :=
  hL.comp₂_continuous hg (continuous_fst.clm_apply continuous_snd)

/-- Continuous bilinear pairing of two Carathéodory maps is Carathéodory whenever either factor is
second countable. -/
protected lemma IsCaratheodoryMap.clm_apply₂ {Ω X 𝕜 E₁ E₂ F : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E₁]
    [NormedSpace 𝕜 E₁] [MeasurableSpace E₁] [OpensMeasurableSpace E₁] [SeminormedAddCommGroup E₂]
    [NormedSpace 𝕜 E₂] [MeasurableSpace E₂] [OpensMeasurableSpace E₂]
    [SecondCountableTopologyEither E₁ E₂] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    [MeasurableSpace F] [BorelSpace F] (B : E₁ →L[𝕜] E₂ →L[𝕜] F) {g₁ : Ω → X → E₁}
    {g₂ : Ω → X → E₂} (hg₁ : IsCaratheodoryMap g₁) (hg₂ : IsCaratheodoryMap g₂) :
    IsCaratheodoryMap (fun ω x ↦ B (g₁ ω x) (g₂ ω x)) :=
  hg₁.comp₂_continuous (Ψ := fun x₁ x₂ ↦ B x₁ x₂) hg₂
    ((B.continuous.comp continuous_fst).clm_apply continuous_snd)

/-- Real inner-product pairing of two Carathéodory maps into a second-countable real inner product
space is Carathéodory. -/
protected lemma IsCaratheodoryMap.inner {Ω X E : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {g₁ g₂ : Ω → X → E}
    (hg₁ : IsCaratheodoryMap g₁) (hg₂ : IsCaratheodoryMap g₂) :
    IsCaratheodoryMap (fun ω x ↦ inner ℝ (g₁ ω x) (g₂ ω x)) :=
  hg₁.comp₂_continuous hg₂ continuous_inner

/-- On a second-countable metrizable space $X$ with measurable open sets, every Carathéodory map
into a pseudometrizable Borel space $Y$ is jointly measurable on $\Omega \times X$. -/
theorem IsCaratheodoryMap.measurable_uncurry {Ω X Y : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [MetrizableSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [PseudoMetrizableSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {g : Ω → X → Y} (hg : IsCaratheodoryMap g) :
    Measurable (Function.uncurry g) :=
  (measurable_uncurry_of_continuous_of_measurable hg.1 hg.2).comp measurable_swap

/-- Nemytskii superposition measurability: for a Carathéodory map $g : \Omega \to X \to Y$ on a
second-countable metrizable space $X$ with measurable open sets into a pseudometrizable Borel space
$Y$ and a measurable map $u : \Omega \to X$, $\omega \mapsto g(\omega, u(\omega))$ is measurable. -/
theorem IsCaratheodoryMap.measurable_comp {Ω X Y : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [MetrizableSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [PseudoMetrizableSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {g : Ω → X → Y} (hg : IsCaratheodoryMap g) {u : Ω → X} (hu : Measurable u) :
    Measurable (fun ω ↦ g ω (u ω)) :=
  hg.measurable_uncurry.comp (measurable_id.prodMk hu)

/-- On $\mathbb{R}$ equipped with its standard Euclidean topology and Borel $\sigma$-algebra,
$(\omega, x) \mapsto \omega + x$ is a Carathéodory map. -/
theorem isCaratheodoryMap_add_real :
    IsCaratheodoryMap (fun ω x : ℝ ↦ ω + x) :=
  (isCaratheodoryMap_of_measurable measurable_id).add
    (isCaratheodoryMap_of_continuous continuous_id)

/-- Positive witness: there exists a Carathéodory map $\mathbb{R} \to \mathbb{R} \to \mathbb{R}$. -/
theorem exists_isCaratheodoryMap :
    ∃ g : ℝ → ℝ → ℝ, IsCaratheodoryMap g :=
  ⟨fun ω x ↦ ω + x, isCaratheodoryMap_add_real⟩

/-- On $\mathbb{R}$ equipped with its standard Euclidean topology and Borel $\sigma$-algebra, the
spatial singleton indicator $(\omega, x) \mapsto \mathbf{1}_{\{0\}}(x)$ is not a Carathéodory map.
-/
theorem not_isCaratheodoryMap_indicator_zero :
    ¬ IsCaratheodoryMap (fun (_ : ℝ) (x : ℝ) ↦ ({0} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) x) := by
  intro hg
  have hcomp := ((hg.continuous_apply 0).tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hzero : (fun n : ℕ ↦ ({0} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) (1 / ((n : ℝ) + 1))) =
      fun _ ↦ (0 : ℝ) := by
    ext n
    exact Set.indicator_of_notMem
      (one_div_ne_zero (by positivity) : (1 / ((n : ℝ) + 1) : ℝ) ≠ 0) (fun _ ↦ (1 : ℝ))
  rw [Function.comp_def, hzero, Set.indicator_of_mem (Set.mem_singleton 0) (fun _ ↦ (1 : ℝ))]
    at hcomp
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hcomp)

/-- Negative witness: there exists a map $\mathbb{R} \to \mathbb{R} \to \mathbb{R}$ that is not a
Carathéodory map. -/
theorem exists_not_isCaratheodoryMap :
    ∃ g : ℝ → ℝ → ℝ, ¬ IsCaratheodoryMap g :=
  ⟨fun _ x ↦ ({0} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) x, not_isCaratheodoryMap_indicator_zero⟩

end CaratheodoryMap

section CompactAttainment

/-- **Compact Attainment Measurability Without Completeness**: over an arbitrary measurable space
$(\Omega, \mathcal{F})$, for a compact subset $K$ of a pseudometrizable space $X$, a metric space
$Y$ with measurable open sets, a Carathéodory map $g : \Omega \to X \to Y$, and $c \in Y$, the
attainment event $\{\omega \in \Omega \mid \exists x \in K,\; g(\omega, x) = c\}$ is measurable. -/
theorem IsCaratheodoryMap.measurableSet_exists_mem_eq_const {Ω X Y : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [PseudoMetrizableSpace X] [MetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {g : Ω → X → Y} (hg : IsCaratheodoryMap g) {K : Set X}
    (hK : IsCompact K) (c : Y) :
    MeasurableSet {ω : Ω | ∃ x ∈ K, g ω x = c} := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  · have : Nonempty K := hKne.to_subtype
    have : SeparableSpace K := hK.isSeparable.separableSpace
    obtain ⟨d, hd⟩ := exists_dense_seq K
    have h_eq : {ω : Ω | ∃ x ∈ K, g ω x = c} =
        ⋂ n : ℕ, ⋃ k : ℕ, (fun ω ↦ g ω (d k)) ⁻¹' Metric.ball c (1 / ((n : ℝ) + 1)) := by
      ext ω
      simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, mem_preimage, Metric.mem_ball]
      constructor
      · rintro ⟨x, hxK, hgx⟩ n
        let U : Set K := (fun z : K ↦ g ω z) ⁻¹' Metric.ball c (1 / ((n : ℝ) + 1))
        have hU_open : IsOpen U :=
          Metric.isOpen_ball.preimage ((hg.continuous_apply ω).comp continuous_subtypeVal)
        have hxU : (⟨x, hxK⟩ : K) ∈ U := by
          simp only [U, mem_preimage, Metric.mem_ball, hgx, dist_self]
          positivity
        exact hd.exists_mem_open hU_open ⟨⟨x, hxK⟩, hxU⟩
      · intro happrox
        choose k hk using happrox
        obtain ⟨x, hxK, φ, hφ_mono, hφ_lim⟩ := hK.isSeqCompact fun n ↦ (d (k n)).property
        refine ⟨x, hxK, ?_⟩
        have hg_lim : Tendsto (fun j ↦ dist (g ω (d (k (φ j)))) c) atTop (𝓝 (dist (g ω x) c)) :=
          (((hg.continuous_apply ω).tendsto x).comp hφ_lim).dist tendsto_const_nhds
        have h_zero : Tendsto (fun j ↦ dist (g ω (d (k (φ j)))) c) atTop (𝓝 0) :=
          squeeze_zero (fun _ ↦ dist_nonneg) (fun j ↦ (hk (φ j)).le)
            ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop)
        exact dist_eq_zero.mp (tendsto_nhds_unique hg_lim h_zero)
    rw [h_eq]
    exact MeasurableSet.iInter fun n ↦
      MeasurableSet.iUnion fun k ↦ hg.measurable_apply (d k) Metric.isOpen_ball.measurableSet

/-- Zero-attainment specialization of `IsCaratheodoryMap.measurableSet_exists_mem_eq_const`. -/
theorem IsCaratheodoryMap.measurableSet_exists_mem_eq_zero {Ω X Y : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [PseudoMetrizableSpace X] [MetricSpace Y] [Zero Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {g : Ω → X → Y} (hg : IsCaratheodoryMap g) {K : Set X}
    (hK : IsCompact K) :
    MeasurableSet {ω : Ω | ∃ x ∈ K, g ω x = 0} :=
  hg.measurableSet_exists_mem_eq_const hK 0

/-- Moving-target compact attainment measurability: when $Y$ is a second-countable metric space with
measurable open sets and $y_0 : \Omega \to Y$ is measurable,
$\{\omega \in \Omega \mid \exists x \in K,\; g(\omega, x) = y_0(\omega)\}$ is measurable. -/
theorem IsCaratheodoryMap.measurableSet_exists_mem_eq {Ω X Y : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [PseudoMetrizableSpace X] [MetricSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {g : Ω → X → Y} (hg : IsCaratheodoryMap g)
    {K : Set X} (hK : IsCompact K) {y₀ : Ω → Y} (hy₀ : Measurable y₀) :
    MeasurableSet {ω : Ω | ∃ x ∈ K, g ω x = y₀ ω} := by
  have hdist : IsCaratheodoryMap (fun ω x ↦ dist (g ω x) (y₀ ω)) :=
    hg.dist (isCaratheodoryMap_of_measurable hy₀)
  have hset : {ω : Ω | ∃ x ∈ K, g ω x = y₀ ω} =
      {ω : Ω | ∃ x ∈ K, dist (g ω x) (y₀ ω) = 0} := by
    ext ω
    simp only [mem_ofPred_eq, dist_eq_zero]
  rw [hset]
  exact hdist.measurableSet_exists_mem_eq_zero hK

end CompactAttainment

section UniqueRootSelector

/-- Let $g : \Omega \to X \to Y$ admit a unique zero $x \in X$ with $g(\omega, x) = 0$ for every
$\omega \in \Omega$. The *unique root selector* assigns to each $\omega \in \Omega$ that unique
zero. -/
noncomputable def uniqueRootSelector {Ω X Y : Type*} [Zero Y] (g : Ω → X → Y)
    (h : ∀ ω, ∃! x : X, g ω x = 0) (ω : Ω) : X :=
  (h ω).choose

/-- Definitional formula for `MeasureTheory.uniqueRootSelector`. -/
lemma uniqueRootSelector_def {Ω X Y : Type*} [Zero Y] (g : Ω → X → Y)
    (h : ∀ ω, ∃! x : X, g ω x = 0) (ω : Ω) :
    uniqueRootSelector g h ω = (h ω).choose :=
  rfl

/-- At every $\omega \in \Omega$, `uniqueRootSelector` satisfies $g(\omega, u(\omega)) = 0$. -/
lemma apply_uniqueRootSelector_eq_zero {Ω X Y : Type*} [Zero Y] (g : Ω → X → Y)
    (h : ∀ ω, ∃! x : X, g ω x = 0) (ω : Ω) :
    g ω (uniqueRootSelector g h ω) = 0 :=
  (h ω).choose_spec.1

/-- Any $x \in X$ satisfying $g(\omega, x) = 0$ equals `uniqueRootSelector` at $\omega$. -/
lemma eq_uniqueRootSelector_of_eq_zero {Ω X Y : Type*} [Zero Y] {g : Ω → X → Y}
    (h : ∀ ω, ∃! x : X, g ω x = 0) {ω : Ω} {x : X} (hx : g ω x = 0) :
    x = uniqueRootSelector g h ω :=
  (h ω).choose_spec.2 x hx

/-- For every $\omega \in \Omega$ and $x \in X$, `uniqueRootSelector g h ω = x` iff
$g(\omega, x) = 0$. -/
lemma uniqueRootSelector_eq_iff {Ω X Y : Type*} [Zero Y] {g : Ω → X → Y}
    (h : ∀ ω, ∃! x : X, g ω x = 0) {ω : Ω} {x : X} :
    uniqueRootSelector g h ω = x ↔ g ω x = 0 :=
  ⟨fun hx ↦ hx ▸ apply_uniqueRootSelector_eq_zero g h ω,
   fun hx ↦ (eq_uniqueRootSelector_of_eq_zero h hx).symm⟩

end UniqueRootSelector

section SigmaCompactRootMeasurability

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MetricSpace X] [SigmaCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [MetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]

/-- **Measurability of Unique Implicit Roots on $\sigma$-Compact Metric Spaces**: if $X$ is a
$\sigma$-compact Borel metric space, $Y$ is a metric space with measurable open sets,
$g : \Omega \to X \to Y$ is Carathéodory, and $u(\omega)$ is the unique solution of
$g(\omega, x) = c$ for every $\omega \in \Omega$, then $u$ is measurable. -/
theorem IsCaratheodoryMap.measurable_of_eq_const_unique {g : Ω → X → Y} (hg : IsCaratheodoryMap g)
    {c : Y} {u : Ω → X} (hu_root : ∀ ω, g ω (u ω) = c)
    (hu_uniq : ∀ ω x, g ω x = c → x = u ω) :
    Measurable u := by
  refine measurable_of_isClosed fun F hF ↦ ?_
  have hpre : u ⁻¹' F =
      ⋃ m : ℕ, {ω : Ω | ∃ x ∈ F ∩ compactCovering X m, g ω x = c} := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_ofPred_eq, mem_inter_iff]
    refine ⟨fun huF ↦ ?_, fun ⟨_, x, ⟨hxF, _⟩, hgx⟩ ↦ hu_uniq ω x hgx ▸ hxF⟩
    obtain ⟨m, hm⟩ := exists_mem_compactCovering (u ω)
    exact ⟨m, u ω, ⟨huF, hm⟩, hu_root ω⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun m ↦
    hg.measurableSet_exists_mem_eq_const ((isCompact_compactCovering X m).inter_left hF) c

/-- Strong measurability of the unique implicit solution of $g(\omega, x) = c$ on a
$\sigma$-compact Borel metric space. -/
theorem IsCaratheodoryMap.stronglyMeasurable_of_eq_const_unique {g : Ω → X → Y}
    (hg : IsCaratheodoryMap g) {c : Y} {u : Ω → X} (hu_root : ∀ ω, g ω (u ω) = c)
    (hu_uniq : ∀ ω x, g ω x = c → x = u ω) :
    StronglyMeasurable u :=
  (hg.measurable_of_eq_const_unique hu_root hu_uniq).stronglyMeasurable

/-- Measurability of the unique zero $u : \Omega \to X$ of $g(\omega, \cdot) = 0$ on a
$\sigma$-compact Borel metric space. -/
theorem IsCaratheodoryMap.measurable_of_eq_zero_unique [Zero Y] {g : Ω → X → Y}
    (hg : IsCaratheodoryMap g) {u : Ω → X} (hu_root : ∀ ω, g ω (u ω) = 0)
    (hu_uniq : ∀ ω x, g ω x = 0 → x = u ω) :
    Measurable u :=
  hg.measurable_of_eq_const_unique hu_root hu_uniq

/-- Strong measurability of the unique zero $u : \Omega \to X$ of $g(\omega, \cdot) = 0$ on a
$\sigma$-compact Borel metric space. -/
theorem IsCaratheodoryMap.stronglyMeasurable_of_eq_zero_unique [Zero Y] {g : Ω → X → Y}
    (hg : IsCaratheodoryMap g) {u : Ω → X} (hu_root : ∀ ω, g ω (u ω) = 0)
    (hu_uniq : ∀ ω x, g ω x = 0 → x = u ω) :
    StronglyMeasurable u :=
  (hg.measurable_of_eq_zero_unique hu_root hu_uniq).stronglyMeasurable

/-- Measurability of `uniqueRootSelector` for a Carathéodory map on a $\sigma$-compact Borel metric
space. -/
theorem IsCaratheodoryMap.measurable_uniqueRootSelector [Zero Y] {g : Ω → X → Y}
    (hg : IsCaratheodoryMap g) (h : ∀ ω, ∃! x : X, g ω x = 0) :
    Measurable (uniqueRootSelector g h) :=
  hg.measurable_of_eq_zero_unique (apply_uniqueRootSelector_eq_zero g h)
    fun _ _ hx ↦ eq_uniqueRootSelector_of_eq_zero h hx

/-- Strong measurability of `uniqueRootSelector` for a Carathéodory map on a $\sigma$-compact Borel
metric space. -/
theorem IsCaratheodoryMap.stronglyMeasurable_uniqueRootSelector [Zero Y] {g : Ω → X → Y}
    (hg : IsCaratheodoryMap g) (h : ∀ ω, ∃! x : X, g ω x = 0) :
    StronglyMeasurable (uniqueRootSelector g h) :=
  (hg.measurable_uniqueRootSelector h).stronglyMeasurable

/-- Moving-target unique implicit root measurability on a $\sigma$-compact Borel metric space $X$
into a second-countable metric space $Y$. -/
theorem IsCaratheodoryMap.measurable_of_eq_unique [SecondCountableTopology Y] {g : Ω → X → Y}
    (hg : IsCaratheodoryMap g) {y₀ : Ω → Y} (hy₀ : Measurable y₀) {u : Ω → X}
    (hu_root : ∀ ω, g ω (u ω) = y₀ ω) (hu_uniq : ∀ ω x, g ω x = y₀ ω → x = u ω) :
    Measurable u :=
  (hg.dist (isCaratheodoryMap_of_measurable hy₀)).measurable_of_eq_zero_unique
    (fun ω ↦ dist_eq_zero.mpr (hu_root ω)) fun ω x hx ↦ hu_uniq ω x (dist_eq_zero.mp hx)

/-- Strong measurability of the unique solution of $g(\omega, x) = y_0(\omega)$ on a
$\sigma$-compact Borel metric space. -/
theorem IsCaratheodoryMap.stronglyMeasurable_of_eq_unique [SecondCountableTopology Y]
    {g : Ω → X → Y}
    (hg : IsCaratheodoryMap g) {y₀ : Ω → Y} (hy₀ : Measurable y₀) {u : Ω → X}
    (hu_root : ∀ ω, g ω (u ω) = y₀ ω) (hu_uniq : ∀ ω x, g ω x = y₀ ω → x = u ω) :
    StronglyMeasurable u :=
  (hg.measurable_of_eq_unique hy₀ hu_root hu_uniq).stronglyMeasurable

end SigmaCompactRootMeasurability

section FiniteDimensionalNormedRootMeasurability

variable {Ω V Y : Type*} [MeasurableSpace Ω] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [MetricSpace Y] [MeasurableSpace Y]
  [OpensMeasurableSpace Y]

/-- Unique implicit zero measurability on a finite-dimensional real normed space $V$. -/
theorem measurable_of_eq_zero_unique_of_finiteDimensional [Zero Y] {g : Ω → V → Y}
    (hg : IsCaratheodoryMap g) {u : Ω → V} (hu_root : ∀ ω, g ω (u ω) = 0)
    (hu_uniq : ∀ ω v, g ω v = 0 → v = u ω) : Measurable u :=
  hg.measurable_of_eq_zero_unique hu_root hu_uniq

/-- Strong measurability of the unique implicit zero on a finite-dimensional real normed space $V$.
-/
theorem stronglyMeasurable_of_eq_zero_unique_of_finiteDimensional [Zero Y] {g : Ω → V → Y}
    (hg : IsCaratheodoryMap g) {u : Ω → V} (hu_root : ∀ ω, g ω (u ω) = 0)
    (hu_uniq : ∀ ω v, g ω v = 0 → v = u ω) : StronglyMeasurable u :=
  hg.stronglyMeasurable_of_eq_zero_unique hu_root hu_uniq

/-- Measurability of `uniqueRootSelector` on a finite-dimensional real normed space $V$. -/
theorem measurable_uniqueRootSelector_of_finiteDimensional [Zero Y] {g : Ω → V → Y}
    (hg : IsCaratheodoryMap g) (h : ∀ ω, ∃! v : V, g ω v = 0) :
    Measurable (uniqueRootSelector g h) :=
  hg.measurable_uniqueRootSelector h

/-- Strong measurability of `uniqueRootSelector` on a finite-dimensional real normed space $V$. -/
theorem stronglyMeasurable_uniqueRootSelector_of_finiteDimensional [Zero Y] {g : Ω → V → Y}
    (hg : IsCaratheodoryMap g) (h : ∀ ω, ∃! v : V, g ω v = 0) :
    StronglyMeasurable (uniqueRootSelector g h) :=
  hg.stronglyMeasurable_uniqueRootSelector h

/-- Moving-target unique implicit root measurability on a finite-dimensional real normed space $V$.
-/
theorem measurable_of_eq_unique_of_finiteDimensional [SecondCountableTopology Y] {g : Ω → V → Y}
    (hg : IsCaratheodoryMap g) {y₀ : Ω → Y} (hy₀ : Measurable y₀) {u : Ω → V}
    (hu_root : ∀ ω, g ω (u ω) = y₀ ω) (hu_uniq : ∀ ω v, g ω v = y₀ ω → v = u ω) :
    Measurable u :=
  hg.measurable_of_eq_unique hy₀ hu_root hu_uniq

/-- Strong measurability of moving-target unique implicit roots on a finite-dimensional real normed
space $V$. -/
theorem stronglyMeasurable_of_eq_unique_of_finiteDimensional [SecondCountableTopology Y]
    {g : Ω → V → Y} (hg : IsCaratheodoryMap g) {y₀ : Ω → Y} (hy₀ : Measurable y₀) {u : Ω → V}
    (hu_root : ∀ ω, g ω (u ω) = y₀ ω) (hu_uniq : ∀ ω v, g ω v = y₀ ω → v = u ω) :
    StronglyMeasurable u :=
  hg.stronglyMeasurable_of_eq_unique hy₀ hu_root hu_uniq

end FiniteDimensionalNormedRootMeasurability

section CoerciveStrictlyMonotoneRoot

/-- **Non-Strict Acute-Angle Zero Theorem**: on a finite-dimensional real inner product space $V$,
if $P : V \to V$ is continuous, $R > 0$, and $\langle P(v), v \rangle_{\mathbb{R}} \ge 0$ for all
$v \in V$ with $\lVert v \rVert = R$, then there exists $v \in V$ with $\lVert v \rVert \le R$ and
$P(v) = 0$. -/
theorem exists_zero_of_inner_nonneg_on_sphere {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : V → V} (hP : Continuous P) {R : ℝ}
    (hR : 0 < R) (hnonneg : ∀ v : V, ‖v‖ = R → 0 ≤ inner ℝ (P v) v) :
    ∃ v : V, ‖v‖ ≤ R ∧ P v = 0 := by
  have hex : ∀ n : ℕ, ∃ v : V, ‖v‖ ≤ R ∧ P v + (1 / ((n : ℝ) + 1)) • v = 0 := fun n ↦ by
    have hPn_cont : Continuous (fun v : V ↦ P v + (1 / ((n : ℝ) + 1)) • v) :=
      hP.add (continuous_const.smul continuous_id)
    refine exists_zero_of_inner_pos_on_sphere hPn_cont hR fun v hv ↦ ?_
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv]
    have hpos : 0 < 1 / ((n : ℝ) + 1) * R ^ 2 := by positivity
    linarith [hnonneg v hv]
  choose v hv_norm hv_eq using hex
  have hv_mem : ∀ n : ℕ, v n ∈ Metric.closedBall (0 : V) R := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hv_norm n
  obtain ⟨v₀, hv₀_mem, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : V) R).isSeqCompact hv_mem
  rw [Metric.mem_closedBall, dist_zero_right] at hv₀_mem
  refine ⟨v₀, hv₀_mem, ?_⟩
  have hP_lim : Tendsto (fun j ↦ P (v (φ j))) atTop (𝓝 (P v₀)) :=
    (hP.tendsto v₀).comp hφ_lim
  have hnorm_le : ∀ j : ℕ, ‖P (v (φ j))‖ ≤ R * (1 / ((φ j : ℝ) + 1)) := fun j ↦ by
    have heq : P (v (φ j)) = -((1 / ((φ j : ℝ) + 1)) • v (φ j)) :=
      eq_neg_of_add_eq_zero_left (hv_eq (φ j))
    have hc_nonneg : (0 : ℝ) ≤ 1 / ((φ j : ℝ) + 1) := by positivity
    rw [heq, norm_neg, norm_smul, Real.norm_of_nonneg hc_nonneg, mul_comm]
    exact mul_le_mul_of_nonneg_right (hv_norm (φ j)) hc_nonneg
  have hzero_lim : Tendsto (fun j ↦ ‖P (v (φ j))‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_le <| by
      simpa [mul_zero] using tendsto_const_nhds.mul
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop)
  exact norm_eq_zero.mp (tendsto_nhds_unique (continuous_norm.tendsto _ |>.comp hP_lim) hzero_lim)

/-- A strictly monotone operator $P : V \to V$ on a real inner product space has at most one zero.
-/
lemma eq_of_strictMono_inner_of_eq_zero {V : Type*} [SeminormedAddCommGroup V]
    [InnerProductSpace ℝ V] {P : V → V}
    (hmono : ∀ u v : V, u ≠ v → 0 < inner ℝ (P u - P v) (u - v)) {u v : V}
    (hu : P u = 0) (hv : P v = 0) :
    u = v := by
  by_contra huv
  have hpos := hmono u v huv
  rw [hu, hv, sub_zero, inner_zero_left] at hpos
  exact lt_irrefl 0 hpos

/-- On a finite-dimensional real inner product space $V$, any continuous strictly monotone map
$P : V \to V$ satisfying $\langle P(v), v \rangle_{\mathbb{R}} \ge 0$ on $\lVert v \rVert = R$
($R > 0$) admits a unique zero. -/
theorem existsUnique_zero_of_strictMono_of_inner_nonneg {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : V → V} (hP : Continuous P)
    (hmono : ∀ u v : V, u ≠ v → 0 < inner ℝ (P u - P v) (u - v)) {R : ℝ} (hR : 0 < R)
    (hnonneg : ∀ v : V, ‖v‖ = R → 0 ≤ inner ℝ (P v) v) :
    ∃! v : V, P v = 0 := by
  obtain ⟨v₀, -, hv₀⟩ := exists_zero_of_inner_nonneg_on_sphere hP hR hnonneg
  exact ⟨v₀, hv₀, fun v hv ↦ eq_of_strictMono_inner_of_eq_zero hmono hv hv₀⟩

/-- Fiberwise unique zero existence for a strictly monotone, sphere-coercive Carathéodory map on a
finite-dimensional real inner product space. -/
theorem IsCaratheodoryMap.existsUnique_zero_of_strictMono_coercive {Ω V : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] {g : Ω → V → V} (hg : IsCaratheodoryMap g)
    (hmono : ∀ ω (u v : V), u ≠ v → 0 < inner ℝ (g ω u - g ω v) (u - v))
    (hcoerc : ∀ ω, ∃ R > 0, ∀ v : V, ‖v‖ = R → 0 ≤ inner ℝ (g ω v) v) (ω : Ω) :
    ∃! v : V, g ω v = 0 := by
  obtain ⟨R, hR, hnonneg⟩ := hcoerc ω
  exact existsUnique_zero_of_strictMono_of_inner_nonneg (hg.continuous_apply ω) (hmono ω) hR
    hnonneg

/-- Measurability of the unique root map of a strictly monotone, sphere-coercive Carathéodory map on
a finite-dimensional real inner product space. -/
theorem IsCaratheodoryMap.measurable_root_of_strictMono_coercive {Ω V : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {g : Ω → V → V} (hg : IsCaratheodoryMap g)
    (hmono : ∀ ω (u v : V), u ≠ v → 0 < inner ℝ (g ω u - g ω v) (u - v))
    (hcoerc : ∀ ω, ∃ R > 0, ∀ v : V, ‖v‖ = R → 0 ≤ inner ℝ (g ω v) v) :
    Measurable
      (uniqueRootSelector g (hg.existsUnique_zero_of_strictMono_coercive hmono hcoerc)) :=
  measurable_uniqueRootSelector_of_finiteDimensional hg
    (hg.existsUnique_zero_of_strictMono_coercive hmono hcoerc)

/-- Strong measurability of the unique root map of a strictly monotone, sphere-coercive Carathéodory
map on a finite-dimensional real inner product space. -/
theorem IsCaratheodoryMap.stronglyMeasurable_root_of_strictMono_coercive {Ω V : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {g : Ω → V → V} (hg : IsCaratheodoryMap g)
    (hmono : ∀ ω (u v : V), u ≠ v → 0 < inner ℝ (g ω u - g ω v) (u - v))
    (hcoerc : ∀ ω, ∃ R > 0, ∀ v : V, ‖v‖ = R → 0 ≤ inner ℝ (g ω v) v) :
    StronglyMeasurable
      (uniqueRootSelector g (hg.existsUnique_zero_of_strictMono_coercive hmono hcoerc)) :=
  stronglyMeasurable_uniqueRootSelector_of_finiteDimensional hg
    (hg.existsUnique_zero_of_strictMono_coercive hmono hcoerc)

/-- Norm bound $\lVert u_g(\omega) \rVert \le R$ whenever $R > 0$ satisfies
$\langle g(\omega, v), v \rangle_{\mathbb{R}} \ge 0$ on $\lVert v \rVert = R$. -/
theorem norm_uniqueRootSelector_le_of_strictMono_of_inner_nonneg {Ω V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {g : Ω → V → V}
    (h : ∀ ω, ∃! v : V, g ω v = 0) {ω : Ω} (hcont : Continuous (g ω))
    (hmono : ∀ u v : V, u ≠ v → 0 < inner ℝ (g ω u - g ω v) (u - v)) {R : ℝ} (hR : 0 < R)
    (hnonneg : ∀ v : V, ‖v‖ = R → 0 ≤ inner ℝ (g ω v) v) :
    ‖uniqueRootSelector g h ω‖ ≤ R := by
  obtain ⟨w, hw_norm, hw_zero⟩ := exists_zero_of_inner_nonneg_on_sphere hcont hR hnonneg
  have heq : uniqueRootSelector g h ω = w :=
    eq_of_strictMono_inner_of_eq_zero hmono (apply_uniqueRootSelector_eq_zero g h ω) hw_zero
  rwa [heq]

/-- An affine-quadratic inner-product lower bound
$\langle P(v), v \rangle_{\mathbb{R}} \ge c \lVert v \rVert^2 - b \lVert v \rVert - C$ with $c > 0$
yields a positive sphere radius $R > 0$ on which $\langle P(v), v \rangle_{\mathbb{R}} \ge 0$. -/
lemma exists_sphere_inner_nonneg_of_quadratic_linear_bound {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {P : V → V} {c b C : ℝ} (hc : 0 < c)
    (hlow : ∀ v : V, c * ‖v‖ ^ 2 - b * ‖v‖ - C ≤ inner ℝ (P v) v) :
    ∃ R > 0, ∀ v : V, ‖v‖ = R → 0 ≤ inner ℝ (P v) v := by
  set R : ℝ := max 1 ((|b| + max 0 C + 1) / c)
  have hR_one : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_one
  refine ⟨R, hR_pos, fun v hv ↦ ?_⟩
  have hmul := mul_le_mul_of_nonneg_left (le_max_right 1 ((|b| + max 0 C + 1) / c)) hc.le
  rw [mul_div_cancel₀ _ hc.ne'] at hmul
  have hbR : b * R ≤ |b| * R := mul_le_mul_of_nonneg_right (le_abs_self b) hR_pos.le
  have hCR : C ≤ max 0 C * R :=
    (le_max_right 0 C).trans <| by simpa using mul_le_mul_of_nonneg_left hR_one (le_max_left 0 C)
  have h_est := hlow v
  rw [hv] at h_est
  nlinarith

/-- A quadratic inner-product lower bound
$\langle P(v), v \rangle_{\mathbb{R}} \ge c \lVert v \rVert^2 - C$ ($c > 0$) yields a positive
sphere radius $R > 0$ on which $\langle P(v), v \rangle_{\mathbb{R}} \ge 0$. -/
lemma exists_sphere_inner_nonneg_of_quadratic_bound {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {P : V → V} {c C : ℝ} (hc : 0 < c)
    (hlow : ∀ v : V, c * ‖v‖ ^ 2 - C ≤ inner ℝ (P v) v) :
    ∃ R > 0, ∀ v : V, ‖v‖ = R → 0 ≤ inner ℝ (P v) v :=
  exists_sphere_inner_nonneg_of_quadratic_linear_bound (b := 0) hc fun v ↦ by simpa using hlow v

/-- Unique zero existence under an affine-quadratic coercivity lower bound
$\langle g(\omega, v), v \rangle_{\mathbb{R}} \ge
c \lVert v \rVert^2 - b(\omega) \lVert v \rVert - C(\omega)$ ($c > 0$). -/
theorem IsCaratheodoryMap.existsUnique_zero_of_quadratic_linear {Ω V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
    {g : Ω → V → V} (hg : IsCaratheodoryMap g)
    (hmono : ∀ ω (u v : V), u ≠ v → 0 < inner ℝ (g ω u - g ω v) (u - v)) {c : ℝ} (hc : 0 < c)
    {b C : Ω → ℝ}
    (hlow : ∀ ω (v : V), c * ‖v‖ ^ 2 - b ω * ‖v‖ - C ω ≤ inner ℝ (g ω v) v) (ω : Ω) :
    ∃! v : V, g ω v = 0 :=
  hg.existsUnique_zero_of_strictMono_coercive hmono
    (fun ω' ↦ exists_sphere_inner_nonneg_of_quadratic_linear_bound hc (hlow ω')) ω

/-- Measurability of the unique root map under affine-quadratic coercivity and strict monotonicity.
-/
theorem IsCaratheodoryMap.measurable_root_of_quadratic_linear {Ω V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
    [BorelSpace V] {g : Ω → V → V} (hg : IsCaratheodoryMap g)
    (hmono : ∀ ω (u v : V), u ≠ v → 0 < inner ℝ (g ω u - g ω v) (u - v)) {c : ℝ} (hc : 0 < c)
    {b C : Ω → ℝ}
    (hlow : ∀ ω (v : V), c * ‖v‖ ^ 2 - b ω * ‖v‖ - C ω ≤ inner ℝ (g ω v) v) :
    Measurable (uniqueRootSelector g (hg.existsUnique_zero_of_quadratic_linear hmono hc hlow)) :=
  measurable_uniqueRootSelector_of_finiteDimensional hg
    (hg.existsUnique_zero_of_quadratic_linear hmono hc hlow)

/-- Strong measurability of the unique root map under affine-quadratic coercivity and strict
monotonicity. -/
theorem IsCaratheodoryMap.stronglyMeasurable_root_of_quadratic_linear {Ω V : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {g : Ω → V → V} (hg : IsCaratheodoryMap g)
    (hmono : ∀ ω (u v : V), u ≠ v → 0 < inner ℝ (g ω u - g ω v) (u - v)) {c : ℝ} (hc : 0 < c)
    {b C : Ω → ℝ}
    (hlow : ∀ ω (v : V), c * ‖v‖ ^ 2 - b ω * ‖v‖ - C ω ≤ inner ℝ (g ω v) v) :
    StronglyMeasurable
      (uniqueRootSelector g (hg.existsUnique_zero_of_quadratic_linear hmono hc hlow)) :=
  stronglyMeasurable_uniqueRootSelector_of_finiteDimensional hg
    (hg.existsUnique_zero_of_quadratic_linear hmono hc hlow)

/-- Unique zero existence under a quadratic coercivity lower bound
$\langle g(\omega, v), v \rangle_{\mathbb{R}} \ge c \lVert v \rVert^2 - C(\omega)$ ($c > 0$). -/
theorem IsCaratheodoryMap.existsUnique_zero_of_quadratic_bound {Ω V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
    {g : Ω → V → V} (hg : IsCaratheodoryMap g)
    (hmono : ∀ ω (u v : V), u ≠ v → 0 < inner ℝ (g ω u - g ω v) (u - v)) {c : ℝ} (hc : 0 < c)
    {C : Ω → ℝ} (hlow : ∀ ω (v : V), c * ‖v‖ ^ 2 - C ω ≤ inner ℝ (g ω v) v) (ω : Ω) :
    ∃! v : V, g ω v = 0 :=
  hg.existsUnique_zero_of_strictMono_coercive hmono
    (fun ω' ↦ exists_sphere_inner_nonneg_of_quadratic_bound hc (hlow ω')) ω

/-- Measurability of the unique root map under quadratic coercivity and strict monotonicity. -/
theorem IsCaratheodoryMap.measurable_root_of_quadratic_bound {Ω V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
    [BorelSpace V] {g : Ω → V → V} (hg : IsCaratheodoryMap g)
    (hmono : ∀ ω (u v : V), u ≠ v → 0 < inner ℝ (g ω u - g ω v) (u - v)) {c : ℝ} (hc : 0 < c)
    {C : Ω → ℝ} (hlow : ∀ ω (v : V), c * ‖v‖ ^ 2 - C ω ≤ inner ℝ (g ω v) v) :
    Measurable (uniqueRootSelector g (hg.existsUnique_zero_of_quadratic_bound hmono hc hlow)) :=
  measurable_uniqueRootSelector_of_finiteDimensional hg
    (hg.existsUnique_zero_of_quadratic_bound hmono hc hlow)

/-- Strong measurability of the unique root map under quadratic coercivity and strict monotonicity.
-/
theorem IsCaratheodoryMap.stronglyMeasurable_root_of_quadratic_bound {Ω V : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {g : Ω → V → V} (hg : IsCaratheodoryMap g)
    (hmono : ∀ ω (u v : V), u ≠ v → 0 < inner ℝ (g ω u - g ω v) (u - v)) {c : ℝ} (hc : 0 < c)
    {C : Ω → ℝ} (hlow : ∀ ω (v : V), c * ‖v‖ ^ 2 - C ω ≤ inner ℝ (g ω v) v) :
    StronglyMeasurable
      (uniqueRootSelector g (hg.existsUnique_zero_of_quadratic_bound hmono hc hlow)) :=
  stronglyMeasurable_uniqueRootSelector_of_finiteDimensional hg
    (hg.existsUnique_zero_of_quadratic_bound hmono hc hlow)

/-- On $\mathbb{R}$ equipped with its standard Euclidean topology and Borel $\sigma$-algebra,
$(\omega, v) \mapsto v - \omega$ is a Carathéodory map. -/
theorem isCaratheodoryMap_sub_real :
    IsCaratheodoryMap (fun ω v : ℝ ↦ v - ω) :=
  (isCaratheodoryMap_of_continuous continuous_id).sub
    (isCaratheodoryMap_of_measurable measurable_id)

/-- On $\mathbb{R}$, $g(\omega, v) = v - \omega$ is fiberwise strictly monotone. -/
theorem inner_sub_real_pos (ω u v : ℝ) (huv : u ≠ v) :
    0 < inner ℝ ((u - ω) - (v - ω)) (u - v) := by
  rw [RCLike.inner_apply, conj_trivial]
  have hsq : 0 < (u - v) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr huv)
  nlinarith

/-- On $\mathbb{R}$, $g(\omega, v) = v - \omega$ satisfies
$1 \cdot \lVert v \rVert^2 - \lvert \omega \rvert \lVert v \rVert - 0 \le
\langle v - \omega, v \rangle_{\mathbb{R}}$. -/
theorem quadratic_linear_le_inner_sub_real (ω v : ℝ) :
    1 * ‖v‖ ^ 2 - |ω| * ‖v‖ - 0 ≤ inner ℝ (v - ω) v := by
  rw [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs]
  have habs : ω * v ≤ |ω| * |v| := by
    rw [← abs_mul]
    exact le_abs_self (ω * v)
  have hsq : |v| ^ 2 = v ^ 2 := sq_abs v
  nlinarith

/-- For every $\omega \in \mathbb{R}$, $v - \omega = 0$ admits a unique solution $v \in \mathbb{R}$.
-/
theorem existsUnique_sub_real (ω : ℝ) :
    ∃! v : ℝ, v - ω = 0 :=
  IsCaratheodoryMap.existsUnique_zero_of_quadratic_linear isCaratheodoryMap_sub_real
    inner_sub_real_pos zero_lt_one quadratic_linear_le_inner_sub_real ω

/-- For $g(\omega, v) = v - \omega$ on $\mathbb{R}$, the unique root selector evaluates to $\omega$.
-/
theorem uniqueRootSelector_sub_real (ω : ℝ) :
    uniqueRootSelector (fun ω v : ℝ ↦ v - ω) existsUnique_sub_real ω = ω :=
  (uniqueRootSelector_eq_iff existsUnique_sub_real).mpr (sub_self ω)

/-- On $\mathbb{R}$, the unique root selector of $g(\omega, v) = v - \omega$ is Borel measurable. -/
theorem measurable_uniqueRootSelector_sub_real :
    Measurable (uniqueRootSelector (fun ω v : ℝ ↦ v - ω) existsUnique_sub_real) :=
  IsCaratheodoryMap.measurable_root_of_quadratic_linear isCaratheodoryMap_sub_real
    inner_sub_real_pos zero_lt_one quadratic_linear_le_inner_sub_real

/-- Joint satisfiability witness on $\mathbb{R}$ for Carathéodory regularity, strict monotonicity,
and affine-quadratic coercivity. -/
theorem exists_coercive_strictMono_isCaratheodoryMap :
    ∃ g : ℝ → ℝ → ℝ, IsCaratheodoryMap g ∧
      (∀ ω u v : ℝ, u ≠ v → 0 < inner ℝ (g ω u - g ω v) (u - v)) ∧
      ∀ ω v : ℝ, 1 * ‖v‖ ^ 2 - |ω| * ‖v‖ - 0 ≤ inner ℝ (g ω v) v :=
  ⟨fun ω v ↦ v - ω, isCaratheodoryMap_sub_real, inner_sub_real_pos,
    quadratic_linear_le_inner_sub_real⟩

end CoerciveStrictlyMonotoneRoot

end MeasureTheory
