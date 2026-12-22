module

public import PaperLib.SetTheory.Descriptive.BaireOne
public import PaperLib.Topology.Baire.SigmaDiscreteFamily

import PaperLib.Topology.Compactness.Pseudocompact
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# Hansell Function Bases, Normed-Space Uniform Limits, and the Fosgerau--Rogers and Stegall Criteria

This module develops Hansell function bases (`TopologicalSpace.IsFunctionBase`) and
$\sigma$-discrete maps (`TopologicalSpace.IsSigmaDiscreteMap`), the Rolewicz--Stegall uniform limit
theorem for Baire class one maps into arbitrary real seminormed spaces, the
Fosgerau--Rogers--Hansell characterization of Baire class one maps via $F_\sigma$-measurability and
$\sigma$-discrete bases, Stegall's closed-set small-oscillation criterion, and concrete
step-function and separation witnesses on $\mathbb{R}$.

## Main declarations

- `TopologicalSpace.IsFunctionBase`, `TopologicalSpace.isFunctionBase_def`,
  `TopologicalSpace.isFunctionBase_iff`, `TopologicalSpace.isFunctionBase_iff_sUnion_subset`,
  `TopologicalSpace.isFunctionBase_univ`, `TopologicalSpace.IsFunctionBase.mono`,
  `TopologicalSpace.isFunctionBase_const`, `Continuous.comp_isFunctionBase`,
  `TopologicalSpace.IsFunctionBase.preimage_comp`,
  `TopologicalSpace.isFunctionBase_of_const_on_cover`: Hansell bases for maps into topological
  spaces and permanence properties.
- `TopologicalSpace.IsSigmaDiscreteMap`, `TopologicalSpace.isSigmaDiscreteMap_def`,
  `TopologicalSpace.isSigmaDiscreteMap_iff`, `TopologicalSpace.isSigmaDiscreteMap_const`,
  `Continuous.comp_isSigmaDiscreteMap`, `TopologicalSpace.IsSigmaDiscreteMap.comp_continuous`,
  `TopologicalSpace.isSigmaDiscreteMap_of_secondCountableTopology`,
  `TopologicalSpace.isBaireOne_of_isSigmaDiscreteSetFamily_isFunctionBase`,
  `TopologicalSpace.isBaireOne_and_isSigmaDiscreteMap_of_const_on_sigmaDiscrete_cover`:
  $\sigma$-discrete maps, automatic $\sigma$-discreteness into second-countable codomains, and
  Hansell's $F_\sigma$-measurability bridge.
- `IsBaireClassOne.of_tendstoUniformly`, `IsBaireClassOne.of_forall_norm_sub_le`:
  Rolewicz--Stegall uniform limit theorem for Baire class one maps from arbitrary topological
  spaces into real seminormed spaces.
- `Descriptive.IsBaireOne.isBaireClassOne_of_isSigmaDiscreteMap`: Fosgerau--Rogers--Hansell theorem
  deducing `IsBaireClassOne` from $F_\sigma$-measurability (`Descriptive.IsBaireOne`) and a
  $\sigma$-discrete Hansell base on any pseudometric domain.
- `isBaireClassOne_of_forall_isClosed_exists_isOpen_ediam_lt`: Stegall's point-free closed-set
  small-oscillation criterion for Baire class one maps from pseudometric spaces into real
  seminormed spaces.
- `not_continuousAt_floor_intCast_real`, `not_continuousAt_floor_zero_real`,
  `TopologicalSpace.isSigmaDiscreteSetFamily_Ico_int_real`,
  `TopologicalSpace.isFunctionBase_Ico_int_floor_real`, `isBaireOne_floor_real`,
  `TopologicalSpace.isSigmaDiscreteMap_floor_real`, `isBaireClassOne_floor_real`,
  `exists_isOpen_ediam_lt_floor_real`, `TopologicalSpace.isFunctionBase_indicator_rat_range`,
  `TopologicalSpace.isSigmaDiscreteMap_indicator_rat_range`,
  `one_le_ediam_image_indicator_rat_range_of_isOpen`,
  `not_forall_isClosed_exists_isOpen_ediam_lt_indicator_rat_range`: concrete floor-function and
  Dirichlet rational-indicator witnesses on $\mathbb{R}$.

## References

* Eva Kopecká, Luděk Zajíček, *The Fréchet derivative is in the first Baire class*,
  arXiv:2608.02233 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set TopologicalSpace Topology
open scoped ENNReal

/-! ### 1. Hansell function bases and $\sigma$-discrete maps -/

namespace TopologicalSpace

section FunctionBases

variable {W X Y Z : Type*}

/-- A collection `ℬ : Set (Set X)` of subsets of `X` is a **Hansell base** (`IsFunctionBase ℬ f`)
for a map `f : X → Y` into a topological space `Y` if the preimage of every open set `V ⊆ Y` is the
union `⋃₀ 𝒢` of some subcollection `𝒢 ⊆ ℬ`. -/
def IsFunctionBase [TopologicalSpace Y] (ℬ : Set (Set X)) (f : X → Y) : Prop :=
  ∀ V : Set Y, IsOpen V → ∃ 𝒢 ⊆ ℬ, f ⁻¹' V = ⋃₀ 𝒢

/-- Definitional unfolding of `TopologicalSpace.IsFunctionBase`. -/
theorem isFunctionBase_def [TopologicalSpace Y] (ℬ : Set (Set X)) (f : X → Y) :
    IsFunctionBase ℬ f = ∀ V : Set Y, IsOpen V → ∃ 𝒢 ⊆ ℬ, f ⁻¹' V = ⋃₀ 𝒢 := by
  rfl

/-- Characterization of `TopologicalSpace.IsFunctionBase`. -/
@[grind =]
theorem isFunctionBase_iff [TopologicalSpace Y] {ℬ : Set (Set X)} {f : X → Y} :
    IsFunctionBase ℬ f ↔ ∀ V : Set Y, IsOpen V → ∃ 𝒢 ⊆ ℬ, f ⁻¹' V = ⋃₀ 𝒢 := by
  rfl

/-- `ℬ` is a Hansell base for `f : X → Y` if and only if for every open `V ⊆ Y`, the preimage
`f ⁻¹' V` equals the union of all `B ∈ ℬ` contained in `f ⁻¹' V`. -/
theorem isFunctionBase_iff_sUnion_subset [TopologicalSpace Y] {ℬ : Set (Set X)} {f : X → Y} :
    IsFunctionBase ℬ f ↔ ∀ V : Set Y, IsOpen V → f ⁻¹' V = ⋃₀ {B ∈ ℬ | B ⊆ f ⁻¹' V} := by
  refine ⟨fun hf V hV ↦ ?_, fun hf V hV ↦ ⟨{B ∈ ℬ | B ⊆ f ⁻¹' V}, sep_subset _ _, hf V hV⟩⟩
  obtain ⟨𝒢, h𝒢, heq⟩ := hf V hV
  refine Subset.antisymm (fun x hx ↦ ?_) (sUnion_subset fun _ hB ↦ hB.2)
  obtain ⟨B, hB𝒢, hxB⟩ := mem_sUnion.mp (heq ▸ hx)
  exact mem_sUnion.mpr ⟨B, ⟨h𝒢 hB𝒢, fun y hy ↦ heq.symm ▸ mem_sUnion.mpr ⟨B, hB𝒢, hy⟩⟩, hxB⟩

/-- The full power set `Set.univ` is a Hansell base for every map `f : X → Y`. -/
@[simp, grind .]
theorem isFunctionBase_univ [TopologicalSpace Y] (f : X → Y) :
    IsFunctionBase (Set.univ : Set (Set X)) f :=
  fun V _ ↦ ⟨{f ⁻¹' V}, subset_univ _, (sUnion_singleton (f ⁻¹' V)).symm⟩

/-- Enlarging a collection of subsets preserves `TopologicalSpace.IsFunctionBase`. -/
theorem IsFunctionBase.mono [TopologicalSpace Y] {ℬ 𝒞 : Set (Set X)} {f : X → Y}
    (h : ℬ ⊆ 𝒞) (hf : IsFunctionBase ℬ f) : IsFunctionBase 𝒞 f :=
  fun V hV ↦ let ⟨𝒢, h𝒢, heq⟩ := hf V hV; ⟨𝒢, h𝒢.trans h, heq⟩

/-- The singleton collection `{Set.univ}` is a Hansell base for any constant map `fun _ : X ↦ y`. -/
@[simp]
theorem isFunctionBase_const [TopologicalSpace Y] {y : Y} :
    IsFunctionBase ({Set.univ} : Set (Set X)) (fun _ : X ↦ y) := fun V _ ↦ by
  by_cases hy : y ∈ V
  · exact ⟨{Set.univ}, Subset.rfl, by simp [Set.preimage_const_of_mem hy]⟩
  · exact ⟨∅, empty_subset _, by simp [Set.preimage_const_of_notMem hy]⟩

/-- Postcomposing `f : X → Y` with a continuous map `g : Y → Z` preserves any Hansell base `ℬ`. -/
theorem _root_.Continuous.comp_isFunctionBase [TopologicalSpace Y] [TopologicalSpace Z]
    {g : Y → Z} {ℬ : Set (Set X)} {f : X → Y} (hg : Continuous g) (hf : IsFunctionBase ℬ f) :
    IsFunctionBase ℬ (g ∘ f) :=
  fun V hV ↦ hf (g ⁻¹' V) (hV.preimage hg)

/-- Pulling a Hansell base `ℬ` for `f : X → Y` back along any map `h : W → X` yields a Hansell
base `(h ⁻¹' ·) '' ℬ` for `f ∘ h`. -/
theorem IsFunctionBase.preimage_comp [TopologicalSpace Y] {ℬ : Set (Set X)} {f : X → Y}
    (hf : IsFunctionBase ℬ f) (h : W → X) :
    IsFunctionBase ((h ⁻¹' ·) '' ℬ) (f ∘ h) := fun V hV ↦ by
  obtain ⟨𝒢, h𝒢, heq⟩ := hf V hV
  refine ⟨(h ⁻¹' ·) '' 𝒢, image_mono h𝒢, ?_⟩
  ext w
  simp only [Function.comp_apply, mem_preimage, mem_sUnion, mem_image, exists_exists_and_eq_and]
  constructor
  · intro hw
    have hw' : h w ∈ f ⁻¹' V := hw
    rw [heq, mem_sUnion] at hw'
    exact hw'
  · rintro ⟨B, hB, hw⟩
    have hw' : h w ∈ ⋃₀ 𝒢 := mem_sUnion.mpr ⟨B, hB, hw⟩
    rwa [← heq] at hw'

/-- Any collection `ℬ` covering `X` on whose members `f : X → Y` is constant is a Hansell base for
`f`. -/
theorem isFunctionBase_of_const_on_cover [TopologicalSpace Y] {ℬ : Set (Set X)} {f : X → Y}
    (hcov : ⋃₀ ℬ = Set.univ) (hconst : ∀ B ∈ ℬ, ∀ x ∈ B, ∀ y ∈ B, f x = f y) :
    IsFunctionBase ℬ f := by
  refine isFunctionBase_iff_sUnion_subset.mpr fun V _ ↦
    Subset.antisymm (fun x hx ↦ ?_) (sUnion_subset fun _ hB ↦ hB.2)
  obtain ⟨B, hBℬ, hxB⟩ := mem_sUnion.mp (hcov.symm ▸ mem_univ x)
  exact mem_sUnion.mpr ⟨B, ⟨hBℬ, fun y hyB ↦ mem_preimage.mpr (hconst B hBℬ y hyB x hxB ▸ hx)⟩, hxB⟩

end FunctionBases

section SigmaDiscreteMaps

variable {W X Y Z : Type*} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

/-- A map `f : X → Y` between topological spaces is a **$\sigma$-discrete map**
(`IsSigmaDiscreteMap f`) if it admits a $\sigma$-discrete Hansell base in `X`. -/
def IsSigmaDiscreteMap (f : X → Y) : Prop :=
  ∃ ℬ : Set (Set X), IsSigmaDiscreteSetFamily ℬ ∧ IsFunctionBase ℬ f

/-- Definitional unfolding of `TopologicalSpace.IsSigmaDiscreteMap`. -/
theorem isSigmaDiscreteMap_def (f : X → Y) :
    IsSigmaDiscreteMap f = ∃ ℬ : Set (Set X), IsSigmaDiscreteSetFamily ℬ ∧ IsFunctionBase ℬ f := by
  rfl

/-- Characterization of `TopologicalSpace.IsSigmaDiscreteMap`. -/
@[simp, grind =]
theorem isSigmaDiscreteMap_iff {f : X → Y} :
    IsSigmaDiscreteMap f ↔ ∃ ℬ : Set (Set X), IsSigmaDiscreteSetFamily ℬ ∧ IsFunctionBase ℬ f := by
  rfl

/-- Every constant map is a $\sigma$-discrete map. Tagged `@[simp high]` so it simplifies directly
to `True` before `isSigmaDiscreteMap_iff` unfolds the existential. -/
@[simp high]
theorem isSigmaDiscreteMap_const {y : Y} : IsSigmaDiscreteMap (fun _ : X ↦ y) :=
  ⟨{Set.univ}, isSigmaDiscreteSetFamily_singleton, isFunctionBase_const⟩

/-- Postcomposing a $\sigma$-discrete map `f : X → Y` with a continuous map `g : Y → Z` yields a
$\sigma$-discrete map. -/
theorem _root_.Continuous.comp_isSigmaDiscreteMap {g : Y → Z} {f : X → Y} (hg : Continuous g)
    (hf : IsSigmaDiscreteMap f) : IsSigmaDiscreteMap (g ∘ f) := by
  obtain ⟨ℬ, hℬ, hbase⟩ := hf
  exact ⟨ℬ, hℬ, hg.comp_isFunctionBase hbase⟩

/-- Precomposing a $\sigma$-discrete map `f : X → Y` with a continuous map `h : W → X` yields a
$\sigma$-discrete map. -/
theorem IsSigmaDiscreteMap.comp_continuous {f : X → Y} {h : W → X}
    (hf : IsSigmaDiscreteMap f) (hh : Continuous h) : IsSigmaDiscreteMap (f ∘ h) := by
  obtain ⟨ℬ, hℬ, hbase⟩ := hf
  obtain ⟨B, rfl, hB⟩ := isSigmaDiscreteSetFamily_iff.mp hℬ
  refine ⟨(h ⁻¹' ·) '' ⋃ n : ℕ, B n, isSigmaDiscreteSetFamily_iff.mpr
    ⟨fun n ↦ (h ⁻¹' ·) '' B n, image_iUnion, fun n ↦ ?_⟩, hbase.preimage_comp h⟩
  have hcoe := (isDiscreteSetFamily_iff_isDiscreteFamily_coe.mp (hB n)).preimage_continuous hh
  have hrange : (h ⁻¹' ·) '' B n = Set.range (fun F : B n ↦ h ⁻¹' F.val) := by
    ext A
    simp only [mem_image, mem_range, Subtype.exists, exists_prop]
  dsimp only
  rw [hrange]
  exact hcoe.isDiscreteSetFamily_range

/-- Every map `f : X → Y` into a second-countable topological space `Y` is automatically a
$\sigma$-discrete map, witnessed by the countable pullback of a countable open basis of `Y`. -/
theorem isSigmaDiscreteMap_of_secondCountableTopology [SecondCountableTopology Y] (f : X → Y) :
    IsSigmaDiscreteMap f := by
  obtain ⟨ℬ₀, hℬ₀c, -, hℬ₀basis⟩ := exists_countable_basis Y
  refine ⟨(f ⁻¹' ·) '' ℬ₀, (hℬ₀c.image _).isSigmaDiscreteSetFamily,
    isFunctionBase_iff_sUnion_subset.mpr fun V hV ↦
      Subset.antisymm (fun x hx ↦ ?_) (sUnion_subset fun _ hB ↦ hB.2)⟩
  obtain ⟨U, hUℬ₀, hfxU, hUV⟩ := hℬ₀basis.exists_subset_of_mem_open hx hV
  exact mem_sUnion.mpr ⟨f ⁻¹' U, ⟨mem_image_of_mem _ hUℬ₀, preimage_mono hUV⟩, hfxU⟩

/-- By Hansell's $\sigma$-discrete $F_\sigma$ union theorem, any map `f : X → Y` admitting a
$\sigma$-discrete Hansell base of $\boldsymbol{\Sigma}^0_2$ ($F_\sigma$) subsets is
$F_\sigma$-measurable (`Descriptive.IsBaireOne`). -/
theorem isBaireOne_of_isSigmaDiscreteSetFamily_isFunctionBase {ℬ : Set (Set X)} {f : X → Y}
    (hℬ : IsSigmaDiscreteSetFamily ℬ) (hFσ : ∀ B ∈ ℬ, PaperLib.Descriptive.IsBoldfaceSigma0 2 B)
    (hbase : IsFunctionBase ℬ f) : Descriptive.IsBaireOne f := by
  refine Descriptive.isBaireOne_iff.mpr fun V hV ↦ ?_
  obtain ⟨𝒢, h𝒢, heq⟩ := hbase V hV
  rw [heq]
  exact (hℬ.mono h𝒢).isBoldfaceSigma0_two_sUnion fun B hB ↦ hFσ B (h𝒢 hB)

/-- If `ℬ` is a $\sigma$-discrete cover of `X` by $\boldsymbol{\Sigma}^0_2$ ($F_\sigma$) subsets
and `f : X → Y` is constant on each `B ∈ ℬ`, then `f` is both $F_\sigma$-measurable
(`Descriptive.IsBaireOne`) and a $\sigma$-discrete map (`IsSigmaDiscreteMap`). -/
theorem isBaireOne_and_isSigmaDiscreteMap_of_const_on_sigmaDiscrete_cover
    {ℬ : Set (Set X)} {f : X → Y} (hℬ : IsSigmaDiscreteSetFamily ℬ)
    (hFσ : ∀ B ∈ ℬ, PaperLib.Descriptive.IsBoldfaceSigma0 2 B) (hcov : ⋃₀ ℬ = Set.univ)
    (hconst : ∀ B ∈ ℬ, ∀ x ∈ B, ∀ y ∈ B, f x = f y) :
    Descriptive.IsBaireOne f ∧ IsSigmaDiscreteMap f := by
  have hbase : IsFunctionBase ℬ f := isFunctionBase_of_const_on_cover hcov hconst
  exact ⟨isBaireOne_of_isSigmaDiscreteSetFamily_isFunctionBase hℬ hFσ hbase, ⟨ℬ, hℬ, hbase⟩⟩

end SigmaDiscreteMaps

end TopologicalSpace

/-! ### 2. Rolewicz--Stegall uniform limit theorem for Baire class one maps -/

section UniformLimit

private lemma continuous_sum_finset {ι X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    [AddCommMonoid Z] [ContinuousAdd Z] (s : Finset ι) {f : ι → X → Z}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_sum_finset {ι α Z : Type*} [TopologicalSpace Z] [AddCommMonoid Z]
    [ContinuousAdd Z] (s : Finset ι) {f : ι → α → Z} {a : ι → Z} {l : Filter α}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private noncomputable def radialClip {Z : Type*} [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    (r : ℝ) (z : Z) : Z :=
  (r / max r ‖z‖) • z

private lemma continuous_radialClip {Z : Type*} [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    {r : ℝ} (hr : 0 < r) : Continuous (radialClip r : Z → Z) :=
  (continuous_const.div (continuous_const.max continuous_norm) fun z ↦
    (lt_of_lt_of_le hr (le_max_left r ‖z‖)).ne').smul continuous_id

private lemma norm_radialClip_le {Z : Type*} [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    {r : ℝ} (hr : 0 < r) (z : Z) : ‖radialClip r z‖ ≤ r := by
  have hmax_pos : 0 < max r ‖z‖ := lt_of_lt_of_le hr (le_max_left r ‖z‖)
  have hdiv_nonneg : 0 ≤ r / max r ‖z‖ := div_nonneg hr.le hmax_pos.le
  rw [radialClip, norm_smul, Real.norm_eq_abs, abs_of_nonneg hdiv_nonneg, div_mul_eq_mul_div]
  exact (div_le_iff₀ hmax_pos).mpr (mul_le_mul_of_nonneg_left (le_max_right r ‖z‖) hr.le)

private lemma radialClip_eq_self {Z : Type*} [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    {r : ℝ} (hr : 0 < r) {z : Z} (hz : ‖z‖ ≤ r) : radialClip r z = z := by
  rw [radialClip, max_eq_left hz, div_self hr.ne', one_smul]

private lemma sum_Ico_inv_two_pow_succ (M : ℕ) : ∀ n, M ≤ n →
    ∑ m ∈ Finset.Ico M n, ((2 : ℝ)⁻¹) ^ (m + 1) = ((2 : ℝ)⁻¹) ^ M - ((2 : ℝ)⁻¹) ^ n := by
  intro n hMn
  induction n, hMn using Nat.le_induction with
  | base => simp
  | succ d hd ih =>
    rw [Finset.sum_Ico_succ_top hd, ih, pow_succ]
    ring

/-- **Rolewicz--Stegall Uniform Limit Theorem**: if `φseq : ℕ → X → Z` is a sequence of Baire class
one maps from an arbitrary topological space `X` into a real seminormed space `Z` converging
uniformly to `φ : X → Z`, then `φ` is of Baire class one. -/
theorem IsBaireClassOne.of_tendstoUniformly
    {X Z : Type*} [TopologicalSpace X] [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    {φseq : ℕ → X → Z} {φ : X → Z}
    (hφ : ∀ n, IsBaireClassOne (φseq n))
    (hunif : TendstoUniformly φseq φ atTop) :
    IsBaireClassOne φ := by
  have hex (m : ℕ) : ∃ N : ℕ, ∀ x : X, ‖φseq N x - φ x‖ < ((2 : ℝ)⁻¹) ^ (m + 2) := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (Metric.tendstoUniformly_iff.mp hunif (((2 : ℝ)⁻¹) ^ (m + 2)) (by positivity))
    exact ⟨N, fun x ↦ by simpa only [dist_eq_norm, norm_sub_rev] using hN N le_rfl x⟩
  choose N hN using hex
  let ψ : ℕ → X → Z := fun m ↦ φseq (N m)
  let r : ℕ → ℝ := fun m ↦ ((2 : ℝ)⁻¹) ^ (m + 1)
  have hr_pos (m : ℕ) : 0 < r m := by positivity
  have hdiff_le (m : ℕ) (x : X) : ‖ψ (m + 1) x - ψ m x‖ ≤ r m := by
    have htri : ‖ψ (m + 1) x - ψ m x‖ ≤ ‖ψ (m + 1) x - φ x‖ + ‖ψ m x - φ x‖ := by
      simpa only [sub_sub_sub_cancel_right] using norm_sub_le (ψ (m + 1) x - φ x) (ψ m x - φ x)
    have hp1 : ((2 : ℝ)⁻¹) ^ (m + 2) = r m * (2 : ℝ)⁻¹ := pow_succ _ (m + 1)
    have hp2 : ((2 : ℝ)⁻¹) ^ (m + 3) = r m * (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ := by
      change ((2 : ℝ)⁻¹) ^ (m + 1 + 2) = _
      rw [pow_succ, pow_succ]
    have hr0 : 0 ≤ r m := (hr_pos m).le
    linarith [hN m x, hN (m + 1) x]
  choose g hgc hgt using fun m ↦ isBaireClassOne_iff.mp (hφ (N m))
  let h : ℕ → X → Z := fun n x ↦
    g 0 n x + ∑ m ∈ Finset.range n, radialClip (r m) (g (m + 1) n x - g m n x)
  refine isBaireClassOne_iff.mpr ⟨h, fun n ↦ (hgc 0 n).add
    (continuous_sum_finset _ fun m _ ↦
      (continuous_radialClip (hr_pos m)).comp ((hgc (m + 1) n).sub (hgc m n))),
    fun x ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨M, hM⟩ :=
    exists_pow_lt_of_lt_one (by positivity : 0 < ε / 3) (by norm_num : (2 : ℝ)⁻¹ < 1)
  have hM_sub : ‖ψ M x - φ x‖ < ε / 3 := by
    have hle : ((2 : ℝ)⁻¹) ^ (M + 2) ≤ ((2 : ℝ)⁻¹) ^ M :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    exact (hN M x).trans_le (hle.trans hM.le)
  have hsum_tend : Tendsto
      (fun n ↦ g 0 n x + ∑ m ∈ Finset.range M, radialClip (r m) (g (m + 1) n x - g m n x))
      atTop (𝓝 (ψ M x)) := by
    have hfin : Tendsto
        (fun n ↦ ∑ m ∈ Finset.range M, radialClip (r m) (g (m + 1) n x - g m n x))
        atTop (𝓝 (∑ m ∈ Finset.range M, (ψ (m + 1) x - ψ m x))) := by
      refine tendsto_sum_finset _ fun m _ ↦ ?_
      have hlim :=
        ((continuous_radialClip (hr_pos m)).tendsto _).comp ((hgt (m + 1) x).sub (hgt m x))
      rwa [radialClip_eq_self (hr_pos m) (hdiff_le m x)] at hlim
    have hg0 : Tendsto (fun n ↦ g 0 n x) atTop (𝓝 (ψ 0 x)) := hgt 0 x
    have htele : ψ 0 x + ∑ m ∈ Finset.range M, (ψ (m + 1) x - ψ m x) = ψ M x := by
      rw [Finset.sum_range_sub (fun m ↦ ψ m x) M, add_sub_cancel]
    rw [← htele]
    exact hg0.add hfin
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hsum_tend (ε / 3) (by positivity)
  refine ⟨max M N₀, fun n hn ↦ ?_⟩
  have hMn : M ≤ n := (le_max_left M N₀).trans hn
  have hN₀n : N₀ ≤ n := (le_max_right M N₀).trans hn
  have hA : ‖(g 0 n x + ∑ m ∈ Finset.range M, radialClip (r m) (g (m + 1) n x - g m n x)) -
      ψ M x‖ < ε / 3 := by
    simpa only [dist_eq_norm] using hN₀ n hN₀n
  have hB : ‖∑ m ∈ Finset.Ico M n, radialClip (r m) (g (m + 1) n x - g m n x)‖ < ε / 3 := by
    calc
      ‖∑ m ∈ Finset.Ico M n, radialClip (r m) (g (m + 1) n x - g m n x)‖
          ≤ ∑ m ∈ Finset.Ico M n, ‖radialClip (r m) (g (m + 1) n x - g m n x)‖ :=
            norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.Ico M n, r m :=
            Finset.sum_le_sum fun m _ ↦ norm_radialClip_le (hr_pos m) _
      _ = ((2 : ℝ)⁻¹) ^ M - ((2 : ℝ)⁻¹) ^ n := sum_Ico_inv_two_pow_succ M n hMn
      _ ≤ ((2 : ℝ)⁻¹) ^ M := sub_le_self _ (by positivity)
      _ < ε / 3 := hM
  have hsplit : h n x - φ x =
      ((g 0 n x + ∑ m ∈ Finset.range M, radialClip (r m) (g (m + 1) n x - g m n x)) - ψ M x) +
      (∑ m ∈ Finset.Ico M n, radialClip (r m) (g (m + 1) n x - g m n x)) +
      (ψ M x - φ x) := by
    dsimp only [h]
    rw [← Finset.sum_range_add_sum_Ico _ hMn]
    abel
  rw [dist_eq_norm, hsplit]
  have htri1 := norm_add_le
    (((g 0 n x + ∑ m ∈ Finset.range M, radialClip (r m) (g (m + 1) n x - g m n x)) - ψ M x) +
      ∑ m ∈ Finset.Ico M n, radialClip (r m) (g (m + 1) n x - g m n x))
    (ψ M x - φ x)
  have htri2 := norm_add_le
    ((g 0 n x + ∑ m ∈ Finset.range M, radialClip (r m) (g (m + 1) n x - g m n x)) - ψ M x)
    (∑ m ∈ Finset.Ico M n, radialClip (r m) (g (m + 1) n x - g m n x))
  linarith

/-- Uniform-approximation form of the **Rolewicz--Stegall Uniform Limit Theorem**: if `φ : X → Z`
into a real seminormed space can be uniformly approximated within every `ε > 0` by a Baire class
one map `ψ : X → Z`, then `φ` is of Baire class one. -/
theorem IsBaireClassOne.of_forall_norm_sub_le
    {X Z : Type*} [TopologicalSpace X] [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    {φ : X → Z}
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ ψ : X → Z, IsBaireClassOne ψ ∧ ∀ x : X, ‖ψ x - φ x‖ ≤ ε) :
    IsBaireClassOne φ := by
  choose ψ hψ_b1 hψ_norm using fun n : ℕ ↦ happrox (1 / ((n : ℝ) + 1)) (by positivity)
  refine IsBaireClassOne.of_tendstoUniformly hψ_b1
    (Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine eventually_atTop.mpr ⟨N, fun n hn x ↦ ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  have hmono : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
  exact (hψ_norm n x).trans_lt (hmono.trans_lt hN)

end UniformLimit

/-! ### 3. Fosgerau--Rogers--Hansell theorem -/

section FosgerauRogers

private lemma eventually_one_le_mul_infDist {X : Type*} [PseudoMetricSpace X]
    {F : Set X} (hFc : IsClosed F) (hne : F.Nonempty) {x : X} (hx : x ∉ F) :
    ∀ᶠ m : ℕ in atTop, 1 ≤ ((m : ℝ) + 1) * infDist x F := by
  have hpos : 0 < infDist x F := (hFc.notMem_iff_infDist_pos hne).mp hx
  obtain ⟨M, hM⟩ := exists_nat_gt (infDist x F)⁻¹
  filter_upwards [eventually_ge_atTop M] with m hm
  have h1 : (infDist x F)⁻¹ ≤ (m : ℝ) + 1 :=
    hM.le.trans (by exact_mod_cast hm.trans (Nat.le_succ m))
  calc
    (1 : ℝ) = (infDist x F)⁻¹ * infDist x F := (inv_mul_cancel₀ hpos.ne').symm
    _ ≤ ((m : ℝ) + 1) * infDist x F := mul_le_mul_of_nonneg_right h1 hpos.le

private lemma exists_continuous_eq_on_isDiscreteFamily {X Z : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z] {ι : Type*} {C : ι → Set X}
    (hdisc : IsDiscreteFamily C) (z : ι → Z) :
    ∃ g : X → Z, Continuous g ∧ ∀ i : ι, ∀ x ∈ C i, g x = z i := by
  classical
  let t : X → Set Z := fun y ↦
    if hy : ∃ i : ι, y ∈ C i then {z (Classical.choose hy)} else Set.univ
  have ht_conv (y : X) : Convex ℝ (t y) := by
    dsimp only [t]
    split_ifs
    · exact convex_singleton _
    · exact convex_univ
  have hloc (x : X) : ∃ c : Z, ∀ᶠ y in 𝓝 x, c ∈ t y := by
    obtain ⟨V, hVo, hxV, hsub⟩ := (isDiscreteFamily_iff _).mp hdisc x
    by_cases hex : ∃ i₀ : ι, (V ∩ C i₀).Nonempty
    · obtain ⟨i₀, hi₀⟩ := hex
      refine ⟨z i₀, ?_⟩
      filter_upwards [hVo.mem_nhds hxV] with y hyV
      dsimp only [t]
      split_ifs with hy
      · have hi_eq : Classical.choose hy = i₀ :=
          hsub ⟨y, hyV, Classical.choose_spec hy⟩ hi₀
        simp [hi_eq]
      · exact mem_univ _
    · refine ⟨0, ?_⟩
      filter_upwards [hVo.mem_nhds hxV] with y hyV
      dsimp only [t]
      split_ifs with hy
      · exact False.elim (hex ⟨Classical.choose hy, y, hyV, Classical.choose_spec hy⟩)
      · exact mem_univ _
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const ht_conv hloc
  refine ⟨g, g.continuous, fun i x hxi ↦ ?_⟩
  have hy : ∃ j : ι, x ∈ C j := ⟨i, hxi⟩
  have hmem : g x ∈ t x := hg x
  simp only [t, hy, ↓reduceDIte, mem_singleton_iff] at hmem
  have hjeq : Classical.choose hy = i := by
    by_contra hne
    exact Set.disjoint_left.mp (hdisc.pairwise_disjoint hne) (Classical.choose_spec hy) hxi
  rwa [hjeq] at hmem

private lemma exists_isBaireClassOne_piecewise_isClosed_cover {X Z : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z] {K : ℕ → Set X} (hKc : ∀ p, IsClosed (K p))
    (hcov : (⋃ p, K p) = Set.univ) (g : ℕ → X → Z) (hgc : ∀ p, Continuous (g p)) :
    ∃ ψ : X → Z, IsBaireClassOne ψ ∧ ∀ x : X, ∃ p : ℕ, x ∈ K p ∧ ψ x = g p x := by
  classical
  let E : ℕ → Set X := fun p ↦ ⋃ q ∈ Finset.range p, K q
  have hEc (p : ℕ) : IsClosed (E p) := isClosed_biUnion_finset fun q _ ↦ hKc q
  let a : ℕ → ℕ → X → ℝ := fun p m x ↦
    if (K p).Nonempty then max 0 (1 - ((m : ℝ) + 1) * infDist x (K p)) else 0
  let b : ℕ → ℕ → X → ℝ := fun p m x ↦
    if (E p).Nonempty then min 1 (((m : ℝ) + 1) * infDist x (E p)) else 1
  have hac (p m : ℕ) : Continuous (a p m) := by
    dsimp only [a]
    split_ifs
    · exact continuous_const.max
        (continuous_const.sub (continuous_const.mul (continuous_infDist_pt (K p))))
    · exact continuous_const
  have hbc (p m : ℕ) : Continuous (b p m) := by
    dsimp only [b]
    split_ifs
    · exact continuous_const.min (continuous_const.mul (continuous_infDist_pt (E p)))
    · exact continuous_const
  let h : ℕ → X → Z := fun m x ↦
    ∑ p ∈ Finset.range (m + 1), (a p m x * b p m x) • g p x
  have hhc (m : ℕ) : Continuous (h m) :=
    continuous_sum_finset _ fun p _ ↦ ((hac p m).mul (hbc p m)).smul (hgc p)
  have hex (x : X) : ∃ p : ℕ, x ∈ K p := mem_iUnion.mp (hcov ▸ mem_univ x)
  let idx (x : X) : ℕ := Nat.find (hex x)
  refine ⟨fun x ↦ g (idx x) x, isBaireClassOne_iff.mpr ⟨h, hhc, fun x ↦ ?_⟩,
    fun x ↦ ⟨idx x, Nat.find_spec (hex x), rfl⟩⟩
  let N := idx x
  have hxKN : x ∈ K N := Nat.find_spec (hex x)
  have hxNotLt (q : ℕ) (hq : q < N) : x ∉ K q := Nat.find_min (hex x) hq
  have hxNotEN : x ∉ E N := fun hxE ↦ by
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp hxE
    exact hxNotLt q (Finset.mem_range.mp hq) hxq
  have ha_lt_ev : ∀ᶠ m in atTop, ∀ p ∈ Finset.range N, a p m x = 0 := by
    rw [eventually_all_finset]
    intro p hp
    by_cases hne : (K p).Nonempty
    · filter_upwards [eventually_one_le_mul_infDist (hKc p) hne
        (hxNotLt p (Finset.mem_range.mp hp))] with m hm
      simp only [a, hne, ↓reduceIte, max_eq_left_iff]
      linarith
    · exact Eventually.of_forall fun m ↦ by simp [a, hne]
  have hbN_ev : ∀ᶠ m in atTop, b N m x = 1 := by
    by_cases hne : (E N).Nonempty
    · filter_upwards [eventually_one_le_mul_infDist (hEc N) hne hxNotEN] with m hm
      simp only [b, hne, ↓reduceIte, min_eq_left hm]
    · exact Eventually.of_forall fun m ↦ by simp [b, hne]
  have hconst_ev : ∀ᶠ m in atTop, h m x = g N x := by
    filter_upwards [ha_lt_ev, hbN_ev, eventually_ge_atTop N] with m ha_lt hbN hmN
    dsimp only [h]
    rw [Finset.sum_eq_single N]
    · have hKN_ne : (K N).Nonempty := ⟨x, hxKN⟩
      have haN : a N m x = 1 := by simp [a, hKN_ne, infDist_zero_of_mem hxKN]
      rw [haN, hbN, one_mul, one_smul]
    · intro p _ hpN
      rcases lt_or_gt_of_ne hpN with hlt | hgt
      · rw [ha_lt p (Finset.mem_range.mpr hlt), zero_mul, zero_smul]
      · have hxEp : x ∈ E p := mem_iUnion₂.mpr ⟨N, Finset.mem_range.mpr hgt, hxKN⟩
        have hEp_ne : (E p).Nonempty := ⟨x, hxEp⟩
        have hbp : b p m x = 0 := by simp [b, hEp_ne, infDist_zero_of_mem hxEp]
        rw [hbp, mul_zero, zero_smul]
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hmN)) hnot
  exact tendsto_const_nhds.congr' (hconst_ev.mono fun _ hm ↦ hm.symm)

/-- **Fosgerau--Rogers--Hansell Theorem**: on any pseudometric space `X`, every
$F_\sigma$-measurable map `φ : X → Z` (`Descriptive.IsBaireOne φ`) into a real seminormed space
`Z` admitting a $\sigma$-discrete Hansell base (`TopologicalSpace.IsSigmaDiscreteMap φ`) is of
Baire class one (`IsBaireClassOne φ`). -/
theorem Descriptive.IsBaireOne.isBaireClassOne_of_isSigmaDiscreteMap
    {X Z : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    {φ : X → Z} (hborel : Descriptive.IsBaireOne φ)
    (hsd : TopologicalSpace.IsSigmaDiscreteMap φ) :
    IsBaireClassOne φ := by
  refine IsBaireClassOne.of_forall_norm_sub_le fun ε hε ↦ ?_
  obtain ⟨ℬ, hℬ_sd, hbase⟩ := isSigmaDiscreteMap_iff.mp hsd
  obtain ⟨B, hℬ_eq, hB_disc⟩ := isSigmaDiscreteSetFamily_iff.mp hℬ_sd
  let B' : ℕ → Set (Set X) := fun n ↦ {S ∈ B n | ∃ z : Z, S ⊆ φ ⁻¹' ball z ε}
  choose zval hzval using fun (n : ℕ) (S : B' n) ↦ S.property.2
  let A : ∀ n : ℕ, B' n → Set X := fun n S ↦ closure S.val ∩ φ ⁻¹' ball (zval n S) ε
  have hA_Fσ (n : ℕ) (S : B' n) : PaperLib.Descriptive.IsBoldfaceSigma0 2 (A n S) :=
    ((PaperLib.Descriptive.isBoldfacePi0_one_iff.mpr isClosed_closure).isBoldfaceSigma0_succ).inter
      (Descriptive.isBaireOne_iff.mp hborel _ isOpen_ball)
  have hA_disc (n : ℕ) : IsDiscreteFamily (A n) := by
    have hcoe : IsDiscreteFamily ((↑) : B' n → Set X) :=
      isDiscreteSetFamily_iff_isDiscreteFamily_coe.mp ((hB_disc n).mono (sep_subset _ _))
    exact hcoe.closure.mono fun _ ↦ inter_subset_left
  choose C₀ hC₀_closed hC₀_eq using fun (n : ℕ) (S : B' n) ↦
    PaperLib.Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed.mp (hA_Fσ n S)
  let I : ℕ → Type _ := fun p ↦ B' (Nat.unpair p).1
  let C : ∀ p : ℕ, I p → Set X := fun p S ↦ C₀ (Nat.unpair p).1 S (Nat.unpair p).2
  let z : ∀ p : ℕ, I p → Z := fun p S ↦ zval (Nat.unpair p).1 S
  have hC_sub_A (p : ℕ) (S : I p) : C p S ⊆ A (Nat.unpair p).1 S := by
    dsimp only [C]
    rw [hC₀_eq (Nat.unpair p).1 S]
    exact subset_iUnion (C₀ (Nat.unpair p).1 S) (Nat.unpair p).2
  have hC_disc (p : ℕ) : IsDiscreteFamily (C p) :=
    (hA_disc (Nat.unpair p).1).mono (hC_sub_A p)
  have hC_closed (p : ℕ) (S : I p) : IsClosed (C p S) :=
    hC₀_closed (Nat.unpair p).1 S (Nat.unpair p).2
  let K : ℕ → Set X := fun p ↦ ⋃ S : I p, C p S
  have hK_closed (p : ℕ) : IsClosed (K p) := (hC_disc p).isClosed_iUnion (hC_closed p)
  have hmem_K {x : X} (p n k : ℕ) (hn : n = (Nat.unpair p).1) (hk : k = (Nat.unpair p).2)
      (S : B' n) (hxk : x ∈ C₀ n S k) : x ∈ K p := by
    subst hn
    subst hk
    exact mem_iUnion.mpr ⟨S, hxk⟩
  have hK_cov : (⋃ p : ℕ, K p) = Set.univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    have hxball : x ∈ φ ⁻¹' ball (φ x) ε := mem_ball_self hε
    have hsub_eq := isFunctionBase_iff_sUnion_subset.mp hbase (ball (φ x) ε) isOpen_ball
    obtain ⟨S₀, ⟨hS₀ℬ, hS₀sub⟩, hxS₀⟩ := mem_sUnion.mp (hsub_eq ▸ hxball)
    obtain ⟨n, hS₀Bn⟩ := mem_iUnion.mp (hℬ_eq ▸ hS₀ℬ)
    let S : B' n := ⟨S₀, hS₀Bn, φ x, hS₀sub⟩
    have hxA : x ∈ A n S := ⟨subset_closure hxS₀, hzval n S hxS₀⟩
    obtain ⟨k, hxk⟩ := mem_iUnion.mp (hC₀_eq n S ▸ hxA)
    have hpair := Nat.unpair_pair n k
    exact mem_iUnion.mpr ⟨Nat.pair n k,
      hmem_K (Nat.pair n k) n k (congrArg Prod.fst hpair).symm (congrArg Prod.snd hpair).symm
        S hxk⟩
  choose g hgc hg_eq using fun p : ℕ ↦ exists_continuous_eq_on_isDiscreteFamily (hC_disc p) (z p)
  obtain ⟨ψ, hψ_b1, hψ_spec⟩ :=
    exists_isBaireClassOne_piecewise_isClosed_cover hK_closed hK_cov g hgc
  refine ⟨ψ, hψ_b1, fun x ↦ ?_⟩
  obtain ⟨p, hxp, hψx⟩ := hψ_spec x
  obtain ⟨S, hxS⟩ := mem_iUnion.mp hxp
  rw [hψx, hg_eq p S x hxS]
  have hxA : x ∈ A (Nat.unpair p).1 S := hC_sub_A p S hxS
  have hlt : ‖φ x - z p S‖ < ε := by
    simpa only [mem_preimage, mem_ball, dist_eq_norm] using hxA.2
  rw [norm_sub_rev]
  exact hlt.le

end FosgerauRogers

/-! ### 4. Stegall's closed-set small-oscillation criterion -/

section StegallCriterion

private structure SetIdx (X : Type*) where
  val : Set X

private lemma exists_isSigmaDiscreteSetFamily_isBoldfaceSigma0_two_ediam_lt
    {X Z : Type*} [PseudoMetricSpace X] [PseudoEMetricSpace Z] {φ : X → Z} {ε : ℝ} (hε : 0 < ε)
    (hosc : ∀ C : Set X, IsClosed C → C.Nonempty →
      ∃ U : Set X, IsOpen U ∧ (U ∩ C).Nonempty ∧
        Metric.ediam (φ '' (U ∩ C)) < ENNReal.ofReal ε) :
    ∃ ℰ : Set (Set X),
      IsSigmaDiscreteSetFamily ℰ ∧
      (∀ E ∈ ℰ, PaperLib.Descriptive.IsBoldfaceSigma0 2 E) ∧
      ⋃₀ ℰ = Set.univ ∧
      ∀ E ∈ ℰ, Metric.ediam (φ '' E) < ENNReal.ofReal ε := by
  classical
  obtain ⟨lo, wf⟩ := exists_wellFoundedLT (SetIdx X)
  let step : ∀ i : SetIdx X, (∀ j < i, {U : Set X // IsOpen U}) → {U : Set X // IsOpen U} :=
    fun i rec ↦
      let W : Set X := ⋃ j : {j : SetIdx X // j < i}, (rec j.val j.property).val
      let hWo : IsOpen W := isOpen_iUnion fun j ↦ (rec j.val j.property).property
      let C : Set X := Wᶜ
      if hCne : C.Nonempty then
        let h := hosc C hWo.isClosed_compl hCne
        ⟨h.choose, h.choose_spec.1⟩
      else
        ⟨∅, isOpen_empty⟩
  let U_sub : SetIdx X → {U : Set X // IsOpen U} := wellFounded_lt.fix step
  let U : SetIdx X → Set X := fun i ↦ (U_sub i).val
  have hUo (i : SetIdx X) : IsOpen (U i) := (U_sub i).property
  let Wlt : SetIdx X → Set X := fun i ↦ ⋃ j : {j : SetIdx X // j < i}, U j.val
  let C : SetIdx X → Set X := fun i ↦ (Wlt i)ᶜ
  have hstep_spec (i : SetIdx X) (hCne : (C i).Nonempty) :
      (U i ∩ C i).Nonempty ∧ Metric.ediam (φ '' (U i ∩ C i)) < ENNReal.ofReal ε := by
    have hfix : U_sub i = step i (fun j _ ↦ U_sub j) := wellFounded_lt.fix_eq step i
    dsimp only [U, C, Wlt] at hCne ⊢
    rw [hfix]
    simp only [step, hCne, ↓reduceDIte]
    exact (hosc _ (isOpen_iUnion fun j : {j : SetIdx X // j < i} ↦
        (U_sub j.val).property).isClosed_compl
      hCne).choose_spec.2
  have hcov : (⋃ i : SetIdx X, U i) = Set.univ := by
    by_contra hnotcov
    have hex_out : ∃ x₀ : X, x₀ ∉ ⋃ i : SetIdx X, U i := by
      by_contra! hall
      exact hnotcov (eq_univ_of_forall hall)
    obtain ⟨x₀, hx₀⟩ := hex_out
    have hCne_all (i : SetIdx X) : (C i).Nonempty := by
      refine ⟨x₀, fun hxW ↦ hx₀ ?_⟩
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hxW
      exact mem_iUnion.mpr ⟨j.val, hxj⟩
    choose p hp using fun i : SetIdx X ↦ (hstep_spec i (hCne_all i)).1
    have hinj : Injective (fun s : Set X ↦ p ⟨s⟩) := by
      intro s₁ s₂ heq
      dsimp only at heq
      rcases lt_trichotomy (⟨s₁⟩ : SetIdx X) ⟨s₂⟩ with hlt | h_eq | hgt
      · exfalso
        have hp₁ : p ⟨s₁⟩ ∈ Wlt ⟨s₂⟩ := mem_iUnion.mpr ⟨⟨⟨s₁⟩, hlt⟩, (hp ⟨s₁⟩).1⟩
        exact (hp ⟨s₂⟩).2 (heq ▸ hp₁)
      · exact congrArg SetIdx.val h_eq
      · exfalso
        have hp₂ : p ⟨s₂⟩ ∈ Wlt ⟨s₁⟩ := mem_iUnion.mpr ⟨⟨⟨s₂⟩, hgt⟩, (hp ⟨s₂⟩).1⟩
        exact (hp ⟨s₁⟩).2 (heq.symm ▸ hp₂)
    exact Function.cantor_injective (fun s : Set X ↦ p ⟨s⟩) hinj
  obtain ⟨E, hE_sub, hE_Fσ, hE_disc, -, hE_cov⟩ :=
    exists_isDiscreteFamily_isBoldfaceSigma0_two_refinement_wellFoundedLT U hUo hcov
  refine ⟨⋃ k : ℕ, Set.range (E k), isSigmaDiscreteSetFamily_iff.mpr
    ⟨fun k ↦ Set.range (E k), rfl, fun k ↦ (hE_disc k).isDiscreteSetFamily_range⟩, ?_, ?_, ?_⟩
  · rintro _ hA
    obtain ⟨k, i, rfl⟩ := mem_iUnion.mp hA
    exact hE_Fσ k i
  · rw [sUnion_iUnion]
    simpa only [sUnion_range] using hE_cov
  · rintro _ hA
    obtain ⟨k, i, rfl⟩ := mem_iUnion.mp hA
    have hsub_UC : E k i ⊆ U i ∩ C i := by
      intro x hx
      obtain ⟨hxU, hxnot⟩ := hE_sub k i hx
      refine ⟨hxU, fun hxW ↦ hxnot ?_⟩
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hxW
      exact mem_iUnion₂.mpr ⟨j.val, j.property, hxj⟩
    rcases (E k i).eq_empty_or_nonempty with hemp | hne
    · rw [hemp, image_empty, Metric.ediam_empty]
      exact ENNReal.ofReal_pos.mpr hε
    · have hCne : (C i).Nonempty := (hne.mono hsub_UC).mono inter_subset_right
      exact (Metric.ediam_mono (image_mono hsub_UC)).trans_lt (hstep_spec i hCne).2

/-- **Stegall's Closed-Set Small-Oscillation Criterion**: let `X` be a pseudometric space and let
`Z` be a real seminormed space. If for every `ε > 0` and every nonempty closed subset `C ⊆ X` there
exists an open subset `U ⊆ X` meeting `C` with `Metric.ediam (φ '' (U ∩ C)) < ENNReal.ofReal ε`,
then `φ : X → Z` is of Baire class one. -/
theorem isBaireClassOne_of_forall_isClosed_exists_isOpen_ediam_lt
    {X Z : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    {φ : X → Z}
    (hosc : ∀ ε : ℝ, 0 < ε → ∀ C : Set X, IsClosed C → C.Nonempty →
      ∃ U : Set X, IsOpen U ∧ (U ∩ C).Nonempty ∧
        Metric.ediam (φ '' (U ∩ C)) < ENNReal.ofReal ε) :
    IsBaireClassOne φ := by
  choose ℰ hℰ_sd hℰ_Fσ hℰ_cov hℰ_diam using fun r : ℕ ↦
    exists_isSigmaDiscreteSetFamily_isBoldfaceSigma0_two_ediam_lt (by positivity)
      (hosc (1 / ((r : ℝ) + 1)) (by positivity))
  let ℬ : Set (Set X) := ⋃ r : ℕ, ℰ r
  have hℬ_sd : IsSigmaDiscreteSetFamily ℬ := .iUnion_nat hℰ_sd
  have hℬ_Fσ : ∀ E ∈ ℬ, PaperLib.Descriptive.IsBoldfaceSigma0 2 E := by
    intro E hE
    obtain ⟨r, hr⟩ := mem_iUnion.mp hE
    exact hℰ_Fσ r E hr
  have hbase : IsFunctionBase ℬ φ := by
    refine isFunctionBase_iff_sUnion_subset.mpr fun W hWo ↦
      Subset.antisymm (fun x hxW ↦ ?_) (sUnion_subset fun _ hE ↦ hE.2)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hWo (φ x) hxW
    obtain ⟨r, hr⟩ := exists_nat_one_div_lt hδ
    obtain ⟨E, hE_mem, hxE⟩ := mem_sUnion.mp (hℰ_cov r ▸ mem_univ x)
    refine mem_sUnion.mpr ⟨E, ⟨mem_iUnion.mpr ⟨r, hE_mem⟩, fun y hyE ↦ ?_⟩, hxE⟩
    have hed : edist (φ y) (φ x) < ENNReal.ofReal (1 / ((r : ℝ) + 1)) :=
      (Metric.edist_le_ediam_of_mem (mem_image_of_mem φ hyE) (mem_image_of_mem φ hxE)).trans_lt
        (hℰ_diam r E hE_mem)
    rw [edist_dist] at hed
    have hdist : dist (φ y) (φ x) < 1 / ((r : ℝ) + 1) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hed
    exact hball (mem_ball.mpr (hdist.trans hr))
  have hborel : Descriptive.IsBaireOne φ :=
    isBaireOne_of_isSigmaDiscreteSetFamily_isFunctionBase hℬ_sd hℬ_Fσ hbase
  exact hborel.isBaireClassOne_of_isSigmaDiscreteMap (isSigmaDiscreteMap_iff.mpr ⟨ℬ, hℬ_sd, hbase⟩)

end StegallCriterion

/-! ### 5. Concrete step-function and separation witnesses on $\mathbb{R}$ -/

section RealWitnesses

/-- The real floor map `x ↦ (⌊x⌋ : ℝ)` is discontinuous at every integer `(z : ℝ)`. -/
theorem not_continuousAt_floor_intCast_real (z : ℤ) :
    ¬ ContinuousAt (fun x : ℝ ↦ (⌊x⌋ : ℝ)) (z : ℝ) := by
  intro hc
  let xseq : ℕ → ℝ := fun n ↦ (z : ℝ) - 1 / ((n : ℝ) + 2)
  have hx_tend : Tendsto xseq atTop (𝓝 (z : ℝ)) := by
    have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    simpa only [xseq, sub_zero] using tendsto_const_nhds.sub hinv
  have hfl_eq (n : ℕ) : (⌊xseq n⌋ : ℝ) = (z : ℝ) - 1 := by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hle1 : 1 / ((n : ℝ) + 2) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hfloor : ⌊xseq n⌋ = z - 1 := Int.floor_eq_iff.mpr
      ⟨by push_cast; dsimp [xseq]; linarith, by push_cast; dsimp [xseq]; linarith⟩
    rw [hfloor]
    push_cast
    rfl
  have hlim := hc.tendsto.comp hx_tend
  simp only [Function.comp_def, hfl_eq, Int.floor_intCast] at hlim
  have heq : (z : ℝ) = (z : ℝ) - 1 :=
    tendsto_nhds_unique hlim (tendsto_const_nhds (x := (z : ℝ) - 1))
  linarith

/-- The real floor map `x ↦ (⌊x⌋ : ℝ)` is discontinuous at `0`. -/
theorem not_continuousAt_floor_zero_real :
    ¬ ContinuousAt (fun x : ℝ ↦ (⌊x⌋ : ℝ)) 0 := by
  simpa using not_continuousAt_floor_intCast_real 0

/-- The half-open integer intervals `{[z, z + 1) | z : ℤ}` form a $\sigma$-discrete collection in
`ℝ`. -/
theorem TopologicalSpace.isSigmaDiscreteSetFamily_Ico_int_real :
    IsSigmaDiscreteSetFamily (Set.range fun z : ℤ ↦ Set.Ico (z : ℝ) ((z : ℝ) + 1)) :=
  (Set.countable_range _).isSigmaDiscreteSetFamily

/-- The half-open integer intervals `{[z, z + 1) | z : ℤ}` form a Hansell base for the floor map
`x ↦ (⌊x⌋ : ℝ)`. -/
theorem TopologicalSpace.isFunctionBase_Ico_int_floor_real :
    IsFunctionBase (Set.range fun z : ℤ ↦ Set.Ico (z : ℝ) ((z : ℝ) + 1))
      (fun x : ℝ ↦ (⌊x⌋ : ℝ)) := by
  refine isFunctionBase_of_const_on_cover ?_ ?_
  · refine eq_univ_of_forall fun x ↦ mem_sUnion.mpr
      ⟨Set.Ico (⌊x⌋ : ℝ) ((⌊x⌋ : ℝ) + 1), mem_range_self ⌊x⌋,
        Int.floor_le x, Int.lt_floor_add_one x⟩
  · rintro _ ⟨z, rfl⟩ x hx y hy
    rw [Int.floor_eq_iff.mpr hx, Int.floor_eq_iff.mpr hy]

private lemma isBaireOne_and_isSigmaDiscreteMap_floor_real :
    Descriptive.IsBaireOne (fun x : ℝ ↦ (⌊x⌋ : ℝ)) ∧
      IsSigmaDiscreteMap (fun x : ℝ ↦ (⌊x⌋ : ℝ)) := by
  refine isBaireOne_and_isSigmaDiscreteMap_of_const_on_sigmaDiscrete_cover
    isSigmaDiscreteSetFamily_Ico_int_real ?_ ?_ ?_
  · rintro _ ⟨z, rfl⟩
    have heq : Set.Ico (z : ℝ) ((z : ℝ) + 1) = Set.Ici (z : ℝ) ∩ Set.Iio ((z : ℝ) + 1) := by
      ext y
      simp only [mem_Ico, mem_inter_iff, mem_Ici, mem_Iio]
    dsimp only
    rw [heq]
    exact
      ((PaperLib.Descriptive.isBoldfacePi0_one_iff.mpr isClosed_Ici).isBoldfaceSigma0_succ).inter
      isOpen_Iio.isBoldfaceSigma0_two
  · exact eq_univ_of_forall fun x ↦ mem_sUnion.mpr
      ⟨Set.Ico (⌊x⌋ : ℝ) ((⌊x⌋ : ℝ) + 1), mem_range_self ⌊x⌋,
        Int.floor_le x, Int.lt_floor_add_one x⟩
  · rintro _ ⟨z, rfl⟩ x hx y hy
    rw [Int.floor_eq_iff.mpr hx, Int.floor_eq_iff.mpr hy]

/-- The real floor map `x ↦ (⌊x⌋ : ℝ)` is $F_\sigma$-measurable (`Descriptive.IsBaireOne`). -/
theorem isBaireOne_floor_real : Descriptive.IsBaireOne (fun x : ℝ ↦ (⌊x⌋ : ℝ)) :=
  isBaireOne_and_isSigmaDiscreteMap_floor_real.1

/-- The real floor map `x ↦ (⌊x⌋ : ℝ)` is a $\sigma$-discrete map. -/
theorem TopologicalSpace.isSigmaDiscreteMap_floor_real :
    IsSigmaDiscreteMap (fun x : ℝ ↦ (⌊x⌋ : ℝ)) :=
  isBaireOne_and_isSigmaDiscreteMap_floor_real.2

/-- The real floor map `x ↦ (⌊x⌋ : ℝ)` is of Baire class one (`IsBaireClassOne`). -/
theorem isBaireClassOne_floor_real : IsBaireClassOne (fun x : ℝ ↦ (⌊x⌋ : ℝ)) :=
  isBaireOne_floor_real.isBaireClassOne_of_isSigmaDiscreteMap isSigmaDiscreteMap_floor_real

private lemma ediam_image_lt_of_const {X Y : Type*} [PseudoEMetricSpace Y] {f : X → Y}
    {S : Set X} {ε : ℝ} (hε : 0 < ε) (hconst : ∀ x ∈ S, ∀ y ∈ S, f x = f y) :
    Metric.ediam (f '' S) < ENNReal.ofReal ε :=
  (Metric.ediam_image_le_iff.mpr fun x hx y hy ↦ by simp [hconst x hx y hy]).trans_lt
    (ENNReal.ofReal_pos.mpr hε)

/-- Direct verification of Stegall's small-oscillation condition for the real floor map
`x ↦ (⌊x⌋ : ℝ)`: every nonempty subset `C ⊆ ℝ` meets an open interval `U` on which `x ↦ (⌊x⌋ : ℝ)`
is constant (hence has extended diameter `0 < ENNReal.ofReal ε`). -/
theorem exists_isOpen_ediam_lt_floor_real {ε : ℝ} (hε : 0 < ε) {C : Set ℝ} (hCne : C.Nonempty) :
    ∃ U : Set ℝ, IsOpen U ∧ (U ∩ C).Nonempty ∧
      Metric.ediam ((fun x : ℝ ↦ (⌊x⌋ : ℝ)) '' (U ∩ C)) < ENNReal.ofReal ε := by
  obtain ⟨c, hcC⟩ := hCne
  let z : ℤ := ⌊c⌋
  by_cases h1 : (Set.Ioo (z : ℝ) ((z : ℝ) + 1) ∩ C).Nonempty
  · refine ⟨Set.Ioo (z : ℝ) ((z : ℝ) + 1), isOpen_Ioo, h1,
      ediam_image_lt_of_const hε fun x hx y hy ↦ ?_⟩
    rw [Int.floor_eq_iff.mpr ⟨hx.1.1.le, hx.1.2⟩, Int.floor_eq_iff.mpr ⟨hy.1.1.le, hy.1.2⟩]
  · by_cases h2 : (Set.Ioo ((z : ℝ) - 1) (z : ℝ) ∩ C).Nonempty
    · refine ⟨Set.Ioo ((z : ℝ) - 1) (z : ℝ), isOpen_Ioo, h2,
        ediam_image_lt_of_const hε fun x hx y hy ↦ ?_⟩
      have hx' : ⌊x⌋ = z - 1 := Int.floor_eq_iff.mpr
        ⟨by push_cast; linarith [hx.1.1], by push_cast; linarith [hx.1.2]⟩
      have hy' : ⌊y⌋ = z - 1 := Int.floor_eq_iff.mpr
        ⟨by push_cast; linarith [hy.1.1], by push_cast; linarith [hy.1.2]⟩
      rw [hx', hy']
    · have hcz : c = (z : ℝ) := by
        have hlo : (z : ℝ) ≤ c := Int.floor_le c
        have hhi : c < (z : ℝ) + 1 := Int.lt_floor_add_one c
        rcases eq_or_lt_of_le hlo with heq | hlt
        · exact heq.symm
        · exact False.elim (h1 ⟨c, ⟨hlt, hhi⟩, hcC⟩)
      refine ⟨Set.Ioo ((z : ℝ) - 1) ((z : ℝ) + 1), isOpen_Ioo,
        ⟨(z : ℝ), ⟨by linarith, by linarith⟩, hcz ▸ hcC⟩,
        ediam_image_lt_of_const hε fun x hx y hy ↦ ?_⟩
      have hxz : x = (z : ℝ) := by
        rcases lt_trichotomy x (z : ℝ) with hlt | heq | hgt
        · exact False.elim (h2 ⟨x, ⟨hx.1.1, hlt⟩, hx.2⟩)
        · exact heq
        · exact False.elim (h1 ⟨x, ⟨hgt, hx.1.2⟩, hx.2⟩)
      have hyz : y = (z : ℝ) := by
        rcases lt_trichotomy y (z : ℝ) with hlt | heq | hgt
        · exact False.elim (h2 ⟨y, ⟨hy.1.1, hlt⟩, hy.2⟩)
        · exact heq
        · exact False.elim (h1 ⟨y, ⟨hgt, hy.1.2⟩, hy.2⟩)
      rw [hxz, hyz]

/-- Dirichlet's rational indicator `Set.indicator (Set.range ((↑) : ℚ → ℝ)) (1 : ℝ → ℝ)` admits the
four-element Hansell base `{∅, ℚ, ℝ \ ℚ, ℝ}`. -/
theorem TopologicalSpace.isFunctionBase_indicator_rat_range :
    IsFunctionBase
      ({∅, Set.range ((↑) : ℚ → ℝ), (Set.range ((↑) : ℚ → ℝ))ᶜ, Set.univ} : Set (Set ℝ))
      (Set.indicator (Set.range ((↑) : ℚ → ℝ)) (1 : ℝ → ℝ)) := by
  let Q : Set ℝ := Set.range ((↑) : ℚ → ℝ)
  intro V _
  by_cases h1 : (1 : ℝ) ∈ V <;> by_cases h0 : (0 : ℝ) ∈ V
  · refine ⟨{Set.univ}, by simp, ?_⟩
    rw [sUnion_singleton]
    ext x
    by_cases hxq : x ∈ Q <;> simp [Q, hxq, h1, h0]
  · refine ⟨{Q}, by simp [Q], ?_⟩
    rw [sUnion_singleton]
    ext x
    by_cases hxq : x ∈ Q <;> simp [Q, hxq, h1, h0]
  · refine ⟨{Qᶜ}, by simp [Q], ?_⟩
    rw [sUnion_singleton]
    ext x
    by_cases hxq : x ∈ Q <;> simp [Q, hxq, h1, h0]
  · refine ⟨{∅}, by simp, ?_⟩
    rw [sUnion_singleton]
    ext x
    by_cases hxq : x ∈ Q <;> simp [Q, hxq, h1, h0]

/-- Sharpness of $F_\sigma$-measurability in the Fosgerau--Rogers--Hansell theorem: Dirichlet's
rational indicator `Set.indicator (Set.range ((↑) : ℚ → ℝ)) (1 : ℝ → ℝ)` is a $\sigma$-discrete
map (even though it is neither `Descriptive.IsBaireOne` nor `IsBaireClassOne`). -/
theorem TopologicalSpace.isSigmaDiscreteMap_indicator_rat_range :
    IsSigmaDiscreteMap (Set.indicator (Set.range ((↑) : ℚ → ℝ)) (1 : ℝ → ℝ)) := by
  refine ⟨{∅, Set.range ((↑) : ℚ → ℝ), (Set.range ((↑) : ℚ → ℝ))ᶜ, Set.univ}, ?_,
    isFunctionBase_indicator_rat_range⟩
  exact (Set.toFinite _).countable.isSigmaDiscreteSetFamily

/-- On every nonempty open subset `U ⊆ ℝ`, the image of `U` under Dirichlet's rational indicator
has extended diameter at least `1`. -/
theorem one_le_ediam_image_indicator_rat_range_of_isOpen {U : Set ℝ} (hUo : IsOpen U)
    (hUne : U.Nonempty) :
    1 ≤ Metric.ediam (Set.indicator (Set.range ((↑) : ℚ → ℝ)) (1 : ℝ → ℝ) '' U) := by
  obtain ⟨x, hxU⟩ := hUne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUo x hxU
  obtain ⟨q, hqx, hqδ⟩ := exists_rat_btwn (by linarith : x < x + δ)
  obtain ⟨r, hr_irr, hrx, hrδ⟩ := exists_irrational_btwn (by linarith : x < x + δ)
  have hqU : (q : ℝ) ∈ U := hball (by
    rw [mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
    linarith)
  have hrU : r ∈ U := hball (by
    rw [mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
    linarith)
  have hfq : Set.indicator (Set.range ((↑) : ℚ → ℝ)) (1 : ℝ → ℝ) q = 1 :=
    indicator_of_mem (mem_range_self q) _
  have hfr : Set.indicator (Set.range ((↑) : ℚ → ℝ)) (1 : ℝ → ℝ) r = 0 :=
    indicator_of_notMem hr_irr _
  have hed : (1 : ℝ≥0∞) = edist (1 : ℝ) (0 : ℝ) := by
    rw [edist_dist, Real.dist_eq, sub_zero, abs_one, ENNReal.ofReal_one]
  rw [hed, ← hfq, ← hfr]
  exact Metric.edist_le_ediam_of_mem (mem_image_of_mem _ hqU) (mem_image_of_mem _ hrU)

/-- Dirichlet's rational indicator on `ℝ` refutes Stegall's closed-set small-oscillation
hypothesis. -/
theorem not_forall_isClosed_exists_isOpen_ediam_lt_indicator_rat_range :
    ¬ ∀ ε : ℝ, 0 < ε → ∀ C : Set ℝ, IsClosed C → C.Nonempty →
      ∃ U : Set ℝ, IsOpen U ∧ (U ∩ C).Nonempty ∧
        Metric.ediam (Set.indicator (Set.range ((↑) : ℚ → ℝ)) (1 : ℝ → ℝ) '' (U ∩ C)) <
          ENNReal.ofReal ε := by
  intro hosc
  obtain ⟨U, hUo, hUne, hdiam⟩ := hosc (1 / 2) (by norm_num) Set.univ isClosed_univ univ_nonempty
  rw [inter_univ] at hUne hdiam
  have hle : (1 : ℝ≥0∞) ≤
      Metric.ediam (Set.indicator (Set.range ((↑) : ℚ → ℝ)) (1 : ℝ → ℝ) '' U) :=
    one_le_ediam_image_indicator_rat_range_of_isOpen hUo hUne
  have hlt : (1 : ℝ≥0∞) < ENNReal.ofReal (1 / 2) := hle.trans_lt hdiam
  have hge : ENNReal.ofReal (1 / 2) < (1 : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  exact lt_irrefl _ (hlt.trans hge)

end RealWitnesses

end
