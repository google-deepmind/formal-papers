module

public import Mathlib.Analysis.Oscillation
public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Topology.UniformSpace.Equicontinuity

import Mathlib.Data.Rat.Denumerable
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Indicator
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Baire Class One Maps and Osgood's Theorems

This module develops pointwise metric oscillation, Baire class one maps (`IsBaireClassOne`),
Baire's generic continuity theorem, and Osgood's local boundedness and generic equicontinuity
theorems:

1. **Oscillation semicontinuity and $G_\delta$ loci**: upper semicontinuity of `oscillationWithin`
   and `oscillation`, open strict sublevel sets, and $G_\delta$ zero-oscillation continuity loci.
2. **Baire class one maps (`IsBaireClassOne`)**: sequential pointwise limits of continuous maps,
   with composition, indexed product (`pi`), binary pairing (`prodMk`), lattice (`sup`/`inf`), and
   algebraic closure (`mul`/`add`, `inv`/`neg`, `div`/`sub`, `smul`/`vadd`).
3. **Baire's generic continuity and measurability**: $F_\sigma$ open preimages, Baire and Borel
   measurability, and unconditional comeagre (`∈ residual X`) continuity loci into
   `PseudoMetrizableSpace` targets (dense $G_\delta$ when `[BaireSpace X]`).
4. **Osgood's theorems**: open comeagre (dense on Baire spaces) local boundedness for pointwise
   bounded continuous families, metric invariance of `EquicontinuousAt` for convergent sequences,
   and comeagre $G_\delta$ `EquicontinuousAt` loci for pointwise convergent continuous sequences.
5. **Separation witnesses**: `{0}`-indicator on `ℝ`, Dirichlet's rational indicator on `ℝ`, and an
   explicit finite-sum Baire class one map `ℚ → ℝ` with empty `ContinuousAt` locus.

## Main declarations

- `isOpen_setOf_oscillationWithin_lt`, `isOpen_setOf_oscillation_lt`,
  `upperSemicontinuous_oscillationWithin`, `upperSemicontinuous_oscillation`,
  `isClosed_setOf_le_oscillationWithin`, `isClosed_setOf_le_oscillation`,
  `isGδ_setOf_oscillationWithin_eq_zero`, `isGδ_setOf_oscillation_eq_zero`,
  `inter_setOf_oscillationWithin_eq_zero`, `setOf_oscillation_eq_zero`.
- `IsBaireClassOne`, `isBaireClassOne_def`, `isBaireClassOne_iff`, `Continuous.isBaireClassOne`,
  `isBaireClassOne_const`, `isBaireClassOne_id`, `isBaireClassOne_id'`,
  `IsBaireClassOne.comp_continuous`, `Continuous.comp_isBaireClassOne`, `IsBaireClassOne.pi`,
  `IsBaireClassOne.prodMk`, `IsBaireClassOne.mul`, `IsBaireClassOne.add`, `IsBaireClassOne.inv`,
  `IsBaireClassOne.neg`, `IsBaireClassOne.div`, `IsBaireClassOne.sub`, `IsBaireClassOne.smul`,
  `IsBaireClassOne.vadd`, `IsBaireClassOne.sup`, `IsBaireClassOne.inf`.
- `isGδ_setOf_equicontinuousAt`, `isGδ_setOf_equicontinuousAt_pseudoMetrizable`,
  `equicontinuousAt_iff_of_tendsto_nat`, `mem_residual_equicontinuousAt_of_tendsto_nat`,
  `dense_setOf_equicontinuousAt_of_tendsto_nat`, `mem_residual_equicontinuousAt_pseudoMetrizable`,
  `dense_setOf_equicontinuousAt_pseudoMetrizable`.
- `IsBaireClassOne.exists_isClosed_iUnion_eq_preimage`,
  `IsBaireClassOne.baireMeasurableSet_preimage`, `IsBaireClassOne.measurable`,
  `IsBaireClassOne.borel_measurable`, `IsBaireClassOne.mem_residual_continuousAt`,
  `IsBaireClassOne.eventually_residual_continuousAt`, `IsBaireClassOne.dense_setOf_continuousAt`,
  `IsBaireClassOne.nonempty_setOf_continuousAt`.
- `Metric.isOpen_setOf_exists_nhds_isBounded_iUnion_image`,
  `Metric.mem_residual_setOf_exists_nhds_isBounded_iUnion_image`,
  `Metric.dense_setOf_exists_nhds_isBounded_iUnion_image`,
  `Metric.isOpen_setOf_exists_nhds_forall_dist_le`,
  `Metric.mem_residual_setOf_exists_nhds_forall_dist_le`,
  `Metric.dense_setOf_exists_nhds_forall_dist_le`.
- `isBaireClassOne_indicator_singleton_zero`, `not_continuousAt_indicator_singleton_zero`,
  `not_continuous_indicator_singleton_zero`, `exists_isBaireClassOne_not_continuous_real`,
  `measurable_indicator_rat_range`, `not_isBaireClassOne_indicator_rat_range`,
  `exists_not_isBaireClassOne_real`, `exists_isBaireClassOne_rat_real_continuousAt_empty`.

## References

* Wanshan Lin, Xueting Tian, *Uniqueness Of Ergodic Optimization Of Top Lyapunov Exponent For
  Typical Matrix Cocycles*, arXiv:2112.12451 (2021) (source licensed under CC0 1.0).
-/

public section

open Filter Function Metric Set TopologicalSpace
open scoped ENNReal Topology Uniformity

/-! ### Oscillation upper semicontinuity and $G_\delta$ continuity loci -/

section Oscillation

variable {X Y : Type*} [TopologicalSpace X] [PseudoEMetricSpace Y]

/-- For any map `f : X → Y` into a pseudo-extended-metric space, any subset `D : Set X`, and any
threshold `c : ℝ≥0∞`, the strict sublevel set `{x : X | oscillationWithin f D x < c}` is open. -/
theorem isOpen_setOf_oscillationWithin_lt (f : X → Y) (D : Set X) (c : ℝ≥0∞) :
    IsOpen {x : X | oscillationWithin f D x < c} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  simp only [mem_ofPred_eq, oscillationWithin, Filter.mem_map, iInf_lt_iff] at hx
  obtain ⟨S, hS, hSc⟩ := hx
  obtain ⟨U, hUo, hxU, hUS⟩ := mem_nhdsWithin.1 hS
  filter_upwards [hUo.mem_nhds hxU] with y hy
  simp only [oscillationWithin, Filter.mem_map, iInf_lt_iff]
  exact ⟨S, mem_nhdsWithin.2 ⟨U, hUo, hy, hUS⟩, hSc⟩

/-- For any map `f : X → Y` into a pseudo-extended-metric space and any threshold `c : ℝ≥0∞`, the
strict sublevel set `{x : X | oscillation f x < c}` is open. -/
theorem isOpen_setOf_oscillation_lt (f : X → Y) (c : ℝ≥0∞) :
    IsOpen {x : X | oscillation f x < c} := by
  simpa only [oscillationWithin_univ_eq_oscillation] using
    isOpen_setOf_oscillationWithin_lt f univ c

/-- For any map `f : X → Y` into a pseudo-extended-metric space and any subset `D : Set X`, the
relative oscillation `oscillationWithin f D : X → ℝ≥0∞` is upper semicontinuous. -/
theorem upperSemicontinuous_oscillationWithin (f : X → Y) (D : Set X) :
    UpperSemicontinuous (oscillationWithin f D) :=
  upperSemicontinuous_iff_isOpen_preimage.2 (isOpen_setOf_oscillationWithin_lt f D)

/-- For any map `f : X → Y` into a pseudo-extended-metric space, the oscillation
`oscillation f : X → ℝ≥0∞` is upper semicontinuous. -/
theorem upperSemicontinuous_oscillation (f : X → Y) :
    UpperSemicontinuous (oscillation f) :=
  upperSemicontinuous_iff_isOpen_preimage.2 (isOpen_setOf_oscillation_lt f)

/-- For any map `f : X → Y` into a pseudo-extended-metric space, any subset `D : Set X`, and any
threshold `c : ℝ≥0∞`, the superlevel set `{x : X | c ≤ oscillationWithin f D x}` is closed. -/
theorem isClosed_setOf_le_oscillationWithin (f : X → Y) (D : Set X) (c : ℝ≥0∞) :
    IsClosed {x : X | c ≤ oscillationWithin f D x} :=
  (upperSemicontinuous_oscillationWithin f D).isClosed_preimage c

/-- For any map `f : X → Y` into a pseudo-extended-metric space and any threshold `c : ℝ≥0∞`, the
superlevel set `{x : X | c ≤ oscillation f x}` is closed. -/
theorem isClosed_setOf_le_oscillation (f : X → Y) (c : ℝ≥0∞) :
    IsClosed {x : X | c ≤ oscillation f x} :=
  (upperSemicontinuous_oscillation f).isClosed_preimage c

/-- The zero-oscillation locus `{x : X | oscillationWithin f D x = 0}` of `f : X → Y` relative to
`D` is a $G_\delta$ subset of `X`. -/
theorem isGδ_setOf_oscillationWithin_eq_zero (f : X → Y) (D : Set X) :
    IsGδ {x : X | oscillationWithin f D x = 0} := by
  have heq : {x : X | oscillationWithin f D x = 0} =
      ⋂ n : ℕ, {x : X | oscillationWithin f D x < ((n : ℝ≥0∞) + 1)⁻¹} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun hx n ↦ by simp [hx], fun hx ↦ le_antisymm ?_ zero_le⟩
    have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
      have hcomp := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using hcomp
    exact ge_of_tendsto' hlim fun n ↦ (hx n).le
  rw [heq]
  exact .iInter_of_isOpen fun n ↦ isOpen_setOf_oscillationWithin_lt f D _

/-- The zero-oscillation locus `{x : X | oscillation f x = 0}` of `f : X → Y` is a $G_\delta$
subset of `X`. -/
theorem isGδ_setOf_oscillation_eq_zero (f : X → Y) :
    IsGδ {x : X | oscillation f x = 0} := by
  simpa only [oscillationWithin_univ_eq_oscillation] using
    isGδ_setOf_oscillationWithin_eq_zero f univ

/-- Intersecting `D` with the zero-oscillation locus `{x : X | oscillationWithin f D x = 0}`
recovers the relative continuity locus `{x ∈ D | ContinuousWithinAt f D x}`. -/
theorem inter_setOf_oscillationWithin_eq_zero (f : X → Y) (D : Set X) :
    D ∩ {x : X | oscillationWithin f D x = 0} = {x ∈ D | ContinuousWithinAt f D x} := by
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, and_congr_right_iff]
  exact fun hx ↦ OscillationWithin.eq_zero_iff_continuousWithinAt f hx

/-- The zero-oscillation locus `{x : X | oscillation f x = 0}` coincides with the continuity locus
`{x : X | ContinuousAt f x}`, recovering `IsGδ.setOfPred_continuousAt` on `PseudoEMetricSpace Y`. -/
theorem setOf_oscillation_eq_zero (f : X → Y) :
    {x : X | oscillation f x = 0} = {x : X | ContinuousAt f x} := by
  ext x
  exact Oscillation.eq_zero_iff_continuousAt f x

end Oscillation

/-! ### Baire class one maps and closure properties -/

section Defs

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A map `f : X → Y` between topological spaces is of **Baire class one** (`IsBaireClassOne f`) if
it is the pointwise limit of a sequence of continuous maps `g : ℕ → X → Y`. -/
def IsBaireClassOne (f : X → Y) : Prop :=
  ∃ g : ℕ → X → Y, (∀ n, Continuous (g n)) ∧ ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x))

/-- Unfolds `IsBaireClassOne f` to the existence of a pointwise converging sequence of continuous
approximants. -/
theorem isBaireClassOne_def (f : X → Y) :
    IsBaireClassOne f =
      ∃ g : ℕ → X → Y, (∀ n, Continuous (g n)) ∧ ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x)) := by
  rfl

@[simp, grind =]
theorem isBaireClassOne_iff {f : X → Y} :
    IsBaireClassOne f ↔
      ∃ g : ℕ → X → Y, (∀ n, Continuous (g n)) ∧ ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x)) :=
  Iff.rfl

/-- Every continuous map is of Baire class one, witnessed by the constant sequence. -/
theorem Continuous.isBaireClassOne {f : X → Y} (hf : Continuous f) : IsBaireClassOne f :=
  ⟨fun _ ↦ f, fun _ ↦ hf, fun _ ↦ tendsto_const_nhds⟩

/-- Constant maps are of Baire class one. -/
@[simp high]
theorem isBaireClassOne_const {y : Y} : IsBaireClassOne (fun _ : X ↦ y) :=
  continuous_const.isBaireClassOne

/-- The identity map on a topological space is of Baire class one. -/
@[simp high]
theorem isBaireClassOne_id : IsBaireClassOne (id : X → X) :=
  continuous_id.isBaireClassOne

@[simp high]
theorem isBaireClassOne_id' : IsBaireClassOne (fun x : X ↦ x) :=
  isBaireClassOne_id

/-- Precomposing a Baire class one map `f : Y → Z` with a continuous map `h : X → Y` yields a
Baire class one map. -/
theorem IsBaireClassOne.comp_continuous {f : Y → Z} {h : X → Y}
    (hf : IsBaireClassOne f) (hh : Continuous h) :
    IsBaireClassOne (f ∘ h) := by
  obtain ⟨g, hgc, hgt⟩ := hf
  exact ⟨fun n ↦ g n ∘ h, fun n ↦ (hgc n).comp hh, fun x ↦ hgt (h x)⟩

/-- Postcomposing a Baire class one map `f : X → Y` with a continuous map `h : Y → Z` yields a
Baire class one map. -/
theorem Continuous.comp_isBaireClassOne {h : Y → Z} {f : X → Y}
    (hh : Continuous h) (hf : IsBaireClassOne f) :
    IsBaireClassOne (h ∘ f) := by
  obtain ⟨g, hgc, hgt⟩ := hf
  exact ⟨fun n ↦ h ∘ g n, fun n ↦ hh.comp (hgc n), fun x ↦ (hh.tendsto (f x)).comp (hgt x)⟩

/-- Coordinatewise tuple of an arbitrary indexed family of Baire class one maps into a product
space `∀ i, W i` is of Baire class one. -/
theorem IsBaireClassOne.pi {ι : Type*} {W : ι → Type*} [∀ i, TopologicalSpace (W i)]
    {f : ∀ i, X → W i} (hf : ∀ i, IsBaireClassOne (f i)) :
    IsBaireClassOne (fun x i ↦ f i x) := by
  choose g hgc hgt using hf
  exact ⟨fun n x i ↦ g i n x, fun n ↦ continuous_pi fun i ↦ hgc i n,
    fun x ↦ tendsto_pi_nhds.2 fun i ↦ hgt i x⟩

/-- Pairing two Baire class one maps into a binary product space yields a Baire class one map. -/
theorem IsBaireClassOne.prodMk {f : X → Y} {h : X → Z}
    (hf : IsBaireClassOne f) (hh : IsBaireClassOne h) :
    IsBaireClassOne (fun x ↦ (f x, h x)) := by
  obtain ⟨g₁, hg₁c, hg₁t⟩ := hf
  obtain ⟨g₂, hg₂c, hg₂t⟩ := hh
  exact ⟨fun n x ↦ (g₁ n x, g₂ n x), fun n ↦ (hg₁c n).prodMk (hg₂c n),
    fun x ↦ (hg₁t x).prodMk_nhds (hg₂t x)⟩

end Defs

section Algebraic

variable {X Y M : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace M]

/-- Pointwise product of two Baire class one maps into a space with continuous multiplication is
Baire class one. -/
@[to_additive /-- Pointwise sum of two Baire class one maps into a space with continuous addition
is Baire class one. -/]
theorem IsBaireClassOne.mul [Mul Y] [ContinuousMul Y] {f₁ f₂ : X → Y}
    (hf₁ : IsBaireClassOne f₁) (hf₂ : IsBaireClassOne f₂) :
    IsBaireClassOne (fun x ↦ f₁ x * f₂ x) :=
  continuous_mul.comp_isBaireClassOne (hf₁.prodMk hf₂)

/-- Pointwise inverse of a Baire class one map into a space with continuous inversion is Baire
class one. -/
@[to_additive /-- Pointwise negation of a Baire class one map into a space with continuous negation
is Baire class one. -/]
theorem IsBaireClassOne.inv [Inv Y] [ContinuousInv Y] {f : X → Y}
    (hf : IsBaireClassOne f) : IsBaireClassOne (fun x ↦ (f x)⁻¹) :=
  continuous_inv.comp_isBaireClassOne hf

/-- Pointwise quotient of two Baire class one maps into a space with continuous division is Baire
class one. -/
@[to_additive /-- Pointwise difference of two Baire class one maps into a space with continuous
subtraction is Baire class one. -/]
theorem IsBaireClassOne.div [Div Y] [ContinuousDiv Y] {f₁ f₂ : X → Y}
    (hf₁ : IsBaireClassOne f₁) (hf₂ : IsBaireClassOne f₂) :
    IsBaireClassOne (fun x ↦ f₁ x / f₂ x) :=
  continuous_div'.comp_isBaireClassOne (hf₁.prodMk hf₂)

/-- Pointwise scalar action of two Baire class one maps under `[ContinuousSMul M Y]` is Baire class
one. -/
@[to_additive /-- Pointwise additive action of two Baire class one maps under
`[ContinuousVAdd M Y]` is Baire class one. -/]
theorem IsBaireClassOne.smul [SMul M Y] [ContinuousSMul M Y] {c : X → M} {f : X → Y}
    (hc : IsBaireClassOne c) (hf : IsBaireClassOne f) :
    IsBaireClassOne (fun x ↦ c x • f x) :=
  continuous_smul.comp_isBaireClassOne (hc.prodMk hf)

/-- Pointwise supremum of two Baire class one maps into a space with continuous binary supremum is
Baire class one. -/
theorem IsBaireClassOne.sup [Max Y] [ContinuousSup Y] {f₁ f₂ : X → Y}
    (hf₁ : IsBaireClassOne f₁) (hf₂ : IsBaireClassOne f₂) :
    IsBaireClassOne (fun x ↦ f₁ x ⊔ f₂ x) :=
  continuous_sup.comp_isBaireClassOne (hf₁.prodMk hf₂)

/-- Pointwise infimum of two Baire class one maps into a space with continuous binary infimum is
Baire class one. -/
theorem IsBaireClassOne.inf [Min Y] [ContinuousInf Y] {f₁ f₂ : X → Y}
    (hf₁ : IsBaireClassOne f₁) (hf₂ : IsBaireClassOne f₂) :
    IsBaireClassOne (fun x ↦ f₁ x ⊓ f₂ x) :=
  continuous_inf.comp_isBaireClassOne (hf₁.prodMk hf₂)

end Algebraic

/-! ### Osgood's boundedness and equicontinuity theorems & Baire's generic continuity theorem -/

private lemma iUnion_interior_mem_residual_of_isClosed_cover {X : Type*} [TopologicalSpace X]
    {F : ℕ → Set X} (hFc : ∀ n, IsClosed (F n)) (hcov : ⋃ n, F n = univ) :
    (⋃ n, interior (F n)) ∈ residual X := by
  have hmem : (⋂ n, (frontier (F n))ᶜ) ∈ residual X :=
    countable_iInter_mem.2 fun n ↦
      residual_of_dense_open isClosed_frontier.isOpen_compl <| by
        rw [dense_iff_closure_eq, closure_compl, interior_frontier (hFc n), compl_empty]
  refine mem_of_superset hmem fun x hx ↦ ?_
  obtain ⟨n, hn⟩ := mem_iUnion.1 (hcov.ge (mem_univ x))
  exact mem_iUnion.2 ⟨n, self_sdiff_frontier (F n) ▸ ⟨hn, mem_iInter.1 hx n⟩⟩

section OsgoodEquicontinuity

/-- For any family of maps `g : ι → X → Y` from a topological space `X` into a uniform space `Y`
with countably generated uniformity, the equicontinuity locus `{x : X | EquicontinuousAt g x}` is a
$G_\delta$ subset of `X`. -/
theorem isGδ_setOf_equicontinuousAt {ι X Y : Type*}
    [TopologicalSpace X] [UniformSpace Y] [IsCountablyGenerated (𝓤 Y)] (g : ι → X → Y) :
    IsGδ {x : X | EquicontinuousAt g x} := by
  let _ : PseudoMetricSpace Y := UniformSpace.pseudoMetricSpace Y
  let O : ℕ → Set X := fun k ↦
    {x : X | ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, ∀ z ∈ U, ∀ i, dist (g i y) (g i z) < ((k : ℝ) + 1)⁻¹}
  have hOo (k : ℕ) : IsOpen (O k) := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨U, hUo, hxU, hU⟩
    filter_upwards [hUo.mem_nhds hxU] with w hw
    exact ⟨U, hUo, hw, hU⟩
  have heq : {x : X | EquicontinuousAt g x} = ⋂ k, O k := by
    ext x
    simp only [mem_ofPred_eq, Metric.equicontinuousAt_iff_pair, mem_iInter]
    refine ⟨fun hx k ↦ ?_, fun hx ε hε ↦ ?_⟩
    · obtain ⟨V, hV, hVdist⟩ := hx (((k : ℝ) + 1)⁻¹) (by positivity)
      obtain ⟨U, hUV, hUo, hxU⟩ := mem_nhds_iff.1 hV
      exact ⟨U, hUo, hxU, fun y hy z hz i ↦ hVdist y (hUV hy) z (hUV hz) i⟩
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      have hkε : ((k : ℝ) + 1)⁻¹ < ε := by simpa [one_div] using hk
      obtain ⟨U, hUo, hxU, hUdist⟩ := hx k
      exact ⟨U, hUo.mem_nhds hxU, fun y hy z hz i ↦ (hUdist y hy z hz i).trans hkε⟩
  rw [heq]
  exact .iInter_of_isOpen hOo

/-- For any family of maps `g : ι → X → Y` from a topological space `X` into a pseudometrizable
space `Y`, the equicontinuity locus with respect to `pseudoMetrizableSpaceUniformity Y` is a
$G_\delta$ subset of `X`. -/
theorem isGδ_setOf_equicontinuousAt_pseudoMetrizable {ι X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [PseudoMetrizableSpace Y] (g : ι → X → Y) :
    IsGδ {x : X | @EquicontinuousAt ι X Y _ (pseudoMetrizableSpaceUniformity Y) g x} := by
  let _ : UniformSpace Y := pseudoMetrizableSpaceUniformity Y
  have _ : IsCountablyGenerated (𝓤 Y) := pseudoMetrizableSpaceUniformity_countably_generated Y
  exact isGδ_setOf_equicontinuousAt g

private lemma equicontinuousAt_of_tendsto_nat_aux {X Y : Type*}
    [TopologicalSpace X] (d₂ : PseudoMetricSpace Y) [d₁ : PseudoMetricSpace Y]
    (htop : d₁.toUniformSpace.toTopologicalSpace = d₂.toUniformSpace.toTopologicalSpace)
    {g : ℕ → X → Y} {x₀ : X}
    (hgt : ∃ y₀ : Y, @Tendsto ℕ Y (fun n ↦ g n x₀) atTop
      (@nhds Y d₁.toUniformSpace.toTopologicalSpace y₀))
    (heq₁ : @EquicontinuousAt ℕ X Y _ d₁.toUniformSpace g x₀) :
    @EquicontinuousAt ℕ X Y _ d₂.toUniformSpace g x₀ := by
  obtain ⟨y₀, hy₀⟩ := hgt
  have hK : IsCompact (insert y₀ (range fun n ↦ g n x₀)) := hy₀.isCompact_insert_range
  rw [@Metric.equicontinuousAt_iff_right Y X d₂ ℕ _ g x₀]
  intro ε hε
  have hball_open (y : Y) : IsOpen (@Metric.ball Y d₂ y (ε / 2)) :=
    htop ▸ @Metric.isOpen_ball Y d₂ y (ε / 2)
  have hball_mem (y : Y) : y ∈ @Metric.ball Y d₂ y (ε / 2) :=
    @Metric.mem_ball_self Y d₂ y (ε / 2) (half_pos hε)
  choose r hr_pos hr_sub using fun y : Y ↦ Metric.isOpen_iff.1 (hball_open y) y (hball_mem y)
  let δ : Y → ℝ := fun y ↦ r y / 2
  have hδ_pos (y : Y) : 0 < δ y := half_pos (hr_pos y)
  have h2δ (y : Y) : 2 * δ y = r y := by dsimp [δ]; ring
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun y ↦ ball y (δ y))
    (fun _ ↦ isOpen_ball) (fun y _ ↦ mem_iUnion.2 ⟨y, mem_ball_self (hδ_pos y)⟩)
  have hs_ne : s.Nonempty := by
    by_contra! hsemp
    have hy₀m := hs (mem_insert y₀ _)
    simp [hsemp] at hy₀m
  let δ₀ : ℝ := s.inf' hs_ne δ
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hs_ne).2 fun y _ ↦ hδ_pos y
  filter_upwards [Metric.equicontinuousAt_iff_right.1 heq₁ δ₀ hδ₀_pos] with x hx n
  have hgn_mem : g n x₀ ∈ ⋃ y ∈ s, ball y (δ y) :=
    hs (mem_insert_of_mem _ (mem_range_self n))
  obtain ⟨y, hys, hgny⟩ := mem_iUnion₂.1 hgn_mem
  have hδ₀y : δ₀ ≤ δ y := Finset.inf'_le δ hys
  have h1 : g n x₀ ∈ @Metric.ball Y d₂ y (ε / 2) := by
    apply hr_sub y
    rw [mem_ball] at hgny ⊢
    linarith [hδ_pos y, h2δ y]
  have h2 : g n x ∈ @Metric.ball Y d₂ y (ε / 2) := by
    apply hr_sub y
    rw [mem_ball] at hgny ⊢
    have htri : dist (g n x) y ≤ dist (g n x) (g n x₀) + dist (g n x₀) y := dist_triangle _ _ _
    have hx_n : dist (g n x) (g n x₀) < δ₀ := by simpa [dist_comm] using hx n
    linarith [h2δ y]
  have hd₁ : @Dist.dist Y d₂.toDist (g n x₀) y < ε / 2 := h1
  have hd₂ : @Dist.dist Y d₂.toDist (g n x) y < ε / 2 := h2
  have htri₂ : @Dist.dist Y d₂.toDist (g n x₀) (g n x) ≤
      @Dist.dist Y d₂.toDist (g n x₀) y + @Dist.dist Y d₂.toDist (g n x) y :=
    @dist_triangle_right Y d₂ (g n x₀) (g n x) y
  linarith

/-- If a sequence `g : ℕ → X → Y` converges at `x₀ : X` in a topological space `(Y, t)`, then
equicontinuity of `g` at `x₀` is independent of the choice of compatible pseudometric on `Y`. -/
theorem equicontinuousAt_iff_of_tendsto_nat {X Y : Type*}
    [TopologicalSpace X] [t : TopologicalSpace Y] {d₁ d₂ : PseudoMetricSpace Y}
    (hd₁ : d₁.toUniformSpace.toTopologicalSpace = t)
    (hd₂ : d₂.toUniformSpace.toTopologicalSpace = t)
    {g : ℕ → X → Y} {x₀ : X}
    (hgt : ∃ y₀ : Y, Tendsto (fun n ↦ g n x₀) atTop (𝓝 y₀)) :
    @EquicontinuousAt ℕ X Y _ d₁.toUniformSpace g x₀ ↔
      @EquicontinuousAt ℕ X Y _ d₂.toUniformSpace g x₀ := by
  obtain ⟨y₀, hy₀⟩ := hgt
  have hgt₁ : ∃ y₀ : Y, @Tendsto ℕ Y (fun n ↦ g n x₀) atTop
      (@nhds Y d₁.toUniformSpace.toTopologicalSpace y₀) := ⟨y₀, by rwa [hd₁]⟩
  have hgt₂ : ∃ y₀ : Y, @Tendsto ℕ Y (fun n ↦ g n x₀) atTop
      (@nhds Y d₂.toUniformSpace.toTopologicalSpace y₀) := ⟨y₀, by rwa [hd₂]⟩
  exact ⟨@equicontinuousAt_of_tendsto_nat_aux X Y _ d₂ d₁ (hd₁.trans hd₂.symm) g x₀ hgt₁,
    @equicontinuousAt_of_tendsto_nat_aux X Y _ d₁ d₂ (hd₂.trans hd₁.symm) g x₀ hgt₂⟩

/-- **Osgood's Equicontinuity Theorem (uniform space form)**: if `g : ℕ → X → Y` is a sequence of
continuous maps from a topological space `X` into a uniform space `Y` with countably generated
uniformity that converges pointwise at every `x : X`, then the equicontinuity locus
`{x : X | EquicontinuousAt g x}` belongs to `residual X` (without requiring `BaireSpace X` or
second countability of `Y`). -/
theorem mem_residual_equicontinuousAt_of_tendsto_nat {X Y : Type*}
    [TopologicalSpace X] [UniformSpace Y] [IsCountablyGenerated (𝓤 Y)]
    {g : ℕ → X → Y} (hgc : ∀ n, Continuous (g n))
    (hgt : ∀ x, ∃ y, Tendsto (fun n ↦ g n x) atTop (𝓝 y)) :
    {x : X | EquicontinuousAt g x} ∈ residual X := by
  let _ : PseudoMetricSpace Y := UniformSpace.pseudoMetricSpace Y
  let F : ℕ → ℕ → Set X := fun k N ↦
    ⋂ m ∈ Ici N, ⋂ n ∈ Ici N, {x : X | dist (g m x) (g n x) ≤ ((k : ℝ) + 1)⁻¹}
  have hFc (k N : ℕ) : IsClosed (F k N) :=
    isClosed_biInter fun m _ ↦ isClosed_biInter fun n _ ↦
      isClosed_le ((hgc m).dist (hgc n)) continuous_const
  have hcov (k : ℕ) : ⋃ N, F k N = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨y, hy⟩ := hgt x
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hy.cauchySeq (((k : ℝ) + 1)⁻¹) (by positivity)
    exact mem_iUnion.2 ⟨N, mem_iInter₂.2 fun m hm ↦ mem_iInter₂.2 fun n hn ↦ (hN m hm n hn).le⟩
  have hres : (⋂ k, ⋃ N, interior (F k N)) ∈ residual X :=
    countable_iInter_mem.2 fun k ↦ iUnion_interior_mem_residual_of_isClosed_cover (hFc k) (hcov k)
  refine mem_of_superset hres fun x hx ↦ Metric.equicontinuousAt_iff_right.2 fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 3)
  have hkε : ((k : ℝ) + 1)⁻¹ < ε / 3 := by simpa [one_div] using hk
  obtain ⟨N, hxN⟩ := mem_iUnion.1 (mem_iInter.1 hx k)
  have hxF : x ∈ F k N := interior_subset hxN
  have hfin : ∀ᶠ z in 𝓝 x, ∀ n ∈ Finset.range (N + 1), dist (g n x) (g n z) < ε / 3 := by
    rw [eventually_all_finset]
    intro n _
    exact ((hgc n).continuousAt.tendsto.eventually
      (ball_mem_nhds (g n x) (by positivity : 0 < ε / 3))).mono
      fun z hz ↦ by simpa [dist_comm] using hz
  filter_upwards [isOpen_interior.mem_nhds hxN, hfin] with z hzN hzfin i
  by_cases hi : i ≤ N
  · exact (hzfin i (Finset.mem_range.2 (Nat.lt_succ_of_le hi))).trans (by linarith)
  · have hiN : N ≤ i := le_of_not_ge hi
    have h1 : dist (g i x) (g N x) ≤ ((k : ℝ) + 1)⁻¹ :=
      mem_iInter₂.1 (mem_iInter₂.1 hxF i hiN) N (mem_Ici.2 le_rfl)
    have h2 : dist (g N x) (g N z) < ε / 3 :=
      hzfin N (Finset.mem_range.2 (Nat.lt_succ_self N))
    have h3 : dist (g i z) (g N z) ≤ ((k : ℝ) + 1)⁻¹ :=
      mem_iInter₂.1 (mem_iInter₂.1 (interior_subset hzN) i hiN) N (mem_Ici.2 le_rfl)
    have htri₁ : dist (g i x) (g i z) ≤ dist (g i x) (g N x) + dist (g N x) (g i z) :=
      dist_triangle _ _ _
    have htri₂ : dist (g N x) (g i z) ≤ dist (g N x) (g N z) + dist (g i z) (g N z) := by
      simpa [dist_comm (g N z) (g i z)] using dist_triangle (g N x) (g N z) (g i z)
    linarith

/-- **Osgood's Equicontinuity Theorem on Baire spaces**: if `X` is a Baire space and
`g : ℕ → X → Y` is a pointwise convergent sequence of continuous maps into a uniform space `Y` with
countably generated uniformity, then `{x : X | EquicontinuousAt g x}` is dense in `X`. -/
theorem dense_setOf_equicontinuousAt_of_tendsto_nat {X Y : Type*}
    [TopologicalSpace X] [BaireSpace X] [UniformSpace Y] [IsCountablyGenerated (𝓤 Y)]
    {g : ℕ → X → Y} (hgc : ∀ n, Continuous (g n))
    (hgt : ∀ x, ∃ y, Tendsto (fun n ↦ g n x) atTop (𝓝 y)) :
    Dense {x : X | EquicontinuousAt g x} :=
  dense_of_mem_residual (mem_residual_equicontinuousAt_of_tendsto_nat hgc hgt)

/-- **Osgood's Equicontinuity Theorem (`PseudoMetrizableSpace` form)**: for a pointwise convergent
sequence `g : ℕ → X → Y` of continuous maps into a pseudometrizable space `Y`, the equicontinuity
locus with respect to `pseudoMetrizableSpaceUniformity Y` belongs to `residual X`. -/
theorem mem_residual_equicontinuousAt_pseudoMetrizable {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [PseudoMetrizableSpace Y]
    {g : ℕ → X → Y} (hgc : ∀ n, Continuous (g n))
    (hgt : ∀ x, ∃ y, Tendsto (fun n ↦ g n x) atTop (𝓝 y)) :
    {x : X | @EquicontinuousAt ℕ X Y _ (pseudoMetrizableSpaceUniformity Y) g x} ∈ residual X := by
  let _ : UniformSpace Y := pseudoMetrizableSpaceUniformity Y
  have _ : IsCountablyGenerated (𝓤 Y) := pseudoMetrizableSpaceUniformity_countably_generated Y
  exact mem_residual_equicontinuousAt_of_tendsto_nat hgc hgt

/-- On a Baire space `X`, any pointwise convergent sequence `g : ℕ → X → Y` of continuous maps into
a pseudometrizable space `Y` is equicontinuous (for `pseudoMetrizableSpaceUniformity Y`) on a dense
subset of `X`. -/
theorem dense_setOf_equicontinuousAt_pseudoMetrizable {X Y : Type*}
    [TopologicalSpace X] [BaireSpace X] [TopologicalSpace Y] [PseudoMetrizableSpace Y]
    {g : ℕ → X → Y} (hgc : ∀ n, Continuous (g n))
    (hgt : ∀ x, ∃ y, Tendsto (fun n ↦ g n x) atTop (𝓝 y)) :
    Dense {x : X | @EquicontinuousAt ℕ X Y _ (pseudoMetrizableSpaceUniformity Y) g x} :=
  dense_of_mem_residual (mem_residual_equicontinuousAt_pseudoMetrizable hgc hgt)

end OsgoodEquicontinuity

section BaireGenericContinuity

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [PseudoMetrizableSpace Y]

/-- Every open subset `U` of a pseudometrizable space `Y` has an $F_\sigma$ preimage under any
Baire class one map `f : X → Y`. -/
theorem IsBaireClassOne.exists_isClosed_iUnion_eq_preimage {f : X → Y} (hf : IsBaireClassOne f)
    {U : Set Y} (hU : IsOpen U) :
    ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ f ⁻¹' U = ⋃ n, F n := by
  let _ : PseudoMetricSpace Y := pseudoMetrizableSpacePseudoMetric Y
  rcases eq_empty_or_nonempty Uᶜ with hUc | hUc
  · have hUuniv : U = univ := compl_empty_iff.1 hUc
    exact ⟨fun _ ↦ univ, fun _ ↦ isClosed_univ, by simp [hUuniv, iUnion_const]⟩
  obtain ⟨g, hgc, hgt⟩ := hf
  let F : ℕ → Set X := fun k ↦
    ⋂ m ∈ Ici k, {x : X | ((k : ℝ) + 1)⁻¹ ≤ infDist (g m x) Uᶜ}
  have hFc (k : ℕ) : IsClosed (F k) :=
    isClosed_biInter fun m _ ↦
      isClosed_le continuous_const ((continuous_infDist_pt Uᶜ).comp (hgc m))
  refine ⟨F, hFc, Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)⟩
  · have hpos : 0 < infDist (f x) Uᶜ :=
      (hU.isClosed_compl.notMem_iff_infDist_pos hUc).1 (notMem_compl_iff.2 hx)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hpos)
    have hlim : Tendsto (fun m ↦ infDist (g m x) Uᶜ) atTop (𝓝 (infDist (f x) Uᶜ)) :=
      ((continuous_infDist_pt Uᶜ).tendsto (f x)).comp (hgt x)
    have hev : ∀ᶠ m in atTop, infDist (f x) Uᶜ / 2 < infDist (g m x) Uᶜ :=
      hlim.eventually (Ioi_mem_nhds (half_lt_self hpos))
    obtain ⟨M, hM⟩ := eventually_atTop.1 hev
    refine mem_iUnion.2 ⟨max n M, mem_iInter₂.2 fun m hm ↦ ?_⟩
    have hmM : M ≤ m := le_trans (le_max_right n M) hm
    have hle_cast : (n : ℝ) + 1 ≤ ((max n M : ℕ) : ℝ) + 1 := by
      gcongr
      exact le_max_left n M
    have hnk : (((max n M : ℕ) : ℝ) + 1)⁻¹ ≤ ((n : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) hle_cast
    have h1 : ((n : ℝ) + 1)⁻¹ < infDist (f x) Uᶜ / 2 := by simpa [one_div] using hn
    exact (hnk.trans h1.le).trans (hM m hmM).le
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    have hlim : Tendsto (fun m ↦ infDist (g m x) Uᶜ) atTop (𝓝 (infDist (f x) Uᶜ)) :=
      ((continuous_infDist_pt Uᶜ).tendsto (f x)).comp (hgt x)
    have hle : ((k : ℝ) + 1)⁻¹ ≤ infDist (f x) Uᶜ :=
      ge_of_tendsto hlim (eventually_atTop.2 ⟨k, fun m hm ↦ mem_iInter₂.1 hk m hm⟩)
    have hpos : 0 < infDist (f x) Uᶜ := lt_of_lt_of_le (by positivity) hle
    exact notMem_compl_iff.1 ((hU.isClosed_compl.notMem_iff_infDist_pos hUc).2 hpos)

/-- For any Baire class one map `f : X → Y` into a pseudometrizable space `Y` and any open set
`U ⊆ Y`, the preimage `f ⁻¹' U` has the property of Baire (`BaireMeasurableSet`). -/
theorem IsBaireClassOne.baireMeasurableSet_preimage {f : X → Y} (hf : IsBaireClassOne f)
    {U : Set Y} (hU : IsOpen U) :
    BaireMeasurableSet (f ⁻¹' U) := by
  obtain ⟨F, hFc, hFU⟩ := hf.exists_isClosed_iUnion_eq_preimage hU
  rw [hFU]
  exact BaireMeasurableSet.iUnion fun n ↦ (hFc n).isOpen_compl.baireMeasurableSet.of_compl

/-- Any Baire class one map `f : X → Y` from a space with measurable open sets
`[OpensMeasurableSpace X]` (in particular `[BorelSpace X]`) into a pseudometrizable Borel space
`[BorelSpace Y]` is Borel measurable. -/
theorem IsBaireClassOne.measurable {f : X → Y} (hf : IsBaireClassOne f)
    [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace Y] [BorelSpace Y] :
    Measurable f := by
  refine measurable_of_isOpen fun U hU ↦ ?_
  obtain ⟨F, hFc, hFU⟩ := hf.exists_isClosed_iUnion_eq_preimage hU
  rw [hFU]
  exact MeasurableSet.iUnion fun n ↦ (hFc n).measurableSet

/-- When `Y` is equipped with a measurable structure `[OpensMeasurableSpace Y]` coarser than
`borel Y`, any Baire class one map `f : X → Y` is measurable from `X` to `(Y, borel Y)`. -/
theorem IsBaireClassOne.borel_measurable {f : X → Y} (hf : IsBaireClassOne f)
    [MeasurableSpace X] [OpensMeasurableSpace X] :
    @Measurable X Y _ (borel Y) f := by
  let _ : MeasurableSpace Y := borel Y
  have _ : BorelSpace Y := ⟨rfl⟩
  exact hf.measurable

/-- **Baire's Generic Continuity Theorem (unconditional residual form)**: for any topological space
`X` (without `[BaireSpace X]`) and any pseudometrizable space `Y` (without
`[SecondCountableTopology Y]`), the continuity locus `{x : X | ContinuousAt f x}` of every Baire
class one map `f : X → Y` belongs to `residual X`. -/
theorem IsBaireClassOne.mem_residual_continuousAt {f : X → Y} (hf : IsBaireClassOne f) :
    {x : X | ContinuousAt f x} ∈ residual X := by
  let _ : UniformSpace Y := pseudoMetrizableSpaceUniformity Y
  have _ : IsCountablyGenerated (𝓤 Y) := pseudoMetrizableSpaceUniformity_countably_generated Y
  obtain ⟨g, hgc, hgt⟩ := hf
  have heq : {x : X | EquicontinuousAt g x} ∈ residual X :=
    mem_residual_equicontinuousAt_of_tendsto_nat hgc fun x ↦ ⟨f x, hgt x⟩
  have hpi : Tendsto g atTop (𝓝 f) := tendsto_pi_nhds.2 hgt
  exact mem_of_superset heq fun x hx ↦ hpi.continuousAt_of_equicontinuousAt hx

/-- Equivalent Baire-category quantifier formulation (`∀ᵇ x, ContinuousAt f x`) of
`IsBaireClassOne.mem_residual_continuousAt`. -/
theorem IsBaireClassOne.eventually_residual_continuousAt {f : X → Y} (hf : IsBaireClassOne f) :
    ∀ᵇ x, ContinuousAt f x :=
  hf.mem_residual_continuousAt

/-- **Baire's Generic Continuity Theorem on Baire spaces**: if `X` is a Baire space and `Y` is
pseudometrizable, then the continuity locus `{x : X | ContinuousAt f x}` of any Baire class one map
`f : X → Y` is a dense ($G_\delta$) subset of `X`. -/
theorem IsBaireClassOne.dense_setOf_continuousAt [BaireSpace X] {f : X → Y}
    (hf : IsBaireClassOne f) :
    Dense {x : X | ContinuousAt f x} :=
  dense_of_mem_residual hf.mem_residual_continuousAt

/-- On a nonempty Baire space `X`, every Baire class one map into a pseudometrizable space `Y` has
at least one point of continuity. -/
theorem IsBaireClassOne.nonempty_setOf_continuousAt [BaireSpace X] [Nonempty X] {f : X → Y}
    (hf : IsBaireClassOne f) :
    {x : X | ContinuousAt f x}.Nonempty :=
  hf.dense_setOf_continuousAt.nonempty

end BaireGenericContinuity

namespace Metric

section OsgoodBoundedness

variable {ι X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]

/-- For any family of maps `g : ι → X → Y` into a pseudometric space, the set of points admitting a
neighbourhood `U` on which the joint image `⋃ i, g i '' U` is metrically bounded is open in `X`. -/
theorem isOpen_setOf_exists_nhds_isBounded_iUnion_image (g : ι → X → Y) :
    IsOpen {x : X | ∃ U ∈ 𝓝 x, Bornology.IsBounded (⋃ i, g i '' U)} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨U, hU, hb⟩
  obtain ⟨V, hVU, hVo, hxV⟩ := _root_.mem_nhds_iff.1 hU
  filter_upwards [hVo.mem_nhds hxV] with y hy
  exact ⟨V, hVo.mem_nhds hy, hb.subset (iUnion_mono fun i ↦ image_mono hVU)⟩

/-- For any family of maps `g : ι → X → Y` into a pseudometric space, the set of points admitting a
neighbourhood `U ∈ 𝓝 x` and a uniform bound `M` on `dist (g i z) (g i x)` for all `i` and `z ∈ U`
is open in `X`. -/
theorem isOpen_setOf_exists_nhds_forall_dist_le (g : ι → X → Y) :
    IsOpen {x : X | ∃ U ∈ 𝓝 x, ∃ M : ℝ, ∀ i, ∀ z ∈ U, dist (g i z) (g i x) ≤ M} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨U, hU, M, hM⟩
  obtain ⟨V, hVU, hVo, hxV⟩ := _root_.mem_nhds_iff.1 hU
  filter_upwards [hVo.mem_nhds hxV] with y hy
  refine ⟨V, hVo.mem_nhds hy, 2 * M, fun i z hz ↦ ?_⟩
  have hzx : dist (g i z) (g i x) ≤ M := hM i z (hVU hz)
  have hyx : dist (g i y) (g i x) ≤ M := hM i y (hVU hy)
  calc
    dist (g i z) (g i y) ≤ dist (g i z) (g i x) + dist (g i x) (g i y) := dist_triangle _ _ _
    _ = dist (g i z) (g i x) + dist (g i y) (g i x) := by rw [dist_comm (g i x) (g i y)]
    _ ≤ M + M := add_le_add hzx hyx
    _ = 2 * M := by ring

/-- **Osgood's Local Boundedness Theorem (comeagre bounded-image form)**: for any topological space
`X` (without `[BaireSpace X]`) and any pointwise bounded family `g : ι → X → Y` of continuous maps
into a pseudometric space `Y`, the open locus of points admitting a neighbourhood `U` with bounded
joint image `⋃ i, g i '' U` belongs to `residual X`. -/
theorem mem_residual_setOf_exists_nhds_isBounded_iUnion_image {g : ι → X → Y}
    (hgc : ∀ i, Continuous (g i))
    (hgb : ∀ x, Bornology.IsBounded (range fun i ↦ g i x)) :
    {x : X | ∃ U ∈ 𝓝 x, Bornology.IsBounded (⋃ i, g i '' U)} ∈ residual X := by
  cases isEmpty_or_nonempty X with
  | inl hX =>
    exact univ_mem' fun x ↦ hX.elim x
  | inr hX =>
    obtain ⟨x₀⟩ := hX
    cases isEmpty_or_nonempty ι with
    | inl _ =>
      exact univ_mem' fun _ ↦ ⟨univ, univ_mem, by simp⟩
    | inr hι =>
      obtain ⟨i₀⟩ := hι
      let y₀ : Y := g i₀ x₀
      let F : ℕ → Set X := fun N ↦ ⋂ i, {x : X | dist (g i x) y₀ ≤ N}
      have hFc (N : ℕ) : IsClosed (F N) :=
        isClosed_iInter fun i ↦ isClosed_le ((hgc i).dist continuous_const) continuous_const
      have hcov : ⋃ N, F N = univ := by
        refine eq_univ_of_forall fun x ↦ ?_
        obtain ⟨r, hr⟩ := (hgb x).subset_closedBall y₀
        obtain ⟨N, hN⟩ := exists_nat_ge r
        exact mem_iUnion.2 ⟨N, mem_iInter.2 fun i ↦ (hr (mem_range_self i)).trans hN⟩
      refine mem_of_superset (_root_.iUnion_interior_mem_residual_of_isClosed_cover hFc hcov)
        fun x hx ↦ ?_
      obtain ⟨N, hxN⟩ := mem_iUnion.1 hx
      refine ⟨interior (F N), isOpen_interior.mem_nhds hxN,
        (isBounded_closedBall (x := y₀) (r := (N : ℝ))).subset ?_⟩
      rintro y ⟨_, ⟨i, rfl⟩, z, hz, rfl⟩
      exact mem_iInter.1 (interior_subset hz) i

/-- **Osgood's Local Boundedness Theorem (comeagre uniform-displacement form)**: for any
topological space `X` and any pointwise bounded family `g : ι → X → Y` of continuous maps into a
pseudometric space `Y`, `{x : X | ∃ U ∈ 𝓝 x, ∃ M : ℝ, ∀ i, ∀ z ∈ U, dist (g i z) (g i x) ≤ M}`
belongs to `residual X`. -/
theorem mem_residual_setOf_exists_nhds_forall_dist_le {g : ι → X → Y}
    (hgc : ∀ i, Continuous (g i))
    (hgb : ∀ x, Bornology.IsBounded (range fun i ↦ g i x)) :
    {x : X | ∃ U ∈ 𝓝 x, ∃ M : ℝ, ∀ i, ∀ z ∈ U, dist (g i z) (g i x) ≤ M} ∈ residual X := by
  refine mem_of_superset (mem_residual_setOf_exists_nhds_isBounded_iUnion_image hgc hgb)
    fun x hx ↦ ?_
  rcases hx with ⟨U, hU, hb⟩
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.1 hb
  refine ⟨U, hU, C, fun i z hz ↦ hC ?_ ?_⟩
  · exact mem_iUnion.2 ⟨i, mem_image_of_mem _ hz⟩
  · exact mem_iUnion.2 ⟨i, mem_image_of_mem _ (mem_of_mem_nhds hU)⟩

/-- **Osgood's Local Boundedness Theorem (bounded-image form)**: if `X` is a Baire space and
`g : ι → X → Y` is a pointwise bounded family of continuous maps into a pseudometric space `Y`,
then the open set of points admitting a neighbourhood `U` with bounded joint image `⋃ i, g i '' U`
is dense in `X`. -/
theorem dense_setOf_exists_nhds_isBounded_iUnion_image [BaireSpace X] {g : ι → X → Y}
    (hgc : ∀ i, Continuous (g i))
    (hgb : ∀ x, Bornology.IsBounded (range fun i ↦ g i x)) :
    Dense {x : X | ∃ U ∈ 𝓝 x, Bornology.IsBounded (⋃ i, g i '' U)} :=
  dense_of_mem_residual (mem_residual_setOf_exists_nhds_isBounded_iUnion_image hgc hgb)

/-- **Osgood's Local Boundedness Theorem (uniform displacement form)**: if `X` is a Baire space and
`g : ι → X → Y` is a pointwise bounded family of continuous maps into a pseudometric space `Y`,
then the open set `{x : X | ∃ U ∈ 𝓝 x, ∃ M : ℝ, ∀ i, ∀ z ∈ U, dist (g i z) (g i x) ≤ M}` is dense
in `X`. -/
theorem dense_setOf_exists_nhds_forall_dist_le [BaireSpace X] {g : ι → X → Y}
    (hgc : ∀ i, Continuous (g i))
    (hgb : ∀ x, Bornology.IsBounded (range fun i ↦ g i x)) :
    Dense {x : X | ∃ U ∈ 𝓝 x, ∃ M : ℝ, ∀ i, ∀ z ∈ U, dist (g i z) (g i x) ≤ M} :=
  dense_of_mem_residual (mem_residual_setOf_exists_nhds_forall_dist_le hgc hgb)

end OsgoodBoundedness

end Metric

/-! ### Domain-authentic witnesses and sharpness of `[BaireSpace X]` -/

section Witnesses

/-- Positive non-continuous witness on `ℝ`: the `{0}`-indicator `Set.indicator {(0 : ℝ)} 1` is of
Baire class one, realized as the pointwise limit of `x ↦ (1 + (n * x) ^ 2)⁻¹`. -/
theorem isBaireClassOne_indicator_singleton_zero :
    IsBaireClassOne (indicator {(0 : ℝ)} (1 : ℝ → ℝ)) := by
  refine ⟨fun n x ↦ (1 + ((n : ℝ) * x) ^ 2)⁻¹, fun n ↦ ?_, fun x ↦ ?_⟩
  · exact Continuous.inv₀ (by fun_prop) fun _ ↦ by positivity
  · by_cases hx : x = 0
    · simp [hx]
    · have hsq : 0 < x ^ 2 := sq_pos_of_ne_zero hx
      have htend : Tendsto (fun n : ℕ ↦ 1 + ((n : ℝ) * x) ^ 2) atTop atTop := by
        have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2) atTop atTop :=
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
        have hmul : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * x ^ 2) atTop atTop :=
          hpow.atTop_mul_const hsq
        refine tendsto_atTop_add_const_left _ 1 ?_
        simpa only [Function.comp_def, mul_pow] using hmul
      simpa only [Function.comp_def, mem_singleton_iff, hx, not_false_eq_true,
        indicator_of_notMem] using tendsto_inv_atTop_zero.comp htend

/-- The `{0}`-indicator `Set.indicator {(0 : ℝ)} 1` on `ℝ` is discontinuous at `0`. -/
theorem not_continuousAt_indicator_singleton_zero :
    ¬ ContinuousAt (indicator {(0 : ℝ)} (1 : ℝ → ℝ)) 0 := by
  intro hc
  have hlim : Tendsto (fun n : ℕ ↦ indicator {(0 : ℝ)} (1 : ℝ → ℝ) (((n : ℝ) + 1)⁻¹))
      atTop (𝓝 (indicator {(0 : ℝ)} (1 : ℝ → ℝ) 0)) :=
    hc.tendsto.comp
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
  have hzero (n : ℕ) : indicator {(0 : ℝ)} (1 : ℝ → ℝ) (((n : ℝ) + 1)⁻¹) = 0 :=
    indicator_of_notMem (mem_singleton_iff.not.2 (by positivity : (0 : ℝ) < _).ne') _
  simp only [hzero, mem_singleton_iff, indicator_of_mem, Pi.one_apply] at hlim
  exact one_ne_zero (tendsto_nhds_unique hlim tendsto_const_nhds)

/-- The `{0}`-indicator `Set.indicator {(0 : ℝ)} 1` on `ℝ` is not continuous. -/
theorem not_continuous_indicator_singleton_zero :
    ¬ Continuous (indicator {(0 : ℝ)} (1 : ℝ → ℝ)) :=
  fun hc ↦ not_continuousAt_indicator_singleton_zero hc.continuousAt

/-- Nontrivial strictness witness on `ℝ`: there exists a Baire class one map `ℝ → ℝ` that is not
continuous. -/
theorem exists_isBaireClassOne_not_continuous_real :
    ∃ f : ℝ → ℝ, IsBaireClassOne f ∧ ¬ Continuous f :=
  ⟨indicator {(0 : ℝ)} 1, isBaireClassOne_indicator_singleton_zero,
    not_continuous_indicator_singleton_zero⟩

/-- Dirichlet's rational indicator `Set.indicator (Set.range ((↑) : ℚ → ℝ)) 1 : ℝ → ℝ` is Borel
measurable. -/
theorem measurable_indicator_rat_range :
    Measurable (indicator (range ((↑) : ℚ → ℝ)) (1 : ℝ → ℝ)) :=
  measurable_const.indicator (countable_range ((↑) : ℚ → ℝ)).measurableSet

/-- Negative witness on `ℝ`: Dirichlet's rational indicator
`Set.indicator (Set.range ((↑) : ℚ → ℝ)) 1 : ℝ → ℝ` is nowhere continuous, hence is not of Baire
class one. -/
theorem not_isBaireClassOne_indicator_rat_range :
    ¬ IsBaireClassOne (indicator (range ((↑) : ℚ → ℝ)) (1 : ℝ → ℝ)) := by
  intro hf
  obtain ⟨x, hcont⟩ := hf.nonempty_setOf_continuousAt
  by_cases hxq : x ∈ range ((↑) : ℚ → ℝ)
  · have hfx : indicator (range ((↑) : ℚ → ℝ)) (1 : ℝ → ℝ) x = 1 := indicator_of_mem hxq _
    have hev := hcont.eventually (Ioi_mem_nhds (by rw [hfx]; norm_num : (0 : ℝ) < _))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨z, hz_irr, hxz, hzε⟩ := exists_irrational_btwn (by linarith : x < x + ε)
    have hz_dist : dist z x < ε := by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
    have hfz : indicator (range ((↑) : ℚ → ℝ)) (1 : ℝ → ℝ) z = 0 :=
      indicator_of_notMem hz_irr _
    have hpos : (0 : ℝ) < indicator (range ((↑) : ℚ → ℝ)) (1 : ℝ → ℝ) z := hball hz_dist
    linarith
  · have hfx : indicator (range ((↑) : ℚ → ℝ)) (1 : ℝ → ℝ) x = 0 := indicator_of_notMem hxq _
    have hev := hcont.eventually (Iio_mem_nhds (by rw [hfx]; norm_num : _ < (1 : ℝ)))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨q, hqx, hqε⟩ := exists_rat_btwn (by linarith : x < x + ε)
    have hq_dist : dist (q : ℝ) x < ε := by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
    have hfq : indicator (range ((↑) : ℚ → ℝ)) (1 : ℝ → ℝ) q = 1 :=
      indicator_of_mem (mem_range_self q) _
    have hlt : indicator (range ((↑) : ℚ → ℝ)) (1 : ℝ → ℝ) q < 1 := hball hq_dist
    linarith

/-- Nontrivial non-tautology witness on `ℝ`: there exists a Borel measurable map `ℝ → ℝ` that is
not of Baire class one. -/
theorem exists_not_isBaireClassOne_real :
    ∃ f : ℝ → ℝ, Measurable f ∧ ¬ IsBaireClassOne f :=
  ⟨indicator (range ((↑) : ℚ → ℝ)) 1, measurable_indicator_rat_range,
    not_isBaireClassOne_indicator_rat_range⟩

private lemma rat_sub_sq_ne_two_div_sq (q r : ℚ) (n : ℕ) :
    ((q : ℝ) - r) ^ 2 ≠ 2 / ((n : ℝ) + 1) ^ 2 := by
  intro h
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hmul : (((q - r : ℚ) * (n + 1 : ℚ) : ℚ) : ℝ) ^ 2 = 2 := by
    push_cast
    rw [mul_pow, h, div_mul_cancel₀ _ (pow_ne_zero 2 hn)]
  have h2 : (((q - r) * (n + 1)) ^ 2 : ℚ) = 2 := by exact_mod_cast hmul
  have hsq : IsSquare ((2 : ℕ) : ℚ) := by
    refine ⟨(q - r) * (n + 1), ?_⟩
    rw [Nat.cast_ofNat, ← sq, h2]
  exact Nat.prime_two.not_isSquare (Rat.isSquare_natCast_iff.mp hsq)

private lemma sum_Ico_half_pow (K : ℕ) : ∀ n, K ≤ n →
    ∑ k ∈ Finset.Ico (K + 1) (n + 1), ((2 : ℝ)⁻¹) ^ k = ((2 : ℝ)⁻¹) ^ K - ((2 : ℝ)⁻¹) ^ n := by
  intro n hKn
  induction n, hKn using Nat.le_induction with
  | base => simp
  | succ d hd ih =>
    rw [Finset.sum_Ico_succ_top (Nat.succ_le_succ hd), ih, pow_succ]
    ring

/-- **Sharpness of `[BaireSpace X]` for dense continuity of Baire class one maps**: on the
non-Baire metrizable space `ℚ`, the pointwise limit `f q = 2 ^ (-(e.symm q))` of the finite sums
`g n q = ∑ k ∈ Finset.range (n + 1), (C k n).indicator (fun _ ↦ 2 ^ (-k)) q` over clopen
$\sqrt{2}/(n + 1)$-balls is of Baire class one yet has empty continuity locus on `ℚ`. -/
theorem exists_isBaireClassOne_rat_real_continuousAt_empty :
    ∃ f : ℚ → ℝ, IsBaireClassOne f ∧ {q : ℚ | ContinuousAt f q} = ∅ := by
  classical
  let e : ℕ ≃ ℚ := (Denumerable.eqv ℚ).symm
  let C : ℕ → ℕ → Set ℚ := fun k n ↦ {q : ℚ | ((q : ℝ) - e k) ^ 2 < 2 / ((n : ℝ) + 1) ^ 2}
  have hcont_sub (k : ℕ) : Continuous (fun q : ℚ ↦ ((q : ℝ) - e k) ^ 2) :=
    (Rat.continuous_coe_real.sub continuous_const).pow 2
  have hCo (k n : ℕ) : IsOpen (C k n) :=
    isOpen_lt (hcont_sub k) continuous_const
  have hCc (k n : ℕ) : IsClosed (C k n) := by
    have heq : C k n = {q : ℚ | ((q : ℝ) - e k) ^ 2 ≤ 2 / ((n : ℝ) + 1) ^ 2} := by
      ext q
      simp only [C, mem_ofPred_eq]
      exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle (rat_sub_sq_ne_two_div_sq q (e k) n)⟩
    rw [heq]
    exact isClosed_le (hcont_sub k) continuous_const
  let g : ℕ → ℚ → ℝ := fun n q ↦
    ∑ k ∈ Finset.range (n + 1), (C k n).indicator (fun _ ↦ ((2 : ℝ)⁻¹) ^ k) q
  let f : ℚ → ℝ := fun q ↦ ((2 : ℝ)⁻¹) ^ (e.symm q)
  have hgc (n : ℕ) : Continuous (g n) := by
    dsimp only [g]
    induction Finset.range (n + 1) using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert k s hk ih =>
      simp_rw [Finset.sum_insert hk]
      exact (IsClopen.continuous_indicator ⟨hCc k n, hCo k n⟩ continuous_const).add ih
  have hgt (q : ℚ) : Tendsto (fun n ↦ g n q) atTop (𝓝 (f q)) := by
    let m := e.symm q
    have hqm : e m = q := e.apply_symm_apply q
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K₀, hK₀⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
    let K := max m K₀
    have hmK : m ≤ K := le_max_left m K₀
    have hKε : ((2 : ℝ)⁻¹) ^ K < ε :=
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (le_max_right m K₀)).trans_lt hK₀
    have hev_off : ∀ᶠ n in atTop, ∀ k ∈ (Finset.range (K + 1)).erase m, q ∉ C k n := by
      rw [eventually_all_finset]
      intro k hk
      have hkm : k ≠ m := Finset.ne_of_mem_erase hk
      have hne : (q : ℝ) - e k ≠ 0 := by
        rw [← hqm, sub_ne_zero]
        exact_mod_cast e.injective.ne hkm.symm
      have hpos : 0 < ((q : ℝ) - e k) ^ 2 := sq_pos_of_ne_zero hne
      have hlim : Tendsto (fun n : ℕ ↦ 2 / ((n : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2) atTop atTop :=
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
            (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
        simpa using tendsto_const_nhds.div_atTop h1
      filter_upwards [hlim.eventually (Iio_mem_nhds hpos)] with n hn hqC
      exact not_lt_of_gt hn hqC
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev_off
    refine ⟨max K N₀, fun n hn ↦ ?_⟩
    have hKn : K ≤ n := (le_max_left K N₀).trans hn
    have hNn : N₀ ≤ n := (le_max_right K N₀).trans hn
    have hsplit : g n q =
        (∑ k ∈ Finset.range (K + 1), (C k n).indicator (fun _ ↦ ((2 : ℝ)⁻¹) ^ k) q) +
        ∑ k ∈ Finset.Ico (K + 1) (n + 1), (C k n).indicator (fun _ ↦ ((2 : ℝ)⁻¹) ^ k) q :=
      (Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hKn)).symm
    have hhead :
        (∑ k ∈ Finset.range (K + 1), (C k n).indicator (fun _ ↦ ((2 : ℝ)⁻¹) ^ k) q) = f q := by
      rw [Finset.sum_eq_single m]
      · have hqC : q ∈ C m n := by
          simp only [C, mem_ofPred_eq, hqm, sub_self, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow]
          positivity
        exact indicator_of_mem hqC _
      · intro k hk hkm
        exact indicator_of_notMem (hN₀ n hNn k (Finset.mem_erase.2 ⟨hkm, hk⟩)) _
      · intro hm_not
        exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hmK)) hm_not
    have htail_nonneg :
        0 ≤ ∑ k ∈ Finset.Ico (K + 1) (n + 1), (C k n).indicator (fun _ ↦ ((2 : ℝ)⁻¹) ^ k) q :=
      Finset.sum_nonneg fun k _ ↦ indicator_nonneg (fun _ _ ↦ by positivity) _
    have htail_le :
        (∑ k ∈ Finset.Ico (K + 1) (n + 1), (C k n).indicator (fun _ ↦ ((2 : ℝ)⁻¹) ^ k) q) ≤
          ((2 : ℝ)⁻¹) ^ K := by
      calc
        (∑ k ∈ Finset.Ico (K + 1) (n + 1), (C k n).indicator (fun _ ↦ ((2 : ℝ)⁻¹) ^ k) q)
            ≤ ∑ k ∈ Finset.Ico (K + 1) (n + 1), ((2 : ℝ)⁻¹) ^ k := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              by_cases hqk : q ∈ C k n <;> simp [hqk]
        _ = ((2 : ℝ)⁻¹) ^ K - ((2 : ℝ)⁻¹) ^ n := sum_Ico_half_pow K n hKn
        _ ≤ ((2 : ℝ)⁻¹) ^ K := sub_le_self _ (by positivity)
    rw [Real.dist_eq, hsplit, hhead, add_sub_cancel_left, abs_of_nonneg htail_nonneg]
    exact htail_le.trans_lt hKε
  refine ⟨f, ⟨g, hgc, hgt⟩, ?_⟩
  ext q
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
  intro hcont
  have hfq_pos : 0 < f q := by positivity
  have hev := hcont.eventually (Ioi_mem_nhds (half_lt_self hfq_pos))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  let δ' : ℝ := (Finset.range (e.symm q + 1)).inf' Finset.nonempty_range_add_one
    fun i ↦ if e i = q then δ else min δ (dist (e i) q)
  have hδ'pos : 0 < δ' := (Finset.lt_inf'_iff _).2 fun i _ ↦ by
    split_ifs with hi
    · exact hδ
    · exact lt_min hδ (dist_pos.2 hi)
  have hδ'le : δ' ≤ δ :=
    (Finset.inf'_le _ (Finset.mem_range.2 (Nat.zero_lt_succ _))).trans (by split_ifs <;> simp)
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (by linarith : (q : ℝ) < q + δ')
  have hr_ne : r ≠ q := fun h ↦ by subst h; linarith
  have hr_dist : dist r q < δ' := by
    rw [Rat.dist_eq, abs_of_pos (by linarith)]
    linarith
  have hgt_idx : e.symm q + 1 ≤ e.symm r := by
    by_contra! hlt
    have hmem : e.symm r ∈ Finset.range (e.symm q + 1) := Finset.mem_range.2 hlt
    have hle := Finset.inf'_le (fun i ↦ if e i = q then δ else min δ (dist (e i) q)) hmem
    simp only [e.apply_symm_apply, hr_ne, ↓reduceIte, le_min_iff] at hle
    exact not_lt_of_ge hle.2 hr_dist
  have hfr_le : f r ≤ f q / 2 := by
    dsimp only [f]
    calc ((2 : ℝ)⁻¹) ^ e.symm r ≤ ((2 : ℝ)⁻¹) ^ (e.symm q + 1) :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) hgt_idx
      _ = ((2 : ℝ)⁻¹) ^ e.symm q / 2 := by rw [pow_succ]; ring
  linarith [hball (hr_dist.trans_le hδ'le)]

end Witnesses

end
