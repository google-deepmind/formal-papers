module

public import PaperLib.Topology.MetricSpace.BiLipschitz
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Segment
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Symmetric Bi-Lipschitz Mappings, Optimal Distortion Constants, and Quantitative Gluing

This module develops symmetric `L`-bi-Lipschitz mappings (`L⁻¹ * dist x y ≤ dist (f x) (f y) ≤
L * dist x y` with `L > 0`), optimal Lipschitz and symmetric bi-Lipschitz distortion constants,
finite-dimensional Euclidean homeomorphism upgrades via Brouwer's invariance of domain, compatible
gluing of map families, transition-point and locally-finite-convex-cover Lipschitz gluing, and
boundary-separated bi-Lipschitz gluing.

## Main declarations

- `Metric.SymmBiLipschitzOnWith`, `Metric.SymmBiLipschitzWith`: subset-localized and global
  symmetric `L`-bi-Lipschitz predicates on pseudometric spaces, bridged to `BiLipschitzOnWith` and
  `BiLipschitzWith`.
- `Metric.optLipOn`, `Metric.optBiLipOn`, `Metric.optBiLip`: optimal Lipschitz and symmetric
  bi-Lipschitz distortion constants and infimum attainment
  (`SymmBiLipschitzOnWith.optBiLipOn_le_iff`).
- `Metric.SymmBiLipschitzWith.surjective_of_finiteDimensional`,
  `Metric.SymmBiLipschitzWith.toHomeomorph`,
  `Metric.SymmBiLipschitzWith.symmBiLipschitzWith_toHomeomorph_symm`: every global symmetric
  bi-Lipschitz self-map of a finite-dimensional real normed space is a homeomorphism with symmetric
  bi-Lipschitz inverse.
- `Set.PairwiseEqOn`, `Set.IsGluingOf`, `Set.gluePair`, `Set.glueFamily`: compatible two-set and
  indexed map gluing operations.
- `Metric.dist_le_mul_union_of_transition`,
  `Metric.dist_le_mul_of_locallyFinite_isClosed_cover_convex`,
  `Metric.symmBiLipschitzOnWith_union_of_frontier_subset`,
  `Metric.symmBiLipschitzOnWith_iUnion_of_pairwise`: quantitative Lipschitz and symmetric
  bi-Lipschitz gluing criteria.
- `Metric.symmBiLipschitzWith_anisotropicStretch`,
  `Metric.not_symmBiLipschitzWith_one_anisotropicStretch`,
  `Metric.not_symmBiLipschitzWith_const`: nontrivial positive and negative planar witnesses.

## References

* Michael Dymond, Vojtěch Kaluža, *Planar bilipschitz extension from separated nets*,
  arXiv:2410.22294 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set TauCeti Topology
open scoped NNReal ENNReal

/-! ### Compatible Map Families and Gluing Operations -/

namespace Set

variable {ι α β : Type*}

/-- An indexed family of maps `f i : α → β` is pairwise compatible on subsets `A i ⊆ α` if `f i`
and `f j` agree on `A i ∩ A j` for all `i, j : ι`. -/
def PairwiseEqOn (A : ι → Set α) (f : ι → α → β) : Prop :=
  ∀ i j, EqOn (f i) (f j) (A i ∩ A j)

/-- Definitional unfolding of `Set.PairwiseEqOn`. -/
theorem pairwiseEqOn_def (A : ι → Set α) (f : ι → α → β) :
    PairwiseEqOn A f = ∀ i j, EqOn (f i) (f j) (A i ∩ A j) :=
  rfl

/-- Characterization of `Set.PairwiseEqOn`. -/
@[simp, grind =]
theorem pairwiseEqOn_iff {A : ι → Set α} {f : ι → α → β} :
    PairwiseEqOn A f ↔ ∀ i j, ∀ ⦃x⦄, x ∈ A i → x ∈ A j → f i x = f j x :=
  ⟨fun h i j _ hxi hxj ↦ h i j ⟨hxi, hxj⟩, fun h i j _ hx ↦ h i j hx.1 hx.2⟩

/-- A map `g : α → β` is a gluing of `(f i)_{i : ι}` over `(A i)_{i : ι}` onto `s` if
`⋃ i, A i = s` and `g` agrees with `f i` on `A i` for every `i`. -/
def IsGluingOf (A : ι → Set α) (f : ι → α → β) (s : Set α) (g : α → β) : Prop :=
  (⋃ i, A i) = s ∧ ∀ i, EqOn g (f i) (A i)

/-- Definitional unfolding of `Set.IsGluingOf`. -/
theorem isGluingOf_def (A : ι → Set α) (f : ι → α → β) (s : Set α) (g : α → β) :
    IsGluingOf A f s g = ((⋃ i, A i) = s ∧ ∀ i, EqOn g (f i) (A i)) :=
  rfl

/-- Characterization of `Set.IsGluingOf`. -/
@[simp, grind =]
theorem isGluingOf_iff {A : ι → Set α} {f : ι → α → β} {s : Set α} {g : α → β} :
    IsGluingOf A f s g ↔ (⋃ i, A i) = s ∧ ∀ i, EqOn g (f i) (A i) :=
  Iff.rfl

/-- Totalized gluing of two maps `f₁, f₂ : α → β` over `A₁` and `A₂`, taking values from `f₁` on
`A₁` and from `f₂` outside `A₁`. When `EqOn f₁ f₂ (A₁ ∩ A₂)`, it agrees with both `f₁` on `A₁` and
`f₂` on `A₂`. -/
noncomputable def gluePair (A₁ : Set α) (f₁ f₂ : α → β) (x : α) : β :=
  @ite _ (x ∈ A₁) (Classical.propDecidable _) (f₁ x) (f₂ x)

/-- Definitional unfolding of `Set.gluePair`. -/
theorem gluePair_def (A₁ : Set α) (f₁ f₂ : α → β) (x : α) :
    gluePair A₁ f₁ f₂ x = @ite _ (x ∈ A₁) (Classical.propDecidable _) (f₁ x) (f₂ x) :=
  rfl

/-- `Set.gluePair A₁ f₁ f₂` agrees with `f₁` at every point of `A₁`. -/
@[simp]
theorem gluePair_of_mem_left {A₁ : Set α} {f₁ f₂ : α → β} {x : α} (hx : x ∈ A₁) :
    gluePair A₁ f₁ f₂ x = f₁ x := by
  simp [gluePair, hx]

/-- `Set.gluePair A₁ f₁ f₂` agrees with `f₂` outside `A₁`. -/
@[simp]
theorem gluePair_of_notMem_left {A₁ : Set α} {f₁ f₂ : α → β} {x : α} (hx : x ∉ A₁) :
    gluePair A₁ f₁ f₂ x = f₂ x := by
  simp [gluePair, hx]

/-- `Set.gluePair A₁ f₁ f₂` agrees with `f₁` on `A₁`. -/
theorem eqOn_gluePair_left (A₁ : Set α) (f₁ f₂ : α → β) :
    EqOn (gluePair A₁ f₁ f₂) f₁ A₁ :=
  fun _ hx ↦ gluePair_of_mem_left hx

/-- When `f₁` and `f₂` agree on `A₁ ∩ A₂`, `Set.gluePair A₁ f₁ f₂` agrees with `f₂` on `A₂`. -/
theorem eqOn_gluePair_right {A₁ A₂ : Set α} {f₁ f₂ : α → β} (hcompat : EqOn f₁ f₂ (A₁ ∩ A₂)) :
    EqOn (gluePair A₁ f₁ f₂) f₂ A₂ := by
  intro x hx₂
  by_cases hx₁ : x ∈ A₁
  · rw [gluePair_of_mem_left hx₁]
    exact hcompat ⟨hx₁, hx₂⟩
  · exact gluePair_of_notMem_left hx₁

/-- Totalized gluing of an indexed family `f i : α → β` over `A i ⊆ α` with fallback `d : α → β`
outside `⋃ i, A i`. -/
noncomputable def glueFamily (A : ι → Set α) (f : ι → α → β) (d : α → β) (x : α) : β :=
  @dite _ (∃ i, x ∈ A i) (Classical.propDecidable _) (fun h ↦ f h.choose x) (fun _ ↦ d x)

/-- Definitional unfolding of `Set.glueFamily`. -/
theorem glueFamily_def (A : ι → Set α) (f : ι → α → β) (d : α → β) (x : α) :
    glueFamily A f d x =
      @dite _ (∃ i, x ∈ A i) (Classical.propDecidable _) (fun h ↦ f h.choose x) (fun _ ↦ d x) :=
  rfl

/-- For a pairwise compatible family `(f i)`, `Set.glueFamily A f d` evaluates to `f i x` whenever
`x ∈ A i`. -/
theorem glueFamily_of_mem {A : ι → Set α} {f : ι → α → β} {d : α → β}
    (hcompat : PairwiseEqOn A f) {i : ι} {x : α} (hx : x ∈ A i) :
    glueFamily A f d x = f i x := by
  have hex : ∃ j, x ∈ A j := ⟨i, hx⟩
  simp only [glueFamily, hex, ↓reduceDIte]
  exact hcompat hex.choose i ⟨hex.choose_spec, hx⟩

/-- Outside `⋃ i, A i`, `Set.glueFamily A f d` evaluates to the fallback `d x`. -/
@[simp]
theorem glueFamily_of_notMem {A : ι → Set α} {f : ι → α → β} {d : α → β} {x : α}
    (hx : x ∉ ⋃ i, A i) : glueFamily A f d x = d x := by
  have hne : ¬ ∃ i, x ∈ A i := fun ⟨i, hi⟩ ↦ hx (mem_iUnion.mpr ⟨i, hi⟩)
  simp [glueFamily, hne]

/-- For a pairwise compatible family, `Set.glueFamily A f d` is a valid gluing onto `⋃ i, A i`. -/
theorem isGluingOf_glueFamily {A : ι → Set α} {f : ι → α → β} (d : α → β)
    (hcompat : PairwiseEqOn A f) : IsGluingOf A f (⋃ i, A i) (glueFamily A f d) :=
  ⟨rfl, fun _ _ hx ↦ glueFamily_of_mem hcompat hx⟩

end Set

/-! ### Symmetric Bi-Lipschitz Predicates and Optimal Distortion Constants -/

namespace Metric

section Definitions

variable {α β γ : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β] [PseudoMetricSpace γ]

/-- A map `f : α → β` between pseudometric spaces is symmetrically `L`-bi-Lipschitz on `s ⊆ α` if
`0 < L` and `L⁻¹ * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ L * dist x y` for all
`x, y ∈ s`. Including `0 < L` guards against the totalized `0⁻¹ = 0` degeneracy. -/
def SymmBiLipschitzOnWith (L : ℝ) (f : α → β) (s : Set α) : Prop :=
  0 < L ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s →
    L⁻¹ * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ L * dist x y

/-- A map `f : α → β` between pseudometric spaces is globally symmetrically `L`-bi-Lipschitz if
`0 < L` and `L⁻¹ * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ L * dist x y` for all
`x, y : α`. -/
def SymmBiLipschitzWith (L : ℝ) (f : α → β) : Prop :=
  0 < L ∧ ∀ x y : α, L⁻¹ * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ L * dist x y

/-- Optimal real Lipschitz constant of `f` on `s ⊆ α` (`0` if `f` has no finite Lipschitz bound on
`s` via Mathlib's `sInf ∅ = 0`). -/
noncomputable def optLipOn (f : α → β) (s : Set α) : ℝ :=
  sInf {L : ℝ | 0 ≤ L ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → dist (f x) (f y) ≤ L * dist x y}

/-- Optimal symmetric bi-Lipschitz constant of `f` on `s ⊆ α` over `L ≥ 1` (`0` if no finite
symmetric bi-Lipschitz bound exists on `s`). -/
noncomputable def optBiLipOn (f : α → β) (s : Set α) : ℝ :=
  sInf {L : ℝ | 1 ≤ L ∧ SymmBiLipschitzOnWith L f s}

/-- Optimal global symmetric bi-Lipschitz constant of `f : α → β`. -/
noncomputable def optBiLip (f : α → β) : ℝ :=
  optBiLipOn f univ

variable {L L' L₁ L₂ : ℝ} {f f' : α → β} {g : β → γ} {s t : Set α}

/-- Definitional unfolding of `Metric.SymmBiLipschitzOnWith`. -/
theorem symmBiLipschitzOnWith_def :
    SymmBiLipschitzOnWith L f s =
      (0 < L ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s →
        L⁻¹ * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ L * dist x y) :=
  rfl

/-- Pairwise distance characterization of `Metric.SymmBiLipschitzOnWith`. -/
@[grind =]
theorem symmBiLipschitzOnWith_iff :
    SymmBiLipschitzOnWith L f s ↔
      0 < L ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s →
        L⁻¹ * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ L * dist x y :=
  Iff.rfl

/-- Definitional unfolding of `Metric.SymmBiLipschitzWith`. -/
theorem symmBiLipschitzWith_def :
    SymmBiLipschitzWith L f =
      (0 < L ∧ ∀ x y : α, L⁻¹ * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ L * dist x y) :=
  rfl

/-- Pairwise distance characterization of `Metric.SymmBiLipschitzWith`. -/
@[grind =]
theorem symmBiLipschitzWith_iff :
    SymmBiLipschitzWith L f ↔
      0 < L ∧ ∀ x y : α, L⁻¹ * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ L * dist x y :=
  Iff.rfl

/-- Definitional unfolding of `Metric.optLipOn`. -/
theorem optLipOn_def (f : α → β) (s : Set α) :
    optLipOn f s =
      sInf {L : ℝ | 0 ≤ L ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → dist (f x) (f y) ≤ L * dist x y} :=
  rfl

/-- Definitional unfolding of `Metric.optBiLipOn`. -/
theorem optBiLipOn_def (f : α → β) (s : Set α) :
    optBiLipOn f s = sInf {L : ℝ | 1 ≤ L ∧ SymmBiLipschitzOnWith L f s} :=
  rfl

/-- Definitional unfolding of `Metric.optBiLip`. -/
theorem optBiLip_def (f : α → β) : optBiLip f = optBiLipOn f univ :=
  rfl

/-- `optBiLipOn f univ` equals `optBiLip f`. -/
@[simp]
theorem optBiLipOn_univ (f : α → β) : optBiLipOn f univ = optBiLip f :=
  rfl

/-- Symmetric `L`-bi-Lipschitz on `Set.univ` is equivalent to global `SymmBiLipschitzWith L`. -/
@[simp, grind =]
theorem symmBiLipschitzOnWith_univ : SymmBiLipschitzOnWith L f univ ↔ SymmBiLipschitzWith L f := by
  simp [SymmBiLipschitzOnWith, SymmBiLipschitzWith]

/-- Every map is symmetrically `L`-bi-Lipschitz on `∅` whenever `0 < L`. -/
theorem symmBiLipschitzOnWith_empty (hL : 0 < L) (f : α → β) : SymmBiLipschitzOnWith L f ∅ :=
  ⟨hL, fun _ hx ↦ hx.elim⟩

/-- Positivity of `L` from `SymmBiLipschitzOnWith L f s`. -/
theorem SymmBiLipschitzOnWith.pos (hf : SymmBiLipschitzOnWith L f s) : 0 < L :=
  hf.1

/-- Positivity of `L` from `SymmBiLipschitzWith L f`. -/
theorem SymmBiLipschitzWith.pos (hf : SymmBiLipschitzWith L f) : 0 < L :=
  hf.1

/-- Lower distance bound `L⁻¹ * dist x y ≤ dist (f x) (f y)` on `s`. -/
theorem SymmBiLipschitzOnWith.inv_mul_dist_le (hf : SymmBiLipschitzOnWith L f s)
    {x y : α} (hx : x ∈ s) (hy : y ∈ s) : L⁻¹ * dist x y ≤ dist (f x) (f y) :=
  (hf.2 hx hy).1

/-- Upper distance bound `dist (f x) (f y) ≤ L * dist x y` on `s`. -/
theorem SymmBiLipschitzOnWith.dist_le_mul (hf : SymmBiLipschitzOnWith L f s)
    {x y : α} (hx : x ∈ s) (hy : y ∈ s) : dist (f x) (f y) ≤ L * dist x y :=
  (hf.2 hx hy).2

/-- Rearranged antilipschitz distance bound `dist x y ≤ L * dist (f x) (f y)` on `s`. -/
theorem SymmBiLipschitzOnWith.dist_le_mul_dist_image (hf : SymmBiLipschitzOnWith L f s)
    {x y : α} (hx : x ∈ s) (hy : y ∈ s) : dist x y ≤ L * dist (f x) (f y) := by
  have hpos := hf.pos
  have h1 := hf.inv_mul_dist_le hx hy
  calc dist x y = L * (L⁻¹ * dist x y) := by field_simp [hpos.ne']
    _ ≤ L * dist (f x) (f y) := mul_le_mul_of_nonneg_left h1 hpos.le

/-- Global lower distance bound `L⁻¹ * dist x y ≤ dist (f x) (f y)`. -/
theorem SymmBiLipschitzWith.inv_mul_dist_le (hf : SymmBiLipschitzWith L f) (x y : α) :
    L⁻¹ * dist x y ≤ dist (f x) (f y) :=
  (hf.2 x y).1

/-- Global upper distance bound `dist (f x) (f y) ≤ L * dist x y`. -/
theorem SymmBiLipschitzWith.dist_le_mul (hf : SymmBiLipschitzWith L f) (x y : α) :
    dist (f x) (f y) ≤ L * dist x y :=
  (hf.2 x y).2

/-- Global rearranged antilipschitz distance bound `dist x y ≤ L * dist (f x) (f y)`. -/
theorem SymmBiLipschitzWith.dist_le_mul_dist_image (hf : SymmBiLipschitzWith L f) (x y : α) :
    dist x y ≤ L * dist (f x) (f y) :=
  (symmBiLipschitzOnWith_univ.mpr hf).dist_le_mul_dist_image (mem_univ x) (mem_univ y)

/-- A globally symmetrically `L`-bi-Lipschitz map is symmetrically `L`-bi-Lipschitz on any
subset. -/
protected theorem SymmBiLipschitzWith.symmBiLipschitzOnWith (hf : SymmBiLipschitzWith L f)
    (s : Set α) : SymmBiLipschitzOnWith L f s :=
  ⟨hf.1, fun x _ y _ ↦ hf.2 x y⟩

/-- Bridge between `Metric.SymmBiLipschitzOnWith` and `BiLipschitzOnWith` (`ℝ≥0` constants). -/
theorem symmBiLipschitzOnWith_iff_biLipschitzOnWith :
    SymmBiLipschitzOnWith L f s ↔ 0 < L ∧ BiLipschitzOnWith L.toNNReal L.toNNReal f s := by
  constructor
  · intro hf
    refine ⟨hf.pos, ?_⟩
    rw [biLipschitzOnWith_iff_dist]
    intro x hx y hy
    rw [Real.coe_toNNReal L hf.pos.le]
    exact ⟨hf.dist_le_mul_dist_image hx hy, hf.dist_le_mul hx hy⟩
  · rintro ⟨hL, hbi⟩
    rw [biLipschitzOnWith_iff_dist] at hbi
    refine ⟨hL, fun x hx y hy ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hbi x hx y hy
    rw [Real.coe_toNNReal L hL.le] at h1 h2
    refine ⟨?_, h2⟩
    exact (inv_mul_le_iff₀ hL).mpr h1

/-- Bridge between `Metric.SymmBiLipschitzWith` and `BiLipschitzWith` (`ℝ≥0` constants). -/
theorem symmBiLipschitzWith_iff_biLipschitzWith :
    SymmBiLipschitzWith L f ↔ 0 < L ∧ BiLipschitzWith L.toNNReal L.toNNReal f := by
  rw [← symmBiLipschitzOnWith_univ, symmBiLipschitzOnWith_iff_biLipschitzOnWith,
    biLipschitzOnWith_univ]

/-- Extracts `BiLipschitzOnWith L.toNNReal L.toNNReal f s`. -/
theorem SymmBiLipschitzOnWith.biLipschitzOnWith (hf : SymmBiLipschitzOnWith L f s) :
    BiLipschitzOnWith L.toNNReal L.toNNReal f s :=
  (symmBiLipschitzOnWith_iff_biLipschitzOnWith.mp hf).2

/-- Extracts `AntilipschitzOnWith L.toNNReal f s`. -/
theorem SymmBiLipschitzOnWith.antilipschitzOnWith (hf : SymmBiLipschitzOnWith L f s) :
    AntilipschitzOnWith L.toNNReal f s :=
  hf.biLipschitzOnWith.antilipschitzOnWith

/-- Extracts `LipschitzOnWith L.toNNReal f s`. -/
theorem SymmBiLipschitzOnWith.lipschitzOnWith (hf : SymmBiLipschitzOnWith L f s) :
    LipschitzOnWith L.toNNReal f s :=
  hf.biLipschitzOnWith.lipschitzOnWith

/-- Continuity on `s` from `SymmBiLipschitzOnWith L f s`. -/
theorem SymmBiLipschitzOnWith.continuousOn (hf : SymmBiLipschitzOnWith L f s) :
    ContinuousOn f s :=
  hf.lipschitzOnWith.continuousOn

/-- Extracts `BiLipschitzWith L.toNNReal L.toNNReal f`. -/
theorem SymmBiLipschitzWith.biLipschitzWith (hf : SymmBiLipschitzWith L f) :
    BiLipschitzWith L.toNNReal L.toNNReal f :=
  (symmBiLipschitzWith_iff_biLipschitzWith.mp hf).2

/-- Extracts `AntilipschitzWith L.toNNReal f`. -/
theorem SymmBiLipschitzWith.antilipschitzWith (hf : SymmBiLipschitzWith L f) :
    AntilipschitzWith L.toNNReal f :=
  hf.biLipschitzWith.antilipschitzWith

/-- Extracts `LipschitzWith L.toNNReal f`. -/
theorem SymmBiLipschitzWith.lipschitzWith (hf : SymmBiLipschitzWith L f) :
    LipschitzWith L.toNNReal f :=
  hf.biLipschitzWith.lipschitzWith

/-- Global continuity from `SymmBiLipschitzWith L f`. -/
theorem SymmBiLipschitzWith.continuous (hf : SymmBiLipschitzWith L f) : Continuous f :=
  hf.lipschitzWith.continuous

/-- Subtype-restriction characterization of `SymmBiLipschitzOnWith`. -/
theorem symmBiLipschitzOnWith_iff_restrict :
    SymmBiLipschitzOnWith L f s ↔ SymmBiLipschitzWith L (s.domRestrict f) := by
  rw [symmBiLipschitzOnWith_iff_biLipschitzOnWith, symmBiLipschitzWith_iff_biLipschitzWith,
    biLipschitzOnWith_iff_restrict]

/-! ### Calculus of Symmetric Bi-Lipschitz Mappings -/

/-- If `s` contains two points at positive distance, any symmetric bi-Lipschitz constant `L` on `s`
satisfies `1 ≤ L`. -/
theorem SymmBiLipschitzOnWith.one_le_of_dist_pos (hf : SymmBiLipschitzOnWith L f s)
    {x y : α} (hx : x ∈ s) (hy : y ∈ s) (hd : 0 < dist x y) : 1 ≤ L := by
  have h := ( hf.inv_mul_dist_le hx hy ).trans ( hf.dist_le_mul hx hy )
  have h1 : L⁻¹ ≤ L := le_of_mul_le_mul_right h hd
  have hpos := hf.pos
  have hsq : 1 ≤ L * L := by
    calc (1 : ℝ) = L * L⁻¹ := (mul_inv_cancel₀ hpos.ne').symm
      _ ≤ L * L := mul_le_mul_of_nonneg_left h1 hpos.le
  nlinarith

/-- Monotonicity of `SymmBiLipschitzOnWith` in both the subset and the constant. -/
theorem SymmBiLipschitzOnWith.mono (hf : SymmBiLipschitzOnWith L f t) (hst : s ⊆ t)
    (hLL' : L ≤ L') : SymmBiLipschitzOnWith L' f s := by
  have hL' : 0 < L' := hf.pos.trans_le hLL'
  refine ⟨hL', fun x hx y hy ↦ ?_⟩
  have hinv : (L')⁻¹ ≤ L⁻¹ := inv_anti₀ hf.pos hLL'
  exact ⟨(mul_le_mul_of_nonneg_right hinv dist_nonneg).trans (hf.inv_mul_dist_le (hst hx) (hst hy)),
    (hf.dist_le_mul (hst hx) (hst hy)).trans (mul_le_mul_of_nonneg_right hLL' dist_nonneg)⟩

/-- Constant monotonicity of `SymmBiLipschitzWith`. -/
theorem SymmBiLipschitzWith.mono (hf : SymmBiLipschitzWith L f) (hLL' : L ≤ L') :
    SymmBiLipschitzWith L' f := by
  rw [← symmBiLipschitzOnWith_univ] at hf ⊢
  exact hf.mono Subset.rfl hLL'

/-- Congruence of `SymmBiLipschitzOnWith` under `Set.EqOn`. -/
theorem SymmBiLipschitzOnWith.congr (hf : SymmBiLipschitzOnWith L f s) (hfg : EqOn f f' s) :
    SymmBiLipschitzOnWith L f' s := by
  refine ⟨hf.pos, fun x hx y hy ↦ ?_⟩
  rw [← hfg hx, ← hfg hy]
  exact hf.2 hx hy

/-- Every isometry is symmetrically `1`-bi-Lipschitz. -/
theorem _root_.Isometry.symmBiLipschitzWith (hf : Isometry f) : SymmBiLipschitzWith 1 f := by
  refine ⟨one_pos, fun x y ↦ ?_⟩
  simp [hf.dist_eq]

/-- Every isometry is symmetrically `1`-bi-Lipschitz on any subset. -/
theorem _root_.Isometry.symmBiLipschitzOnWith (hf : Isometry f) (s : Set α) :
    SymmBiLipschitzOnWith 1 f s :=
  hf.symmBiLipschitzWith.symmBiLipschitzOnWith s

/-- Composition of subset-localized symmetrically bi-Lipschitz maps. -/
theorem SymmBiLipschitzOnWith.comp {u : Set β} (hg : SymmBiLipschitzOnWith L₂ g u)
    (hf : SymmBiLipschitzOnWith L₁ f s) (hmaps : MapsTo f s u) :
    SymmBiLipschitzOnWith (L₁ * L₂) (g ∘ f) s := by
  have hpos : 0 < L₁ * L₂ := mul_pos hf.pos hg.pos
  refine ⟨hpos, fun x hx y hy ↦ ?_⟩
  have hfx : f x ∈ u := hmaps hx
  have hfy : f y ∈ u := hmaps hy
  constructor
  · calc (L₁ * L₂)⁻¹ * dist x y
        = L₂⁻¹ * (L₁⁻¹ * dist x y) := by ring
      _ ≤ L₂⁻¹ * dist (f x) (f y) :=
          mul_le_mul_of_nonneg_left (hf.inv_mul_dist_le hx hy) (inv_nonneg.mpr hg.pos.le)
      _ ≤ dist (g (f x)) (g (f y)) := hg.inv_mul_dist_le hfx hfy
  · calc dist (g (f x)) (g (f y))
        ≤ L₂ * dist (f x) (f y) := hg.dist_le_mul hfx hfy
      _ ≤ L₂ * (L₁ * dist x y) := mul_le_mul_of_nonneg_left (hf.dist_le_mul hx hy) hg.pos.le
      _ = (L₁ * L₂) * dist x y := by ring

/-- Composition of globally symmetrically bi-Lipschitz maps. -/
theorem SymmBiLipschitzWith.comp (hg : SymmBiLipschitzWith L₂ g) (hf : SymmBiLipschitzWith L₁ f) :
    SymmBiLipschitzWith (L₁ * L₂) (g ∘ f) := by
  rw [← symmBiLipschitzOnWith_univ] at hg hf ⊢
  exact hg.comp hf (mapsTo_univ _ _)

/-- Closure preservation for `SymmBiLipschitzOnWith` when `f` is continuous on `closure s`. -/
theorem SymmBiLipschitzOnWith.closure (hf : SymmBiLipschitzOnWith L f s)
    (hcont : ContinuousOn f (closure s)) : SymmBiLipschitzOnWith L f (closure s) :=
  symmBiLipschitzOnWith_iff_biLipschitzOnWith.mpr ⟨hf.pos, hf.biLipschitzOnWith.closure hcont⟩

/-- Optimal symmetric bi-Lipschitz constant `optBiLipOn f s` is at least `1` whenever `f` admits
some symmetric bi-Lipschitz constant on `s`. -/
theorem SymmBiLipschitzOnWith.one_le_optBiLipOn (hf : SymmBiLipschitzOnWith L f s) :
    1 ≤ optBiLipOn f s := by
  refine le_csInf ⟨max L 1, le_max_right L 1, hf.mono Subset.rfl (le_max_left L 1)⟩ ?_
  rintro M ⟨hM, -⟩
  exact hM

/-- Infimum attainment: if `f` is symmetrically `L`-bi-Lipschitz on `s`, then `f` is symmetrically
`(optBiLipOn f s)`-bi-Lipschitz on `s`. -/
theorem SymmBiLipschitzOnWith.symmBiLipschitzOnWith_optBiLipOn
    (hf : SymmBiLipschitzOnWith L f s) : SymmBiLipschitzOnWith (optBiLipOn f s) f s := by
  have h1 : 1 ≤ optBiLipOn f s := hf.one_le_optBiLipOn
  have hpos : 0 < optBiLipOn f s := zero_lt_one.trans_le h1
  let S : Set ℝ := {M : ℝ | 1 ≤ M ∧ SymmBiLipschitzOnWith M f s}
  have hSne : S.Nonempty := ⟨max L 1, le_max_right L 1, hf.mono Subset.rfl (le_max_left L 1)⟩
  have hSbdd : BddBelow S := ⟨1, fun _ hM ↦ hM.1⟩
  refine ⟨hpos, fun x hx y hy ↦ ⟨?_, ?_⟩⟩
  · by_cases hxy : dist x y = 0
    · simp [hxy]
    · have hdist : dist x y ≤ optBiLipOn f s * dist (f x) (f y) := by
        by_cases hfy : dist (f x) (f y) = 0
        · obtain ⟨M, hM⟩ := hSne
          have h0 := hM.2.dist_le_mul_dist_image hx hy
          simp only [hfy, mul_zero] at h0
          exact absurd (le_antisymm h0 dist_nonneg) hxy
        · have hfpos : 0 < dist (f x) (f y) := lt_of_le_of_ne dist_nonneg (Ne.symm hfy)
          have hbound : ∀ M ∈ S, dist x y / dist (f x) (f y) ≤ M := fun M hM ↦
            (div_le_iff₀ hfpos).mpr (mul_comm M _ ▸ hM.2.dist_le_mul_dist_image hx hy)
          exact (div_le_iff₀ hfpos).mp (le_csInf hSne hbound)
      exact (inv_mul_le_iff₀ hpos).mpr hdist
  · by_cases hxy : dist x y = 0
    · obtain ⟨M, hM⟩ := hSne
      have h0 := hM.2.dist_le_mul hx hy
      simpa only [hxy, mul_zero] using h0
    · have hdpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hxy)
      have hbound : ∀ M ∈ S, dist (f x) (f y) / dist x y ≤ M := fun M hM ↦
        (div_le_iff₀ hdpos).mpr (hM.2.dist_le_mul hx hy)
      exact (div_le_iff₀ hdpos).mp (le_csInf hSne hbound)

/-- Characterization of `optBiLipOn`: when `f` is symmetrically bi-Lipschitz on `s`, for every
`M ≥ 1` one has `SymmBiLipschitzOnWith M f s ↔ optBiLipOn f s ≤ M`. -/
theorem SymmBiLipschitzOnWith.optBiLipOn_le_iff (hf : SymmBiLipschitzOnWith L f s)
    {M : ℝ} (hM : 1 ≤ M) : SymmBiLipschitzOnWith M f s ↔ optBiLipOn f s ≤ M := by
  constructor
  · intro hMf
    exact csInf_le ⟨1, fun _ h ↦ h.1⟩ ⟨hM, hMf⟩
  · intro hle
    exact hf.symmBiLipschitzOnWith_optBiLipOn.mono Subset.rfl hle

end Definitions

section MetricSpaceAPI

variable {α β : Type*} [MetricSpace α] [MetricSpace β] {L : ℝ} {f : α → β} {s : Set α}

/-- Injectivity on `s` for a symmetrically `L`-bi-Lipschitz map between metric spaces. -/
theorem SymmBiLipschitzOnWith.injOn (hf : SymmBiLipschitzOnWith L f s) : InjOn f s :=
  hf.biLipschitzOnWith.injOn

/-- Global injectivity for a symmetrically `L`-bi-Lipschitz map between metric spaces. -/
theorem SymmBiLipschitzWith.injective (hf : SymmBiLipschitzWith L f) : Injective f :=
  hf.biLipschitzWith.injective

/-- On a nontrivial metric space, any globally symmetrically `L`-bi-Lipschitz map satisfies
`1 ≤ L`. -/
theorem SymmBiLipschitzWith.one_le [Nontrivial α] (hf : SymmBiLipschitzWith L f) : 1 ≤ L := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  exact (hf.symmBiLipschitzOnWith univ).one_le_of_dist_pos (mem_univ x) (mem_univ y)
    (dist_pos.mpr hxy)

/-- Inverse symmetry on subsets: if `f` maps `s` bijectively onto `t` with inverse `g : β → α` on
`t` (`RightInvOn g f t` and `MapsTo g t s`), then `g` is symmetrically `L`-bi-Lipschitz on `t`. -/
theorem SymmBiLipschitzOnWith.symm_of_mapsTo_rightInvOn (hf : SymmBiLipschitzOnWith L f s)
    {t : Set β} {g : β → α} (hg_maps : MapsTo g t s) (hfg : RightInvOn g f t) :
    SymmBiLipschitzOnWith L g t := by
  refine ⟨hf.pos, fun u hu v hv ↦ ?_⟩
  have hgu : g u ∈ s := hg_maps hu
  have hgv : g v ∈ s := hg_maps hv
  have hfu : f (g u) = u := hfg hu
  have hfv : f (g v) = v := hfg hv
  constructor
  · have hupper := hf.dist_le_mul hgu hgv
    rw [hfu, hfv] at hupper
    exact (inv_mul_le_iff₀ hf.pos).mpr hupper
  · have hlower := hf.dist_le_mul_dist_image hgu hgv
    rwa [hfu, hfv] at hlower

/-- Inverse symmetry for `Equiv`s: if `e : α ≃ β` is symmetrically `L`-bi-Lipschitz, so is
`e.symm`. -/
theorem _root_.Equiv.symmBiLipschitzWith_symm (e : α ≃ β) (he : SymmBiLipschitzWith L e) :
    SymmBiLipschitzWith L e.symm := by
  rw [← symmBiLipschitzOnWith_univ] at he ⊢
  exact he.symm_of_mapsTo_rightInvOn (mapsTo_univ _ _) fun _ _ ↦ e.apply_symm_apply _

/-- Any globally symmetrically `L`-bi-Lipschitz map from a proper metric space into a metric space
is a proper map (`IsProperMap`). -/
theorem SymmBiLipschitzWith.isProperMap [ProperSpace α] (hf : SymmBiLipschitzWith L f) :
    IsProperMap f := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨hf.continuous, fun K hK ↦ ?_⟩
  have hclosed : IsClosed (f ⁻¹' K) := hK.isClosed.preimage hf.continuous
  refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
  rcases (f ⁻¹' K).eq_empty_or_nonempty with h_emp | ⟨x₀, hx₀⟩
  · simp [h_emp]
  · obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (f x₀)
    rw [isBounded_iff_subset_closedBall x₀]
    refine ⟨L * max R 0, fun x hx ↦ ?_⟩
    rw [mem_closedBall]
    have hfx : dist (f x) (f x₀) ≤ max R 0 :=
      (mem_closedBall.mp (hR hx)).trans (le_max_left R 0)
    exact (hf.dist_le_mul_dist_image x x₀).trans (mul_le_mul_of_nonneg_left hfx hf.pos.le)

end MetricSpaceAPI

section NormedCharacterization

variable {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
  {L : ℝ} {f : E → F} {s : Set E}

/-- Norm characterization of `SymmBiLipschitzOnWith` on seminormed additive groups. -/
theorem symmBiLipschitzOnWith_iff_norm :
    SymmBiLipschitzOnWith L f s ↔
      0 < L ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s →
        L⁻¹ * ‖x - y‖ ≤ ‖f x - f y‖ ∧ ‖f x - f y‖ ≤ L * ‖x - y‖ := by
  simp only [symmBiLipschitzOnWith_iff, dist_eq_norm]

/-- Norm characterization of `SymmBiLipschitzWith` on seminormed additive groups. -/
theorem symmBiLipschitzWith_iff_norm :
    SymmBiLipschitzWith L f ↔
      0 < L ∧ ∀ x y : E, L⁻¹ * ‖x - y‖ ≤ ‖f x - f y‖ ∧ ‖f x - f y‖ ≤ L * ‖x - y‖ := by
  simp only [symmBiLipschitzWith_iff, dist_eq_norm]

end NormedCharacterization

/-! ### Finite-Dimensional Euclidean Homeomorphism Upgrade via Invariance of Domain -/

section FiniteDimensionalHomeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every globally symmetrically `L`-bi-Lipschitz map `f : E → E` on a finite-dimensional real
normed space is surjective, by completeness of `range f` and Brouwer's invariance of domain. -/
theorem SymmBiLipschitzWith.surjective_of_finiteDimensional {L : ℝ} {f : E → E}
    (hf : SymmBiLipschitzWith L f) : Surjective f := by
  have hopen : IsOpen (range f) := by
    rw [← image_univ]
    exact isOpen_univ.image_of_continuousOn_of_injOn (E := E) (F := E) hf.continuous.continuousOn
      hf.injective.injOn rfl
  have hclosed : IsClosed (range f) :=
    (hf.antilipschitzWith.isUniformInducing
      hf.lipschitzWith.uniformContinuous).isComplete_range.isClosed
  have hclopen : IsClopen (range f) := ⟨hclosed, hopen⟩
  have huniv : range f = univ := IsClopen.eq_univ hclopen ⟨f 0, mem_range_self 0⟩
  exact range_eq_univ.mp huniv

/-- Upgrades a globally symmetrically `L`-bi-Lipschitz map `f : E → E` on a finite-dimensional real
normed space to a self-homeomorphism `E ≃ₜ E`. -/
noncomputable def SymmBiLipschitzWith.toHomeomorph {L : ℝ} {f : E → E}
    (hf : SymmBiLipschitzWith L f) : E ≃ₜ E :=
  let e : E ≃ E := Equiv.ofBijective f ⟨hf.injective, hf.surjective_of_finiteDimensional⟩
  have he_symm : SymmBiLipschitzWith L e.symm := e.symmBiLipschitzWith_symm hf
  { toEquiv := e
    continuous_toFun := hf.continuous
    continuous_invFun := he_symm.continuous }

/-- Coercion of `SymmBiLipschitzWith.toHomeomorph` agrees with the original map `f`. -/
@[simp]
theorem SymmBiLipschitzWith.coe_toHomeomorph {L : ℝ} {f : E → E}
    (hf : SymmBiLipschitzWith L f) : (hf.toHomeomorph : E → E) = f :=
  rfl

/-- Applying `hf.toHomeomorph.symm` to `f x` recovers `x`. -/
@[simp]
theorem SymmBiLipschitzWith.toHomeomorph_symm_apply_apply {L : ℝ} {f : E → E}
    (hf : SymmBiLipschitzWith L f) (x : E) : hf.toHomeomorph.symm (f x) = x :=
  hf.toHomeomorph.symm_apply_apply x

/-- Applying `f` to `hf.toHomeomorph.symm y` recovers `y`. -/
theorem SymmBiLipschitzWith.apply_toHomeomorph_symm_apply {L : ℝ} {f : E → E}
    (hf : SymmBiLipschitzWith L f) (y : E) : f (hf.toHomeomorph.symm y) = y :=
  hf.toHomeomorph.apply_symm_apply y

/-- The inverse of `hf.toHomeomorph` is also symmetrically `L`-bi-Lipschitz. -/
theorem SymmBiLipschitzWith.symmBiLipschitzWith_toHomeomorph_symm {L : ℝ} {f : E → E}
    (hf : SymmBiLipschitzWith L f) : SymmBiLipschitzWith L hf.toHomeomorph.symm :=
  hf.toHomeomorph.toEquiv.symmBiLipschitzWith_symm hf

end FiniteDimensionalHomeomorph

/-! ### Quantitative Gluing of Lipschitz and Symmetric Bi-Lipschitz Mappings -/

section Gluing

/-- **Two-set transition-point gluing of Lipschitz mappings** (`lem:pbl-basic-gluing-lipschitz(i)`).
If `f` agrees on `A₁` and `A₂` with `L`-Lipschitz maps `f₁, f₂`, and every `x ∈ A₁ \ A₂` and
`y ∈ A₂ \ A₁` admit a transition point `z ∈ A₁ ∩ A₂` with `dist x z + dist z y ≤ C * dist x y`
(`C ≥ 1`, `L ≥ 0`), then `dist (f x) (f y) ≤ (C * L) * dist x y` on `A₁ ∪ A₂`. -/
theorem dist_le_mul_union_of_transition {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {A₁ A₂ : Set α} {f f₁ f₂ : α → β} {L C : ℝ} (hL : 0 ≤ L) (hC : 1 ≤ C)
    (hf₁ : EqOn f f₁ A₁) (hf₂ : EqOn f f₂ A₂)
    (hlip₁ : ∀ x ∈ A₁, ∀ y ∈ A₁, dist (f₁ x) (f₁ y) ≤ L * dist x y)
    (hlip₂ : ∀ x ∈ A₂, ∀ y ∈ A₂, dist (f₂ x) (f₂ y) ≤ L * dist x y)
    (htrans : ∀ x ∈ A₁ \ A₂, ∀ y ∈ A₂ \ A₁,
      ∃ z ∈ A₁ ∩ A₂, dist x z + dist z y ≤ C * dist x y) :
    ∀ x ∈ A₁ ∪ A₂, ∀ y ∈ A₁ ∪ A₂, dist (f x) (f y) ≤ (C * L) * dist x y := by
  have haux : ∀ x ∈ A₁ \ A₂, ∀ y ∈ A₂ \ A₁, dist (f x) (f y) ≤ (C * L) * dist x y := by
    intro x hx y hy
    obtain ⟨z, ⟨hz₁, hz₂⟩, hdist⟩ := htrans x hx y hy
    have hfz : f₁ z = f₂ z := by rw [← hf₁ hz₁, ← hf₂ hz₂]
    calc dist (f x) (f y)
        = dist (f₁ x) (f₂ y) := by rw [hf₁ hx.1, hf₂ hy.1]
      _ ≤ dist (f₁ x) (f₁ z) + dist (f₁ z) (f₂ y) := dist_triangle _ _ _
      _ = dist (f₁ x) (f₁ z) + dist (f₂ z) (f₂ y) := by rw [hfz]
      _ ≤ L * dist x z + L * dist z y := add_le_add (hlip₁ x hx.1 z hz₁) (hlip₂ z hz₂ y hy.1)
      _ = L * (dist x z + dist z y) := by ring
      _ ≤ L * (C * dist x y) := mul_le_mul_of_nonneg_left hdist hL
      _ = (C * L) * dist x y := by ring
  intro x hx y hy
  by_cases hx₁ : x ∈ A₁
  · by_cases hy₁ : y ∈ A₁
    · calc dist (f x) (f y)
          = dist (f₁ x) (f₁ y) := by rw [hf₁ hx₁, hf₁ hy₁]
        _ ≤ L * dist x y := hlip₁ x hx₁ y hy₁
        _ = 1 * (L * dist x y) := (one_mul _).symm
        _ ≤ C * (L * dist x y) := mul_le_mul_of_nonneg_right hC (mul_nonneg hL dist_nonneg)
        _ = (C * L) * dist x y := (mul_assoc _ _ _).symm
    · have hy₂ : y ∈ A₂ := hy.resolve_left hy₁
      by_cases hx₂ : x ∈ A₂
      · calc dist (f x) (f y)
            = dist (f₂ x) (f₂ y) := by rw [hf₂ hx₂, hf₂ hy₂]
          _ ≤ L * dist x y := hlip₂ x hx₂ y hy₂
          _ = 1 * (L * dist x y) := (one_mul _).symm
          _ ≤ C * (L * dist x y) := mul_le_mul_of_nonneg_right hC (mul_nonneg hL dist_nonneg)
          _ = (C * L) * dist x y := (mul_assoc _ _ _).symm
      · exact haux x ⟨hx₁, hx₂⟩ y ⟨hy₂, hy₁⟩
  · have hx₂ : x ∈ A₂ := hx.resolve_left hx₁
    by_cases hy₂ : y ∈ A₂
    · calc dist (f x) (f y)
          = dist (f₂ x) (f₂ y) := by rw [hf₂ hx₂, hf₂ hy₂]
        _ ≤ L * dist x y := hlip₂ x hx₂ y hy₂
        _ = 1 * (L * dist x y) := (one_mul _).symm
        _ ≤ C * (L * dist x y) := mul_le_mul_of_nonneg_right hC (mul_nonneg hL dist_nonneg)
        _ = (C * L) * dist x y := (mul_assoc _ _ _).symm
    · have hy₁ : y ∈ A₁ := hy.resolve_right hy₂
      rw [dist_comm (f x) (f y), dist_comm x y]
      exact haux y ⟨hy₁, hy₂⟩ x ⟨hx₂, hx₁⟩

/-- Finite-cover interval stepping helper for `dist_le_mul_of_locallyFinite_isClosed_cover_convex`.
-/
private lemma dist_le_mul_on_Icc_of_finset_closed_cover {E β : Type*}
    [PseudoMetricSpace β] {ι : Type*} :
    ∀ (n : ℕ) (F : Finset ι), F.card = n → ∀ {T : ι → Set ℝ},
      (∀ i ∈ F, IsClosed (T i)) → ∀ {γ : ℝ → E} {f : E → β} {L D : ℝ},
      (∀ i ∈ F, ∀ s ∈ T i, ∀ t ∈ T i, dist (f (γ s)) (f (γ t)) ≤ L * |t - s| * D) →
      ∀ {a b : ℝ}, a ≤ b → Icc a b ⊆ (⋃ i ∈ F, T i) →
        dist (f (γ a)) (f (γ b)) ≤ L * (b - a) * D := by
  classical
  intro n
  induction n with
  | zero =>
    intro F hcard _ _ _ _ _ _ _ a b hab hcov
    rw [Finset.card_eq_zero] at hcard
    subst hcard
    have ha := hcov (left_mem_Icc.mpr hab)
    simp at ha
  | succ n ih =>
    intro F hcard T hT_closed γ f L D hf_piece a b hab hcov
    have ha_mem : a ∈ ⋃ i ∈ F, T i := hcov (left_mem_Icc.mpr hab)
    rw [mem_iUnion₂] at ha_mem
    obtain ⟨i₀, hi₀F, hai₀⟩ := ha_mem
    let S₀ : Set ℝ := T i₀ ∩ Icc a b
    have hS₀_closed : IsClosed S₀ := (hT_closed i₀ hi₀F).inter isClosed_Icc
    have hS₀_ne : S₀.Nonempty := ⟨a, hai₀, left_mem_Icc.mpr hab⟩
    have hS₀_bdd : BddAbove S₀ := ⟨b, fun _ hx ↦ hx.2.2⟩
    let c : ℝ := sSup S₀
    have hc_mem : c ∈ S₀ := hS₀_closed.csSup_mem hS₀_ne hS₀_bdd
    have hac : a ≤ c := hc_mem.2.1
    have hcb : c ≤ b := hc_mem.2.2
    have hstep1 : dist (f (γ a)) (f (γ c)) ≤ L * (c - a) * D := by
      have h := hf_piece i₀ hi₀F a hai₀ c hc_mem.1
      rwa [abs_of_nonneg (sub_nonneg.mpr hac)] at h
    rcases eq_or_lt_of_le hcb with hcb_eq | hlt
    · simpa [hcb_eq] using hstep1
    · let F' : Finset ι := F.erase i₀
      have hcard' : F'.card = n := by
        rw [Finset.card_erase_of_mem hi₀F, hcard, Nat.add_sub_cancel]
      have hT'_closed : ∀ i ∈ F', IsClosed (T i) := fun i hi ↦
        hT_closed i (Finset.mem_of_mem_erase hi)
      have hf'_piece : ∀ i ∈ F', ∀ s ∈ T i, ∀ t ∈ T i,
          dist (f (γ s)) (f (γ t)) ≤ L * |t - s| * D := fun i hi ↦
        hf_piece i (Finset.mem_of_mem_erase hi)
      have hcov' : Icc c b ⊆ ⋃ i ∈ F', T i := by
        intro t ht
        rcases eq_or_lt_of_le ht.1 with rfl | hct
        · -- Approach `c` from the right inside `(c, b]` and use finiteness of `F'`.
          have hseq : ∀ k : ℕ, ∃ j ∈ F', c + (b - c) / (k + 1 : ℝ) ∈ T j := by
            intro k
            have hposk : (0 : ℝ) < (k + 1 : ℝ) := by positivity
            have hdiv_pos : 0 < (b - c) / (k + 1 : ℝ) := div_pos (sub_pos.mpr hlt) hposk
            have hdiv_le : (b - c) / (k + 1 : ℝ) ≤ b - c :=
              div_le_self (sub_pos.mpr hlt).le (by linarith [Nat.cast_nonneg (α := ℝ) k])
            set tk := c + (b - c) / (k + 1 : ℝ)
            have htk_Icc : tk ∈ Icc a b := ⟨by linarith, by linarith⟩
            have htk_not_i₀ : tk ∉ T i₀ := by
              intro hmem
              have hle : tk ≤ c := le_csSup hS₀_bdd ⟨hmem, htk_Icc⟩
              linarith
            have htk_U : tk ∈ ⋃ j ∈ F, T j := hcov htk_Icc
            rw [mem_iUnion₂] at htk_U
            obtain ⟨j, hjF, htkj⟩ := htk_U
            have hj_ne : j ≠ i₀ := fun hjeq ↦ htk_not_i₀ (hjeq ▸ htkj)
            exact ⟨j, Finset.mem_erase.mpr ⟨hj_ne, hjF⟩, htkj⟩
          choose j hjF' hmem_j using hseq
          have hF'_ne : F'.Nonempty := ⟨j 0, hjF' 0⟩
          have : Finite F' := Finset.finite_toSet F'
          obtain ⟨j₀, hj₀_inf⟩ := Finite.exists_infinite_fiber (fun k : ℕ ↦ (⟨j k, hjF' k⟩ : F'))
          have hj₀F' : (j₀ : ι) ∈ F' := j₀.property
          rw [mem_iUnion₂]
          refine ⟨j₀, hj₀F', ?_⟩
          have htend : Tendsto (fun k : ℕ ↦ c + (b - c) / (k + 1 : ℝ)) atTop (𝓝 c) := by
            simpa using tendsto_const_nhds.add
              (tendsto_const_nhds.div_atTop
                ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
          refine (hT'_closed j₀ hj₀F').mem_of_frequently_of_tendsto ?_ htend
          rw [frequently_atTop]
          intro N
          have hinf : ((fun k : ℕ ↦ (⟨j k, hjF' k⟩ : F')) ⁻¹' {j₀}).Infinite :=
            Set.infinite_coe_iff.mp hj₀_inf
          obtain ⟨k, hk_mem, hkN⟩ := hinf.exists_gt N
          refine ⟨k, hkN.le, ?_⟩
          have hjk : j k = j₀ := congrArg Subtype.val hk_mem
          exact hjk ▸ hmem_j k
        · have ht_Icc : t ∈ Icc a b := ⟨hac.trans hct.le, ht.2⟩
          have ht_not_i₀ : t ∉ T i₀ := by
            intro hmem
            have hle : t ≤ c := le_csSup hS₀_bdd ⟨hmem, ht_Icc⟩
            linarith
          have ht_U : t ∈ ⋃ j ∈ F, T j := hcov ht_Icc
          rw [mem_iUnion₂] at ht_U ⊢
          obtain ⟨j, hjF, htj⟩ := ht_U
          exact ⟨j, Finset.mem_erase.mpr ⟨fun hjeq ↦ ht_not_i₀ (hjeq ▸ htj), hjF⟩, htj⟩
      have hstep2 : dist (f (γ c)) (f (γ b)) ≤ L * (b - c) * D :=
        ih F' hcard' hT'_closed hf'_piece hlt.le hcov'
      calc dist (f (γ a)) (f (γ b))
          ≤ dist (f (γ a)) (f (γ c)) + dist (f (γ c)) (f (γ b)) := dist_triangle _ _ _
        _ ≤ L * (c - a) * D + L * (b - c) * D := add_le_add hstep1 hstep2
        _ = L * (b - a) * D := by ring

/-- **Locally finite closed-cover gluing of Lipschitz mappings on a convex set**
(`lem:pbl-basic-gluing-lipschitz(ii)`). Let `S` be a convex subset of a real seminormed space `E`,
covered by closed sets `(A i)_{i : ι}` such that every point of `S` admits a neighborhood in `E`
meeting only finitely many `A i`. If `f` agrees on each `A i` with an `L`-Lipschitz map `f i`, then
`f` is `L`-Lipschitz on `S`. -/
theorem dist_le_mul_of_locallyFinite_isClosed_cover_convex {E β ι : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace β]
    {S : Set E} (hS_conv : Convex ℝ S) {A : ι → Set E}
    (hA_closed : ∀ i, IsClosed (A i))
    (hA_loc : ∀ p ∈ S, ∃ U ∈ 𝓝 p, {i : ι | (U ∩ A i).Nonempty}.Finite)
    (hA_cov : S ⊆ ⋃ i, A i) {f : E → β} {f_piece : ι → E → β} {L : ℝ}
    (hf_eq : ∀ i, EqOn f (f_piece i) (A i))
    (hf_lip : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist (f_piece i x) (f_piece i y) ≤ L * ‖x - y‖) :
    ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) ≤ L * ‖x - y‖ := by
  classical
  intro x hx y hy
  let γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
  have hγ_cont : Continuous γ := by fun_prop
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ S := fun t ht ↦
    hS_conv hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  -- Compactness of `[0, 1]` reduces the active index set on `γ '' [0, 1]` to a finite set `F`.
  have hact_fin : {i : ι | (γ '' Icc (0 : ℝ) 1 ∩ A i).Nonempty}.Finite := by
    have hnhds : ∀ t ∈ Icc (0 : ℝ) 1,
        ∃ V : Set ℝ, IsOpen V ∧ t ∈ V ∧ {i : ι | ((γ '' V) ∩ A i).Nonempty}.Finite := by
      intro t ht
      obtain ⟨U, hU, hfin⟩ := hA_loc (γ t) (hγ_mem t ht)
      obtain ⟨U', hU'sub, hU'open, hγtU'⟩ := _root_.mem_nhds_iff.mp hU
      refine ⟨γ ⁻¹' U', hU'open.preimage hγ_cont, hγtU', hfin.subset ?_⟩
      rintro i ⟨_, ⟨s, hs, rfl⟩, hzAi⟩
      exact ⟨γ s, hU'sub hs, hzAi⟩
    choose V hVopen htV hVfin using hnhds
    obtain ⟨G, hGcov⟩ := isCompact_Icc.elim_nhds_subcover' V
      fun t ht ↦ (hVopen t ht).mem_nhds (htV t ht)
    have hunion_fin : (⋃ s ∈ G, {i : ι | ((γ '' V s.val s.property) ∩ A i).Nonempty}).Finite :=
      G.finite_toSet.biUnion fun s _ ↦ hVfin s.val s.property
    refine hunion_fin.subset ?_
    rintro i ⟨_, ⟨t, ht, rfl⟩, hzAi⟩
    have htU := hGcov ht
    rw [mem_iUnion₂] at htU
    obtain ⟨s, hsG, hts⟩ := htU
    rw [mem_iUnion₂]
    exact ⟨s, hsG, ⟨γ t, ⟨t, hts, rfl⟩, hzAi⟩⟩
  let F : Finset ι := hact_fin.toFinset
  let T : ι → Set ℝ := fun i ↦ γ ⁻¹' A i
  have hT_closed : ∀ i ∈ F, IsClosed (T i) := fun i _ ↦ (hA_closed i).preimage hγ_cont
  have hcov : Icc (0 : ℝ) 1 ⊆ ⋃ i ∈ F, T i := by
    intro t ht
    have hγU : γ t ∈ ⋃ i, A i := hA_cov (hγ_mem t ht)
    rw [mem_iUnion] at hγU
    obtain ⟨i, hi⟩ := hγU
    have hiF : i ∈ F := hact_fin.mem_toFinset.mpr ⟨γ t, ⟨t, ht, rfl⟩, hi⟩
    exact mem_iUnion₂.mpr ⟨i, hiF, hi⟩
  have hγ_diff : ∀ s t : ℝ, ‖γ s - γ t‖ = |t - s| * ‖x - y‖ := by
    intro s t
    have heq : γ s - γ t = (t - s) • (x - y) := by
      simp only [γ]
      module
    rw [heq, norm_smul, Real.norm_eq_abs]
  have hf_piece_T : ∀ i ∈ F, ∀ s ∈ T i, ∀ t ∈ T i,
      dist (f (γ s)) (f (γ t)) ≤ L * |t - s| * ‖x - y‖ := by
    intro i _ s hs t ht
    calc dist (f (γ s)) (f (γ t))
        = dist (f_piece i (γ s)) (f_piece i (γ t)) := by rw [hf_eq i hs, hf_eq i ht]
      _ ≤ L * ‖γ s - γ t‖ := hf_lip i (γ s) hs (γ t) ht
      _ = L * |t - s| * ‖x - y‖ := by rw [hγ_diff, mul_assoc]
  have hres := dist_le_mul_on_Icc_of_finset_closed_cover F.card F rfl hT_closed hf_piece_T
    zero_le_one hcov
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ1 : γ 1 = y := by simp [γ]
  simpa [hγ0, hγ1] using hres

/-- Segment exit-to-frontier lemma: if `A₁` is a subset of a real normed space with
`frontier A₁ ⊆ A₁`, then for every `x ∈ A₁` and `y ∉ A₁` there exists `z ∈ frontier A₁`
such that `‖x - z‖ + ‖z - y‖ = ‖x - y‖`. -/
private lemma exists_mem_frontier_dist_add_eq {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {A₁ : Set E} (hfr : frontier A₁ ⊆ A₁) {x y : E} (hx : x ∈ A₁)
    (hy : y ∉ A₁) : ∃ z ∈ frontier A₁, ‖x - z‖ + ‖z - y‖ = ‖x - y‖ := by
  have hA₁_closed : IsClosed A₁ := by
    rw [← closure_subset_iff_isClosed]
    intro p hp
    by_cases hp_int : p ∈ interior A₁
    · exact interior_subset hp_int
    · exact hfr ⟨hp, hp_int⟩
  let γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
  have hγ_cont : Continuous γ := by fun_prop
  let S : Set ℝ := γ ⁻¹' A₁ ∩ Icc 0 1
  have hS_closed : IsClosed S := (hA₁_closed.preimage hγ_cont).inter isClosed_Icc
  have h0S : (0 : ℝ) ∈ S := ⟨by simpa [γ] using hx, left_mem_Icc.mpr zero_le_one⟩
  have h1S : (1 : ℝ) ∉ S := fun h1 ↦ hy (by simpa [γ] using h1.1)
  have hS_bdd : BddAbove S := ⟨1, fun _ ht ↦ ht.2.2⟩
  let tStar : ℝ := sSup S
  have htStar_mem : tStar ∈ S := hS_closed.csSup_mem ⟨0, h0S⟩ hS_bdd
  have htStar_lt : tStar < 1 := lt_of_le_of_ne htStar_mem.2.2 fun heq ↦ h1S (heq ▸ htStar_mem)
  have htStar_nonneg : 0 ≤ tStar := htStar_mem.2.1
  let z : E := γ tStar
  have hzA₁ : z ∈ A₁ := htStar_mem.1
  have hz_cl_compl : z ∈ closure A₁ᶜ := by
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun k : ℕ ↦ γ (tStar + (1 - tStar) / (k + 2 : ℝ)), fun k ↦ ?_, ?_⟩
    · intro hmem_k
      have hposk : (0 : ℝ) < (k + 2 : ℝ) := by positivity
      have hdiv_pos : 0 < (1 - tStar) / (k + 2 : ℝ) := div_pos (sub_pos.mpr htStar_lt) hposk
      have hdiv_le : (1 - tStar) / (k + 2 : ℝ) ≤ 1 - tStar :=
        div_le_self (sub_pos.mpr htStar_lt).le (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have htk_S : tStar + (1 - tStar) / (k + 2 : ℝ) ∈ S :=
        ⟨hmem_k, by linarith, by linarith⟩
      have hle : tStar + (1 - tStar) / (k + 2 : ℝ) ≤ tStar := le_csSup hS_bdd htk_S
      linarith
    · have htend : Tendsto (fun k : ℕ ↦ tStar + (1 - tStar) / (k + 2 : ℝ)) atTop (𝓝 tStar) := by
        simpa using tendsto_const_nhds.add
          (tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
      exact hγ_cont.continuousAt.tendsto.comp htend
  have hz_fr : z ∈ frontier A₁ := by
    rw [frontier_eq_closure_inter_closure]
    exact ⟨subset_closure hzA₁, hz_cl_compl⟩
  refine ⟨z, hz_fr, ?_⟩
  have hxz : x - z = tStar • (x - y) := by
    simp only [z, γ]
    module
  have hzy : z - y = (1 - tStar) • (x - y) := by
    simp only [z, γ]
    module
  rw [hxz, hzy, norm_smul, norm_smul, Real.norm_of_nonneg htStar_nonneg,
    Real.norm_of_nonneg (sub_nonneg.mpr htStar_lt.le)]
  ring

/-- **Gluing of symmetric bi-Lipschitz mappings via Brouwer's invariance of domain**
(`cor:pbl-basic-gluing-bilipschitz`).
Let `E` be a finite-dimensional real normed space, `A₁, A₂ ⊆ E`, and `f : E → E` agree on `A₁` and
`A₂` with maps `f₁, f₂ : E → E` that are symmetrically `L`-bi-Lipschitz on `A₁` and `A₂`. If
`frontier A₁ ⊆ A₁ ∩ A₂` and `(f₁ '' A₁) ∩ (f₂ '' A₂) = f₁ '' (A₁ ∩ A₂)`, then `f` is symmetrically
`L`-bi-Lipschitz on `A₁ ∪ A₂`. -/
theorem symmBiLipschitzOnWith_union_of_frontier_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {A₁ A₂ : Set E} {L : ℝ} {f f₁ f₂ : E → E}
    (hf₁_eq : EqOn f f₁ A₁) (hf₂_eq : EqOn f f₂ A₂)
    (hf₁ : SymmBiLipschitzOnWith L f₁ A₁) (hf₂ : SymmBiLipschitzOnWith L f₂ A₂)
    (hfr : frontier A₁ ⊆ A₁ ∩ A₂)
    (himg : (f₁ '' A₁) ∩ (f₂ '' A₂) = f₁ '' (A₁ ∩ A₂)) :
    SymmBiLipschitzOnWith L f (A₁ ∪ A₂) := by
  classical
  have hL : 0 < L := hf₁.pos
  have hcompat : EqOn f₁ f₂ (A₁ ∩ A₂) := fun x hx ↦ by
    rw [← hf₁_eq hx.1, ← hf₂_eq hx.2]
  -- Step 1: Upper `L`-Lipschitz bound on `A₁ ∪ A₂` via segment exit to `frontier A₁ ⊆ A₁ ∩ A₂`.
  have hupper : ∀ x ∈ A₁ ∪ A₂, ∀ y ∈ A₁ ∪ A₂, dist (f x) (f y) ≤ L * dist x y := by
    have h := dist_le_mul_union_of_transition hL.le le_rfl hf₁_eq hf₂_eq
      (fun x hx y hy ↦ hf₁.dist_le_mul hx hy)
      (fun x hx y hy ↦ hf₂.dist_le_mul hx hy) ?_
    · simpa only [one_mul] using h
    · intro x hx y hy
      obtain ⟨z, hz_fr, hznorm⟩ := exists_mem_frontier_dist_add_eq
        (fun p hp ↦ (hfr hp).1) hx.1 (fun hx₁ ↦ hy.2 hx₁)
      exact ⟨z, hfr hz_fr, by simpa only [dist_eq_norm, one_mul] using hznorm.le⟩
  -- Step 2: Injectivity of `f` on `A₁ ∪ A₂`.
  have hinj : InjOn f (A₁ ∪ A₂) := by
    have hcross : ∀ x ∈ A₁, ∀ y ∈ A₂, f x = f y → x = y := by
      intro x hx y hy hxy
      have hmem_inter : f₁ x ∈ (f₁ '' A₁) ∩ (f₂ '' A₂) := by
        refine ⟨mem_image_of_mem f₁ hx, ?_⟩
        rw [← hf₁_eq hx, hxy, hf₂_eq hy]
        exact mem_image_of_mem f₂ hy
      rw [himg] at hmem_inter
      obtain ⟨w, hw, hfw⟩ := hmem_inter
      have hxw : x = w := (hf₁.injOn hw.1 hx hfw).symm
      subst hxw
      have hf₂wy : f₂ x = f₂ y := by
        rw [← hf₂_eq hw.2, ← hf₂_eq hy, hxy]
      exact hf₂.injOn hw.2 hy hf₂wy
    intro x hx y hy hxy
    rcases hx with hx₁ | hx₂
    · rcases hy with hy₁ | hy₂
      · exact hf₁.injOn hx₁ hy₁ (by rw [← hf₁_eq hx₁, ← hf₁_eq hy₁, hxy])
      · exact hcross x hx₁ y hy₂ hxy
    · rcases hy with hy₁ | hy₂
      · exact (hcross y hy₁ x hx₂ hxy.symm).symm
      · exact hf₂.injOn hx₂ hy₂ (by rw [← hf₂_eq hx₂, ← hf₂_eq hy₂, hxy])
  -- Step 3: Invert on `B₁ := f₁ '' A₁` and `B₂ := f₂ '' A₂` and verify `frontier B₁ ⊆ B₁ ∩ B₂`.
  let B₁ : Set E := f₁ '' A₁
  let B₂ : Set E := f₂ '' A₂
  have hB₁_eq : f '' A₁ = B₁ := image_congr hf₁_eq
  have hB₂_eq : f '' A₂ = B₂ := image_congr hf₂_eq
  have hB_union : f '' (A₁ ∪ A₂) = B₁ ∪ B₂ := by
    rw [image_union, hB₁_eq, hB₂_eq]
  have hex_pre : ∀ u ∈ B₁ ∪ B₂, ∃ x ∈ A₁ ∪ A₂, f x = u := fun u hu ↦ by
    rwa [← hB_union, mem_image] at hu
  -- Define a global right-inverse `g : E → E` on `B₁ ∪ B₂`.
  let g : E → E := fun u ↦ if hu : u ∈ B₁ ∪ B₂ then (hex_pre u hu).choose else 0
  have hg_mem : ∀ u ∈ B₁ ∪ B₂, g u ∈ A₁ ∪ A₂ ∧ f (g u) = u := by
    intro u hu
    simp only [g, hu, ↓reduceDIte]
    exact (hex_pre u hu).choose_spec
  have hg_left : ∀ x ∈ A₁ ∪ A₂, g (f x) = x := by
    intro x hx
    have hfx : f x ∈ B₁ ∪ B₂ := hB_union ▸ mem_image_of_mem f hx
    exact hinj (hg_mem (f x) hfx).1 hx (hg_mem (f x) hfx).2
  have hg_maps₁ : MapsTo g B₁ A₁ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← hf₁_eq hx, hg_left x (mem_union_left _ hx)]
    exact hx
  have hg_maps₂ : MapsTo g B₂ A₂ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← hf₂_eq hx, hg_left x (mem_union_right _ hx)]
    exact hx
  have hg_lip₁ : ∀ u ∈ B₁, ∀ v ∈ B₁, dist (g u) (g v) ≤ L * dist u v := by
    intro u hu v hv
    have h1 := hf₁.dist_le_mul_dist_image (hg_maps₁ hu) (hg_maps₁ hv)
    rwa [← hf₁_eq (hg_maps₁ hu), ← hf₁_eq (hg_maps₁ hv),
      (hg_mem u (mem_union_left _ hu)).2, (hg_mem v (mem_union_left _ hv)).2] at h1
  have hg_lip₂ : ∀ u ∈ B₂, ∀ v ∈ B₂, dist (g u) (g v) ≤ L * dist u v := by
    intro u hu v hv
    have h1 := hf₂.dist_le_mul_dist_image (hg_maps₂ hu) (hg_maps₂ hv)
    rwa [← hf₂_eq (hg_maps₂ hu), ← hf₂_eq (hg_maps₂ hv),
      (hg_mem u (mem_union_right _ hu)).2, (hg_mem v (mem_union_right _ hv)).2] at h1
  -- Show `A₁` is closed, hence complete, hence `B₁ = f₁ '' A₁` is complete and closed.
  have hA₁_closed : IsClosed A₁ := by
    rw [← closure_subset_iff_isClosed]
    intro p hp
    by_cases hp_int : p ∈ interior A₁
    · exact interior_subset hp_int
    · exact (hfr ⟨hp, hp_int⟩).1
  have hB₁_closed : IsClosed B₁ := by
    have hcomp_A₁ : IsComplete A₁ := hA₁_closed.isComplete
    have hind : IsUniformInducing (A₁.domRestrict f₁) := by
      have hbi := symmBiLipschitzOnWith_iff_restrict.mp hf₁
      exact hbi.antilipschitzWith.isUniformInducing hbi.lipschitzWith.uniformContinuous
    have hrange_dom : range (A₁.domRestrict f₁) = B₁ := by
      ext u
      simp [B₁]
    rw [← hrange_dom]
    have : CompleteSpace A₁ := hcomp_A₁.completeSpace_coe
    exact hind.isComplete_range.isClosed
  -- Brouwer's local invariance of domain gives `IsOpen (f₁ '' interior A₁)`, hence
  -- `frontier B₁ ⊆ B₁ ∩ B₂`.
  have hB₁_int_open : IsOpen (f₁ '' interior A₁) :=
    isOpen_interior.image_of_continuousOn_of_injOn (E := E) (F := E)
      (hf₁.continuousOn.mono interior_subset) (hf₁.injOn.mono interior_subset) rfl
  have hB₁_int_sub : f₁ '' interior A₁ ⊆ interior B₁ :=
    interior_maximal (image_mono interior_subset) hB₁_int_open
  have hfr_B₁ : frontier B₁ ⊆ B₁ ∩ B₂ := by
    intro u hu
    have huB₁ : u ∈ B₁ := hB₁_closed.closure_eq ▸ hu.1
    obtain ⟨x, hxA₁, rfl⟩ := huB₁
    have hx_not_int : x ∉ interior A₁ := fun hx_int ↦
      hu.2 (hB₁_int_sub (mem_image_of_mem f₁ hx_int))
    have hx_fr : x ∈ frontier A₁ := ⟨subset_closure hxA₁, hx_not_int⟩
    have hx_inter : x ∈ A₁ ∩ A₂ := hfr hx_fr
    rw [himg]
    exact mem_image_of_mem f₁ hx_inter
  have hg_upper : ∀ u ∈ B₁ ∪ B₂, ∀ v ∈ B₁ ∪ B₂, dist (g u) (g v) ≤ L * dist u v := by
    have h := dist_le_mul_union_of_transition hL.le le_rfl (eqOn_refl g B₁) (eqOn_refl g B₂)
      hg_lip₁ hg_lip₂ ?_
    · simpa only [one_mul] using h
    · intro u hu v hv
      obtain ⟨w, hw_fr, hwnorm⟩ := exists_mem_frontier_dist_add_eq
        (fun p hp ↦ (hfr_B₁ hp).1) hu.1 (fun hu₁ ↦ hv.2 hu₁)
      exact ⟨w, hfr_B₁ hw_fr, by simpa only [dist_eq_norm, one_mul] using hwnorm.le⟩
  refine ⟨hL, fun x hx y hy ↦ ⟨?_, hupper x hx y hy⟩⟩
  have hfx : f x ∈ B₁ ∪ B₂ := hB_union ▸ mem_image_of_mem f hx
  have hfy : f y ∈ B₁ ∪ B₂ := hB_union ▸ mem_image_of_mem f hy
  have hinv_bound := hg_upper (f x) hfx (f y) hfy
  rw [hg_left x hx, hg_left y hy] at hinv_bound
  exact (inv_mul_le_iff₀ hL).mpr hinv_bound

/-- **Indexed pairwise symmetric bi-Lipschitz gluing**: if `L > 0` and `f` is symmetrically
`L`-bi-Lipschitz on `A i ∪ A j` for every pair `i, j : ι`, then `f` is symmetrically
`L`-bi-Lipschitz on `⋃ i, A i`. -/
theorem symmBiLipschitzOnWith_iUnion_of_pairwise {α β ι : Type*} [PseudoMetricSpace α]
    [PseudoMetricSpace β] {A : ι → Set α} {L : ℝ} (hL : 0 < L) {f : α → β}
    (hpair : ∀ i j : ι, SymmBiLipschitzOnWith L f (A i ∪ A j)) :
    SymmBiLipschitzOnWith L f (⋃ i, A i) := by
  refine ⟨hL, fun x hx y hy ↦ ?_⟩
  rw [mem_iUnion] at hx hy
  obtain ⟨i, hxi⟩ := hx
  obtain ⟨j, hyj⟩ := hy
  exact (hpair i j).2 (mem_union_left _ hxi) (mem_union_right _ hyj)

end Gluing

/-! ### Concrete Planar Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section PlanarWitnesses

/-- The anisotropic horizontal stretch `(x₀, x₁) ↦ (2 x₀, x₁)` on `ℝ²`. -/
noncomputable def planarAnisotropicStretch (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[2 * x 0, x 1]

/-- Definitional unfolding of `Metric.planarAnisotropicStretch`. -/
theorem planarAnisotropicStretch_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarAnisotropicStretch x = !₂[2 * x 0, x 1] :=
  rfl

/-- Evaluation of `planarAnisotropicStretch` at coordinate `0`. -/
@[simp]
theorem planarAnisotropicStretch_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    planarAnisotropicStretch x 0 = 2 * x 0 :=
  rfl

/-- Evaluation of `planarAnisotropicStretch` at coordinate `1`. -/
@[simp]
theorem planarAnisotropicStretch_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    planarAnisotropicStretch x 1 = x 1 :=
  rfl

/-- `planarAnisotropicStretch` is globally symmetrically `2`-bi-Lipschitz on `ℝ²`
(`ex:pbl-basic-planar-witnesses`). -/
theorem symmBiLipschitzWith_anisotropicStretch :
    SymmBiLipschitzWith 2 planarAnisotropicStretch := by
  rw [symmBiLipschitzWith_iff_norm]
  refine ⟨by positivity, fun x y ↦ ?_⟩
  have hnorm_xy : ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hnorm_f : ‖planarAnisotropicStretch x - planarAnisotropicStretch y‖ ^ 2 =
      4 * (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp only [PiLp.sub_apply, planarAnisotropicStretch_apply_zero,
      planarAnisotropicStretch_apply_one, Real.norm_eq_abs, sq_abs]
    ring
  constructor
  · have hle : ((2 : ℝ)⁻¹ * ‖x - y‖) ^ 2 ≤
        ‖planarAnisotropicStretch x - planarAnisotropicStretch y‖ ^ 2 := by
      have : ((2 : ℝ)⁻¹ * ‖x - y‖) ^ 2 = 4⁻¹ * ‖x - y‖ ^ 2 := by ring
      rw [this, hnorm_xy, hnorm_f]
      nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
    exact le_of_sq_le_sq hle (norm_nonneg _)
  · have hle : ‖planarAnisotropicStretch x - planarAnisotropicStretch y‖ ^ 2 ≤
        (2 * ‖x - y‖) ^ 2 := by
      have : (2 * ‖x - y‖) ^ 2 = 4 * ‖x - y‖ ^ 2 := by ring
      rw [this, hnorm_xy, hnorm_f]
      nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
    exact le_of_sq_le_sq hle (by positivity)

/-- `planarAnisotropicStretch` is not symmetrically `1`-bi-Lipschitz on `ℝ²`. -/
theorem not_symmBiLipschitzWith_one_anisotropicStretch :
    ¬ SymmBiLipschitzWith 1 planarAnisotropicStretch := by
  intro h
  rw [symmBiLipschitzWith_iff_norm] at h
  have h01 := (h.2 !₂[1, 0] 0).2
  have hn1 : ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) - 0‖ = 1 := by
    rw [sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp
  have hn2 : ‖planarAnisotropicStretch !₂[1, 0] - planarAnisotropicStretch 0‖ = 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [planarAnisotropicStretch]
  linarith

/-- No constant map on `ℝ²` is symmetrically `L`-bi-Lipschitz for any `L : ℝ`. -/
theorem not_symmBiLipschitzWith_const (c : EuclideanSpace ℝ (Fin 2)) (L : ℝ) :
    ¬ SymmBiLipschitzWith L (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c) := by
  intro h
  have hpos := h.pos
  rw [symmBiLipschitzWith_iff_norm] at h
  have h01 := (h.2 !₂[1, 0] 0).1
  have hn1 : ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) - 0‖ = 1 := by
    rw [sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp
  rw [hn1, mul_one, sub_self, norm_zero] at h01
  linarith [inv_pos.mpr hpos]

end PlanarWitnesses

end Metric

