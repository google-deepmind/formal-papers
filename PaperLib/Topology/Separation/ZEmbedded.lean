module

public import PaperLib.Topology.Compactness.CountablyParacompact

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.TietzeExtension

/-!
# $C^*$-Embedded and $z$-Embedded Subspaces and Continuum-Discrete Obstructions

This module develops the Gillman--Jerison and Blair--Hager extension classes of $C^*$-embedded
(`TopologicalSpace.IsCStarEmbedded`) and $z$-embedded (`TopologicalSpace.IsZEmbedded`) subsets of
topological spaces together with Jones's and Mack's continuum-discrete obstructions:
1. **Zero-set trace API and pseudometric zero sets**: subspace trace stability for
   `TopologicalSpace.zeroSets` (`preimage_subtype_mem_zeroSets`) and equality of zero sets and
   closed sets in pseudometric spaces (`IsClosed.mem_zeroSets`, `mem_zeroSets_iff_isClosed`).
2. **Extension hierarchy and real witnesses**: clopen and homeomorphism invariance, bounded Tietze
   (`IsClosed.isCStarEmbedded`), clamping (`IsCStarEmbedded.isZEmbedded`), transitivity across
   $t \subseteq s \subseteq X$, universal $z$-embeddedness in pseudometric spaces, and interval
   witnesses $[0, 1]$ ($C^*$-embedded) vs. $(0, 1)$ ($z$-embedded yet not $C^*$-embedded in
   $\mathbb{R}$).
3. **Jones and Mack continuum-discrete obstructions**: `#C(X, ℝ) ≤ 𝔠` and `#(zeroSets X) ≤ 𝔠` on
   separable spaces, discrete power-set zero sets, non-$z$-embeddedness of discrete subsets of size
   $\ge \mathfrak{c}$, Jones's obstruction to `NormalSpace X`, Mack's separation-free obstruction
   to `CountablyParacompactSpace X`, and an explicit separable $T_0$ witness on `Option ℝ`.

## Main declarations

- `TopologicalSpace.IsCStarEmbedded`, `TopologicalSpace.isCStarEmbedded_def`,
  `TopologicalSpace.isCStarEmbedded_iff`, `TopologicalSpace.IsZEmbedded`,
  `TopologicalSpace.isZEmbedded_def`, `TopologicalSpace.isZEmbedded_iff`,
  `TopologicalSpace.isZEmbedded_iff_forall_continuousMap`,
  `TopologicalSpace.isZEmbedded_iff_surjective_preimage`: $C^*$-embedded and $z$-embedded subsets.
- `TopologicalSpace.isCStarEmbedded_empty`, `TopologicalSpace.isCStarEmbedded_univ`,
  `TopologicalSpace.isZEmbedded_empty`, `TopologicalSpace.isZEmbedded_univ`,
  `Homeomorph.isCStarEmbedded_preimage_iff`, `Homeomorph.isCStarEmbedded_image_iff`,
  `Homeomorph.isZEmbedded_preimage_iff`, `Homeomorph.isZEmbedded_image_iff`: boundary cases and
  homeomorphism invariance.
- `IsClosed.isCStarEmbedded`, `TopologicalSpace.IsCStarEmbedded.isZEmbedded`,
  `IsClosed.isZEmbedded`, `IsClopen.isCStarEmbedded`, `IsClopen.isZEmbedded`,
  `TopologicalSpace.IsCStarEmbedded.trans`, `TopologicalSpace.IsZEmbedded.trans`,
  `TopologicalSpace.isZEmbedded_of_pseudoMetricSpace`: extension hierarchy and transitivity.
- `TopologicalSpace.isCStarEmbedded_Icc_real`, `TopologicalSpace.isZEmbedded_Icc_real`,
  `TopologicalSpace.isZEmbedded_Ioo_real`, `TopologicalSpace.not_isCStarEmbedded_Ioo_real`,
  `TopologicalSpace.exists_isZEmbedded_not_isCStarEmbedded_real`: real interval witnesses.
- `TopologicalSpace.card_continuousMap_real_le_continuum`,
  `TopologicalSpace.card_zeroSets_le_continuum`,
  `TopologicalSpace.zeroSets_eq_univ_of_discreteTopology`,
  `TopologicalSpace.not_isZEmbedded_of_isDiscrete_continuum_le`,
  `TopologicalSpace.not_isZEmbedded_of_isDiscrete_card_eq_continuum`,
  `TopologicalSpace.not_normalSpace_of_separable_isClosed_isDiscrete_continuum_le`,
  `TopologicalSpace.not_normalSpace_of_separable_isClosed_isDiscrete_card_eq_continuum`,
  `TopologicalSpace.not_countablyParacompactSpace_of_separable_isClosed_isDiscrete_continuum_le`,
  `not_countablyParacompactSpace_of_separable_isClosed_isDiscrete_card_eq_continuum`,
  `TopologicalSpace.exists_separable_t0_isClosed_isDiscrete_card_eq_continuum`:
  Jones and Mack continuum-discrete obstructions and concrete witness.

## References

* Vitalij A. Chatyrko, *On a modification of finite-dimensional Niemytzki spaces*,
  arXiv:2405.02708 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set Topology
open scoped BoundedContinuousFunction Cardinal

universe u

/-! ### Zero-set trace properties and pseudometric zero sets -/

namespace TopologicalSpace

section ZeroSetPreliminaries

variable {X : Type*} [TopologicalSpace X]

/-- Intersecting a zero set $W \in \mathcal{Z}(X)$ with a subspace $s \subseteq X$ produces a zero
set `(Subtype.val : s → X) ⁻¹' W ∈ zeroSets s`. -/
theorem preimage_subtype_mem_zeroSets {s W : Set X} (hW : W ∈ zeroSets X) :
    (Subtype.val : s → X) ⁻¹' W ∈ zeroSets s := by
  obtain ⟨g, rfl⟩ := mem_zeroSets_iff.mp hW
  exact mem_zeroSets_iff.mpr ⟨g.restrict s, rfl⟩

end ZeroSetPreliminaries

end TopologicalSpace

/-- In a pseudometric space $X$, every closed subset $F \subseteq X$ belongs to $\mathcal{Z}(X)$
(realized by $x \mapsto \mathrm{infDist}(x, F)$ when $F$ is nonempty and by $1$ when
$F = \emptyset$). -/
theorem IsClosed.mem_zeroSets {X : Type*} [PseudoMetricSpace X] {F : Set X} (hF : IsClosed F) :
    F ∈ TopologicalSpace.zeroSets X := by
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · exact TopologicalSpace.mem_zeroSets_iff.mpr ⟨1, by ext; simp⟩
  · exact TopologicalSpace.mem_zeroSets_iff.mpr
      ⟨⟨fun x ↦ Metric.infDist x F, Metric.continuous_infDist_pt F⟩,
        Set.ext fun x ↦ (hF.mem_iff_infDist_zero hFne).symm⟩

namespace TopologicalSpace

/-- In a pseudometric space $X$, a subset belongs to $\mathcal{Z}(X)$ iff it is closed. -/
theorem mem_zeroSets_iff_isClosed {X : Type*} [PseudoMetricSpace X] {F : Set X} :
    F ∈ zeroSets X ↔ IsClosed F :=
  ⟨isClosed_of_mem_zeroSets, IsClosed.mem_zeroSets⟩

/-! ### Definitions of $C^*$-embedded and $z$-embedded subsets -/

section Definitions

variable {X : Type*} [TopologicalSpace X]

/-- A subset $s$ of a topological space $X$ is *$C^*$-embedded in $X$* if every bounded continuous
real-valued function $f \in C_b(s, \mathbb{R})$ extends to some bounded continuous function
$g \in C_b(X, \mathbb{R})$ satisfying `g.domRestrict s = f`. -/
def IsCStarEmbedded (s : Set X) : Prop :=
  ∀ f : s →ᵇ ℝ, ∃ g : X →ᵇ ℝ, g.domRestrict s = f

/-- Explicit definitional unfolding of `TopologicalSpace.IsCStarEmbedded`. -/
lemma isCStarEmbedded_def (s : Set X) :
    IsCStarEmbedded s = (∀ f : s →ᵇ ℝ, ∃ g : X →ᵇ ℝ, g.domRestrict s = f) := rfl

/-- Equivalence characterization of `TopologicalSpace.IsCStarEmbedded`. -/
@[grind =] theorem isCStarEmbedded_iff {s : Set X} :
    IsCStarEmbedded s ↔ ∀ f : s →ᵇ ℝ, ∃ g : X →ᵇ ℝ, g.domRestrict s = f := Iff.rfl

/-- A subset $s$ of a topological space $X$ is *$z$-embedded in $X$* if every zero set
$Z \in \mathcal{Z}(s)$ is the trace `(Subtype.val : s → X) ⁻¹' W` of some zero set
$W \in \mathcal{Z}(X)$. -/
def IsZEmbedded (s : Set X) : Prop :=
  ∀ Z ∈ zeroSets s, ∃ W ∈ zeroSets X, (Subtype.val : s → X) ⁻¹' W = Z

/-- Explicit definitional unfolding of `TopologicalSpace.IsZEmbedded`. -/
lemma isZEmbedded_def (s : Set X) :
    IsZEmbedded s = (∀ Z ∈ zeroSets s, ∃ W ∈ zeroSets X, (Subtype.val : s → X) ⁻¹' W = Z) := rfl

/-- Equivalence characterization of `TopologicalSpace.IsZEmbedded`. -/
@[grind =] theorem isZEmbedded_iff {s : Set X} :
    IsZEmbedded s ↔ ∀ Z ∈ zeroSets s, ∃ W ∈ zeroSets X, (Subtype.val : s → X) ⁻¹' W = Z := Iff.rfl

/-- Function-level characterization of `TopologicalSpace.IsZEmbedded`: $s \subseteq X$ is
$z$-embedded iff for every $f \in C(s, \mathbb{R})$ there exists $g \in C(X, \mathbb{R})$ with
$g^{-1}(\{0\}) \cap s = f^{-1}(\{0\})$. -/
theorem isZEmbedded_iff_forall_continuousMap {s : Set X} :
    IsZEmbedded s ↔
      ∀ f : C(s, ℝ), ∃ g : C(X, ℝ), (Subtype.val : s → X) ⁻¹' g.zeroSet = f.zeroSet := by
  rw [isZEmbedded_iff]
  refine ⟨fun h f ↦ ?_, fun h Z hZ ↦ ?_⟩
  · obtain ⟨W, hW, hpre⟩ := h f.zeroSet (mem_zeroSets_iff.mpr ⟨f, rfl⟩)
    obtain ⟨g, rfl⟩ := mem_zeroSets_iff.mp hW
    exact ⟨g, hpre⟩
  · obtain ⟨f, rfl⟩ := mem_zeroSets_iff.mp hZ
    obtain ⟨g, hg⟩ := h f
    exact ⟨g.zeroSet, mem_zeroSets_iff.mpr ⟨g, rfl⟩, hg⟩

/-- Surjectivity characterization of `TopologicalSpace.IsZEmbedded`: $s \subseteq X$ is
$z$-embedded iff the zero-set trace map $\mathcal{Z}(X) \to \mathcal{Z}(s)$, $W \mapsto W \cap s$,
is surjective. -/
theorem isZEmbedded_iff_surjective_preimage {s : Set X} :
    IsZEmbedded s ↔
      Surjective (fun W : zeroSets X ↦
        (⟨(Subtype.val : s →
            X) ⁻¹' W.val, preimage_subtype_mem_zeroSets W.property⟩ : zeroSets s)) := by
  rw [isZEmbedded_iff]
  refine ⟨fun h ⟨Z, hZ⟩ ↦ ?_, fun h Z hZ ↦ ?_⟩
  · obtain ⟨W, hW, hpre⟩ := h Z hZ; exact ⟨⟨W, hW⟩, Subtype.ext hpre⟩
  · obtain ⟨⟨W, hW⟩, hpre⟩ := h ⟨Z, hZ⟩; exact ⟨W, hW, congrArg Subtype.val hpre⟩

end Definitions

/-! ### Extension hierarchy, homeomorphism invariance, transitivity, and real witnesses -/

section HierarchyAndPermanence

variable {X : Type*} [TopologicalSpace X]

/-- The empty subset $\emptyset \subseteq X$ is $C^*$-embedded in $X$. -/
@[simp] theorem isCStarEmbedded_empty : IsCStarEmbedded (∅ : Set X) :=
  isCStarEmbedded_iff.mpr fun _ ↦ ⟨0, by ext x; exact False.elim x.property⟩

/-- The whole space `Set.univ` is $C^*$-embedded in $X$. -/
@[simp] theorem isCStarEmbedded_univ : IsCStarEmbedded (Set.univ : Set X) :=
  isCStarEmbedded_iff.mpr fun f ↦
    ⟨f.compContinuous ⟨fun x ↦ ⟨x, Set.mem_univ x⟩, continuous_id.subtype_mk _⟩, by ext; rfl⟩

/-- Every $C^*$-embedded subset $s \subseteq X$ is $z$-embedded in $X$: clamping any
$f \in C(s, \mathbb{R})$ to $\max(-1, \min(1, f))$ produces a bounded continuous map on $s$ with
the same zero set, whose extension to $X$ traces back to $Z(f)$. -/
theorem IsCStarEmbedded.isZEmbedded {s : Set X} (hs : IsCStarEmbedded s) : IsZEmbedded s := by
  rw [isZEmbedded_iff_forall_continuousMap]
  intro f
  let f₀ : s →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y ↦ max (-1 : ℝ) (min 1 (f y)))
    (continuous_const.max (continuous_const.min f.continuous)) 1
    (fun y ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left (-1) _, max_le (by norm_num) (min_le_left 1 (f y))⟩)
  obtain ⟨g, hg⟩ := isCStarEmbedded_iff.mp hs f₀
  refine ⟨g.toContinuousMap, Set.ext fun y ↦ ?_⟩
  have hgy : g y.val = max (-1 : ℝ) (min 1 (f y)) := DFunLike.congr_fun hg y
  simp only [mem_preimage, ContinuousMap.mem_zeroSet_iff]
  change g y.val = 0 ↔ f y = 0
  rw [hgy]
  rcases lt_trichotomy (f y) 0 with hlt | heq | hgt
  · exact ⟨fun h ↦ absurd h (max_lt (by norm_num) (min_lt_of_right_lt hlt)).ne,
      fun h ↦ absurd h hlt.ne⟩
  · rw [heq]; norm_num
  · exact ⟨fun h ↦ absurd h (lt_max_of_lt_right (lt_min zero_lt_one hgt)).ne',
      fun h ↦ absurd h hgt.ne'⟩

/-- The empty subset $\emptyset \subseteq X$ is $z$-embedded in $X$. -/
@[simp] theorem isZEmbedded_empty : IsZEmbedded (∅ : Set X) := isCStarEmbedded_empty.isZEmbedded

/-- The whole space `Set.univ` is $z$-embedded in $X$. -/
@[simp] theorem isZEmbedded_univ : IsZEmbedded (Set.univ : Set X) :=
  isCStarEmbedded_univ.isZEmbedded

/-- Pulling back a $C^*$-embedded subset along a homeomorphism preserves $C^*$-embeddedness. -/
theorem IsCStarEmbedded.preimage_homeomorph {Y : Type*} [TopologicalSpace Y] (e : X ≃ₜ Y)
    {s : Set Y} (hs : IsCStarEmbedded s) : IsCStarEmbedded (e ⁻¹' s) := by
  rw [isCStarEmbedded_iff]; intro f
  let φ : C(s, e ⁻¹' s) := ⟨fun y ↦ ⟨e.symm y.val, by simp⟩,
    (e.continuous_symm.comp continuous_subtypeVal).subtype_mk fun _ ↦ by simp⟩
  obtain ⟨g, hg⟩ := isCStarEmbedded_iff.mp hs (f.compContinuous φ)
  refine ⟨g.compContinuous e.toContinuousMap, ?_⟩
  ext x; simpa [φ] using DFunLike.congr_fun hg ⟨e x.val, x.property⟩

/-- Pushing forward a $C^*$-embedded subset along a homeomorphism preserves $C^*$-embeddedness. -/
theorem IsCStarEmbedded.image_homeomorph {Y : Type*} [TopologicalSpace Y] (e : X ≃ₜ Y)
    {s : Set X} (hs : IsCStarEmbedded s) : IsCStarEmbedded (e '' s) := by
  rw [e.image_eq_preimage_symm]; exact hs.preimage_homeomorph e.symm

/-- Pulling back a $z$-embedded subset along a homeomorphism preserves $z$-embeddedness. -/
theorem IsZEmbedded.preimage_homeomorph {Y : Type*} [TopologicalSpace Y] (e : X ≃ₜ Y)
    {s : Set Y} (hs : IsZEmbedded s) : IsZEmbedded (e ⁻¹' s) := by
  rw [isZEmbedded_iff_forall_continuousMap]; intro f
  let φ : C(s, e ⁻¹' s) := ⟨fun y ↦ ⟨e.symm y.val, by simp⟩,
    (e.continuous_symm.comp continuous_subtypeVal).subtype_mk fun _ ↦ by simp⟩
  obtain ⟨g, hg⟩ := isZEmbedded_iff_forall_continuousMap.mp hs (f.comp φ)
  refine ⟨g.comp e.toContinuousMap, Set.ext fun x ↦ ?_⟩
  simpa [φ, ContinuousMap.mem_zeroSet_iff] using Set.ext_iff.mp hg ⟨e x.val, x.property⟩

/-- Pushing forward a $z$-embedded subset along a homeomorphism preserves $z$-embeddedness. -/
theorem IsZEmbedded.image_homeomorph {Y : Type*} [TopologicalSpace Y] (e : X ≃ₜ Y)
    {s : Set X} (hs : IsZEmbedded s) : IsZEmbedded (e '' s) := by
  rw [e.image_eq_preimage_symm]; exact hs.preimage_homeomorph e.symm

/-- Transitivity of $C^*$-embeddings across nested subsets $t \subseteq s \subseteq X$: if $t$ is
$C^*$-embedded in $s$ and $s$ is $C^*$-embedded in $X$, then $t$ is $C^*$-embedded in $X$. -/
theorem IsCStarEmbedded.trans {t s : Set X} (hts : t ⊆ s)
    (ht : IsCStarEmbedded ((Subtype.val : s → X) ⁻¹' t)) (hs : IsCStarEmbedded s) :
    IsCStarEmbedded t := by
  rw [isCStarEmbedded_iff]; intro f
  let toSub : C((Subtype.val : s → X) ⁻¹' t, t) :=
    ⟨fun z ↦ ⟨z.val.val, z.property⟩,
        (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _⟩
  obtain ⟨g₁, hg₁⟩ := isCStarEmbedded_iff.mp ht (f.compContinuous toSub)
  obtain ⟨g, hg⟩ := isCStarEmbedded_iff.mp hs g₁
  refine ⟨g, ?_⟩
  ext z
  exact (DFunLike.congr_fun hg ⟨z.val, hts z.property⟩).trans
    (DFunLike.congr_fun hg₁ ⟨⟨z.val, hts z.property⟩, z.property⟩)

/-- Transitivity of $z$-embeddings across nested subsets $t \subseteq s \subseteq X$: if $t$ is
$z$-embedded in $s$ and $s$ is $z$-embedded in $X$, then $t$ is $z$-embedded in $X$. -/
theorem IsZEmbedded.trans {t s : Set X} (hts : t ⊆ s)
    (ht : IsZEmbedded ((Subtype.val : s → X) ⁻¹' t)) (hs : IsZEmbedded s) :
    IsZEmbedded t := by
  rw [isZEmbedded_iff_forall_continuousMap]; intro f
  let toSub : C((Subtype.val : s → X) ⁻¹' t, t) :=
    ⟨fun z ↦ ⟨z.val.val, z.property⟩,
        (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _⟩
  obtain ⟨g₁, hg₁⟩ := isZEmbedded_iff_forall_continuousMap.mp ht (f.comp toSub)
  obtain ⟨g, hg⟩ := isZEmbedded_iff_forall_continuousMap.mp hs g₁
  exact ⟨g, Set.ext fun z ↦ (Set.ext_iff.mp hg ⟨z.val, hts z.property⟩).trans
    (Set.ext_iff.mp hg₁ ⟨⟨z.val, hts z.property⟩, z.property⟩)⟩

end HierarchyAndPermanence

end TopologicalSpace

/-- Preimage under a homeomorphism preserves `TopologicalSpace.IsCStarEmbedded` exactly. -/
@[simp, grind =] theorem Homeomorph.isCStarEmbedded_preimage_iff {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) {s : Set Y} :
    TopologicalSpace.IsCStarEmbedded (e ⁻¹' s) ↔ TopologicalSpace.IsCStarEmbedded s :=
  ⟨fun h ↦ by simpa using h.image_homeomorph e, fun h ↦ h.preimage_homeomorph e⟩

/-- Image under a homeomorphism preserves `TopologicalSpace.IsCStarEmbedded` exactly. -/
@[simp, grind =] theorem Homeomorph.isCStarEmbedded_image_iff {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) {s : Set X} :
    TopologicalSpace.IsCStarEmbedded (e '' s) ↔ TopologicalSpace.IsCStarEmbedded s := by
  rw [e.image_eq_preimage_symm, e.symm.isCStarEmbedded_preimage_iff]

/-- Preimage under a homeomorphism preserves `TopologicalSpace.IsZEmbedded` exactly. -/
@[simp, grind =] theorem Homeomorph.isZEmbedded_preimage_iff {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) {s : Set Y} :
    TopologicalSpace.IsZEmbedded (e ⁻¹' s) ↔ TopologicalSpace.IsZEmbedded s :=
  ⟨fun h ↦ by simpa using h.image_homeomorph e, fun h ↦ h.preimage_homeomorph e⟩

/-- Image under a homeomorphism preserves `TopologicalSpace.IsZEmbedded` exactly. -/
@[simp, grind =] theorem Homeomorph.isZEmbedded_image_iff {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) {s : Set X} :
    TopologicalSpace.IsZEmbedded (e '' s) ↔ TopologicalSpace.IsZEmbedded s := by
  rw [e.image_eq_preimage_symm, e.symm.isZEmbedded_preimage_iff]

/-- Every clopen subset of any topological space $X$ is $C^*$-embedded in $X$ (extending by $0$ on
its open complement, without any separation assumption). -/
theorem IsClopen.isCStarEmbedded {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsClopen s) :
    TopologicalSpace.IsCStarEmbedded s := by
  rw [TopologicalSpace.isCStarEmbedded_iff]; intro f; classical
  let g₀ : X → ℝ := fun x ↦ if hx : x ∈ s then f ⟨x, hx⟩ else 0
  have hcont : Continuous g₀ := by
    rw [continuous_iff_continuousAt]; intro x
    by_cases hx : x ∈ s
    · rw [ContinuousAt, show g₀ x = f ⟨x, hx⟩ by simp [g₀, hx], ← hs.isOpen.nhdsWithin_eq hx,
        nhdsWithin_eq_map_subtypeVal hx, tendsto_map'_iff]
      exact (f.continuous.tendsto ⟨x, hx⟩).congr fun y ↦ by simp [g₀, y.property]
    · rw [ContinuousAt, show g₀ x = 0 by simp [g₀, hx]]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hs.isClosed.isOpen_compl.mem_nhds hx] with y hy
      have hys : y ∉ s := hy; simp [g₀, hys]
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup g₀ hcont ‖f‖ (fun x ↦ ?_),
    by ext x; simp [g₀, x.property]⟩
  dsimp [g₀]; split_ifs with hx
  · exact f.norm_coe_le_norm ⟨x, hx⟩
  · simp

/-- Every clopen subset of any topological space $X$ is $z$-embedded in $X$. -/
theorem IsClopen.isZEmbedded {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsClopen s) :
    TopologicalSpace.IsZEmbedded s := hs.isCStarEmbedded.isZEmbedded

/-- By the bounded Tietze extension theorem, every closed subset $s$ of a normal space $X$ is
$C^*$-embedded in $X$. -/
theorem IsClosed.isCStarEmbedded {X : Type*} [TopologicalSpace X] [NormalSpace X] {s : Set X}
    (hs : IsClosed s) : TopologicalSpace.IsCStarEmbedded s :=
  TopologicalSpace.isCStarEmbedded_iff.mpr fun f ↦
    let ⟨g, _, hg⟩ := BoundedContinuousFunction.exists_norm_eq_domRestrict_eq_of_closed f hs
    ⟨g, hg⟩

/-- Every closed subset $s$ of a normal space $X$ is $z$-embedded in $X$. -/
theorem IsClosed.isZEmbedded {X : Type*} [TopologicalSpace X] [NormalSpace X] {s : Set X}
    (hs : IsClosed s) : TopologicalSpace.IsZEmbedded s := hs.isCStarEmbedded.isZEmbedded

namespace TopologicalSpace

section MetricAndRealWitnesses

/-- Every subset $s$ of a pseudometric space $X$ is $z$-embedded in $X$: every zero set of $s$ is
closed in the subspace topology and hence equals $F \cap s$ for some closed set $F \subseteq X$,
which belongs to $\mathcal{Z}(X)$ by `IsClosed.mem_zeroSets`. -/
theorem isZEmbedded_of_pseudoMetricSpace {X : Type*} [PseudoMetricSpace X] (s : Set X) :
    IsZEmbedded s :=
  isZEmbedded_iff.mpr fun _ hZ ↦
    let ⟨F, hFc, hpre⟩ := isClosed_induced_iff.mp (isClosed_of_mem_zeroSets hZ)
    ⟨F, hFc.mem_zeroSets, hpre⟩

/-- The closed unit interval $[0, 1] \subseteq \mathbb{R}$ is $C^*$-embedded in $\mathbb{R}$. -/
theorem isCStarEmbedded_Icc_real : IsCStarEmbedded (Set.Icc (0 : ℝ) 1) :=
  isClosed_Icc.isCStarEmbedded

/-- The closed unit interval $[0, 1] \subseteq \mathbb{R}$ is $z$-embedded in $\mathbb{R}$. -/
theorem isZEmbedded_Icc_real : IsZEmbedded (Set.Icc (0 : ℝ) 1) := isClosed_Icc.isZEmbedded

/-- The open unit interval $(0, 1) \subseteq \mathbb{R}$ is $z$-embedded in $\mathbb{R}$. -/
theorem isZEmbedded_Ioo_real : IsZEmbedded (Set.Ioo (0 : ℝ) 1) :=
  isZEmbedded_of_pseudoMetricSpace (Set.Ioo (0 : ℝ) 1)

/-- The open unit interval $(0, 1) \subseteq \mathbb{R}$ is *not* $C^*$-embedded in $\mathbb{R}$,
witnessed by the bounded continuous function $x \mapsto \sin(1 / x)$ oscillating between $+1$ and
$-1$ as $x \to 0^+$. -/
theorem not_isCStarEmbedded_Ioo_real : ¬ IsCStarEmbedded (Set.Ioo (0 : ℝ) 1) := by
  intro hs
  let s : Set ℝ := Set.Ioo (0 : ℝ) 1
  let f : s →ᵇ ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup (fun y : s ↦ Real.sin (1 / y.val))
    (Real.continuous_sin.comp (continuous_const.div continuous_subtypeVal fun y ↦ y.property.1.ne'))
    1 (fun y ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
  obtain ⟨g, hg⟩ := isCStarEmbedded_iff.mp hs f
  let a : ℕ → ℝ := fun k ↦ Real.pi / 2 + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi)
  let b : ℕ → ℝ := fun k ↦ -(Real.pi / 2) + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi)
  have ha_gt : ∀ k : ℕ, 1 < a k := fun k ↦ by
    have hk : (0 : ℝ) ≤ (k : ℝ) * (2 * Real.pi) := mul_nonneg (Nat.cast_nonneg k) Real.two_pi_pos.le
    dsimp [a]; push_cast; linarith [Real.two_le_pi, Real.pi_div_two_pos]
  have hb_gt : ∀ k : ℕ, 1 < b k := fun k ↦ by
    have hk : (0 : ℝ) ≤ (k : ℝ) * (2 * Real.pi) := mul_nonneg (Nat.cast_nonneg k) Real.two_pi_pos.le
    dsimp [b]; push_cast; linarith [Real.two_le_pi, Real.pi_div_two_le_two]
  have ha_mem : ∀ k : ℕ, (a k)⁻¹ ∈ s := fun k ↦
    ⟨inv_pos.mpr (zero_lt_one.trans (ha_gt k)), inv_lt_one_of_one_lt₀ (ha_gt k)⟩
  have hb_mem : ∀ k : ℕ, (b k)⁻¹ ∈ s := fun k ↦
    ⟨inv_pos.mpr (zero_lt_one.trans (hb_gt k)), inv_lt_one_of_one_lt₀ (hb_gt k)⟩
  have hmul_atTop : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * (2 * Real.pi)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const Real.two_pi_pos
  have ha_zero : Tendsto (fun k : ℕ ↦ (a k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop hmul_atTop)
  have hb_zero : Tendsto (fun k : ℕ ↦ (b k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop hmul_atTop)
  have hga : ∀ k : ℕ, g (a k)⁻¹ = 1 := fun k ↦ by
    have hgk : g (a k)⁻¹ = Real.sin (1 / (a k)⁻¹) := DFunLike.congr_fun hg ⟨(a k)⁻¹, ha_mem k⟩
    rw [hgk, one_div, inv_inv]; dsimp [a]; rw [Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hgb : ∀ k : ℕ, g (b k)⁻¹ = -1 := fun k ↦ by
    have hgk : g (b k)⁻¹ = Real.sin (1 / (b k)⁻¹) := DFunLike.congr_fun hg ⟨(b k)⁻¹, hb_mem k⟩
    rw [hgk, one_div, inv_inv]; dsimp [b]
    rw [Real.sin_add_nat_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two]
  have hg0_one : g 0 = 1 := tendsto_nhds_unique
    ((g.continuous.tendsto 0).comp ha_zero) (tendsto_const_nhds.congr fun k ↦ (hga k).symm)
  have hg0_neg : g 0 = -1 := tendsto_nhds_unique
    ((g.continuous.tendsto 0).comp hb_zero) (tendsto_const_nhds.congr fun k ↦ (hgb k).symm)
  linarith

/-- There exists a nonempty subset of $\mathbb{R}$ that is $z$-embedded in $\mathbb{R}$ yet not
$C^*$-embedded in $\mathbb{R}$, witnessing strictness of `IsCStarEmbedded.isZEmbedded`. -/
theorem exists_isZEmbedded_not_isCStarEmbedded_real :
    ∃ s : Set ℝ, s.Nonempty ∧ IsZEmbedded s ∧ ¬ IsCStarEmbedded s :=
  ⟨Set.Ioo 0 1, ⟨1 / 2, by norm_num⟩, isZEmbedded_Ioo_real, not_isCStarEmbedded_Ioo_real⟩

end MetricAndRealWitnesses

/-! ### Jones and Mack continuum-discrete obstructions -/

section ContinuumDiscreteObstructions

/-- On any separable topological space $X$, the space $C(X, \mathbb{R})$ of continuous real-valued
functions has cardinality at most the continuum $\mathfrak{c} = 2^{\aleph_0}$. -/
theorem card_continuousMap_real_le_continuum (X : Type u) [TopologicalSpace X] [SeparableSpace X] :
    #C(X, ℝ) ≤ Cardinal.continuum := by
  obtain ⟨D, hD_cnt, hD_dense⟩ := exists_countable_dense X
  let res : C(X, ℝ) → (D → ULift.{u} ℝ) := fun f d ↦ ULift.up (f d.val)
  have hres : Injective res := fun f g hfg ↦
    ContinuousMap.injective_restrict hD_dense <|
      DFunLike.ext _ _ fun d ↦ congrArg ULift.down (congrFun hfg d)
  calc
    #C(X, ℝ) ≤ #(D → ULift.{u} ℝ) := Cardinal.mk_le_of_injective hres
    _ = #(ULift.{u} ℝ) ^ #D := by rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id]
    _ = 𝔠 ^ #D := by rw [Cardinal.mk_uLift, Cardinal.mk_real, Cardinal.lift_continuum]
    _ ≤ 𝔠 ^ ℵ₀ := Cardinal.power_le_power_left Cardinal.continuum_ne_zero hD_cnt.le_aleph0
    _ = 𝔠 := Cardinal.continuum_power_aleph0

/-- On any separable topological space $X$, the family $\mathcal{Z}(X)$ of zero sets has
cardinality at most $\mathfrak{c}$. -/
theorem card_zeroSets_le_continuum (X : Type u) [TopologicalSpace X] [SeparableSpace X] :
    #(zeroSets X) ≤ Cardinal.continuum := by
  rw [zeroSets_def]; exact Cardinal.mk_range_le.trans (card_continuousMap_real_le_continuum X)

/-- On any discrete topological space $Y$, every subset of $Y$ is a zero set:
$\mathcal{Z}(Y) = \mathcal{P}(Y)$. -/
theorem zeroSets_eq_univ_of_discreteTopology (Y : Type u) [TopologicalSpace Y]
    [DiscreteTopology Y] : zeroSets Y = Set.univ := by
  classical
  exact Set.eq_univ_of_forall fun S ↦ mem_zeroSets_iff.mpr
    ⟨⟨fun y ↦ if y ∈ S then 0 else 1, continuous_of_discreteTopology⟩, by ext y; simp⟩

/-- In a separable topological space $X$, no discrete subset $Y \subseteq X$ with
$|Y| \ge \mathfrak{c}$ is $z$-embedded in $X$. -/
theorem not_isZEmbedded_of_isDiscrete_continuum_le {X : Type u} [TopologicalSpace X]
    [SeparableSpace X] {Y : Set X} (hdisc : IsDiscrete Y) (hcard : Cardinal.continuum ≤ #Y) :
    ¬ IsZEmbedded Y := by
  intro hz
  have : DiscreteTopology Y := hdisc.to_subtype
  have hsurj : Surjective (fun W : zeroSets X ↦ (Subtype.val : Y → X) ⁻¹' W.val) := fun S ↦ by
    have hS : S ∈ zeroSets Y := by rw [zeroSets_eq_univ_of_discreteTopology Y]; trivial
    obtain ⟨W, hW, hpre⟩ := isZEmbedded_iff.mp hz S hS
    exact ⟨⟨W, hW⟩, hpre⟩
  exact lt_irrefl (𝔠 : Cardinal.{u}) <| calc
    (𝔠 : Cardinal.{u}) < 2 ^ 𝔠 := Cardinal.cantor 𝔠
    _ ≤ 2 ^ #Y := Cardinal.power_le_power_left two_ne_zero hcard
    _ = #(Set Y) := Cardinal.mk_set.symm
    _ ≤ #(zeroSets X) := Cardinal.mk_le_of_surjective hsurj
    _ ≤ 𝔠 := card_zeroSets_le_continuum X

/-- In a separable topological space $X$, no discrete subset $Y \subseteq X$ of cardinality
$|Y| = \mathfrak{c}$ is $z$-embedded in $X$. -/
theorem not_isZEmbedded_of_isDiscrete_card_eq_continuum {X : Type u} [TopologicalSpace X]
    [SeparableSpace X] {Y : Set X} (hdisc : IsDiscrete Y) (hcard : #Y = Cardinal.continuum) :
    ¬ IsZEmbedded Y :=
  not_isZEmbedded_of_isDiscrete_continuum_le hdisc hcard.ge

/-- **Jones's continuum-discrete obstruction**: a separable topological space $X$ containing a
closed discrete subset $Y \subseteq X$ with $|Y| \ge \mathfrak{c}$ is not normal. -/
theorem not_normalSpace_of_separable_isClosed_isDiscrete_continuum_le {X : Type u}
    [TopologicalSpace X] [SeparableSpace X] {Y : Set X} (hcl : IsClosed Y) (hdisc : IsDiscrete Y)
    (hcard : Cardinal.continuum ≤ #Y) : ¬ NormalSpace X :=
  fun hnorm ↦ not_isZEmbedded_of_isDiscrete_continuum_le hdisc hcard
    (@IsClosed.isZEmbedded X _ hnorm Y hcl)

/-- Specialization of Jones's obstruction when $|Y| = \mathfrak{c}$: a separable topological space
containing a closed discrete subset of cardinality $\mathfrak{c}$ is not normal. -/
theorem not_normalSpace_of_separable_isClosed_isDiscrete_card_eq_continuum {X : Type u}
    [TopologicalSpace X] [SeparableSpace X] {Y : Set X} (hcl : IsClosed Y) (hdisc : IsDiscrete Y)
    (hcard : #Y = Cardinal.continuum) : ¬ NormalSpace X :=
  not_normalSpace_of_separable_isClosed_isDiscrete_continuum_le hcl hdisc hcard.ge

/-- **Mack's separation-free continuum-discrete obstruction**: a separable topological space $X$
(without any separation axiom) containing a closed discrete subset $Y \subseteq X$ with
$|Y| \ge \mathfrak{c}$ is not countably paracompact. -/
theorem not_countablyParacompactSpace_of_separable_isClosed_isDiscrete_continuum_le {X : Type u}
    [TopologicalSpace X] [SeparableSpace X] {Y : Set X} (hcl : IsClosed Y) (hdisc : IsDiscrete Y)
    (hcard : Cardinal.continuum ≤ #Y) : ¬ CountablyParacompactSpace X := by
  intro hcp
  obtain ⟨D, hD_cnt, hD_dense⟩ := exists_countable_dense X
  let 𝒜 : Set (ℕ → Set D) :=
    {A : ℕ → Set D | (⋂ n : ℕ, closure ((Subtype.val : D → X) '' A n)) = ∅}
  have h𝒜_ne : Nonempty 𝒜 := ⟨⟨fun _ ↦ ∅, by ext; simp⟩⟩
  have hcard_𝒜 : #𝒜 ≤ #Y := calc
    #𝒜 ≤ #(ℕ → Set D) := Cardinal.mk_subtype_le _
    _ = #(ULift.{u} ℕ → Set D) :=
      Cardinal.mk_congr (Equiv.arrowCongr Equiv.ulift.symm (Equiv.refl (Set D)))
    _ = #(Set D) ^ #(ULift.{u} ℕ) := by rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id]
    _ = (2 ^ #D) ^ ℵ₀ := by
      rw [Cardinal.mk_set, Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
    _ ≤ (2 ^ ℵ₀) ^ ℵ₀ :=
      Cardinal.power_le_power_right (Cardinal.power_le_power_left two_ne_zero hD_cnt.le_aleph0)
    _ = 𝔠 := by rw [Cardinal.two_power_aleph0, Cardinal.continuum_power_aleph0]
    _ ≤ #Y := hcard
  obtain ⟨e⟩ := (Cardinal.le_def 𝒜 Y).mp hcard_𝒜
  classical
  let ψ : Y → 𝒜 := Function.invFun e
  have hψ : ∀ a : 𝒜, ψ (e a) = a := Function.leftInverse_invFun e.injective
  have hex : ∀ y : Y, ∃ n : ℕ, (y : X) ∉ closure ((Subtype.val : D → X) '' (ψ y).val n) :=
      fun y ↦ by
    by_contra! hall
    have hmem : (y : X) ∈ ⋂ n : ℕ, closure ((Subtype.val : D → X) '' (ψ y).val n) :=
      Set.mem_iInter.mpr hall
    rw [(ψ y).property] at hmem; exact hmem
  choose f hf using hex
  let F : ℕ → Set X := fun n ↦ (Subtype.val : Y → X) '' {y : Y | n ≤ f y}
  have hF_closed : ∀ n : ℕ, IsClosed (F n) := fun n ↦
    isClosed_of_subset_discrete_closed (Subtype.coe_image_subset Y _) hdisc hcl
  have hF_anti : Antitone F := fun _ _ hmn ↦ Set.image_mono fun _ hy ↦ hmn.trans hy
  have hF_empty : (⋂ n : ℕ, F n) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ hx ↦ by
    obtain ⟨y, -, rfl⟩ := Set.mem_iInter.mp hx 0
    obtain ⟨y', hy', hy'eq⟩ := Set.mem_iInter.mp hx (f y + 1)
    cases Subtype.ext hy'eq
    exact Nat.not_succ_le_self (f y) hy'
  obtain ⟨G, hGo, hFG, hG_empty⟩ :=
    (@countablyParacompactSpace_iff_antitone_closed X _).mp hcp F hF_closed hF_anti hF_empty
  let B : ℕ → Set D := fun n ↦ (Subtype.val : D → X) ⁻¹' G n
  have hB_cl : ∀ n : ℕ, closure ((Subtype.val : D → X) '' B n) = closure (G n) := fun n ↦
    Subset.antisymm (closure_mono (Set.image_preimage_subset _ _))
      (isClosed_closure.closure_subset_iff.mpr
        (hD_dense.denseRange_subtypeVal.subset_closure_image_preimage_of_isOpen (hGo n)))
  have hB_mem : B ∈ 𝒜 := by
    change (⋂ n : ℕ, closure ((Subtype.val : D → X) '' B n)) = ∅
    simp_rw [hB_cl]; exact hG_empty
  let y₀ : Y := e ⟨B, hB_mem⟩
  have hy₀_ψ : (ψ y₀).val = B := congrArg Subtype.val (hψ ⟨B, hB_mem⟩)
  have hy₀_F : (y₀ : X) ∈ F (f y₀) := Set.mem_image_of_mem Subtype.val (le_refl (f y₀))
  have hy₀_mem : (y₀ : X) ∈ closure ((Subtype.val : D → X) '' (ψ y₀).val (f y₀)) := by
    rw [hy₀_ψ, hB_cl (f y₀)]; exact subset_closure (hFG (f y₀) hy₀_F)
  exact hf y₀ hy₀_mem

/-- Specialization of Mack's obstruction when $|Y| = \mathfrak{c}$: a separable topological space
containing a closed discrete subset of cardinality $\mathfrak{c}$ is not countably paracompact. -/
theorem not_countablyParacompactSpace_of_separable_isClosed_isDiscrete_card_eq_continuum
    {X : Type u} [TopologicalSpace X] [SeparableSpace X] {Y : Set X} (hcl : IsClosed Y)
    (hdisc : IsDiscrete Y) (hcard : #Y = Cardinal.continuum) : ¬ CountablyParacompactSpace X :=
  not_countablyParacompactSpace_of_separable_isClosed_isDiscrete_continuum_le hcl hdisc hcard.ge

/-- Concrete intended-domain witness: equipping `Option ℝ` with the particular-point topology at
`none` produces a separable $T_0$ space containing a closed discrete subset $Y$ of cardinality
$\mathfrak{c}$, witnessing `¬ IsZEmbedded Y`, `¬ NormalSpace X`, and
`¬ CountablyParacompactSpace X` simultaneously. -/
theorem exists_separable_t0_isClosed_isDiscrete_card_eq_continuum :
    ∃ (X : Type) (τ : TopologicalSpace X),
      @SeparableSpace X τ ∧ @T0Space X τ ∧
      ∃ Y : Set X, @IsClosed X τ Y ∧ @IsDiscrete X τ Y ∧ #Y = Cardinal.continuum ∧
        ¬ @IsZEmbedded X τ Y ∧ ¬ @NormalSpace X τ ∧ ¬ @CountablyParacompactSpace X τ := by
  let τ : TopologicalSpace (Option ℝ) :=
    { IsOpen := fun U ↦ U = ∅ ∨ (none : Option ℝ) ∈ U
      isOpen_univ := Or.inr trivial
      isOpen_inter := fun U V hU hV ↦ by
        rcases hU with rfl | hU; · exact Or.inl (Set.empty_inter V)
        rcases hV with rfl | hV; · exact Or.inl (Set.inter_empty U)
        exact Or.inr ⟨hU, hV⟩
      isOpen_sUnion := fun S hS ↦ by
        by_cases hne : ∃ U ∈ S, U.Nonempty
        · obtain ⟨U, hUS, hx⟩ := hne; exact Or.inr ⟨U, hUS, (hS U hUS).resolve_left hx.ne_empty⟩
        · push Not at hne; exact Or.inl (Set.sUnion_eq_empty.mpr hne) }
  let _ : TopologicalSpace (Option ℝ) := τ
  have hsep : SeparableSpace (Option ℝ) :=
    ⟨⟨{none}, Set.countable_singleton none, dense_iff_inter_open.mpr fun U hU hUne ↦
      ⟨none, hU.resolve_left hUne.ne_empty, rfl⟩⟩⟩
  have ht0 : T0Space (Option ℝ) := by
    rw [t0Space_iff_inseparable]; intro a b hab
    have hopen := inseparable_iff_forall_isOpen.mp hab
    cases a with
    | none => exact ((hopen {none} (Or.inr rfl)).mp rfl).symm
    | some r =>
      cases b with
      | none => exact (hopen {none} (Or.inr rfl)).mpr rfl
      | some s =>
        rcases (hopen {none, some r} (Or.inr (Or.inl rfl))).mp (Or.inr rfl) with hno | hsr
        · cases hno
        · exact hsr.symm
  let Y : Set (Option ℝ) := Set.range Option.some
  have hY_cl : IsClosed Y := isOpen_compl_iff.mp <| Or.inr fun ⟨r, hr⟩ ↦ Option.some_ne_none r hr
  have hY_disc : IsDiscrete Y := by
    rw [isDiscrete_iff_forall_mem_exists_isOpen]; rintro _ ⟨r, rfl⟩
    exact ⟨{none, some r}, Or.inr (Or.inl rfl), by ext x; cases x <;> simp [Y]⟩
  have hY_card : #Y = Cardinal.continuum :=
    Cardinal.mk_real ▸
      Cardinal.mk_congr (Equiv.ofInjective Option.some (Option.some_injective ℝ)).symm
  exact ⟨Option ℝ, τ, hsep, ht0, Y, hY_cl, hY_disc, hY_card,
    not_isZEmbedded_of_isDiscrete_card_eq_continuum hY_disc hY_card,
    not_normalSpace_of_separable_isClosed_isDiscrete_card_eq_continuum hY_cl hY_disc hY_card,
    not_countablyParacompactSpace_of_separable_isClosed_isDiscrete_card_eq_continuum
      hY_cl hY_disc hY_card⟩

end ContinuumDiscreteObstructions

end TopologicalSpace
