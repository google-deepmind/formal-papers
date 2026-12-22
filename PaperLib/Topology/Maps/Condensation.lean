module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.SetTheory.Cardinal.Defs
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Separation.CompletelyRegular

import PaperLib.Topology.Constructions.SubspaceCollapse
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Topological Condensations, Somewhere Homeomorphic Spaces, and Parhomenko's Theorem

This module develops the theory of topological condensations (continuous bijections), the
preordering `CondensesOnto` of spaces by condensation, somewhere homeomorphic and nowhere
separable spaces, Baire category obstructions for condensations of countable topological sums,
Parhomenko's (1941) compact Hausdorff condensation theorem for locally compact Hausdorff spaces,
and an explicit figure-eight condensation witness on $\mathbb{R}$:

1. **Condensations and `CondensesOnto`**: definitions `IsCondensation` and `CondensesOnto`, basic
   structural properties and homeomorphism transfer, compact-to-Hausdorff rigidity
   (`IsCondensation.isHomeomorph_of_compact_t2`, `IsCondensation.toHomeomorphOfCompactT2`), the
   coarser-topology characterization (`condensesOnto_iff_exists_coarser_homeomorph`), discrete
   and compact-Hausdorff specializations (`condensesOnto_iff_nonempty_equiv_of_discreteTopology`,
   `condensesOnto_iff_nonempty_homeomorph_of_compact_t2`), and topological-sum gluing over
   pairwise-disjoint embedded families (`isCondensation_sigma_range`, `condensesOnto_sigma_range`).
2. **Somewhere homeomorphic and nowhere separable spaces, and Baire sum condensations**:
   `AreSomewhereHomeomorphic`, `IsNowhereSeparable`, open-subspace separability
   (`IsOpen.separableSpace`), separability obstruction
   (`not_areSomewhereHomeomorphic_of_isNowhereSeparable_of_separableSpace`), and Baire category
   theorems showing that any condensation of a countable topological sum of $\sigma$-compact spaces
   onto a nonempty Hausdorff Baire space makes at least one summand somewhere homeomorphic to the
   target (`exists_areSomewhereHomeomorphic_of_sigmaCompact_condensesOnto_baire`), and infinitely
   many summands when every summand is compact and nonempty
   (`infinite_areSomewhereHomeomorphic_of_compact_condensesOnto_baire`).
3. **Parhomenko's theorem (1941) and the figure-eight condensation of $\mathbb{R}$**: every nonempty
   locally compact Hausdorff space condenses onto a cardinality-preserving compact Hausdorff (hence
   Tychonoff $T_{3.5}$) space (`exists_compact_t2_condensesOnto_of_locallyCompact`) via the
   two-point collapse of `{∞, (x₀ : OnePoint X)}` in `OnePoint X`, and the explicit map
   `realFigureEightMap : ℝ → ℂ` condenses $\mathbb{R}$ onto the compact figure-eight
   `Metric.sphere (-1 : ℂ) 1 ∪ Metric.sphere (1 : ℂ) 1` without being a homeomorphism.

## Main declarations

* `TopologicalSpace.IsCondensation`, `TopologicalSpace.isCondensation_def`,
  `TopologicalSpace.isCondensation_iff`, `TopologicalSpace.IsCondensation.continuous`,
  `TopologicalSpace.IsCondensation.bijective`, `TopologicalSpace.IsCondensation.injective`,
  `TopologicalSpace.IsCondensation.surjective`, `TopologicalSpace.isCondensation_id`,
  `TopologicalSpace.IsCondensation.comp`, `Homeomorph.isCondensation`,
  `TopologicalSpace.IsCondensation.isHomeomorph_of_compact_t2`,
  `TopologicalSpace.IsCondensation.toHomeomorphOfCompactT2`,
  `TopologicalSpace.IsCondensation.toHomeomorphOfCompactT2_def`,
  `TopologicalSpace.IsCondensation.toHomeomorphOfCompactT2_apply`,
  `TopologicalSpace.IsCondensation.apply_toHomeomorphOfCompactT2_symm`,
  `TopologicalSpace.IsCondensation.toHomeomorphOfCompactT2_symm_apply`: topological condensations
  and compact-Hausdorff homeomorphism rigidity.
* `TopologicalSpace.CondensesOnto`, `TopologicalSpace.condensesOnto_def`,
  `TopologicalSpace.condensesOnto_iff`, `TopologicalSpace.CondensesOnto.refl`,
  `TopologicalSpace.CondensesOnto.trans`, `Homeomorph.condensesOnto`,
  `TopologicalSpace.CondensesOnto.congr`,
  `TopologicalSpace.condensesOnto_iff_exists_coarser_homeomorph`,
  `TopologicalSpace.condensesOnto_iff_nonempty_equiv_of_discreteTopology`,
  `TopologicalSpace.condensesOnto_iff_nonempty_homeomorph_of_compact_t2`,
  `TopologicalSpace.isCondensation_sigma_range`, `TopologicalSpace.condensesOnto_sigma_range`:
  condensation preorder, coarser-topology equivalence, discrete/compact characterizations, and
  sigma-range gluing.
* `TopologicalSpace.AreSomewhereHomeomorphic`, `TopologicalSpace.areSomewhereHomeomorphic_def`,
  `TopologicalSpace.areSomewhereHomeomorphic_iff`, `TopologicalSpace.AreSomewhereHomeomorphic.symm`,
  `TopologicalSpace.areSomewhereHomeomorphic_comm`,
  `TopologicalSpace.AreSomewhereHomeomorphic.of_homeomorph`,
  `Homeomorph.areSomewhereHomeomorphic_congr`, `TopologicalSpace.IsNowhereSeparable`,
  `TopologicalSpace.isNowhereSeparable_def`, `TopologicalSpace.isNowhereSeparable_iff`,
  `Homeomorph.isNowhereSeparable_iff`, `IsOpen.separableSpace`,
  `TopologicalSpace.not_areSomewhereHomeomorphic_of_isNowhereSeparable_of_separableSpace`:
  somewhere homeomorphic spaces, nowhere separable spaces, and separability obstructions.
* `TopologicalSpace.exists_areSomewhereHomeomorphic_of_sigmaCompact_condensesOnto_baire`,
  `TopologicalSpace.infinite_areSomewhereHomeomorphic_of_compact_condensesOnto_baire`: Baire
  category theorems for condensations of countable topological sums.
* `TopologicalSpace.exists_compact_t2_condensesOnto_of_locallyCompact`: Parhomenko's (1941)
  compact Hausdorff condensation theorem for locally compact Hausdorff spaces.
* `TopologicalSpace.realFigureEightMap`, `TopologicalSpace.realFigureEightMap_def`,
  `TopologicalSpace.realFigureEightMap_of_nonneg`, `TopologicalSpace.realFigureEightMap_of_neg`,
  `TopologicalSpace.realFigureEightMap_zero`, `TopologicalSpace.continuous_realFigureEightMap`,
  `TopologicalSpace.injective_realFigureEightMap`, `TopologicalSpace.range_realFigureEightMap`,
  `TopologicalSpace.isCompact_range_realFigureEightMap`,
  `TopologicalSpace.condensesOnto_real_range_realFigureEightMap`,
  `TopologicalSpace.condensesOnto_real_figureEight`,
  `TopologicalSpace.not_nonempty_homeomorph_real_figureEight`,
  `TopologicalSpace.not_isNowhereSeparable_real`: explicit figure-eight condensation of
  $\mathbb{R}$ and separation witnesses.

## References

* István Juhász, Jan van Mill, Lajos Soukup, *Condensations with extra properties*,
  arXiv:2511.13850 (2025) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace TopologicalSpace

open Filter Function Set Topology
open PaperLib (SubspaceCollapse)
open scoped Cardinal OnePoint

universe u

/-! ### Part 1: Topological condensations (`IsCondensation` and `CondensesOnto`) -/

section IsCondensationBasic

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A map `f : X → Y` between topological spaces is a *condensation* if it is continuous and
bijective. -/
def IsCondensation (f : X → Y) : Prop :=
  Continuous f ∧ Function.Bijective f

/-- Definitional expansion of `TopologicalSpace.IsCondensation`. -/
lemma isCondensation_def (f : X → Y) :
    IsCondensation f = (Continuous f ∧ Function.Bijective f) :=
  rfl

/-- Unfolding characterization of `TopologicalSpace.IsCondensation`. -/
@[simp, grind =]
theorem isCondensation_iff (f : X → Y) :
    IsCondensation f ↔ Continuous f ∧ Function.Bijective f :=
  Iff.rfl

namespace IsCondensation

variable {f : X → Y}

/-- A condensation is continuous. -/
theorem continuous (hf : IsCondensation f) : Continuous f :=
  hf.1

/-- A condensation is bijective. -/
theorem bijective (hf : IsCondensation f) : Function.Bijective f :=
  hf.2

/-- A condensation is injective. -/
theorem injective (hf : IsCondensation f) : Function.Injective f :=
  hf.2.injective

/-- A condensation is surjective. -/
theorem surjective (hf : IsCondensation f) : Function.Surjective f :=
  hf.2.surjective

/-- The composition of two condensations is a condensation. -/
theorem comp {g : Y → Z} (hg : IsCondensation g) (hf : IsCondensation f) :
    IsCondensation (g ∘ f) :=
  ⟨hg.continuous.comp hf.continuous, hg.bijective.comp hf.bijective⟩

/-- Every condensation from a compact space onto a Hausdorff space is a homeomorphism. -/
theorem isHomeomorph_of_compact_t2 [CompactSpace X] [T2Space Y] (hf : IsCondensation f) :
    IsHomeomorph f :=
  isHomeomorph_iff_continuous_bijective.mpr hf

/-- Bundled homeomorphism `X ≃ₜ Y` associated to a condensation from a compact space onto a
Hausdorff space. -/
noncomputable def toHomeomorphOfCompactT2 [CompactSpace X] [T2Space Y]
    (hf : IsCondensation f) : X ≃ₜ Y :=
  hf.isHomeomorph_of_compact_t2.homeomorph f

/-- Definitional expansion of `TopologicalSpace.IsCondensation.toHomeomorphOfCompactT2`. -/
lemma toHomeomorphOfCompactT2_def [CompactSpace X] [T2Space Y] (hf : IsCondensation f) :
    hf.toHomeomorphOfCompactT2 = hf.isHomeomorph_of_compact_t2.homeomorph f :=
  rfl

/-- Evaluating `IsCondensation.toHomeomorphOfCompactT2` recovers `f`. -/
@[simp, grind =]
lemma toHomeomorphOfCompactT2_apply [CompactSpace X] [T2Space Y] (hf : IsCondensation f)
    (x : X) : hf.toHomeomorphOfCompactT2 x = f x :=
  rfl

/-- Right-inverse evaluation for `IsCondensation.toHomeomorphOfCompactT2`. -/
lemma apply_toHomeomorphOfCompactT2_symm [CompactSpace X] [T2Space Y] (hf : IsCondensation f)
    (y : Y) : f (hf.toHomeomorphOfCompactT2.symm y) = y :=
  hf.toHomeomorphOfCompactT2.apply_symm_apply y

/-- Left-inverse evaluation for `IsCondensation.toHomeomorphOfCompactT2`. -/
lemma toHomeomorphOfCompactT2_symm_apply [CompactSpace X] [T2Space Y] (hf : IsCondensation f)
    (x : X) : hf.toHomeomorphOfCompactT2.symm (f x) = x :=
  hf.toHomeomorphOfCompactT2.symm_apply_apply x

end IsCondensation

/-- The identity map on any topological space is a condensation. -/
theorem isCondensation_id : IsCondensation (id : X → X) :=
  ⟨continuous_id, Function.bijective_id⟩

/-- Every homeomorphism is a condensation. -/
theorem _root_.Homeomorph.isCondensation (h : X ≃ₜ Y) : IsCondensation h :=
  ⟨h.continuous, h.bijective⟩

end IsCondensationBasic

section CondensesOntoDefs

/-- A topological space `X` *condenses onto* `Y` if there exists a condensation `f : X → Y`. -/
def CondensesOnto (X : Type*) [TopologicalSpace X] (Y : Type*) [TopologicalSpace Y] : Prop :=
  ∃ f : X → Y, IsCondensation f

/-- Definitional expansion of `TopologicalSpace.CondensesOnto`. -/
lemma condensesOnto_def (X : Type*) [TopologicalSpace X] (Y : Type*) [TopologicalSpace Y] :
    CondensesOnto X Y = (∃ f : X → Y, IsCondensation f) :=
  rfl

/-- Unfolding characterization of `TopologicalSpace.CondensesOnto`. -/
@[simp, grind =]
theorem condensesOnto_iff (X : Type*) [TopologicalSpace X] (Y : Type*) [TopologicalSpace Y] :
    CondensesOnto X Y ↔ ∃ f : X → Y, IsCondensation f :=
  Iff.rfl

/-- Every topological space condenses onto itself. -/
protected theorem CondensesOnto.refl (X : Type*) [TopologicalSpace X] : CondensesOnto X X :=
  ⟨id, isCondensation_id⟩

end CondensesOntoDefs

section CondensesOntoBasic

variable {X X' Y Y' Z : Type*} [TopologicalSpace X] [TopologicalSpace X']
  [TopologicalSpace Y] [TopologicalSpace Y'] [TopologicalSpace Z]

/-- Condensation is transitive. -/
protected theorem CondensesOnto.trans (hXY : CondensesOnto X Y) (hYZ : CondensesOnto Y Z) :
    CondensesOnto X Z :=
  let ⟨f, hf⟩ := hXY
  let ⟨g, hg⟩ := hYZ
  ⟨g ∘ f, hg.comp hf⟩

/-- Homeomorphic spaces condense onto one another. -/
theorem _root_.Homeomorph.condensesOnto (h : X ≃ₜ Y) : CondensesOnto X Y :=
  ⟨h, h.isCondensation⟩

/-- The relation `CondensesOnto` is invariant under homeomorphisms in both arguments. -/
theorem CondensesOnto.congr (eX : X ≃ₜ X') (eY : Y ≃ₜ Y') :
    CondensesOnto X Y ↔ CondensesOnto X' Y' :=
  ⟨fun h ↦ (eX.symm.condensesOnto.trans h).trans eY.condensesOnto,
    fun h ↦ (eX.condensesOnto.trans h).trans eY.symm.condensesOnto⟩

/-- A discrete space condenses onto `Y` if and only if there is a bijection `X ≃ Y`. -/
theorem condensesOnto_iff_nonempty_equiv_of_discreteTopology [DiscreteTopology X] :
    CondensesOnto X Y ↔ Nonempty (X ≃ Y) :=
  ⟨fun ⟨f, _, hbij⟩ ↦ ⟨Equiv.ofBijective f hbij⟩,
    fun ⟨e⟩ ↦ ⟨e, continuous_of_discreteTopology, e.bijective⟩⟩

/-- A compact space condenses onto a Hausdorff space `Y` if and only if they are homeomorphic. -/
theorem condensesOnto_iff_nonempty_homeomorph_of_compact_t2 [CompactSpace X] [T2Space Y] :
    CondensesOnto X Y ↔ Nonempty (X ≃ₜ Y) :=
  ⟨fun ⟨_, hf⟩ ↦ ⟨hf.toHomeomorphOfCompactT2⟩, fun ⟨e⟩ ↦ e.condensesOnto⟩

end CondensesOntoBasic

section CoarserTopology

/-- A topological space `(X, tX)` condenses onto `(Y, tY)` if and only if `X` admits a coarser
topology `t'` (`tX ≤ t'`) such that `(X, t')` is homeomorphic to `(Y, tY)`. -/
theorem condensesOnto_iff_exists_coarser_homeomorph {X : Type*} [tX : TopologicalSpace X]
    {Y : Type*} [tY : TopologicalSpace Y] :
    CondensesOnto X Y ↔
      ∃ t' : TopologicalSpace X, tX ≤ t' ∧ Nonempty (@Homeomorph X Y t' tY) := by
  constructor
  · rintro ⟨f, hfcont, hfbij⟩
    let t' : TopologicalSpace X := TopologicalSpace.induced f tY
    refine ⟨t', (continuous_iff_le_induced (t₁ := tX) (t₂ := tY)).mp hfcont, ⟨?_⟩⟩
    exact
      { toEquiv := Equiv.ofBijective f hfbij
        continuous_toFun := continuous_induced_dom (t := tY)
        continuous_invFun := (continuous_induced_rng (t₁ := tY) (t₂ := tY) (f := f)).mpr <| by
          have hcomp : f ∘ (Equiv.ofBijective f hfbij).invFun = id :=
            funext (Equiv.ofBijective_apply_symm_apply f hfbij)
          rw [hcomp]
          exact @continuous_id Y tY }
  · rintro ⟨t', hle, ⟨e⟩⟩
    exact ⟨e.toFun, continuous_def.mpr fun U hU ↦ hle _ (e.continuous_toFun.isOpen_preimage U hU),
      e.bijective⟩

end CoarserTopology

section SigmaRange

/-- If a family of spaces `X i` embeds into pairwise-disjoint subsets of `Z` via `f i`, the induced
map from `Σ i, X i` onto `⋃ i, Set.range (f i)` is a condensation. -/
theorem isCondensation_sigma_range {I Z : Type*} {X : I → Type*}
    [∀ i, TopologicalSpace (X i)] [TopologicalSpace Z] {f : ∀ i, X i → Z}
    (hemb : ∀ i, Topology.IsEmbedding (f i))
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.range (f i)) (Set.range (f j))) :
    IsCondensation (fun p : Σ i, X i ↦
      (⟨f p.1 p.2, Set.mem_iUnion.mpr ⟨p.1, Set.mem_range_self p.2⟩⟩ :
        ↥(⋃ i, Set.range (f i)))) := by
  refine ⟨Continuous.subtype_mk (continuous_sigma fun i ↦ (hemb i).continuous) _, ?_, ?_⟩
  · rintro ⟨i, x⟩ ⟨j, y⟩ hxy
    have hval : f i x = f j y := congrArg Subtype.val hxy
    by_cases hij : i = j
    · subst hij
      exact congrArg (Sigma.mk i) ((hemb i).injective hval)
    · exact False.elim ((Set.disjoint_left.mp (hdisj hij)) (Set.mem_range_self x)
        ⟨y, hval.symm⟩)
  · rintro ⟨z, hz⟩
    obtain ⟨i, x, rfl⟩ := Set.mem_iUnion.mp hz
    exact ⟨⟨i, x⟩, rfl⟩

/-- If a family of spaces `X i` embeds into pairwise-disjoint subsets of `Z` via `f i`, then
`Σ i, X i` condenses onto `⋃ i, Set.range (f i)`. -/
theorem condensesOnto_sigma_range {I Z : Type*} {X : I → Type*}
    [∀ i, TopologicalSpace (X i)] [TopologicalSpace Z] {f : ∀ i, X i → Z}
    (hemb : ∀ i, Topology.IsEmbedding (f i))
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.range (f i)) (Set.range (f j))) :
    CondensesOnto (Σ i, X i) ↥(⋃ i, Set.range (f i)) :=
  ⟨_, isCondensation_sigma_range hemb hdisj⟩

end SigmaRange

/-! ### Part 2: Somewhere homeomorphic spaces, nowhere separable spaces, and Baire sums -/

section SomewhereHomeomorphicAndNowhereSeparableDefs

/-- Two topological spaces `X` and `Y` are *somewhere homeomorphic* if they contain nonempty open
subsets `U ⊆ X` and `V ⊆ Y` that are homeomorphic as subspaces. -/
def AreSomewhereHomeomorphic (X : Type*) [TopologicalSpace X]
    (Y : Type*) [TopologicalSpace Y] : Prop :=
  ∃ (U : Set X) (V : Set Y),
    IsOpen U ∧ IsOpen V ∧ U.Nonempty ∧ V.Nonempty ∧ Nonempty (U ≃ₜ V)

/-- Definitional expansion of `TopologicalSpace.AreSomewhereHomeomorphic`. -/
lemma areSomewhereHomeomorphic_def (X : Type*) [TopologicalSpace X]
    (Y : Type*) [TopologicalSpace Y] :
    AreSomewhereHomeomorphic X Y =
      (∃ (U : Set X) (V : Set Y),
        IsOpen U ∧ IsOpen V ∧ U.Nonempty ∧ V.Nonempty ∧ Nonempty (U ≃ₜ V)) :=
  rfl

/-- Unfolding characterization of `TopologicalSpace.AreSomewhereHomeomorphic`. -/
@[simp, grind =]
theorem areSomewhereHomeomorphic_iff (X : Type*) [TopologicalSpace X]
    (Y : Type*) [TopologicalSpace Y] :
    AreSomewhereHomeomorphic X Y ↔
      ∃ (U : Set X) (V : Set Y),
        IsOpen U ∧ IsOpen V ∧ U.Nonempty ∧ V.Nonempty ∧ Nonempty (U ≃ₜ V) :=
  Iff.rfl

/-- A topological space `X` is *nowhere separable* if no nonempty open subset of `X` is
separable in the subspace topology. -/
def IsNowhereSeparable (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty → ¬ SeparableSpace U

/-- Definitional expansion of `TopologicalSpace.IsNowhereSeparable`. -/
lemma isNowhereSeparable_def (X : Type*) [TopologicalSpace X] :
    IsNowhereSeparable X = (∀ U : Set X, IsOpen U → U.Nonempty → ¬ SeparableSpace U) :=
  rfl

/-- Unfolding characterization of `TopologicalSpace.IsNowhereSeparable`. -/
@[simp, grind =]
theorem isNowhereSeparable_iff (X : Type*) [TopologicalSpace X] :
    IsNowhereSeparable X ↔ ∀ U : Set X, IsOpen U → U.Nonempty → ¬ SeparableSpace U :=
  Iff.rfl

end SomewhereHomeomorphicAndNowhereSeparableDefs

section SomewhereHomeomorphicAndNowhereSeparable

variable {X X' Y Y' : Type*} [TopologicalSpace X] [TopologicalSpace X']
  [TopologicalSpace Y] [TopologicalSpace Y']

/-- `AreSomewhereHomeomorphic` is symmetric. -/
theorem AreSomewhereHomeomorphic.symm (h : AreSomewhereHomeomorphic X Y) :
    AreSomewhereHomeomorphic Y X :=
  let ⟨U, V, hUo, hVo, hUne, hVne, ⟨e⟩⟩ := h
  ⟨V, U, hVo, hUo, hVne, hUne, ⟨e.symm⟩⟩

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- Commutativity of `AreSomewhereHomeomorphic`. -/
theorem areSomewhereHomeomorphic_comm (X : Type*) [TopologicalSpace X]
    (Y : Type*) [TopologicalSpace Y] :
    AreSomewhereHomeomorphic X Y ↔ AreSomewhereHomeomorphic Y X :=
  ⟨AreSomewhereHomeomorphic.symm, AreSomewhereHomeomorphic.symm⟩

/-- Any two homeomorphic nonempty spaces are somewhere homeomorphic. -/
theorem AreSomewhereHomeomorphic.of_homeomorph [Nonempty X] (e : X ≃ₜ Y) :
    AreSomewhereHomeomorphic X Y :=
  let _ : Nonempty Y := ⟨e (Classical.arbitrary X)⟩
  ⟨Set.univ, Set.univ, isOpen_univ, isOpen_univ, Set.univ_nonempty, Set.univ_nonempty,
    ⟨(Homeomorph.Set.univ X).trans (e.trans (Homeomorph.Set.univ Y).symm)⟩⟩

private def homeomorphImageSet {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) (S : Set A) : S ≃ₜ ↥(e '' S) where
  toFun x := ⟨e x.val, Set.mem_image_of_mem e x.property⟩
  invFun y := ⟨e.symm y.val, by
    obtain ⟨x, hxS, hxy⟩ := y.property
    simpa only [← hxy, Homeomorph.symm_apply_apply] using hxS⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  continuous_toFun := (e.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtypeVal).subtype_mk _

private lemma areSomewhereHomeomorphic_of_homeomorphs
    {A A' B B' : Type*} [TopologicalSpace A] [TopologicalSpace A']
    [TopologicalSpace B] [TopologicalSpace B']
    (eA : A ≃ₜ A') (eB : B ≃ₜ B') (h : AreSomewhereHomeomorphic A B) :
    AreSomewhereHomeomorphic A' B' := by
  obtain ⟨U, V, hUo, hVo, hUne, hVne, ⟨eUV⟩⟩ := h
  refine ⟨eA '' U, eB '' V, eA.isOpenMap U hUo, eB.isOpenMap V hVo, hUne.image eA,
    hVne.image eB, ⟨?_⟩⟩
  exact (homeomorphImageSet eA U).symm.trans (eUV.trans (homeomorphImageSet eB V))

/-- `AreSomewhereHomeomorphic` is invariant under homeomorphisms in both arguments. -/
theorem _root_.Homeomorph.areSomewhereHomeomorphic_congr (eX : X ≃ₜ X') (eY : Y ≃ₜ Y') :
    AreSomewhereHomeomorphic X Y ↔ AreSomewhereHomeomorphic X' Y' :=
  ⟨areSomewhereHomeomorphic_of_homeomorphs eX eY,
    areSomewhereHomeomorphic_of_homeomorphs eX.symm eY.symm⟩

private lemma isNowhereSeparable_of_homeomorph {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] (e : A ≃ₜ B) (hA : IsNowhereSeparable A) : IsNowhereSeparable B := by
  intro V hVo hVne hsep
  let U : Set A := e ⁻¹' V
  have hUo : IsOpen U := hVo.preimage e.continuous
  have hUne : U.Nonempty := by
    obtain ⟨y, hy⟩ := hVne
    exact ⟨e.symm y, by simpa [U] using hy⟩
  have himg : e '' U = V := e.image_preimage V
  let eUV : U ≃ₜ V := (homeomorphImageSet e U).trans (Homeomorph.setCongr himg)
  have hsepU : SeparableSpace U := eUV.symm.surjective.denseRange.separableSpace eUV.symm.continuous
  exact hA U hUo hUne hsepU

/-- `IsNowhereSeparable` is invariant under homeomorphisms. -/
theorem _root_.Homeomorph.isNowhereSeparable_iff (e : X ≃ₜ Y) :
    IsNowhereSeparable X ↔ IsNowhereSeparable Y :=
  ⟨isNowhereSeparable_of_homeomorph e, isNowhereSeparable_of_homeomorph e.symm⟩

/-- Every open subset of a separable topological space is separable in the subspace topology. -/
theorem _root_.IsOpen.separableSpace {A : Type*} [TopologicalSpace A] [SeparableSpace A]
    {U : Set A} (hU : IsOpen U) : SeparableSpace U :=
  hU.isOpenEmbedding_subtypeVal.separableSpace

/-- A nowhere separable space cannot be somewhere homeomorphic to a separable space. -/
theorem not_areSomewhereHomeomorphic_of_isNowhereSeparable_of_separableSpace
    [SeparableSpace Y] (hX : IsNowhereSeparable X) :
    ¬ AreSomewhereHomeomorphic X Y := by
  rintro ⟨U, V, hUo, hVo, hUne, _, ⟨e⟩⟩
  have hsepV : SeparableSpace V := hVo.separableSpace
  have hsepU : SeparableSpace U := e.symm.surjective.denseRange.separableSpace e.symm.continuous
  exact hX U hUo hUne hsepU

end SomewhereHomeomorphicAndNowhereSeparable

section BaireCondensations

private lemma areSomewhereHomeomorphic_of_isCompact_interior_nonempty
    {I : Type*} {X : I → Type*} [∀ i, TopologicalSpace (X i)]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {f : (Σ i, X i) → Y} (hf : IsCondensation f)
    {i : I} {K : Set (X i)} (hKc : IsCompact K)
    {V : Set Y} (hVo : IsOpen V) (hVne : V.Nonempty)
    (hVsub : V ⊆ f '' (Sigma.mk i '' K)) :
    AreSomewhereHomeomorphic (X i) Y := by
  let S : Set Y := f '' (Sigma.mk i '' K)
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  let φ : K → S :=
      fun x ↦ ⟨f ⟨i, x.val⟩, Set.mem_image_of_mem f (Set.mem_image_of_mem _ x.property)⟩
  have hφ_cont : Continuous φ :=
    ((hf.continuous.comp continuous_sigmaMk).comp continuous_subtypeVal).subtype_mk _
  have hφ_bij : Function.Bijective φ := by
    constructor
    · intro x₁ x₂ hx
      have hSigma : (⟨i, x₁.val⟩ : Σ m, X m) = ⟨i, x₂.val⟩ :=
        hf.injective (congrArg Subtype.val hx)
      exact Subtype.ext (eq_of_heq (Sigma.ext_iff.mp hSigma).2)
    · rintro ⟨_, _, ⟨x, hxK, rfl⟩, rfl⟩
      exact ⟨⟨x, hxK⟩, rfl⟩
  have hφ : IsCondensation φ := ⟨hφ_cont, hφ_bij⟩
  let eK : K ≃ₜ S := hφ.toHomeomorphOfCompactT2
  let U : Set (X i) := {x : X i | f ⟨i, x⟩ ∈ V}
  have hUo : IsOpen U := hVo.preimage (hf.continuous.comp continuous_sigmaMk)
  have hUne : U.Nonempty := by
    obtain ⟨y, hyV⟩ := hVne
    obtain ⟨_, ⟨x, _, rfl⟩, rfl⟩ := hVsub hyV
    exact ⟨x, hyV⟩
  have hUsub : U ⊆ K := by
    intro x hxU
    obtain ⟨_, ⟨x', hx'K, rfl⟩, hfx⟩ := hVsub hxU
    have hSigma : (⟨i, x'⟩ : Σ m, X m) = ⟨i, x⟩ := hf.injective hfx
    have hxx' : x' = x := eq_of_heq (Sigma.ext_iff.mp hSigma).2
    rwa [← hxx']
  have hinv_mem : ∀ y : V, (eK.symm ⟨y.val, hVsub y.property⟩).val ∈ U := fun y ↦ by
    have heq : eK (eK.symm ⟨y.val, hVsub y.property⟩) = ⟨y.val, hVsub y.property⟩ :=
      eK.apply_symm_apply _
    rw [IsCondensation.toHomeomorphOfCompactT2_apply] at heq
    have hval : f ⟨i, (eK.symm ⟨y.val, hVsub y.property⟩).val⟩ = y.val := congrArg Subtype.val heq
    change f ⟨i, (eK.symm ⟨y.val, hVsub y.property⟩).val⟩ ∈ V
    rw [hval]
    exact y.property
  let eUV : U ≃ₜ V :=
    { toFun := fun x ↦ ⟨f ⟨i, x.val⟩, x.property⟩
      invFun := fun y ↦ ⟨(eK.symm ⟨y.val, hVsub y.property⟩).val, hinv_mem y⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        have hfx : eK ⟨x.val, hUsub x.property⟩ = ⟨f ⟨i, x.val⟩, hVsub x.property⟩ := rfl
        have hsymm : eK.symm ⟨f ⟨i, x.val⟩, hVsub x.property⟩ = ⟨x.val, hUsub x.property⟩ := by
          rw [← hfx]
          exact eK.symm_apply_apply ⟨x.val, hUsub x.property⟩
        exact congrArg (fun z : K ↦ (z : X i)) hsymm
      right_inv := fun y ↦ by
        apply Subtype.ext
        have heq : eK (eK.symm ⟨y.val, hVsub y.property⟩) = ⟨y.val, hVsub y.property⟩ :=
          eK.apply_symm_apply _
        rw [IsCondensation.toHomeomorphOfCompactT2_apply] at heq
        exact congrArg (fun z : S ↦ (z : Y)) heq
      continuous_toFun :=
        ((hf.continuous.comp continuous_sigmaMk).comp continuous_subtypeVal).subtype_mk _
      continuous_invFun :=
        (continuous_subtypeVal.comp
          (eK.symm.continuous.comp (continuous_inclusion hVsub))).subtype_mk hinv_mem }
  exact ⟨U, V, hUo, hVo, hUne, hVne, ⟨eUV⟩⟩

/-- If a countable topological sum of $\sigma$-compact spaces condenses onto a nonempty Hausdorff
Baire space `Y`, then at least one summand `X n` is somewhere homeomorphic to `Y`. -/
theorem exists_areSomewhereHomeomorphic_of_sigmaCompact_condensesOnto_baire
    {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)] [∀ n, SigmaCompactSpace (X n)]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [BaireSpace Y] [Nonempty Y]
    (h : CondensesOnto (Σ n : ℕ, X n) Y) :
    ∃ n : ℕ, AreSomewhereHomeomorphic (X n) Y := by
  obtain ⟨f, hf⟩ := h
  let C : ℕ × ℕ → Set Y := fun p ↦ (f ∘ Sigma.mk p.1) '' compactCovering (X p.1) p.2
  have hC_closed : ∀ p, IsClosed (C p) := fun p ↦
    ((isCompact_compactCovering (X p.1) p.2).image
      (hf.continuous.comp continuous_sigmaMk)).isClosed
  have hC_univ : ⋃ p : ℕ × ℕ, C p = Set.univ := by
    refine Set.eq_univ_of_forall fun y ↦ ?_
    obtain ⟨⟨n, x⟩, rfl⟩ := hf.surjective y
    have hx : x ∈ ⋃ k, compactCovering (X n) k := by
      rw [iUnion_compactCovering]
      exact Set.mem_univ x
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨(n, k), x, hk, rfl⟩
  obtain ⟨⟨n, k⟩, hne⟩ := nonempty_interior_of_iUnion_of_closed hC_closed hC_univ
  have hVsub : interior (C (n, k)) ⊆ f '' (Sigma.mk n '' compactCovering (X n) k) := by
    rw [← Set.image_comp]
    exact interior_subset
  exact ⟨n, areSomewhereHomeomorphic_of_isCompact_interior_nonempty hf
    (isCompact_compactCovering (X n) k) isOpen_interior hne hVsub⟩

/-- If a countable topological sum of nonempty compact spaces condenses onto a Hausdorff Baire
space `Y`, then infinitely many summands `X n` are somewhere homeomorphic to `Y`. -/
theorem infinite_areSomewhereHomeomorphic_of_compact_condensesOnto_baire
    {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)] [∀ n, CompactSpace (X n)]
    [∀ n, Nonempty (X n)] {Y : Type*} [TopologicalSpace Y] [T2Space Y] [BaireSpace Y]
    (h : CondensesOnto (Σ n : ℕ, X n) Y) :
    {n : ℕ | AreSomewhereHomeomorphic (X n) Y}.Infinite := by
  classical
  obtain ⟨f, hf⟩ := h
  by_contra hfin
  rw [Set.not_infinite] at hfin
  let S : Set ℕ := {n : ℕ | AreSomewhereHomeomorphic (X n) Y}
  let C : ℕ → Set Y := fun n ↦ (f ∘ Sigma.mk n) '' Set.univ
  have hC_closed : ∀ n, IsClosed (C n) := fun n ↦
    (isCompact_univ.image (hf.continuous.comp continuous_sigmaMk)).isClosed
  let F : Set Y := ⋃ n ∈ S, C n
  have hF_closed : IsClosed F := hfin.isClosed_biUnion fun n _ ↦ hC_closed n
  let W : Set Y := Fᶜ
  have hW_open : IsOpen W := hF_closed.isOpen_compl
  have hSc_ne : Sᶜ.Nonempty := by
    rw [Set.compl_eq_univ_sdiff]
    exact (Set.infinite_univ.sdiff hfin).nonempty
  obtain ⟨m₀, hm₀⟩ := hSc_ne
  obtain ⟨x₀⟩ := ‹∀ n, Nonempty (X n)› m₀
  have hm₀_mem : f ⟨m₀, x₀⟩ ∈ W := by
    intro hmemF
    obtain ⟨n, hnS, x, _, hfx⟩ := Set.mem_iUnion₂.mp hmemF
    have hSigma : (⟨n, x⟩ : Σ k, X k) = ⟨m₀, x₀⟩ := hf.injective hfx
    have hnm : n = m₀ := (Sigma.ext_iff.mp hSigma).1
    exact hm₀ (hnm ▸ hnS)
  let _ : Nonempty W := ⟨⟨f ⟨m₀, x₀⟩, hm₀_mem⟩⟩
  let _ : BaireSpace W := hW_open.baireSpace
  let A : ↥(Sᶜ) → Set W := fun n ↦ Subtype.val ⁻¹' C n.val
  have hA_closed : ∀ n : ↥(Sᶜ), IsClosed (A n) := fun n ↦
    (hC_closed n.val).preimage continuous_subtypeVal
  have hA_univ : ⋃ n : ↥(Sᶜ), A n = Set.univ := by
    refine Set.eq_univ_of_forall fun ⟨y, hyW⟩ ↦ ?_
    obtain ⟨⟨n, x⟩, rfl⟩ := hf.surjective y
    have hn : n ∉ S := fun hnS ↦
      hyW (Set.mem_iUnion₂.mpr ⟨n, hnS, x, Set.mem_univ x, rfl⟩)
    exact Set.mem_iUnion.mpr ⟨⟨n, hn⟩, x, Set.mem_univ x, rfl⟩
  obtain ⟨⟨n, hn⟩, hVW_ne⟩ := nonempty_interior_of_iUnion_of_closed hA_closed hA_univ
  let V : Set Y := Subtype.val '' interior (A ⟨n, hn⟩)
  have hVo : IsOpen V := hW_open.isOpenMap_subtypeVal _ isOpen_interior
  have hVne : V.Nonempty := hVW_ne.image Subtype.val
  have hVsub : V ⊆ f '' (Sigma.mk n '' Set.univ) := by
    rintro y ⟨w, hw, rfl⟩
    rw [← Set.image_comp]
    have hwA : w ∈ A ⟨n, hn⟩ := interior_subset hw
    exact hwA
  exact hn (areSomewhereHomeomorphic_of_isCompact_interior_nonempty hf isCompact_univ
    hVo hVne hVsub)

end BaireCondensations

/-! ### Part 3: Parhomenko's theorem (1941) and the figure-eight condensation of `ℝ` -/

section Parhomenko

/-- **Parhomenko's theorem (1941)**: every nonempty locally compact Hausdorff space `X` condenses
onto a compact Hausdorff (hence Tychonoff $T_{3.5}$) space `Y` in the same universe with the same
cardinality `#Y = #X`. -/
theorem exists_compact_t2_condensesOnto_of_locallyCompact (X : Type u)
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [Nonempty X] :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : T2Space Y)
      (_ : T35Space Y), CondensesOnto X Y ∧ #Y = #X := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let A : Set (OnePoint X) := {∞, (x₀ : OnePoint X)}
  have hA_fin : A.Finite := (Set.finite_singleton _).insert ∞
  have hA_compact : IsCompact A := hA_fin.isCompact
  let _ : T4Space (OnePoint X) := inferInstance
  let _ : T4Space (SubspaceCollapse A) := SubspaceCollapse.t4Space hA_compact.isClosed
  let f : X → SubspaceCollapse A := fun x ↦ SubspaceCollapse.mk A (x : OnePoint X)
  have hf_cont : Continuous f :=
    (SubspaceCollapse.continuous_mk A).comp OnePoint.continuous_coe
  have hf_bij : Function.Bijective f := by
    refine ⟨fun x₁ x₂ hx ↦ ?_, fun q ↦ ?_⟩
    · rcases SubspaceCollapse.mk_eq_mk_iff.mp hx with hcoe | ⟨hx₁A, hx₂A⟩
      · exact OnePoint.coe_injective hcoe
      · have hx₁ : (x₁ : OnePoint X) = (x₀ : OnePoint X) := by
          rcases hx₁A with hinf | hx₁eq
          · exact False.elim (OnePoint.coe_ne_infty x₁ hinf)
          · exact hx₁eq
        have hx₂ : (x₂ : OnePoint X) = (x₀ : OnePoint X) := by
          rcases hx₂A with hinf | hx₂eq
          · exact False.elim (OnePoint.coe_ne_infty x₂ hinf)
          · exact hx₂eq
        exact (OnePoint.coe_injective hx₁).trans (OnePoint.coe_injective hx₂).symm
    · induction q using SubspaceCollapse.ind with
      | h z =>
        induction z using OnePoint.rec with
        | infty =>
          exact ⟨x₀, (SubspaceCollapse.mk_eq_mk_of_mem (Set.mem_insert _ _)
            (Set.mem_insert_of_mem _ (Set.mem_singleton _))).symm⟩
        | coe x => exact ⟨x, rfl⟩
  refine ⟨SubspaceCollapse A, inferInstance, inferInstance,
    SubspaceCollapse.t2Space hA_compact, inferInstance, ⟨f, hf_cont, hf_bij⟩, ?_⟩
  exact (Cardinal.mk_congr (Equiv.ofBijective f hf_bij)).symm

end Parhomenko

section RealFigureEight

/-- Explicit figure-eight condensation map `ℝ → ℂ` wrapping `[0, ∞)` onto `Metric.sphere (-1 : ℂ) 1`
and `(-∞, 0)` onto `Metric.sphere (1 : ℂ) 1 \ {0}`. -/
noncomputable def realFigureEightMap (t : ℝ) : ℂ :=
  if 0 ≤ t then Complex.exp (2 * Real.pi * Complex.I * (t / (1 + t))) - 1
  else 1 - Complex.exp (2 * Real.pi * Complex.I * ((-t) / (1 - t)))

/-- Definitional expansion of `TopologicalSpace.realFigureEightMap`. -/
lemma realFigureEightMap_def (t : ℝ) :
    realFigureEightMap t =
      if 0 ≤ t then Complex.exp (2 * Real.pi * Complex.I * (t / (1 + t))) - 1
      else 1 - Complex.exp (2 * Real.pi * Complex.I * ((-t) / (1 - t))) :=
  rfl

/-- Explicit formula for `realFigureEightMap` on the nonnegative ray `0 ≤ t`. -/
@[simp, grind =]
lemma realFigureEightMap_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    realFigureEightMap t = Complex.exp (2 * Real.pi * Complex.I * (t / (1 + t))) - 1 := by
  simp [realFigureEightMap, ht]

/-- Explicit formula for `realFigureEightMap` on the negative ray `t < 0`. -/
@[simp, grind =]
lemma realFigureEightMap_of_neg {t : ℝ} (ht : t < 0) :
    realFigureEightMap t = 1 - Complex.exp (2 * Real.pi * Complex.I * ((-t) / (1 - t))) := by
  simp [realFigureEightMap, not_le.mpr ht]

/-- `realFigureEightMap` sends `0` to the figure-eight basepoint `0 : ℂ`. -/
lemma realFigureEightMap_zero : realFigureEightMap 0 = 0 := by
  simp

/-- The figure-eight map `realFigureEightMap : ℝ → ℂ` is continuous. -/
theorem continuous_realFigureEightMap : Continuous realFigureEightMap := by
  let fPos : ℝ → ℂ := fun t ↦ Complex.exp (2 * Real.pi * Complex.I * (t / (1 + t))) - 1
  let fNeg : ℝ → ℂ := fun t ↦ 1 - Complex.exp (2 * Real.pi * Complex.I * ((-t) / (1 - t)))
  have hfPos_cont : ContinuousOn fPos {t : ℝ | (0 : ℝ) ≤ t} := by
    refine ContinuousOn.sub ?_ continuousOn_const
    refine Complex.continuous_exp.comp_continuousOn ?_
    refine continuousOn_const.mul ?_
    refine Complex.continuous_ofReal.continuousOn.div
      (continuousOn_const.add Complex.continuous_ofReal.continuousOn) fun t ht ↦ ?_
    have ht0 : (0 : ℝ) ≤ t := ht
    exact_mod_cast (by linarith : 1 + t ≠ 0)
  have hfNeg_cont : ContinuousOn fNeg {t : ℝ | t ≤ (0 : ℝ)} := by
    refine ContinuousOn.sub continuousOn_const ?_
    refine Complex.continuous_exp.comp_continuousOn ?_
    refine continuousOn_const.mul ?_
    refine Complex.continuous_ofReal.continuousOn.neg.div
      (continuousOn_const.sub Complex.continuous_ofReal.continuousOn) fun t ht ↦ ?_
    have ht0 : t ≤ (0 : ℝ) := ht
    exact_mod_cast (by linarith : 1 - t ≠ 0)
  have hcont : Continuous fun t : ℝ ↦ if (0 : ℝ) ≤ t then fPos t else fNeg t :=
    continuous_if_le continuous_const continuous_id hfPos_cont hfNeg_cont fun t ht ↦ by
      have ht0 : t = 0 := ht.symm
      subst ht0
      simp [fPos, fNeg]
  exact hcont

private lemma realFigureEightMap_re_nonneg {t : ℝ} (ht : 0 ≤ t) :
    (realFigureEightMap t).re ≤ 0 := by
  rw [realFigureEightMap_of_nonneg ht, Complex.sub_re, Complex.one_re]
  have hmul : 2 * Real.pi * Complex.I * ((t : ℂ) / (1 + (t : ℂ))) =
      (((2 * Real.pi * (t / (1 + t)) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hmul, Complex.exp_ofReal_mul_I_re]
  linarith [Real.cos_le_one (2 * Real.pi * (t / (1 + t)))]

private lemma realFigureEightMap_re_pos_of_neg {t : ℝ} (ht : t < 0) :
    0 < (realFigureEightMap t).re := by
  rw [realFigureEightMap_of_neg ht, Complex.sub_re, Complex.one_re]
  have hmul : 2 * Real.pi * Complex.I * (-(t : ℂ) / (1 - (t : ℂ))) =
      (((2 * Real.pi * ((-t) / (1 - t)) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hmul, Complex.exp_ofReal_mul_I_re]
  have hpos : 0 < (-t) / (1 - t) := div_pos (neg_pos.mpr ht) (by linarith)
  have hlt1 : (-t) / (1 - t) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have harg_pos : 0 < 2 * Real.pi * ((-t) / (1 - t)) := mul_pos Real.two_pi_pos hpos
  have harg_lt : 2 * Real.pi * ((-t) / (1 - t)) < 2 * Real.pi := by
    nlinarith [Real.two_pi_pos]
  have hne1 : Real.cos (2 * Real.pi * ((-t) / (1 - t))) ≠ 1 := by
    intro hcos
    have h0 := (Real.cos_eq_one_iff_of_lt_of_lt
      (by linarith [Real.two_pi_pos]) harg_lt).mp hcos
    linarith
  have hcos_lt : Real.cos (2 * Real.pi * ((-t) / (1 - t))) < 1 :=
    lt_of_le_of_ne (Real.cos_le_one _) hne1
  linarith

private lemma exp_two_pi_I_mul_injOn_Ico :
    Set.InjOn (fun s : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * s)) (Set.Ico 0 1) := by
  intro s₁ hs₁ s₂ hs₂ h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hdiff : ((s₁ - s₂ : ℝ) : ℂ) = (k : ℂ) := by
    apply mul_left_cancel₀ h2pi_ne
    calc
      2 * Real.pi * Complex.I * (s₁ - s₂ : ℝ) =
          2 * Real.pi * Complex.I * s₁ - 2 * Real.pi * Complex.I * s₂ := by
        push_cast; ring
      _ = k * (2 * Real.pi * Complex.I) := by
        rw [hk]
        ring
      _ = 2 * Real.pi * Complex.I * (k : ℂ) := by ring
  have hreal : s₁ - s₂ = (k : ℝ) := by
    exact_mod_cast hdiff
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by linarith [hs₁.1, hs₂.2]
  have hk_lt : (k : ℝ) < 1 := by linarith [hs₁.2, hs₂.1]
  have hk_int : (-1 : ℤ) < k ∧ k < 1 := ⟨by exact_mod_cast hk_gt, by exact_mod_cast hk_lt⟩
  have hk0 : k = 0 := by omega
  subst hk0
  rw [Int.cast_zero] at hreal
  linarith

/-- The figure-eight map `realFigureEightMap : ℝ → ℂ` is injective. -/
theorem injective_realFigureEightMap : Function.Injective realFigureEightMap := by
  intro t₁ t₂ h
  by_cases h₁ : 0 ≤ t₁ <;> by_cases h₂ : 0 ≤ t₂
  · have hexp : Complex.exp (2 * Real.pi * Complex.I * ((t₁ / (1 + t₁) : ℝ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((t₂ / (1 + t₂) : ℝ) : ℂ)) := by
      rw [realFigureEightMap_of_nonneg h₁, realFigureEightMap_of_nonneg h₂] at h
      push_cast
      exact sub_left_inj.mp h
    have hs₁ : t₁ / (1 + t₁) ∈ Set.Ico 0 1 :=
      ⟨div_nonneg h₁ (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
    have hs₂ : t₂ / (1 + t₂) ∈ Set.Ico 0 1 :=
      ⟨div_nonneg h₂ (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
    have hdiv := exp_two_pi_I_mul_injOn_Ico hs₁ hs₂ hexp
    have h1 : 1 + t₁ ≠ 0 := by linarith
    have h2 : 1 + t₂ ≠ 0 := by linarith
    rw [div_eq_div_iff h1 h2] at hdiv
    linarith
  · have ht₂ : t₂ < 0 := not_le.mp h₂
    have hle := realFigureEightMap_re_nonneg h₁
    have hgt := realFigureEightMap_re_pos_of_neg ht₂
    rw [h] at hle
    linarith
  · have ht₁ : t₁ < 0 := not_le.mp h₁
    have hle := realFigureEightMap_re_nonneg h₂
    have hgt := realFigureEightMap_re_pos_of_neg ht₁
    rw [← h] at hle
    linarith
  · have ht₁ : t₁ < 0 := not_le.mp h₁
    have ht₂ : t₂ < 0 := not_le.mp h₂
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (((-t₁) / (1 - t₁) : ℝ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (((-t₂) / (1 - t₂) : ℝ) : ℂ)) := by
      rw [realFigureEightMap_of_neg ht₁, realFigureEightMap_of_neg ht₂] at h
      push_cast
      exact sub_right_inj.mp h
    have hs₁ : (-t₁) / (1 - t₁) ∈ Set.Ico 0 1 :=
      ⟨div_nonneg (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
    have hs₂ : (-t₂) / (1 - t₂) ∈ Set.Ico 0 1 :=
      ⟨div_nonneg (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
    have hdiv := exp_two_pi_I_mul_injOn_Ico hs₁ hs₂ hexp
    have h1 : 1 - t₁ ≠ 0 := by linarith
    have h2 : 1 - t₂ ≠ 0 := by linarith
    rw [div_eq_div_iff h1 h2] at hdiv
    linarith

private lemma exists_Ico_exp_two_pi_I_eq {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ s ∈ Set.Ico (0 : ℝ) 1, Complex.exp (2 * Real.pi * Complex.I * s) = w := by
  let θ := Complex.arg w
  have hθ_gt : -Real.pi < θ := Complex.neg_pi_lt_arg w
  have hθ_le : θ ≤ Real.pi := Complex.arg_le_pi w
  have hnorm : Complex.exp (θ * Complex.I) = w := by
    have hmul := Complex.norm_mul_exp_arg_mul_I w
    rwa [hw, Complex.ofReal_one, one_mul] at hmul
  by_cases hθ0 : 0 ≤ θ
  · refine ⟨θ / (2 * Real.pi), ⟨div_nonneg hθ0 Real.two_pi_pos.le,
        (div_lt_one Real.two_pi_pos).mpr (by linarith [Real.pi_pos])⟩, ?_⟩
    have hmul : 2 * Real.pi * Complex.I * (θ / (2 * Real.pi) : ℝ) = (θ : ℂ) * Complex.I := by
      push_cast
      have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by
        exact_mod_cast Real.two_pi_pos.ne'
      rw [mul_assoc, mul_comm Complex.I _, ← mul_assoc, mul_div_cancel₀ _ h2pi, mul_comm]
    rw [hmul, hnorm]
  · have hθ_neg : θ < 0 := not_le.mp hθ0
    refine ⟨(θ + 2 * Real.pi) / (2 * Real.pi),
        ⟨div_nonneg (by linarith) Real.two_pi_pos.le,
          (div_lt_one Real.two_pi_pos).mpr (by linarith)⟩, ?_⟩
    have hmul : 2 * Real.pi * Complex.I * ((θ + 2 * Real.pi) / (2 * Real.pi) : ℝ) =
        (θ : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
      push_cast
      have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by
        exact_mod_cast Real.two_pi_pos.ne'
      calc
        2 * (Real.pi : ℂ) * Complex.I * (((θ : ℂ) + 2 * Real.pi) / (2 * Real.pi)) =
            (((θ : ℂ) + 2 * Real.pi) * (2 * Real.pi) / (2 * Real.pi)) * Complex.I := by ring
        _ = ((θ : ℂ) + 2 * Real.pi) * Complex.I := by rw [mul_div_cancel_right₀ _ h2pi]
        _ = (θ : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by ring
    rw [hmul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, hnorm]

/-- The image of `realFigureEightMap` is the union of the two tangent circles
`Metric.sphere (-1 : ℂ) 1` and `Metric.sphere (1 : ℂ) 1` meeting at `0`. -/
theorem range_realFigureEightMap :
    Set.range realFigureEightMap = Metric.sphere (-1 : ℂ) 1 ∪ Metric.sphere (1 : ℂ) 1 := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    by_cases ht : 0 ≤ t
    · left
      rw [Metric.mem_sphere, dist_eq_norm, realFigureEightMap_of_nonneg ht]
      have hsub : Complex.exp (2 * Real.pi * Complex.I * ((t : ℂ) / (1 + (t : ℂ)))) - 1 - (-1) =
          Complex.exp (((2 * Real.pi * (t / (1 + t)) : ℝ) : ℂ) * Complex.I) := by
        rw [sub_neg_eq_add, sub_add_cancel]
        congr 1
        push_cast
        ring
      rw [hsub, Complex.norm_exp_ofReal_mul_I]
    · right
      have ht_neg : t < 0 := not_le.mp ht
      rw [Metric.mem_sphere, dist_eq_norm, realFigureEightMap_of_neg ht_neg]
      have hsub : 1 - Complex.exp (2 * Real.pi * Complex.I * (-(t : ℂ) / (1 - (t : ℂ)))) - 1 =
          -Complex.exp (((2 * Real.pi * ((-t) / (1 - t)) : ℝ) : ℂ) * Complex.I) := by
        rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, add_comm (-Complex.exp _), ← add_assoc,
          add_neg_cancel, zero_add]
        congr 2
        push_cast
        ring
      rw [hsub, norm_neg, Complex.norm_exp_ofReal_mul_I]
  · rintro (hz | hz)
    · rw [Metric.mem_sphere, dist_eq_norm] at hz
      have hnorm : ‖z - (-1)‖ = 1 := hz
      obtain ⟨s, hs, hsexp⟩ := exists_Ico_exp_two_pi_I_eq hnorm
      let t : ℝ := s / (1 - s)
      have ht : 0 ≤ t := div_nonneg hs.1 (by linarith [hs.2])
      have hratio : t / (1 + t) = s := by
        have h1s : 1 - s ≠ 0 := by linarith [hs.2]
        calc
          t / (1 + t) = (s / (1 - s)) / (1 + s / (1 - s)) := rfl
          _ = (s / (1 - s)) / ((1 - s + s) / (1 - s)) := by rw [one_add_div h1s]
          _ = (s / (1 - s)) / (1 / (1 - s)) := by rw [sub_add_cancel]
          _ = s / 1 := div_div_div_cancel_right₀ h1s s 1
          _ = s := div_one s
      have hratioC : ((t : ℂ) / (1 + (t : ℂ))) = (s : ℂ) := by
        calc
          ((t : ℂ) / (1 + (t : ℂ))) = ((t / (1 + t) : ℝ) : ℂ) := by push_cast; rfl
          _ = (s : ℂ) := by rw [hratio]
      refine ⟨t, ?_⟩
      rw [realFigureEightMap_of_nonneg ht, hratioC, hsexp]
      ring
    · by_cases hz0 : z = 0
      · subst hz0
        exact ⟨0, realFigureEightMap_zero⟩
      · rw [Metric.mem_sphere, dist_eq_norm] at hz
        have hnorm : ‖1 - z‖ = 1 := by
          simpa [norm_sub_rev] using hz
        obtain ⟨s, hs, hsexp⟩ := exists_Ico_exp_two_pi_I_eq hnorm
        have hs_pos : 0 < s := by
          refine lt_of_le_of_ne hs.1 ?_
          rintro rfl
          simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hsexp
          have hz_sub : (1 : ℂ) - z = 1 - 0 := by simpa only [sub_zero] using hsexp.symm
          exact hz0 (sub_right_inj.mp hz_sub)
        let t : ℝ := -(s / (1 - s))
        have ht : t < 0 := neg_lt_zero.mpr (div_pos hs_pos (by linarith [hs.2]))
        have hratio : (-t) / (1 - t) = s := by
          have h1s : 1 - s ≠ 0 := by linarith [hs.2]
          calc
            (-t) / (1 - t) = (s / (1 - s)) / (1 + s / (1 - s)) := by
              dsimp only [t]; rw [neg_neg, sub_neg_eq_add]
            _ = (s / (1 - s)) / ((1 - s + s) / (1 - s)) := by rw [one_add_div h1s]
            _ = (s / (1 - s)) / (1 / (1 - s)) := by rw [sub_add_cancel]
            _ = s / 1 := div_div_div_cancel_right₀ h1s s 1
            _ = s := div_one s
        have hratioC : (-(t : ℂ) / (1 - (t : ℂ))) = (s : ℂ) := by
          calc
            (-(t : ℂ) / (1 - (t : ℂ))) = (((-t) / (1 - t) : ℝ) : ℂ) := by push_cast; rfl
            _ = (s : ℂ) := by rw [hratio]
        refine ⟨t, ?_⟩
        rw [realFigureEightMap_of_neg ht, hratioC, hsexp]
        ring

/-- The range of `realFigureEightMap` is compact in `ℂ`. -/
theorem isCompact_range_realFigureEightMap : IsCompact (Set.range realFigureEightMap) := by
  rw [range_realFigureEightMap]
  exact (isCompact_sphere (-1 : ℂ) 1).union (isCompact_sphere (1 : ℂ) 1)

/-- `ℝ` condenses onto the range of `realFigureEightMap`. -/
theorem condensesOnto_real_range_realFigureEightMap :
    CondensesOnto ℝ (Set.range realFigureEightMap) :=
  ⟨Set.rangeFactorization realFigureEightMap, continuous_realFigureEightMap.subtype_mk _,
    injective_realFigureEightMap.codRestrict _, Set.rangeFactorization_surjective⟩

/-- `ℝ` condenses onto the compact figure-eight
`Metric.sphere (-1 : ℂ) 1 ∪ Metric.sphere (1 : ℂ) 1`. -/
theorem condensesOnto_real_figureEight :
    CondensesOnto ℝ ↥(Metric.sphere (-1 : ℂ) 1 ∪ Metric.sphere (1 : ℂ) 1) :=
  (CondensesOnto.congr (Homeomorph.refl ℝ)
    (Homeomorph.setCongr range_realFigureEightMap)).mp
    condensesOnto_real_range_realFigureEightMap

/-- `ℝ` is not homeomorphic to the compact figure-eight `Metric.sphere (-1 : ℂ) 1 ∪
Metric.sphere (1 : ℂ) 1`, witnessing that `condensesOnto_real_figureEight` is a genuine
non-homeomorphism condensation. -/
theorem not_nonempty_homeomorph_real_figureEight :
    ¬ Nonempty (ℝ ≃ₜ ↥(Metric.sphere (-1 : ℂ) 1 ∪ Metric.sphere (1 : ℂ) 1)) := by
  rintro ⟨e⟩
  have hcomp_fig : IsCompact (Metric.sphere (-1 : ℂ) 1 ∪ Metric.sphere (1 : ℂ) 1) :=
    range_realFigureEightMap ▸ isCompact_range_realFigureEightMap
  have _ : CompactSpace ↥(Metric.sphere (-1 : ℂ) 1 ∪ Metric.sphere (1 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp hcomp_fig
  have hcomp_real : CompactSpace ℝ := e.symm.compactSpace
  exact not_compactSpace_iff.mpr inferInstance hcomp_real

/-- `ℝ` is not nowhere separable, since `ℝ` is separable and `Set.univ` is nonempty and open. -/
theorem not_isNowhereSeparable_real : ¬ IsNowhereSeparable ℝ := fun h ↦
  h Set.univ isOpen_univ Set.univ_nonempty inferInstance

end RealFigureEight

end TopologicalSpace
