module

public import PaperLib.MeasureTheory.Constructions.SuslinSpace
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Lusin Topological Spaces

This module defines Lusin topological spaces as a universe-polymorphic `Prop`-valued typeclass
`MeasureTheory.IsLusinSpace` (Hausdorff topological spaces admitting a finer Polish topology on the
same underlying type, equivalently admitting a continuous bijection from a Polish space) and
develops their Polish–Lusin–Suslin hierarchy, the Lusin–Souslin Borel isomorphism and standard Borel
structure, compact Polish rigidity, subspace/product/disjoint-union permanence, weak-topology
Lusinness of separable real Banach spaces, failure of the Baire property on infinite-dimensional
weak normed spaces, and `[Nontrivial]` positive and negative witnesses.

## Main declarations

- `MeasureTheory.IsLusinSpace`, `MeasureTheory.isLusinSpace_iff`,
  `MeasureTheory.IsLusinSpace.of_continuous_bijective_of_polishSpace`,
  `MeasureTheory.isLusinSpace_iff_exists_polishSpace_bijective`,
  `MeasureTheory.isLusinSpace_iff_exists_polishSpace_type_bijective`: definition of Lusin spaces via
  finer Polish topologies and equivalent characterizations via continuous bijections from Polish
  spaces in the same universe or in `Type`.
- `MeasureTheory.IsLusinSpace.of_polishSpace`, `MeasureTheory.IsLusinSpace.of_isEmpty`,
  `MeasureTheory.IsLusinSpace.of_countable`, `MeasureTheory.IsLusinSpace.of_continuous_bijective`,
  `Homeomorph.isLusinSpace`, `Homeomorph.isLusinSpace_iff`,
  `MeasureTheory.IsLusinSpace.isSuslinSpace`, `MeasureTheory.IsLusinSpace.isLindelof`,
  `MeasureTheory.IsLusinSpace.toHereditarilyLindelofSpace`,
  `MeasureTheory.IsLusinSpace.mk_le_continuum`: Polish–Lusin–Suslin hierarchy, continuous-bijection
  and homeomorphism invariance, the hereditarily Lindelöf property, and continuum cardinality bound.
- `Continuous.measurableEquivOfBijective`, `MeasureTheory.borel_eq_borel_of_le_of_polishSpace`,
  `MeasureTheory.IsLusinSpace.standardBorelSpace`,
  `PolishSpace.of_compactSpace_continuous_bijective`: Lusin–Souslin Borel isomorphism, Borel
  $\sigma$-algebra invariance under Polish topological refinements of Hausdorff topologies, standard
  Borel structure of Lusin Borel spaces, and compact Polish rigidity.
- `IsClosed.isLusinSpace`, `MeasureTheory.IsLusinSpace.of_isClosed`, `IsOpen.isLusinSpace`,
  `MeasureTheory.IsLusinSpace.of_isOpen`, `MeasureTheory.IsLusinSpace.of_isClosedEmbedding`,
  `MeasurableSet.isLusinSpace`, `MeasureTheory.IsLusinSpace.prod`,
  `MeasureTheory.IsLusinSpace.pi`, `MeasureTheory.IsLusinSpace.sum`,
  `MeasureTheory.IsLusinSpace.sigma`: permanence under closed, open, and Borel measurable subspaces,
  closed embeddings, binary and countable products, and binary and countable disjoint unions.
- `MeasureTheory.IsLusinSpace.weakSpace`,
  `MeasureTheory.not_baireSpace_weakSpace_of_not_finiteDimensional`,
  `MeasureTheory.isLusinSpace_real`, `MeasureTheory.isLusinSpace_rat`,
  `MeasureTheory.not_baireSpace_rat`, `MeasureTheory.isLusinSpace_weakSpace_lp_two`,
  `MeasureTheory.not_baireSpace_weakSpace_lp_two`,
  `MeasureTheory.not_isLusinSpace_cantor_baire`: weak-topology Lusinness of separable real Banach
  spaces, non-Baireness of infinite-dimensional weak real normed spaces, and concrete witnesses on
  $\mathbb{R}$, $\mathbb{Q}$, $\ell^2(\mathbb{N}; \mathbb{R})$, and
  $\{0, 1\}^{\mathbb{N}^{\mathbb{N}}}$.

## References

* Alina Kargol, Yuri Kozitsky, *Lusin spaces as images of locally compact Polish spaces*,
  arXiv:2206.07735 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MeasureTheory

open Set Function Filter Topology TopologicalSpace Cardinal
open scoped ENNReal

universe u

section Defs

/-- A topological space $X$ is a *Lusin space* if $X$ is Hausdorff and admits a finer Polish
topology on the same underlying type (equivalently, $X$ is Hausdorff and admits a continuous
bijection from a Polish space). -/
class IsLusinSpace (X : Type*) [tX : TopologicalSpace X] : Prop extends T2Space X where
  /-- There exists a Polish topology `tP` on `X` finer than `tX` (`tP ≤ tX`). -/
  exists_polishSpace_le : ∃ tP : TopologicalSpace X, tP ≤ tX ∧ @PolishSpace X tP

/-- Equivalence characterization of `MeasureTheory.IsLusinSpace`. -/
@[simp, grind =]
theorem isLusinSpace_iff {X : Type*} [tX : TopologicalSpace X] :
    IsLusinSpace X ↔
      T2Space X ∧ ∃ tP : TopologicalSpace X, tP ≤ tX ∧ @PolishSpace X tP :=
  ⟨fun h ↦ ⟨h.toT2Space, h.exists_polishSpace_le⟩,
   fun ⟨hT2, hP⟩ ↦ @IsLusinSpace.mk X tX hT2 hP⟩

/-- Any Hausdorff space admitting a continuous bijection from a Polish space (in any universe) is a
Lusin space. -/
theorem IsLusinSpace.of_continuous_bijective_of_polishSpace {P X : Type*} [tP : TopologicalSpace P]
    [PolishSpace P] [tX : TopologicalSpace X] [T2Space X] {f : P → X}
    (hf : Continuous f) (hbij : Bijective f) :
    IsLusinSpace X where
  exists_polishSpace_le := by
    let e : P ≃ X := Equiv.ofBijective f hbij
    have hfe : f ∘ e.symm = id := funext fun x ↦ Equiv.ofBijective_apply_symm_apply f hbij x
    refine ⟨tP.induced e.symm, ?_, e.symm.polishSpace_induced⟩
    calc tP.induced e.symm
        ≤ (tX.induced f).induced e.symm := induced_mono hf.le_induced
      _ = tX.induced (f ∘ e.symm) := induced_compose
      _ = tX := by rw [hfe, induced_id]

/-- A topological space `X : Type u` is Lusin if and only if `X` is Hausdorff and admits a
continuous bijection from a Polish space in the same universe `Type u`. -/
theorem isLusinSpace_iff_exists_polishSpace_bijective {X : Type u} [tX : TopologicalSpace X] :
    IsLusinSpace X ↔ T2Space X ∧
      ∃ (P : Type u) (tP : TopologicalSpace P) (_ : @PolishSpace P tP) (f : P → X),
        @Continuous P X tP tX f ∧ Bijective f := by
  refine ⟨fun h ↦ ⟨h.toT2Space, ?_⟩, fun ⟨_, P, tP, hPol, f, hf, hbij⟩ ↦
    @IsLusinSpace.of_continuous_bijective_of_polishSpace P X tP hPol tX _ f hf hbij⟩
  obtain ⟨tP, hle, hPol⟩ := h.exists_polishSpace_le
  exact ⟨X, tP, hPol, id, continuous_id_of_le hle, bijective_id⟩

/-- A topological space `X : Type u` (in any universe `u`) is Lusin if and only if `X` is Hausdorff
and admits a continuous bijection from a Polish space in `Type`. -/
theorem isLusinSpace_iff_exists_polishSpace_type_bijective {X : Type u} [tX : TopologicalSpace X] :
    IsLusinSpace X ↔ T2Space X ∧
      ∃ (P : Type) (tP : TopologicalSpace P) (_ : @PolishSpace P tP) (f : P → X),
        @Continuous P X tP tX f ∧ Bijective f := by
  refine ⟨fun h ↦ ⟨h.toT2Space, ?_⟩, fun ⟨_, P, tP, hPol, f, hf, hbij⟩ ↦
    @IsLusinSpace.of_continuous_bijective_of_polishSpace P X tP hPol tX _ f hf hbij⟩
  obtain ⟨tP, hle, hPol⟩ := h.exists_polishSpace_le
  rcases isEmpty_or_nonempty X with hEmpty | hNE
  · exact ⟨Empty, inferInstance, inferInstance, Empty.elim, continuous_bot,
      ⟨fun a ↦ isEmptyElim a, fun x ↦ isEmptyElim x⟩⟩
  · obtain ⟨g, -, hgsurj⟩ := @PolishSpace.exists_nat_nat_continuous_surjective X tP hPol hNE
    have : Small.{0} X := small_of_surjective hgsurj
    let e : Shrink.{0} X ≃ X := (equivShrink.{0} X).symm
    refine ⟨Shrink.{0} X, tP.induced e, @Equiv.polishSpace_induced _ X tP hPol e, e, ?_,
      e.bijective⟩
    exact (continuous_iff_le_induced (t₁ := tP.induced e) (t₂ := tX)).mpr (induced_mono hle)

end Defs

section HierarchyAndBorel

namespace IsLusinSpace

/-- Every Polish space (in any universe) is a Lusin space. -/
instance (priority := 100) of_polishSpace (X : Type*) [tX : TopologicalSpace X] [PolishSpace X] :
    IsLusinSpace X where
  exists_polishSpace_le := ⟨tX, le_rfl, ‹_›⟩

/-- Every empty topological space is a Lusin space. -/
instance (priority := 100) of_isEmpty (X : Type*) [TopologicalSpace X] [IsEmpty X] :
    IsLusinSpace X := by
  have : T2Space X := ⟨fun x ↦ isEmptyElim x⟩
  exact of_continuous_bijective_of_polishSpace (P := Empty) (f := Empty.elim) continuous_bot
    ⟨fun a ↦ isEmptyElim a, fun x ↦ isEmptyElim x⟩

/-- Every countable Hausdorff topological space is a Lusin space (via the finer discrete Polish
topology). -/
theorem of_countable (X : Type*) [TopologicalSpace X] [T2Space X] [Countable X] :
    IsLusinSpace X := by
  obtain ⟨g, hg⟩ := exists_injective_nat X
  have : PolishSpace (range g) := (isClosed_discrete (range g)).polishSpace
  exact of_continuous_bijective_of_polishSpace (P := range g)
    continuous_of_discreteTopology (Equiv.ofInjective g hg).symm.bijective

end IsLusinSpace

/-- Continuous bijections from a Lusin space onto a Hausdorff space preserve Lusinness. -/
theorem IsLusinSpace.of_continuous_bijective {P X : Type*} [TopologicalSpace P]
    [tX : TopologicalSpace X] [hP : IsLusinSpace P] [T2Space X] {f : P → X}
    (hf : Continuous f) (hbij : Bijective f) :
    IsLusinSpace X := by
  obtain ⟨tP, hle, hPol⟩ := hP.exists_polishSpace_le
  exact @IsLusinSpace.of_continuous_bijective_of_polishSpace P X tP hPol tX _ f
    ((continuous_iff_le_induced (t₁ := tP) (t₂ := tX)).mpr (hle.trans hf.le_induced)) hbij

/-- Homeomorphic images of Lusin spaces are Lusin spaces. -/
theorem _root_.Homeomorph.isLusinSpace {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [IsLusinSpace X] (e : X ≃ₜ Y) :
    IsLusinSpace Y := by
  have : T2Space Y := e.symm.isEmbedding.t2Space
  exact IsLusinSpace.of_continuous_bijective e.continuous e.bijective

/-- Lusinness is invariant under homeomorphisms. -/
theorem _root_.Homeomorph.isLusinSpace_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) :
    IsLusinSpace X ↔ IsLusinSpace Y :=
  ⟨fun _ ↦ e.isLusinSpace, fun _ ↦ e.symm.isLusinSpace⟩

namespace IsLusinSpace

/-- Every Lusin space is a Suslin space. -/
instance (priority := 100) isSuslinSpace (X : Type*) [tX : TopologicalSpace X]
    [hX : IsLusinSpace X] :
    IsSuslinSpace X where
  analyticSet_univ := by
    obtain ⟨tP, hle, hPol⟩ := hX.exists_polishSpace_le
    rw [← range_id]
    exact @analyticSet_range_of_polishSpace X tX X tP hPol id (continuous_id_of_le hle)

/-- Every subset $S$ of a Lusin space $X$ is Lindelöf. -/
theorem isLindelof {X : Type*} [TopologicalSpace X] [IsLusinSpace X] (S : Set X) :
    IsLindelof S :=
  IsSuslinSpace.isLindelof S

/-- Every Lusin space is hereditarily Lindelöf. -/
theorem toHereditarilyLindelofSpace (X : Type*) [TopologicalSpace X] [IsLusinSpace X] :
    HereditarilyLindelofSpace X :=
  inferInstance

/-- Every Lusin space $X$ (in any universe) has cardinality at most continuum $\mathfrak{c}$. -/
theorem mk_le_continuum (X : Type*) [TopologicalSpace X] [IsLusinSpace X] :
    #X ≤ 𝔠 :=
  IsSuslinSpace.mk_le_continuum X

end IsLusinSpace

/-- **Lusin–Souslin Borel isomorphism**: any continuous bijection $f : P \to X$ from a Polish Borel
space $P$ onto a Hausdorff Borel space $X$ is a Borel isomorphism $P \simeq^{\mathrm{m}} X$. -/
noncomputable def _root_.Continuous.measurableEquivOfBijective {P X : Type*}
    [TopologicalSpace P] [PolishSpace P] [MeasurableSpace P] [BorelSpace P]
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {f : P → X} (hf : Continuous f) (hbij : Bijective f) :
    P ≃ᵐ X where
  toEquiv := Equiv.ofBijective f hbij
  measurable_toFun := hf.measurable
  measurable_invFun := fun s hs ↦ by
    have heq : (Equiv.ofBijective f hbij).symm ⁻¹' s = f '' s := by
      ext y
      simp only [mem_preimage, mem_image]
      exact ⟨fun hy ↦ ⟨(Equiv.ofBijective f hbij).symm y, hy,
        Equiv.ofBijective_apply_symm_apply f hbij y⟩,
        fun ⟨p, hp, hfp⟩ ↦ by rwa [← hfp, Equiv.ofBijective_symm_apply_apply]⟩
    rw [heq]
    exact (hf.measurableEmbedding hbij.injective).measurableSet_image.mpr hs

/-- Underlying `Equiv` of `Continuous.measurableEquivOfBijective`. -/
theorem _root_.Continuous.measurableEquivOfBijective_toEquiv {P X : Type*}
    [TopologicalSpace P] [PolishSpace P] [MeasurableSpace P] [BorelSpace P]
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {f : P → X} (hf : Continuous f) (hbij : Bijective f) :
    (hf.measurableEquivOfBijective hbij).toEquiv = Equiv.ofBijective f hbij :=
  rfl

/-- Forward evaluation of `Continuous.measurableEquivOfBijective`. -/
@[simp, grind =]
theorem _root_.Continuous.measurableEquivOfBijective_apply {P X : Type*}
    [TopologicalSpace P] [PolishSpace P] [MeasurableSpace P] [BorelSpace P]
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {f : P → X} (hf : Continuous f) (hbij : Bijective f) (p : P) :
    hf.measurableEquivOfBijective hbij p = f p :=
  rfl

/-- Inverse evaluation of `Continuous.measurableEquivOfBijective`. -/
@[simp, grind =]
theorem _root_.Continuous.measurableEquivOfBijective_symm_apply {P X : Type*}
    [TopologicalSpace P] [PolishSpace P] [MeasurableSpace P] [BorelSpace P]
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {f : P → X} (hf : Continuous f) (hbij : Bijective f) (x : X) :
    (hf.measurableEquivOfBijective hbij).symm x = (Equiv.ofBijective f hbij).symm x :=
  rfl

/-- If a Polish topology `tP` on `X` refines a Hausdorff topology `tX` (`tP ≤ tX`), then both
topologies generate the exact same Borel $\sigma$-algebra. -/
theorem borel_eq_borel_of_le_of_polishSpace {X : Type*} {tP tX : TopologicalSpace X}
    (hle : tP ≤ tX) (hP : @PolishSpace X tP) (hT2 : @T2Space X tX) :
    @borel X tP = @borel X tX := by
  refine le_antisymm ?_ (borel_anti hle)
  intro s hs
  have hemb := @Continuous.measurableEmbedding X X (@borel X tX) tX hT2 id
    (@BorelSpace.mk X tX (@borel X tX) rfl) tP hP (@borel X tP)
    (@BorelSpace.mk X tP (@borel X tP) rfl) (continuous_id_of_le hle) injective_id
  simpa only [id_eq, image_id'] using
    @MeasurableEmbedding.measurableSet_image' X X (@borel X tP) (@borel X tX) id hemb s hs

namespace IsLusinSpace

/-- Every Lusin Borel space is a standard Borel space. -/
instance (priority := 100) standardBorelSpace (X : Type*) [TopologicalSpace X]
    [hX : IsLusinSpace X] [mX : MeasurableSpace X] [hB : BorelSpace X] :
    StandardBorelSpace X where
  polish := by
    obtain ⟨tP, hle, hPol⟩ := hX.exists_polishSpace_le
    refine ⟨tP, @BorelSpace.mk X tP mX ?_, hPol⟩
    exact hB.measurable_eq.trans
      (borel_eq_borel_of_le_of_polishSpace hle hPol hX.toT2Space).symm

end IsLusinSpace

/-- **Compact Polish rigidity**: if $f : P \to X$ is a continuous bijection from a compact Polish
space $P$ onto a Hausdorff space $X$, then $X$ is compact and Polish. -/
theorem _root_.PolishSpace.of_compactSpace_continuous_bijective {P X : Type*}
    [TopologicalSpace P] [CompactSpace P] [PolishSpace P]
    [TopologicalSpace X] [T2Space X] {f : P → X}
    (hf : Continuous f) (hbij : Bijective f) :
    CompactSpace X ∧ PolishSpace X := by
  let h : P ≃ₜ X := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij) hf
  exact ⟨h.compactSpace, h.symm.isClosedEmbedding.polishSpace⟩

end HierarchyAndBorel

section Stability

/-- Every closed subset $S$ of a Lusin space $X$ is a Lusin space in the subspace topology. -/
theorem _root_.IsClosed.isLusinSpace {X : Type*} [TopologicalSpace X] [hX : IsLusinSpace X]
    {S : Set X} (hS : IsClosed S) :
    IsLusinSpace S where
  exists_polishSpace_le := by
    obtain ⟨tP, hle, hPol⟩ := hX.exists_polishSpace_le
    exact ⟨tP.induced Subtype.val, induced_mono hle,
      @IsClosed.polishSpace X tP hPol S (hS.mono hle)⟩

namespace IsLusinSpace

/-- Typeclass instance equipping any closed subset `[Fact (IsClosed S)]` of a Lusin space with its
`IsLusinSpace` structure. -/
instance of_isClosed {X : Type*} [TopologicalSpace X] [IsLusinSpace X] {S : Set X}
    [Fact (IsClosed S)] :
    IsLusinSpace S :=
  (Fact.out (p := IsClosed S)).isLusinSpace

end IsLusinSpace

/-- Every open subset $S$ of a Lusin space $X$ is a Lusin space in the subspace topology. -/
theorem _root_.IsOpen.isLusinSpace {X : Type*} [TopologicalSpace X] [hX : IsLusinSpace X]
    {S : Set X} (hS : IsOpen S) :
    IsLusinSpace S where
  exists_polishSpace_le := by
    obtain ⟨tP, hle, hPol⟩ := hX.exists_polishSpace_le
    exact ⟨tP.induced Subtype.val, induced_mono hle, @IsOpen.polishSpace X tP hPol S (hle S hS)⟩

namespace IsLusinSpace

/-- Typeclass instance equipping any open subset `[Fact (IsOpen S)]` of a Lusin space with its
`IsLusinSpace` structure. -/
instance of_isOpen {X : Type*} [TopologicalSpace X] [IsLusinSpace X] {S : Set X}
    [Fact (IsOpen S)] :
    IsLusinSpace S :=
  (Fact.out (p := IsOpen S)).isLusinSpace

end IsLusinSpace

/-- Any topological space admitting a closed topological embedding into a Lusin space is itself a
Lusin space. -/
theorem IsLusinSpace.of_isClosedEmbedding {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    [IsLusinSpace Y] {h : Z → Y} (hh : IsClosedEmbedding h) :
    IsLusinSpace Z := by
  have : IsLusinSpace (range h) := hh.isClosed_range.isLusinSpace
  exact hh.toHomeomorph.symm.isLusinSpace

/-- Every Borel measurable subset $S$ of a Lusin Borel space $X$ is a Lusin space in the subspace
topology. -/
theorem _root_.MeasurableSet.isLusinSpace {X : Type*} [TopologicalSpace X] [hX : IsLusinSpace X]
    [MeasurableSpace X] [BorelSpace X] {S : Set X} (hS : MeasurableSet S) :
    IsLusinSpace S where
  exists_polishSpace_le := by
    obtain ⟨tP, hle, hPol⟩ := hX.exists_polishSpace_le
    have hS_tP : @MeasurableSet X (@borel X tP) S := by
      rw [borel_eq_borel_of_le_of_polishSpace hle hPol hX.toT2Space, ← BorelSpace.measurable_eq]
      exact hS
    obtain ⟨tP', htP'_le, htP'_pol, hS_closed, -⟩ :=
      (@isClopenable_iff_measurableSet X S tP hPol (@borel X tP)
        (@BorelSpace.mk X tP (@borel X tP) rfl)).mpr hS_tP
    exact ⟨tP'.induced Subtype.val, induced_mono (htP'_le.trans hle),
      @IsClosed.polishSpace X tP' htP'_pol S hS_closed⟩

namespace IsLusinSpace

/-- The binary product $X \times Y$ of two Lusin spaces is a Lusin space. -/
instance prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [hX : IsLusinSpace X] [hY : IsLusinSpace Y] :
    IsLusinSpace (X × Y) where
  exists_polishSpace_le := by
    obtain ⟨tPX, hleX, hPolX⟩ := hX.exists_polishSpace_le
    obtain ⟨tPY, hleY, hPolY⟩ := hY.exists_polishSpace_le
    exact ⟨@instTopologicalSpaceProd X Y tPX tPY,
      inf_le_inf (induced_mono hleX) (induced_mono hleY),
      by let _ := tPX; let _ := tPY; infer_instance⟩

/-- A countable product $\prod_{i \in \iota} X_i$ of Lusin spaces is a Lusin space. -/
instance pi {ι : Type*} [Countable ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [hX : ∀ i, IsLusinSpace (X i)] :
    IsLusinSpace (∀ i, X i) where
  exists_polishSpace_le := by
    choose tP hle hPol using fun i ↦ (hX i).exists_polishSpace_le
    exact ⟨@Pi.topologicalSpace ι X tP, iInf_mono fun i ↦ induced_mono (hle i),
      by let _ := tP; infer_instance⟩

/-- The disjoint union $X \oplus Y$ of two Lusin spaces is a Lusin space. -/
instance sum {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [hX : IsLusinSpace X] [hY : IsLusinSpace Y] :
    IsLusinSpace (X ⊕ Y) where
  exists_polishSpace_le := by
    obtain ⟨tPX, hleX, hPolX⟩ := hX.exists_polishSpace_le
    obtain ⟨tPY, hleY, hPolY⟩ := hY.exists_polishSpace_le
    exact ⟨@instTopologicalSpaceSum X Y tPX tPY,
      sup_le_sup (coinduced_mono hleX) (coinduced_mono hleY),
      by let _ := tPX; let _ := tPY; infer_instance⟩

/-- A countable disjoint union $\bigsqcup_{i \in \iota} X_i$ of Lusin spaces is a Lusin space. -/
instance sigma {ι : Type*} [Countable ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [hX : ∀ i, IsLusinSpace (X i)] :
    IsLusinSpace (Σ i, X i) where
  exists_polishSpace_le := by
    choose tP hle hPol using fun i ↦ (hX i).exists_polishSpace_le
    exact ⟨@instTopologicalSpaceSigma ι X tP, iSup_mono fun i ↦ coinduced_mono (hle i),
      by let _ := tP; infer_instance⟩

end IsLusinSpace

end Stability

section WeakBanachAndWitnesses

namespace IsLusinSpace

/-- For every separable real Banach space $E$, the space `WeakSpace ℝ E` equipped with the weak
topology $\sigma(E, E^*)$ is a Lusin space. -/
instance weakSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SeparableSpace E] :
    IsLusinSpace (WeakSpace ℝ E) :=
  of_continuous_bijective_of_polishSpace (toWeakSpaceCLM ℝ E).continuous toWeakSpaceCLM_bijective

end IsLusinSpace

/-- For every infinite-dimensional real normed space $E$, the space `WeakSpace ℝ E` equipped with
the weak topology $\sigma(E, E^*)$ is not a Baire space. -/
theorem not_baireSpace_weakSpace_of_not_finiteDimensional {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hfin : ¬ FiniteDimensional ℝ E) :
    ¬ BaireSpace (WeakSpace ℝ E) := by
  intro hBaire
  let B : ℕ → Set (WeakSpace ℝ E) := fun n ↦ toWeakSpace ℝ E '' Metric.closedBall (0 : E) (n + 1)
  have hB_closed : ∀ n : ℕ, IsClosed (B n) := fun n ↦ by
    have hcl := (convex_closedBall (0 : E) (n + 1 : ℝ)).toWeakSpace_closure ℝ
    rw [Metric.isClosed_closedBall.closure_eq] at hcl
    exact isClosed_of_closure_subset hcl.symm.subset
  have hB_nowhere : ∀ n : ℕ, IsNowhereDense (B n) := fun n ↦ by
    rw [IsNowhereDense, (hB_closed n).closure_eq, eq_empty_iff_forall_notMem]
    intro y₀ hy₀
    let x₀ : E := (toWeakSpace ℝ E).symm y₀
    have hy₀_eq : toWeakSpace ℝ E x₀ = y₀ := (toWeakSpace ℝ E).apply_symm_apply y₀
    have hnhds : (· + y₀) ⁻¹' B n ∈ 𝓝 (0 : WeakSpace ℝ E) := by
      have hcont : Continuous (fun z : WeakSpace ℝ E ↦ z + y₀) :=
        continuous_id.add continuous_const
      exact hcont.continuousAt.preimage_mem_nhds
        (by simpa only [zero_add] using mem_interior_iff_mem_nhds.mp hy₀)
    obtain ⟨U, hU_basis, hU_sub⟩ :=
      (LinearMap.IsWeak.hasBasis_nhds_zero (WeakSpace.pairing ℝ E)).mem_iff.mp hnhds
    obtain ⟨F, r, hr, rfl⟩ := (SeminormFamily.basisSets_iff _).mp hU_basis
    let Φ : E →ₗ[ℝ] (F → ℝ) := LinearMap.pi fun φ : F ↦ (φ.val : E →ₗ[ℝ] ℝ)
    have hnot_inj : ¬ Injective Φ := fun hinj ↦ hfin (FiniteDimensional.of_injective Φ hinj)
    obtain ⟨v₁, v₂, hΦv, hv₁₂⟩ := not_injective_iff.mp hnot_inj
    let v : E := v₁ - v₂
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr hv₁₂
    have hφv : ∀ φ ∈ F, φ v = 0 := fun φ hφ ↦ by
      have h12 : φ v₁ = φ v₂ := congrFun hΦv ⟨φ, hφ⟩
      simp [v, map_sub, h12]
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let t : ℝ := (‖x₀‖ + (n + 2 : ℝ)) / ‖v‖
    have htv_mem : toWeakSpace ℝ E (t • v) ∈
        Seminorm.ball (F.sup (WeakSpace.pairing ℝ E).toSeminormFamily) 0 r := by
      rw [Seminorm.ball_finset_sup_eq_iInter _ _ _ hr]
      refine mem_iInter₂.mpr fun φ hφ ↦ ?_
      rw [Seminorm.mem_ball_zero]
      change ‖(WeakSpace.pairing ℝ E) (toWeakSpace ℝ E (t • v)) φ‖ < r
      rw [WeakSpace.pairing_apply_toWeakSpace_apply]
      simp [map_smul, hφv φ hφ, hr]
    have hsum_mem : toWeakSpace ℝ E (t • v + x₀) ∈ B n := by
      rw [map_add, hy₀_eq]
      exact hU_sub htv_mem
    obtain ⟨w, hw_ball, hw_eq⟩ := hsum_mem
    have htw : t • v + x₀ = w := (toWeakSpace ℝ E).injective hw_eq.symm
    have hnorm_le : ‖t • v + x₀‖ ≤ (n : ℝ) + 1 := by
      simpa only [htw, Metric.mem_closedBall, dist_zero_right] using hw_ball
    have ht_nonneg : 0 ≤ t := by positivity
    have htv_norm : ‖t • v‖ = ‖x₀‖ + (n + 2 : ℝ) := by
      rw [norm_smul, Real.norm_of_nonneg ht_nonneg, div_mul_cancel₀ _ hv_pos.ne']
    have hrev : ‖t • v‖ - ‖x₀‖ ≤ ‖t • v + x₀‖ := by
      simpa only [sub_neg_eq_add, norm_neg] using norm_sub_norm_le (t • v) (-x₀)
    linarith
  have hcov : (⋃ n : ℕ, B n) = Set.univ := by
    ext y
    simp only [B, mem_iUnion, mem_univ, iff_true]
    refine ⟨⌈‖(toWeakSpace ℝ E).symm y‖⌉₊, (toWeakSpace ℝ E).symm y, ?_,
      (toWeakSpace ℝ E).apply_symm_apply y⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Nat.le_ceil _).trans (by linarith)
  have hempty : interior (⋃ n : ℕ, B n) = ∅ :=
    interior_iUnion_eq_empty_of_isClosed_nat hB_closed hB_nowhere
  rw [hcov, interior_univ] at hempty
  exact notMem_empty _ (hempty ▸ mem_univ (0 : WeakSpace ℝ E))

/-- The nontrivial Euclidean line $\mathbb{R}$ is a Lusin space. -/
theorem isLusinSpace_real : Nontrivial ℝ ∧ IsLusinSpace ℝ :=
  ⟨inferInstance, inferInstance⟩

/-- The rational line $\mathbb{Q}$ is a nontrivial Lusin space. -/
theorem isLusinSpace_rat : Nontrivial ℚ ∧ IsLusinSpace ℚ :=
  ⟨inferInstance, IsLusinSpace.of_countable ℚ⟩

/-- The rational line $\mathbb{Q}$ is not a Baire space. -/
theorem not_baireSpace_rat : ¬ BaireSpace ℚ := by
  intro hBaire
  have hnd : ∀ q : ℚ, IsNowhereDense ({q} : Set ℚ) := fun q ↦ by
    rw [IsNowhereDense, isClosed_singleton.closure_eq, eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    rcases mem_singleton_iff.mp (interior_subset hx) with rfl
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    let q' : ℚ := x + 1 / (k + 1 : ℚ)
    have hq'_mem : q' ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, Rat.dist_eq]
      have hsub : (q' : ℝ) - (x : ℝ) = 1 / ((k : ℝ) + 1) := by push_cast [q']; ring
      rw [hsub, abs_of_pos (by positivity)]
      exact hk
    have hq'_eq : q' = x := mem_singleton_iff.mp (hball hq'_mem)
    have hpos : (0 : ℚ) < 1 / (k + 1 : ℚ) := by positivity
    linarith [show x + 1 / (k + 1 : ℚ) = x from hq'_eq]
  have hempty : interior (⋃ q : ℚ, ({q} : Set ℚ)) = ∅ :=
    interior_iUnion_of_isClosed (fun q ↦ isClosed_singleton) hnd
  have hcov : (⋃ q : ℚ, ({q} : Set ℚ)) = Set.univ := by ext q; simp
  rw [hcov, interior_univ] at hempty
  exact notMem_empty _ (hempty ▸ mem_univ (0 : ℚ))

/-- The separable real Hilbert sequence space $\ell^2(\mathbb{N}; \mathbb{R})$ equipped with its
weak topology is a nontrivial Lusin space. -/
theorem isLusinSpace_weakSpace_lp_two :
    Nontrivial (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) ∧
      IsLusinSpace (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  have : SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) :=
    lp.separableSpace (E := fun _ : ℕ ↦ ℝ) (p := 2) (by norm_num)
  have hnt : Nontrivial (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := by
    refine ⟨0, toWeakSpace ℝ _ (lp.single 2 0 (1 : ℝ)), fun h ↦ ?_⟩
    have h0 := (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).injective
      ((map_zero (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2))).trans h)
    have h1 : (0 : lp (fun _ : ℕ ↦ ℝ) 2) 0 = (lp.single (E := fun _ : ℕ ↦ ℝ) 2 0 (1 : ℝ)) 0 :=
      congrArg (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ x 0) h0
    simp only [FunLike.coe_zero, Pi.zero_apply, lp.single_apply, Pi.single_eq_same] at h1
    exact zero_ne_one h1
  exact ⟨hnt, inferInstance⟩

/-- The real Hilbert sequence space $\ell^2(\mathbb{N}; \mathbb{R})$ equipped with its weak
topology is not a Baire space. -/
theorem not_baireSpace_weakSpace_lp_two :
    ¬ BaireSpace (WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  apply not_baireSpace_weakSpace_of_not_finiteDimensional
  intro
  exact Infinite.not_finite (lp.linearIndependent_single_one (ι := ℕ) (𝕜 := ℝ) (p := 2)).finite

/-- The compact Hausdorff (hence Baire) Cantor cube $\{0, 1\}^{\mathbb{N}^{\mathbb{N}}}$ is a
nontrivial topological space that is not a Lusin space. -/
theorem not_isLusinSpace_cantor_baire :
    Nontrivial ((ℕ → ℕ) → Bool) ∧ CompactSpace ((ℕ → ℕ) → Bool) ∧
      T2Space ((ℕ → ℕ) → Bool) ∧ BaireSpace ((ℕ → ℕ) → Bool) ∧
      ¬ IsLusinSpace ((ℕ → ℕ) → Bool) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    fun h ↦ not_isSuslinSpace_cantor_baire.2.2.2 (@IsLusinSpace.isSuslinSpace _ _ h)⟩

end WeakBanachAndWitnesses

end MeasureTheory
