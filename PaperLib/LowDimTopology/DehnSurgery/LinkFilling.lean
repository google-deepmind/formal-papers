/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.SurfaceMappingClass.Torus
public import TauCeti.KnotTheory.SmoothLink.Whitehead
public import TauCeti.LowDimTopology.DehnSurgery.Link.Filling
public import TauCeti.LowDimTopology.DehnSurgery.Orientation

import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.LowDimTopology.DehnSurgery.Uniqueness
import TauCeti.LowDimTopology.SolidTorusNeighborhood.Link.Sphere

/-!
# Link Dehn Fillings: Orientations, Slope Uniqueness, Conditional DNB, and Component Deletion

This module develops the orientation theory, gluing-isotopy and slope-uniqueness calculus,
conditional Dehn--Nielsen--Baer upgrade, and meridional component-deletion (`∞`-surgery) operation
for Dehn fillings of link exteriors (`TauCeti.LinkDehnFilling`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with the Dehn--Nielsen--Baer upgrade taking
`Homeomorph.TorusDehnNielsenBaerProperty` as an explicit hypothesis:

1. **Open link exterior and orientation compatibility**:
   `TauCeti.IsSolidTorusLinkNeighborhood.openLinkExterior` (`(⋃ i, range (Φ i))ᶜ`),
   `TauCeti.LinkDehnFilling.openExteriorEmbedding` with image
   `(⋃ i, range (F.solidTorusEmbedding i))ᶜ`, and `TauCeti.LinkDehnFilling.IsOrientationCompatible`,
   including uniqueness on connected filled spaces, negation and homeomorphism transport,
   compatibility of `meridianDehnFilling` (with positive and negative witnesses on `whiteheadLink`
   in $S^3$), and agreement with `TauCeti.DehnFilling` for `[Unique ι]`.
2. **Componentwise solid-torus homeomorphisms, isotopy invariance, and matrix-gluing uniqueness**:
   `TauCeti.LinkDehnFilling.homeomorphOfSolidTorus`,
   `TauCeti.LinkDehnFilling.exists_homeomorph_of_isotopic`,
   `TauCeti.LinkDehnFilling.exists_homeomorph_of_isotopic_torusHomeomorph`, and
   `TauCeti.LinkDehnFilling.nonempty_homeomorph_of_fillingSlope_meridian`.
3. **Conditional Dehn--Nielsen--Baer upgrade**:
   under `Homeomorph.TorusDehnNielsenBaerProperty`, every self-homeomorphism `g` of
   `Circle × Circle` is isotopic to `(Homeomorph.torusMatrixHom g).torusHomeomorph`, removing the
   matrix-isotopy hypotheses from knot and link slope uniqueness and meridional component deletion.
4. **Meridian-filling (`∞`-surgery) component deletion**:
   `TauCeti.IsSolidTorusLinkNeighborhood.complSublink`, `linkExterior_complSublink`,
   `TauCeti.LinkDehnFilling.deleteComponent`, `TauCeti.LinkDehnFilling.deleteOfGluingRefl`, and
   `TauCeti.LinkDehnFilling.exists_deleteOfMeridianSlope`.

## Main definitions

* `TauCeti.IsSolidTorusLinkNeighborhood.openLinkExterior`: open link exterior `(⋃ i, range (Φ i))ᶜ`
  as an element of `TopologicalSpace.Opens X`.
* `TauCeti.LinkDehnFilling.openExteriorEmbedding`: restriction of `F.exteriorEmbedding` to
  `h.openLinkExterior`.
* `TauCeti.LinkDehnFilling.IsOrientationCompatible`: compatibility of homological orientations on
  `X` and `Y` via pullback to `h.openLinkExterior`.
* `TauCeti.LinkDehnFilling.homeomorphOfSolidTorus`: homeomorphism between two link Dehn fillings
  induced by componentwise solid-torus extensions of the boundary transition maps.
* `TauCeti.IsSolidTorusLinkNeighborhood.complSublinkExteriorInclusion`,
  `TauCeti.IsSolidTorusLinkNeighborhood.complSublinkTorusInclusion`: closed embeddings partitioning
  the exterior of the complementary sublink `{j : ι // j ≠ i₀}`.
* `TauCeti.LinkDehnFilling.deleteComponent`, `TauCeti.LinkDehnFilling.deleteOfGluingRefl`:
  component deletion from a link Dehn filling along an extendable (or identity) boundary gluing.

## Main results

* `TauCeti.LinkDehnFilling.range_openExteriorEmbedding`,
  `TauCeti.LinkDehnFilling.isOpenEmbedding_openExteriorEmbedding`: the open link exterior embeds
  openly onto `(⋃ i, range (F.solidTorusEmbedding i))ᶜ`.
* `TauCeti.LinkDehnFilling.IsOrientationCompatible.unique`,
  `TauCeti.LinkDehnFilling.isOrientationCompatible_neg_iff`,
  `TauCeti.LinkDehnFilling.isOrientationCompatible_transHomeomorph_iff`,
  `TauCeti.IsSolidTorusLinkNeighborhood.isOrientationCompatible_meridianDehnFilling`,
  `TauCeti.DehnFilling.isOrientationCompatible_toLinkDehnFilling_iff`,
  `TauCeti.exists_whiteheadLink_isOrientationCompatible_and_not`: uniqueness, transport, and
  Whitehead-link separation for orientation compatibility.
* `TauCeti.LinkDehnFilling.exists_homeomorph_of_isotopic`,
  `TauCeti.LinkDehnFilling.exists_homeomorph_of_isotopic_torusHomeomorph`,
  `TauCeti.LinkDehnFilling.nonempty_homeomorph_of_fillingSlope_meridian`: isotopy invariance,
  slope uniqueness, and all-meridian (`∞`) link surgery recovery.
* `Homeomorph.TorusDehnNielsenBaerProperty.isotopic_torusMatrixHom`,
  `TauCeti.DehnFilling.exists_homeomorph_of_torusDehnNielsenBaer`,
  `TauCeti.DehnFilling.nonempty_homeomorph_meridian_of_torusDehnNielsenBaer`,
  `TauCeti.LinkDehnFilling.exists_homeomorph_of_torusDehnNielsenBaer`,
  `TauCeti.LinkDehnFilling.nonempty_homeomorph_meridian_of_torusDehnNielsenBaer`: conditional
  Dehn--Nielsen--Baer upgrades removing matrix-isotopy hypotheses.
* `TauCeti.IsSolidTorusLinkNeighborhood.complSublink`,
  `TauCeti.IsSolidTorusLinkNeighborhood.linkExterior_complSublink`,
  `TauCeti.LinkDehnFilling.exists_deleteOfMeridianSlope`,
  `TauCeti.LinkDehnFilling.exists_deleteOfMeridianSlope_of_torusDehnNielsenBaer`: complementary
  sublink exterior decomposition and `∞`-surgery component deletion.

## References

* B. Farb and D. Margalit, *A Primer on Mapping Class Groups*, Princeton Mathematical Series
  **49**, Princeton University Press, Princeton, NJ, 2011, Theorems 2.5 and 8.1,
  `doi:10.1515/9781400839049`.
* R. E. Gompf and A. I. Stipsicz, *4-Manifolds and Kirby Calculus*, Graduate Studies in
  Mathematics **20**, American Mathematical Society, Providence, RI, 1999, Chapter 5,
  `doi:10.1090/gsm/020`, ISBN 0-8218-0994-6.
* D. Rolfsen, *Knots and Links*, Mathematics Lecture Series **7**, Publish or Perish, Berkeley, CA,
  1976, Chapter 9, ISBN 0-914098-16-0.
* D. Rolfsen, *Rational surgery calculus: extension of Kirby's theorem*, Pacific J. Math. **110**
  (1984), no. 2, 377–386, `doi:10.2140/pjm.1984.110.377`.
* Velibor Bojković, Jovana Nikolić, Mladen Zekić, *A note on rational surgeries on a Hopf link*,
  arXiv:2410.13014 (2024) (source licensed under CC0 1.0).

## Tags

Dehn surgery, link filling, homological orientation, Dehn-Nielsen-Baer theorem, meridian surgery
-/

public section

noncomputable section

open Set Metric Topology Function Module
open scoped Manifold MatrixGroups

/-! ### 1. Open link exterior and orientation compatibility -/

namespace TauCeti

namespace IsSolidTorusLinkNeighborhood

section OpenLinkExterior

variable {ι : Type*} [Finite ι] {X : Type*} [TopologicalSpace X] [T2Space X]
  {f : ι → Circle → X} {Φ : ι → SolidTorus → X}

/-- The **open exterior** of a finite solid-torus link neighbourhood `Φ` in a Hausdorff space `X`:
the open complement `(⋃ i, range (Φ i))ᶜ` of the union of all closed solid-torus neighbourhoods,
which equals `linkExterior Φ` with all boundary tori removed
(`TauCeti.linkExterior_sdiff_iUnion_range`). -/
def openLinkExterior (h : IsSolidTorusLinkNeighborhood f Φ) : TopologicalSpace.Opens X :=
  ⟨(⋃ i, range (Φ i))ᶜ,
    (isClosed_iUnion_of_finite fun i ↦
      (h.neighborhood i).isClosedEmbedding.isClosed_range).isOpen_compl⟩

/-- Definitional unfolding of `TauCeti.IsSolidTorusLinkNeighborhood.openLinkExterior`. -/
theorem openLinkExterior_def (h : IsSolidTorusLinkNeighborhood f Φ) :
    h.openLinkExterior =
      ⟨(⋃ i, range (Φ i))ᶜ,
        (isClosed_iUnion_of_finite fun i ↦
          (h.neighborhood i).isClosedEmbedding.isClosed_range).isOpen_compl⟩ := by rfl

/-- The underlying set of `openLinkExterior` is `(⋃ i, range (Φ i))ᶜ`. -/
@[simp, grind =]
theorem coe_openLinkExterior (h : IsSolidTorusLinkNeighborhood f Φ) :
    (h.openLinkExterior : Set X) = (⋃ i, range (Φ i))ᶜ := by rfl

/-- A point belongs to `h.openLinkExterior` if and only if it lies outside every `range (Φ i)`. -/
@[simp, grind =]
theorem mem_openLinkExterior (h : IsSolidTorusLinkNeighborhood f Φ) {x : X} :
    x ∈ h.openLinkExterior ↔ ∀ i, x ∉ range (Φ i) := by
  change x ∈ (⋃ i, range (Φ i))ᶜ ↔ _
  simp

/-- The open link exterior is contained in the closed link exterior `linkExterior Φ`. -/
theorem openLinkExterior_subset_linkExterior (h : IsSolidTorusLinkNeighborhood f Φ) :
    (h.openLinkExterior : Set X) ⊆ linkExterior Φ := by
  rw [coe_openLinkExterior, ← linkExterior_sdiff_iUnion_range]
  exact sdiff_subset

end OpenLinkExterior

end IsSolidTorusLinkNeighborhood

namespace LinkDehnFilling

section OpenExteriorEmbedding

variable {ι : Type*} [Finite ι] {X : Type} [TopologicalSpace X] [T2Space X]
  {f : ι → Circle → X} {Φ : ι → SolidTorus → X}
  {h : IsSolidTorusLinkNeighborhood f Φ}
  {s : ∀ i, Slope (h.neighborhood i).framedBoundaryTorus.H}
  {Y : Type*} [TopologicalSpace Y]

/-- The **open link exterior in the filled space**: the restriction of `F.exteriorEmbedding` to
`h.openLinkExterior`, embedding `(⋃ i, range (Φ i))ᶜ` openly onto the complement of all filling
solid tori in `Y` (`TauCeti.LinkDehnFilling.range_openExteriorEmbedding`). -/
def openExteriorEmbedding (F : LinkDehnFilling h s Y) : h.openLinkExterior → Y :=
  F.exteriorEmbedding ∘ inclusion h.openLinkExterior_subset_linkExterior

/-- Definitional unfolding of `TauCeti.LinkDehnFilling.openExteriorEmbedding`. -/
theorem openExteriorEmbedding_def (F : LinkDehnFilling h s Y) :
    F.openExteriorEmbedding =
      F.exteriorEmbedding ∘ inclusion h.openLinkExterior_subset_linkExterior := by rfl

/-- Evaluating `F.openExteriorEmbedding` at `x : h.openLinkExterior` applies `F.exteriorEmbedding`
to `x` viewed in `linkExterior Φ`. -/
@[simp, grind =]
theorem openExteriorEmbedding_apply (F : LinkDehnFilling h s Y) (x : h.openLinkExterior) :
    F.openExteriorEmbedding x =
      F.exteriorEmbedding ⟨x, h.openLinkExterior_subset_linkExterior x.property⟩ := by rfl

/-- **The open link exterior fills the complement of all filling solid tori** in `Y`. -/
theorem range_openExteriorEmbedding (F : LinkDehnFilling h s Y) :
    range F.openExteriorEmbedding = (⋃ i, range (F.solidTorusEmbedding i))ᶜ := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩ hy
    obtain ⟨i, p, hp⟩ := mem_iUnion.1 hy
    obtain ⟨q, -, hq⟩ := F.exteriorEmbedding_eq_solidTorusEmbedding_iff.1 hp.symm
    refine h.mem_openLinkExterior.1 x.property i ⟨SolidTorus.boundaryInclusion (F.gluing i q), ?_⟩
    rw [← h.coe_exteriorBoundaryInclusion_apply, ← hq]
  · intro hy
    obtain ⟨x, rfl⟩ := (eq_univ_iff_forall.1 F.range_union_iUnion_range y).resolve_right hy
    refine ⟨⟨x, ?_⟩, rfl⟩
    rw [← SetLike.mem_coe, h.coe_openLinkExterior, ← linkExterior_sdiff_iUnion_range]
    refine ⟨x.property, fun hbd ↦ ?_⟩
    obtain ⟨i, q, hq⟩ := mem_iUnion.1 hbd
    have hx : x = h.exteriorBoundaryInclusion i (F.gluing i ((F.gluing i).symm q)) := by
      rw [Homeomorph.apply_symm_apply]
      exact Subtype.ext (by rw [h.coe_exteriorBoundaryInclusion_apply]; exact hq.symm)
    exact hy (mem_iUnion.2
      ⟨i, _, by rw [hx, F.exteriorEmbedding_exteriorBoundaryInclusion]⟩)

/-- For finitely many components, `F.openExteriorEmbedding` is an open topological embedding into
the filled space `Y`. -/
theorem isOpenEmbedding_openExteriorEmbedding (F : LinkDehnFilling h s Y) :
    IsOpenEmbedding F.openExteriorEmbedding :=
  (isOpenEmbedding_iff _).2
    ⟨F.isClosedEmbedding_exteriorEmbedding.isEmbedding.comp (IsEmbedding.inclusion _), by
      rw [range_openExteriorEmbedding]
      exact (isClosed_iUnion_of_finite fun i ↦
        (F.isClosedEmbedding_solidTorusEmbedding i).isClosed_range).isOpen_compl⟩

/-- Transporting a link Dehn filling along `e : Y ≃ₜ Y'` composes `openExteriorEmbedding` with
`e`. -/
@[simp]
theorem transHomeomorph_openExteriorEmbedding (F : LinkDehnFilling h s Y) {Y' : Type*}
    [TopologicalSpace Y'] (e : Y ≃ₜ Y') :
    (F.transHomeomorph e).openExteriorEmbedding = e ∘ F.openExteriorEmbedding := by
  ext x; simp

end OpenExteriorEmbedding

end LinkDehnFilling

namespace IsSolidTorusLinkNeighborhood

variable {ι : Type*} [Finite ι] {X : Type} [TopologicalSpace X] [T2Space X]
  {f : ι → Circle → X} {Φ : ι → SolidTorus → X}

/-- In the trivial meridian link filling `h.meridianDehnFilling`, the open link exterior is
embedded by `Subtype.val`. -/
@[simp]
theorem meridianDehnFilling_openExteriorEmbedding (h : IsSolidTorusLinkNeighborhood f Φ) :
    h.meridianDehnFilling.openExteriorEmbedding = Subtype.val := by
  ext x; simp

end IsSolidTorusLinkNeighborhood

namespace LinkDehnFilling

section Orientation

variable {ι : Type*} [Finite ι] {X : Type} [TopologicalSpace X] [T2Space X]
  {f : ι → Circle → X} {Φ : ι → SolidTorus → X}
  {h : IsSolidTorusLinkNeighborhood f Φ}
  {s : ∀ i, Slope (h.neighborhood i).framedBoundaryTorus.H}
  {Y : Type} [TopologicalSpace Y] [T2Space Y]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E X] [ChartedSpace E Y] {d : ℕ}

/-- A homological orientation `oY` on the filled space `Y` of a finite link Dehn filling `F` is
**compatible** with a homological orientation `o` on the ambient space `X` when `oY` and `o` pull
back to the same orientation on `h.openLinkExterior` along
`F.isOpenEmbedding_openExteriorEmbedding` and `h.openLinkExterior.isOpenEmbedding'`. -/
def IsOrientationCompatible (F : LinkDehnFilling h s Y) (o : HomologicalOrientation X E d)
    (oY : HomologicalOrientation Y E d) : Prop :=
  oY.comap F.isOpenEmbedding_openExteriorEmbedding = o.comap h.openLinkExterior.isOpenEmbedding'

/-- Unfolding characterization of `LinkDehnFilling.IsOrientationCompatible`. -/
@[grind =]
theorem isOrientationCompatible_iff (F : LinkDehnFilling h s Y)
    (o : HomologicalOrientation X E d) (oY : HomologicalOrientation Y E d) :
    F.IsOrientationCompatible o oY ↔
      oY.comap F.isOpenEmbedding_openExteriorEmbedding =
        o.comap h.openLinkExterior.isOpenEmbedding' := by rfl

/-- At a point `x : h.openLinkExterior`, an orientation `oY` compatible with `o` agrees with `o x`
under the local-orientation equivalences induced by `F.isOpenEmbedding_openExteriorEmbedding` and
`h.openLinkExterior.isOpenEmbedding'`. -/
theorem IsOrientationCompatible.apply_openExteriorEmbedding {F : LinkDehnFilling h s Y}
    {o : HomologicalOrientation X E d} {oY : HomologicalOrientation Y E d}
    (hF : F.IsOrientationCompatible o oY) (x : h.openLinkExterior) :
    oY (F.openExteriorEmbedding x) =
      F.isOpenEmbedding_openExteriorEmbedding.localOrientationEquiv x d
        ((h.openLinkExterior.isOpenEmbedding'.localOrientationEquiv x d).symm (o x)) := by
  rw [← HomologicalOrientation.localOrientationEquiv_comap_apply oY
    F.isOpenEmbedding_openExteriorEmbedding x,
    (isOrientationCompatible_iff F o oY).1 hF,
    HomologicalOrientation.comap_apply]

/-- **Uniqueness of compatible orientations for link fillings**: on a connected filled space `Y`,
any two orientations compatible with the same ambient orientation `o` coincide whenever
`h.openLinkExterior` contains a point `x`. -/
theorem IsOrientationCompatible.unique [ConnectedSpace Y] {F : LinkDehnFilling h s Y}
    {o : HomologicalOrientation X E d} {oY oY' : HomologicalOrientation Y E d}
    (hF : F.IsOrientationCompatible o oY) (hF' : F.IsOrientationCompatible o oY')
    (x : h.openLinkExterior) : oY = oY' :=
  HomologicalOrientation.eq_of_apply_eq (x := F.openExteriorEmbedding x)
    (by rw [hF.apply_openExteriorEmbedding, hF'.apply_openExteriorEmbedding])

/-- Simultaneous orientation reversal on `X` and `Y` preserves orientation compatibility. -/
@[simp]
theorem isOrientationCompatible_neg_iff (F : LinkDehnFilling h s Y)
    (o : HomologicalOrientation X E d) (oY : HomologicalOrientation Y E d) :
    F.IsOrientationCompatible (-o) (-oY) ↔ F.IsOrientationCompatible o oY := by
  simp only [isOrientationCompatible_iff, HomologicalOrientation.comap_neg, neg_inj]

/-- Transporting `F` along a homeomorphism `e : Y ≃ₜ Y'` makes `oY'` compatible with `o` if and
only if `oY'.comap e.isOpenEmbedding` is compatible with `o` for `F`. -/
theorem isOrientationCompatible_transHomeomorph_iff (F : LinkDehnFilling h s Y) {Y' : Type}
    [TopologicalSpace Y'] [T2Space Y'] [ChartedSpace E Y'] (e : Y ≃ₜ Y')
    (o : HomologicalOrientation X E d) (oY' : HomologicalOrientation Y' E d) :
    (F.transHomeomorph e).IsOrientationCompatible o oY' ↔
      F.IsOrientationCompatible o (oY'.comap e.isOpenEmbedding) := by
  rw [isOrientationCompatible_iff, isOrientationCompatible_iff,
    HomologicalOrientation.comap_comap,
    oY'.comap_congr (F.transHomeomorph e).isOpenEmbedding_openExteriorEmbedding
      (e.isOpenEmbedding.comp F.isOpenEmbedding_openExteriorEmbedding)
      (F.transHomeomorph_openExteriorEmbedding e)]

end Orientation

end LinkDehnFilling

namespace IsSolidTorusLinkNeighborhood

variable {ι : Type*} [Finite ι] {X : Type} [TopologicalSpace X] [T2Space X]
  {f : ι → Circle → X} {Φ : ι → SolidTorus → X}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E X] {d : ℕ}

/-- The trivial meridian link filling `h.meridianDehnFilling` carries every ambient homological
orientation `o` on `X` as a compatible orientation. -/
theorem isOrientationCompatible_meridianDehnFilling (h : IsSolidTorusLinkNeighborhood f Φ)
    (o : HomologicalOrientation X E d) : h.meridianDehnFilling.IsOrientationCompatible o o :=
  o.comap_congr _ _ h.meridianDehnFilling_openExteriorEmbedding

end IsSolidTorusLinkNeighborhood

namespace DehnFilling

section UniqueComponent

variable {ι : Type*} [Unique ι] {X : Type} [TopologicalSpace X] [T2Space X]
  {f : ι → Circle → X} {Φ : ι → SolidTorus → X}
  (h : IsSolidTorusLinkNeighborhood f Φ)
  {s : ∀ i, Slope (h.neighborhood i).framedBoundaryTorus.H}
  {Y : Type} [TopologicalSpace Y] [T2Space Y]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E X] [ChartedSpace E Y] {d : ℕ}

/-- For a one-component link (`[Unique ι]`), orientation compatibility of `F.toLinkDehnFilling h`
is equivalent to knot-filling orientation compatibility `F.IsOrientationCompatible o oY`. -/
@[simp]
theorem isOrientationCompatible_toLinkDehnFilling_iff
    (F : DehnFilling (h.neighborhood default) (s default) Y)
    (o : HomologicalOrientation X E d) (oY : HomologicalOrientation Y E d) :
    (F.toLinkDehnFilling h).IsOrientationCompatible o oY ↔ F.IsOrientationCompatible o oY := by
  have hopen : (h.openLinkExterior : Set X) = (h.neighborhood default).openExterior := by
    rw [h.coe_openLinkExterior, (h.neighborhood default).coe_openExterior]
    exact congrArg compl (iUnion_eq_const fun i ↦
      congrArg (range ∘ Φ) (Subsingleton.elim i default))
  let e : h.openLinkExterior ≃ₜ (h.neighborhood default).openExterior := Homeomorph.setCongr hopen
  have he_emb : (F.toLinkDehnFilling h).openExteriorEmbedding = F.openExteriorEmbedding ∘ e := by
    ext x
    simp only [LinkDehnFilling.openExteriorEmbedding_apply,
      toLinkDehnFilling_exteriorEmbedding_apply, openExteriorEmbedding_apply, comp_apply]
    rfl
  have he_inc : (Subtype.val : h.openLinkExterior → X) = Subtype.val ∘ e := funext fun _ ↦ rfl
  rw [LinkDehnFilling.isOrientationCompatible_iff, DehnFilling.isOrientationCompatible_iff,
    oY.comap_congr (F.toLinkDehnFilling h).isOpenEmbedding_openExteriorEmbedding
      (F.isOpenEmbedding_openExteriorEmbedding.comp e.isOpenEmbedding) he_emb,
    o.comap_congr h.openLinkExterior.isOpenEmbedding'
      ((h.neighborhood default).openExterior.isOpenEmbedding'.comp e.isOpenEmbedding) he_inc,
    ← HomologicalOrientation.comap_comap oY F.isOpenEmbedding_openExteriorEmbedding
      e.isOpenEmbedding,
    ← HomologicalOrientation.comap_comap o
      (h.neighborhood default).openExterior.isOpenEmbedding' e.isOpenEmbedding]
  refine ⟨fun hEq ↦ ?_, fun hEq ↦ congrArg (HomologicalOrientation.comap · e.isOpenEmbedding) hEq⟩
  simpa only [HomologicalOrientation.comap_symm_comap] using
    congrArg (HomologicalOrientation.comap · e.symm.isOpenEmbedding) hEq

end UniqueComponent

end DehnFilling

section OrientationNonVacuity

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

/-- **Non-vacuity and non-degeneracy witness for `LinkDehnFilling.IsOrientationCompatible`**: the
two-component Whitehead link `whiteheadLink` in $S^3$ admits a disjoint solid-torus link
neighbourhood `h` with nonempty `openLinkExterior` and a degree-$3$ homological orientation `o` on
$S^3$ such that `h.meridianDehnFilling.IsOrientationCompatible o o` holds while
`¬ h.meridianDehnFilling.IsOrientationCompatible o (-o)`. -/
theorem exists_whiteheadLink_isOrientationCompatible_and_not :
    ∃ (Φ : Fin 2 → SolidTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (h : IsSolidTorusLinkNeighborhood (fun i ↦ whiteheadLink i) Φ)
      (o : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (EuclideanSpace ℝ (Fin 3)) 3),
      Nonempty h.openLinkExterior ∧
        h.meridianDehnFilling.IsOrientationCompatible o o ∧
        ¬ h.meridianDehnFilling.IsOrientationCompatible o (-o) := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    simplyConnectedSpace_sphere_euclideanSpace (by decide : 2 ≤ 3)
  obtain ⟨Φ, h₀⟩ := whiteheadLink.exists_isSolidTorusLinkNeighborhood_sphere
  let h := h₀.comp_halve
  obtain ⟨o⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace
    (M := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (E := EuclideanSpace ℝ (Fin 3))
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
  have hx : Φ 0 (SolidTorus.boundaryInclusion (1, 1)) ∈ h.openLinkExterior := by
    rw [h.mem_openLinkExterior]
    rintro i ⟨p, hp⟩
    fin_cases i
    · have hnorm := congrArg (fun q : SolidTorus ↦ ‖(q.1 : ℂ)‖)
        ((h₀.neighborhood 0).isEmbedding.injective hp)
      simp only [SolidTorus.coe_halve_fst, SolidTorus.coe_boundaryInclusion_fst, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹), Circle.norm_coe] at hnorm
      linarith [mem_closedBall_zero_iff.mp p.1.property]
    · exact (h₀.pairwiseDisjoint_range (by decide : (1 : Fin 2) ≠ 0)).ne_of_mem
        (mem_range_self (SolidTorus.halve p))
        (mem_range_self (SolidTorus.boundaryInclusion (1, 1))) hp
  let x₀ : h.openLinkExterior := ⟨Φ 0 (SolidTorus.boundaryInclusion (1, 1)), hx⟩
  have hpos : h.meridianDehnFilling.IsOrientationCompatible o o :=
    h.isOrientationCompatible_meridianDehnFilling o
  exact ⟨fun i ↦ Φ i ∘ SolidTorus.halve, h, o, ⟨x₀⟩, hpos, fun hneg ↦
    HomologicalOrientation.neg_ne (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) o
      (hneg.unique hpos x₀)⟩

end OrientationNonVacuity

/-! ### 2. Componentwise solid-torus homeomorphisms, isotopy invariance, and slope uniqueness -/

namespace LinkDehnFilling

section HomeomorphOfSolidTorus

variable {ι : Type*} {X : Type} [TopologicalSpace X] [T2Space X]
  {f : ι → Circle → X} {Φ : ι → SolidTorus → X}
  {h : IsSolidTorusLinkNeighborhood f Φ}
  {s s' : ∀ i, Slope (h.neighborhood i).framedBoundaryTorus.H}
  {Y Y' : Type*} [TopologicalSpace Y] [TopologicalSpace Y']

private theorem symm_apply_boundaryInclusion (F : LinkDehnFilling h s Y)
    (F' : LinkDehnFilling h s' Y') {ψ : ι → SolidTorus ≃ₜ SolidTorus}
    (hψ : ∀ i q, ψ i (SolidTorus.boundaryInclusion q) =
      SolidTorus.boundaryInclusion ((F'.gluing i).symm (F.gluing i q)))
    (i : ι) (q : Circle × Circle) :
    (ψ i).symm (SolidTorus.boundaryInclusion q) =
      SolidTorus.boundaryInclusion ((F.gluing i).symm (F'.gluing i q)) := by
  rw [Homeomorph.symm_apply_eq, hψ, Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply]

variable [Finite ι]

private def descOfSolidTorus (F : LinkDehnFilling h s Y) (F' : LinkDehnFilling h s' Y')
    (ψ : ι → SolidTorus ≃ₜ SolidTorus)
    (hψ : ∀ i q, ψ i (SolidTorus.boundaryInclusion q) =
      SolidTorus.boundaryInclusion ((F'.gluing i).symm (F.gluing i q))) : C(Y, Y') :=
  F.desc ⟨_, F'.isClosedEmbedding_exteriorEmbedding.continuous⟩
    (fun i ↦ ⟨_, (F'.isClosedEmbedding_solidTorusEmbedding i).continuous.comp (ψ i).continuous⟩)
    fun i q ↦ by
      simp only [ContinuousMap.coe_mk, comp_apply, hψ,
        ← F'.exteriorEmbedding_exteriorBoundaryInclusion, Homeomorph.apply_symm_apply]

private theorem descOfSolidTorus_comp (F : LinkDehnFilling h s Y) (F' : LinkDehnFilling h s' Y')
    (ψ : ι → SolidTorus ≃ₜ SolidTorus)
    (hψ : ∀ i q, ψ i (SolidTorus.boundaryInclusion q) =
      SolidTorus.boundaryInclusion ((F'.gluing i).symm (F.gluing i q))) (y : Y) :
    descOfSolidTorus F' F (fun i ↦ (ψ i).symm) (symm_apply_boundaryInclusion F F' hψ)
      (descOfSolidTorus F F' ψ hψ y) = y := by
  refine DFunLike.congr_fun (F.hom_ext
    (φ := (descOfSolidTorus F' F (fun i ↦ (ψ i).symm)
      (symm_apply_boundaryInclusion F F' hψ)).comp (descOfSolidTorus F F' ψ hψ))
    (ψ := ContinuousMap.id Y) (fun x ↦ ?_) (fun i p ↦ ?_)) y <;>
  simp [descOfSolidTorus]

/-- **Link fillings with gluings related componentwise over the solid tori are homeomorphic.** For
finitely many components, if each boundary-torus transition `(F'.gluing i).symm ∘ F.gluing i`
extends to a self-homeomorphism `ψ i` of `SolidTorus`, then `Y` and `Y'` are homeomorphic by a
map matching the exterior embeddings and applying `ψ i` on the `i`-th filling solid torus. -/
def homeomorphOfSolidTorus (F : LinkDehnFilling h s Y) (F' : LinkDehnFilling h s' Y')
    (ψ : ι → SolidTorus ≃ₜ SolidTorus)
    (hψ : ∀ i q, ψ i (SolidTorus.boundaryInclusion q) =
      SolidTorus.boundaryInclusion ((F'.gluing i).symm (F.gluing i q))) : Y ≃ₜ Y' where
  toFun := descOfSolidTorus F F' ψ hψ
  invFun := descOfSolidTorus F' F (fun i ↦ (ψ i).symm) (symm_apply_boundaryInclusion F F' hψ)
  left_inv := descOfSolidTorus_comp F F' ψ hψ
  right_inv y := by
    simpa only [Homeomorph.symm_symm] using descOfSolidTorus_comp F' F (fun i ↦ (ψ i).symm)
      (symm_apply_boundaryInclusion F F' hψ) y
  continuous_toFun := (descOfSolidTorus F F' ψ hψ).continuous
  continuous_invFun := (descOfSolidTorus F' F (fun i ↦ (ψ i).symm) _).continuous

/-- `homeomorphOfSolidTorus` intertwines the link exterior embeddings of `F` and `F'`. -/
@[simp]
theorem homeomorphOfSolidTorus_exteriorEmbedding (F : LinkDehnFilling h s Y)
    (F' : LinkDehnFilling h s' Y') (ψ : ι → SolidTorus ≃ₜ SolidTorus)
    (hψ : ∀ i q, ψ i (SolidTorus.boundaryInclusion q) =
      SolidTorus.boundaryInclusion ((F'.gluing i).symm (F.gluing i q))) (x : linkExterior Φ) :
    homeomorphOfSolidTorus F F' ψ hψ (F.exteriorEmbedding x) = F'.exteriorEmbedding x := by
  change descOfSolidTorus F F' ψ hψ (F.exteriorEmbedding x) = F'.exteriorEmbedding x
  simp [descOfSolidTorus]

/-- `homeomorphOfSolidTorus` acts as `ψ i` on the `i`-th filling solid torus. -/
@[simp]
theorem homeomorphOfSolidTorus_solidTorusEmbedding (F : LinkDehnFilling h s Y)
    (F' : LinkDehnFilling h s' Y') (ψ : ι → SolidTorus ≃ₜ SolidTorus)
    (hψ : ∀ i q, ψ i (SolidTorus.boundaryInclusion q) =
      SolidTorus.boundaryInclusion ((F'.gluing i).symm (F.gluing i q))) (i : ι) (p : SolidTorus) :
    homeomorphOfSolidTorus F F' ψ hψ (F.solidTorusEmbedding i p) =
      F'.solidTorusEmbedding i (ψ i p) := by
  change descOfSolidTorus F F' ψ hψ (F.solidTorusEmbedding i p) =
    F'.solidTorusEmbedding i (ψ i p)
  simp [descOfSolidTorus]

/-- **Link Dehn fillings with componentwise isotopic gluings are homeomorphic.** For finitely many
components, if `F.gluing i` is isotopic to `F'.gluing i` for every `i`, then `Y` and `Y'` are
homeomorphic by a map matching the exterior embeddings. -/
theorem exists_homeomorph_of_isotopic (F : LinkDehnFilling h s Y) (F' : LinkDehnFilling h s' Y')
    (hFF' : ∀ i, Isotopic (F.gluing i).toContinuousMap (F'.gluing i).toContinuousMap) :
    ∃ e : Y ≃ₜ Y', ∀ x, e (F.exteriorEmbedding x) = F'.exteriorEmbedding x := by
  have hex (i : ι) :=
    SolidTorus.exists_homeomorph_boundaryInclusion_symm_apply_of_isotopic (hFF' i).symm
  choose ψ hψ using hex
  exact ⟨homeomorphOfSolidTorus F F' ψ hψ, homeomorphOfSolidTorus_exteriorEmbedding F F' ψ hψ⟩

/-- **Link Dehn fillings with gluings componentwise isotopic to matrix gluings depend only on the
slopes.** For finitely many components, two fillings of `linkExterior Φ` along the same slope
family `s`, whose gluings are componentwise isotopic to `GL (Fin 2) ℤ` monomial torus
homeomorphisms, are homeomorphic by a map matching the exterior embeddings. -/
theorem exists_homeomorph_of_isotopic_torusHomeomorph (F : LinkDehnFilling h s Y)
    (F' : LinkDehnFilling h s Y') {A A' : ι → GL (Fin 2) ℤ}
    (hA : ∀ i, Isotopic (F.gluing i).toContinuousMap (A i).torusHomeomorph.toContinuousMap)
    (hA' : ∀ i,
      Isotopic (F'.gluing i).toContinuousMap (A' i).torusHomeomorph.toContinuousMap) :
    ∃ e : Y ≃ₜ Y', ∀ x, e (F.exteriorEmbedding x) = F'.exteriorEmbedding x := by
  have hex (i : ι) : ∃ ψ : SolidTorus ≃ₜ SolidTorus, ∀ q, ψ (SolidTorus.boundaryInclusion q) =
      SolidTorus.boundaryInclusion ((F'.gluing i).symm (F.gluing i q)) := by
    have hslope :
        (h.neighborhood i).fillingSlope (A i).torusHomeomorph =
          (h.neighborhood i).fillingSlope (A' i).torusHomeomorph := by
      rw [← (h.neighborhood i).fillingSlope_eq_of_homotopic (hA i).homotopic,
        ← (h.neighborhood i).fillingSlope_eq_of_homotopic (hA' i).homotopic,
        F.fillingSlope_gluing, F'.fillingSlope_gluing]
    obtain ⟨ψ₁, hψ₁⟩ :=
      SolidTorus.exists_homeomorph_boundaryInclusion_symm_apply_of_isotopic (hA' i)
    obtain ⟨ψ₂, hψ₂⟩ :=
      (h.neighborhood i).exists_homeomorph_boundaryInclusion_symm_apply_of_fillingSlope_eq hslope
    obtain ⟨ψ₃, hψ₃⟩ :=
      SolidTorus.exists_homeomorph_boundaryInclusion_symm_apply_of_isotopic (hA i).symm
    refine ⟨ψ₃.trans (ψ₂.trans ψ₁), fun q ↦ ?_⟩
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, hψ₃, hψ₂, hψ₁,
      Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  choose ψ hψ using hex
  exact ⟨homeomorphOfSolidTorus F F' ψ hψ, homeomorphOfSolidTorus_exteriorEmbedding F F' ψ hψ⟩

/-- **All-meridian (`∞`) link surgery.** For finitely many components, a link Dehn filling along
the meridian slope of every component whose gluings are componentwise isotopic to `GL (Fin 2) ℤ`
monomial torus homeomorphisms is homeomorphic to the ambient space `X`. -/
theorem nonempty_homeomorph_of_fillingSlope_meridian
    (F : LinkDehnFilling h (fun i ↦ (h.neighborhood i).framedBoundaryTorus.meridian) Y)
    {A : ι → GL (Fin 2) ℤ}
    (hA : ∀ i,
      Isotopic (F.gluing i).toContinuousMap (A i).torusHomeomorph.toContinuousMap) :
    Nonempty (Y ≃ₜ X) := by
  have h₁ (i : ι) : Isotopic
      (h.meridianDehnFilling.gluing i).toContinuousMap
      (1 : GL (Fin 2) ℤ).torusHomeomorph.toContinuousMap := by
    rw [IsSolidTorusLinkNeighborhood.meridianDehnFilling_gluing,
      Matrix.GeneralLinearGroup.torusHomeomorph_one]
    exact Isotopic.refl _ (Homeomorph.refl _).isEmbedding
  obtain ⟨e, -⟩ := F.exists_homeomorph_of_isotopic_torusHomeomorph h.meridianDehnFilling hA h₁
  exact ⟨e⟩

end HomeomorphOfSolidTorus

end LinkDehnFilling

end TauCeti

/-! ### 3. Conditional Dehn--Nielsen--Baer upgrade for torus gluings and slope uniqueness -/

namespace Homeomorph.TorusDehnNielsenBaerProperty

/-- Under `Homeomorph.TorusDehnNielsenBaerProperty`, every self-homeomorphism `g` of
`Circle × Circle` is isotopic (through topological embeddings) to the monomial homeomorphism
`(Homeomorph.torusMatrixHom g).torusHomeomorph` of its homotopy matrix. -/
theorem isotopic_torusMatrixHom (hDNB : Homeomorph.TorusDehnNielsenBaerProperty)
    (g : Circle × Circle ≃ₜ Circle × Circle) :
    TauCeti.Isotopic g.toContinuousMap
      (Homeomorph.torusMatrixHom g).torusHomeomorph.toContinuousMap := by
  have hmk : Homeomorph.MappingClassGroup.mk g =
      Homeomorph.MappingClassGroup.mk (Homeomorph.torusMatrixHom g).torusHomeomorph :=
    hDNB.bijective_torusGLHom.1 (by simp)
  obtain ⟨Φ, hΦ⟩ := Homeomorph.MappingClassGroup.mk_eq_mk_iff.1 hmk
  have hfinal : Φ.final.comp
      (Homeomorph.torusMatrixHom g).torusHomeomorph.toContinuousMap =
      g.toContinuousMap :=
    ContinuousMap.ext fun x ↦ by
      rw [ContinuousMap.comp_apply, ← TauCeti.AmbientIsotopy.finalHomeomorph_apply, hΦ,
        Homeomorph.mul_apply, Homeomorph.inv_def]
      change g ((Homeomorph.torusMatrixHom g).torusHomeomorph.symm
        ((Homeomorph.torusMatrixHom g).torusHomeomorph x)) = g x
      rw [Homeomorph.symm_apply_apply]
  exact (hfinal ▸ Φ.isotopic (Homeomorph.torusMatrixHom g).torusHomeomorph.isEmbedding).symm

end Homeomorph.TorusDehnNielsenBaerProperty

namespace TauCeti

namespace DehnFilling

variable {X : Type} [TopologicalSpace X] [T2Space X] {f : Circle → X} {Φ : SolidTorus → X}
  {h : IsSolidTorusNeighborhood f Φ} {s : Slope h.framedBoundaryTorus.H}
  {Y Y' : Type*} [TopologicalSpace Y] [TopologicalSpace Y']

/-- **Slope uniqueness of knot Dehn fillings under torus Dehn--Nielsen--Baer.** Assuming
`Homeomorph.TorusDehnNielsenBaerProperty`, any two Dehn fillings of `knotExterior` along the same
slope `s` are homeomorphic by a map matching the exterior embeddings, with no matrix-isotopy
assumptions on their gluings. -/
theorem exists_homeomorph_of_torusDehnNielsenBaer
    (hDNB : Homeomorph.TorusDehnNielsenBaerProperty)
    (F : DehnFilling h s Y) (F' : DehnFilling h s Y') :
    ∃ e : Y ≃ₜ Y', ∀ x, e (F.exteriorEmbedding x) = F'.exteriorEmbedding x :=
  F.exists_homeomorph_of_isotopic_torusHomeomorph F'
    (hDNB.isotopic_torusMatrixHom F.gluing) (hDNB.isotopic_torusMatrixHom F'.gluing)

/-- **Unconditional `∞`-surgery on a knot under torus Dehn--Nielsen--Baer.** Assuming
`Homeomorph.TorusDehnNielsenBaerProperty`, every Dehn filling of `knotExterior` along the meridian
slope is homeomorphic to the ambient space `X`. -/
theorem nonempty_homeomorph_meridian_of_torusDehnNielsenBaer
    (hDNB : Homeomorph.TorusDehnNielsenBaerProperty)
    (F : DehnFilling h h.framedBoundaryTorus.meridian Y) :
    Nonempty (Y ≃ₜ X) :=
  F.nonempty_homeomorph_of_fillingSlope_meridian (hDNB.isotopic_torusMatrixHom F.gluing)

end DehnFilling

namespace LinkDehnFilling

variable {ι : Type*} [Finite ι] {X : Type} [TopologicalSpace X] [T2Space X]
  {f : ι → Circle → X} {Φ : ι → SolidTorus → X}
  {h : IsSolidTorusLinkNeighborhood f Φ}
  {s : ∀ i, Slope (h.neighborhood i).framedBoundaryTorus.H}
  {Y Y' : Type*} [TopologicalSpace Y] [TopologicalSpace Y']

/-- **Slope uniqueness of link Dehn fillings under torus Dehn--Nielsen--Baer.** For finitely many
components, assuming `Homeomorph.TorusDehnNielsenBaerProperty`, any two link Dehn fillings along
the same slope family `s` are homeomorphic by a map matching the exterior embeddings. -/
theorem exists_homeomorph_of_torusDehnNielsenBaer
    (hDNB : Homeomorph.TorusDehnNielsenBaerProperty)
    (F : LinkDehnFilling h s Y) (F' : LinkDehnFilling h s Y') :
    ∃ e : Y ≃ₜ Y', ∀ x, e (F.exteriorEmbedding x) = F'.exteriorEmbedding x :=
  F.exists_homeomorph_of_isotopic_torusHomeomorph F'
    (fun i ↦ hDNB.isotopic_torusMatrixHom (F.gluing i))
    (fun i ↦ hDNB.isotopic_torusMatrixHom (F'.gluing i))

/-- **Unconditional all-meridian (`∞`) link surgery under torus Dehn--Nielsen--Baer.** For finitely
many components, assuming `Homeomorph.TorusDehnNielsenBaerProperty`, every link Dehn filling along
the meridian slopes of all components is homeomorphic to the ambient space `X`. -/
theorem nonempty_homeomorph_meridian_of_torusDehnNielsenBaer
    (hDNB : Homeomorph.TorusDehnNielsenBaerProperty)
    (F : LinkDehnFilling h (fun i ↦ (h.neighborhood i).framedBoundaryTorus.meridian) Y) :
    Nonempty (Y ≃ₜ X) :=
  F.nonempty_homeomorph_of_fillingSlope_meridian
    (fun i ↦ hDNB.isotopic_torusMatrixHom (F.gluing i))

end LinkDehnFilling

/-! ### 4. Meridian-filling (`∞`-surgery) component deletion -/

namespace IsSolidTorusLinkNeighborhood

section ComplSublink

variable {ι X : Type*} [TopologicalSpace X] {f : ι → Circle → X} {Φ : ι → SolidTorus → X}

/-- Restricting a solid-torus link neighbourhood `h` to `{j : ι // j ≠ i₀}` yields the solid-torus
link neighbourhood of the complementary sublink obtained by deleting component `i₀`. -/
theorem complSublink (h : IsSolidTorusLinkNeighborhood f Φ) (i₀ : ι) :
    IsSolidTorusLinkNeighborhood (fun j : {j : ι // j ≠ i₀} ↦ f j.val)
      (fun j : {j : ι // j ≠ i₀} ↦ Φ j.val) where
  neighborhood j := h.neighborhood j.val
  pairwiseDisjoint_range _ _ hj := h.pairwiseDisjoint_range (Subtype.coe_ne_coe.2 hj)

/-- **Exterior of the complementary sublink.** Deleting component `i₀` from a solid-torus link
neighbourhood `h` enlarges `linkExterior Φ` by adding back the `i₀`-th closed solid torus
`range (Φ i₀)` (requiring neither `[Finite ι]` nor `[T2Space X]`). -/
theorem linkExterior_complSublink (h : IsSolidTorusLinkNeighborhood f Φ) (i₀ : ι) :
    linkExterior (fun j : {j : ι // j ≠ i₀} ↦ Φ j.val) = linkExterior Φ ∪ range (Φ i₀) := by
  ext x
  simp only [mem_linkExterior, Subtype.forall, mem_union, mem_range]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · by_cases hi₀ : x ∈ Φ i₀ '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1}
    · rcases hi₀ with ⟨p, -, rfl⟩; exact Or.inr ⟨p, rfl⟩
    · refine Or.inl fun i ↦ ?_
      by_cases hi : i = i₀
      exacts [hi ▸ hi₀, hx i hi]
  · rintro (hx | ⟨p, rfl⟩) j hj
    · exact hx j
    · exact fun hjmem ↦ (h.pairwiseDisjoint_range hj).ne_of_mem
        (image_subset_range _ _ hjmem) (mem_range_self p) rfl

/-- The natural inclusion `linkExterior Φ → linkExterior (fun j : {j : ι // j ≠ i₀} ↦ Φ j.1)`. -/
def complSublinkExteriorInclusion (h : IsSolidTorusLinkNeighborhood f Φ) (i₀ : ι) :
    linkExterior Φ → linkExterior (fun j : {j : ι // j ≠ i₀} ↦ Φ j.val) :=
  inclusion (by rw [h.linkExterior_complSublink i₀]; exact subset_union_left)

/-- Definitional unfolding of
`TauCeti.IsSolidTorusLinkNeighborhood.complSublinkExteriorInclusion`. -/
theorem complSublinkExteriorInclusion_def (h : IsSolidTorusLinkNeighborhood f Φ) (i₀ : ι) :
    h.complSublinkExteriorInclusion i₀ =
      inclusion (by rw [h.linkExterior_complSublink i₀]; exact subset_union_left) := by rfl

/-- `complSublinkExteriorInclusion` preserves the underlying ambient point in `X`. -/
@[simp, grind =]
theorem coe_complSublinkExteriorInclusion_apply (h : IsSolidTorusLinkNeighborhood f Φ) (i₀ : ι)
    (x : linkExterior Φ) :
    ((h.complSublinkExteriorInclusion i₀ x :
      linkExterior (fun j : {j : ι // j ≠ i₀} ↦ Φ j.val)) : X) = x := by rfl

/-- `complSublinkExteriorInclusion` is a closed embedding of `linkExterior Φ` into the exterior of
the complementary sublink. -/
theorem isClosedEmbedding_complSublinkExteriorInclusion
    (h : IsSolidTorusLinkNeighborhood f Φ) (i₀ : ι) :
    IsClosedEmbedding (h.complSublinkExteriorInclusion i₀) :=
  (h.complSublink i₀).isClosed_linkExterior.isClosedEmbedding_subtypeVal.of_comp_iff.1
    h.isClosed_linkExterior.isClosedEmbedding_subtypeVal

/-- The natural map `SolidTorus → linkExterior (fun j : {j : ι // j ≠ i₀} ↦ Φ j.1)` parametrizing
`range (Φ i₀)` inside the exterior of the complementary sublink. -/
def complSublinkTorusInclusion (h : IsSolidTorusLinkNeighborhood f Φ) (i₀ : ι) (p : SolidTorus) :
    linkExterior (fun j : {j : ι // j ≠ i₀} ↦ Φ j.val) :=
  ⟨Φ i₀ p, by rw [h.linkExterior_complSublink i₀]; exact Or.inr (mem_range_self p)⟩

/-- Definitional unfolding of `TauCeti.IsSolidTorusLinkNeighborhood.complSublinkTorusInclusion`. -/
theorem complSublinkTorusInclusion_def (h : IsSolidTorusLinkNeighborhood f Φ) (i₀ : ι)
    (p : SolidTorus) :
    h.complSublinkTorusInclusion i₀ p =
      ⟨Φ i₀ p, by rw [h.linkExterior_complSublink i₀]; exact Or.inr (mem_range_self p)⟩ := by rfl

/-- As a point of `X`, `h.complSublinkTorusInclusion i₀ p` equals `Φ i₀ p`. -/
@[simp, grind =]
theorem coe_complSublinkTorusInclusion_apply (h : IsSolidTorusLinkNeighborhood f Φ) (i₀ : ι)
    (p : SolidTorus) :
    ((h.complSublinkTorusInclusion i₀ p :
      linkExterior (fun j : {j : ι // j ≠ i₀} ↦ Φ j.val)) : X) = Φ i₀ p := by rfl

/-- In a Hausdorff ambient space `X`, `complSublinkTorusInclusion` is a closed embedding of
`SolidTorus` into the exterior of the complementary sublink. -/
theorem isClosedEmbedding_complSublinkTorusInclusion [T2Space X]
    (h : IsSolidTorusLinkNeighborhood f Φ) (i₀ : ι) :
    IsClosedEmbedding (h.complSublinkTorusInclusion i₀) :=
  (h.complSublink i₀).isClosed_linkExterior.isClosedEmbedding_subtypeVal.of_comp_iff.1
    (h.neighborhood i₀).isClosedEmbedding

/-- The exterior of the complementary sublink is covered by `complSublinkExteriorInclusion` and
`complSublinkTorusInclusion`. -/
theorem range_complSublinkExteriorInclusion_union_range
    (h : IsSolidTorusLinkNeighborhood f Φ) (i₀ : ι) :
    range (h.complSublinkExteriorInclusion i₀) ∪
      range (h.complSublinkTorusInclusion i₀) = univ := by
  rw [eq_univ_iff_forall]; intro w
  rcases (h.linkExterior_complSublink i₀ ▸ w.property : (w : X) ∈ linkExterior Φ ∪ range
      (Φ i₀)) with
    hw | ⟨p, hp⟩
  exacts [Or.inl ⟨⟨w, hw⟩, Subtype.ext rfl⟩, Or.inr ⟨p, Subtype.ext hp⟩]

end ComplSublink

end IsSolidTorusLinkNeighborhood

namespace LinkDehnFilling

section DeleteComponent

private theorem isClosedEmbedding_glueClosedEmbeddings
    {X₁ X₂ W Y : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    [TopologicalSpace W] [TopologicalSpace Y]
    {i : X₁ → W} {j : X₂ → W} (hi : IsClosedEmbedding i) (hj : IsClosedEmbedding j)
    (hij : range i ∪ range j = univ)
    {a : C(X₁, Y)} {b : C(X₂, Y)} (ha : IsClosedEmbedding a) (hb : IsClosedEmbedding b)
    (hab : ∀ x p, i x = j p → a x = b p)
    (hinter : ∀ x p, a x = b p → i x = j p) :
    IsClosedEmbedding (ContinuousMap.glueClosedEmbeddings a b hi hj hij hab) := by
  let g := ContinuousMap.glueClosedEmbeddings a b hi hj hij hab
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap g.continuous ?_ ?_
  · intro w₁ w₂ hw
    obtain ⟨x₁, rfl⟩ | ⟨p₁, rfl⟩ := hij.symm ▸ mem_univ w₁ <;>
    obtain ⟨x₂, rfl⟩ | ⟨p₂, rfl⟩ := hij.symm ▸ mem_univ w₂
    · simp only [ContinuousMap.glueClosedEmbeddings_apply_left] at hw
      exact congrArg i (ha.injective hw)
    · simp only [ContinuousMap.glueClosedEmbeddings_apply_left,
        ContinuousMap.glueClosedEmbeddings_apply_right] at hw
      exact hinter x₁ p₂ hw
    · simp only [ContinuousMap.glueClosedEmbeddings_apply_left,
        ContinuousMap.glueClosedEmbeddings_apply_right] at hw
      exact (hinter x₂ p₁ hw.symm).symm
    · simp only [ContinuousMap.glueClosedEmbeddings_apply_right] at hw
      exact congrArg j (hb.injective hw)
  · intro C hC
    have hsplit : C = i '' (i ⁻¹' C) ∪ j '' (j ⁻¹' C) := by
      rw [image_preimage_eq_inter_range, image_preimage_eq_inter_range, ← inter_union_distrib_left,
        hij, inter_univ]
    rw [hsplit, image_union, ← image_comp, ← image_comp,
      (funext fun x ↦ by simp [g] : (g ∘ i : X₁ → Y) = a),
      (funext fun p ↦ by simp [g] : (g ∘ j : X₂ → Y) = b)]
    exact (ha.isClosedMap _ (hC.preimage hi.continuous)).union
      (hb.isClosedMap _ (hC.preimage hj.continuous))

variable {ι : Type*} {X : Type} [TopologicalSpace X] [T2Space X]
  {f : ι → Circle → X} {Φ : ι → SolidTorus → X}
  {h : IsSolidTorusLinkNeighborhood f Φ}
  {s : ∀ i, Slope (h.neighborhood i).framedBoundaryTorus.H}
  {Y : Type*} [TopologicalSpace Y]

private theorem deleteExteriorMap_compat (F : LinkDehnFilling h s Y) (i₀ : ι)
    {ψ : SolidTorus ≃ₜ SolidTorus}
    (hψ : ∀ q, ψ (SolidTorus.boundaryInclusion q) =
      SolidTorus.boundaryInclusion (F.gluing i₀ q))
    (x : linkExterior Φ) (p : SolidTorus)
    (hxp : h.complSublinkExteriorInclusion i₀ x = h.complSublinkTorusInclusion i₀ p) :
    F.exteriorEmbedding x = F.solidTorusEmbedding i₀ (ψ.symm p) := by
  have hxval : (x : X) = Φ i₀ p := by simpa using congrArg Subtype.val hxp
  have hnorm : ‖(p.1 : ℂ)‖ = 1 :=
    le_antisymm (mem_closedBall_zero_iff.mp p.1.property)
      (not_lt.mp fun hp ↦ mem_linkExterior.1 x.property i₀ ⟨p, hp, hxval.symm⟩)
  obtain ⟨q, rfl⟩ : p ∈ range SolidTorus.boundaryInclusion := by
    rw [SolidTorus.range_boundaryInclusion]; exact hnorm
  obtain rfl : x = h.exteriorBoundaryInclusion i₀ q :=
    Subtype.ext (hxval.trans (h.coe_exteriorBoundaryInclusion_apply i₀ q).symm)
  have hψsymm : ψ.symm (SolidTorus.boundaryInclusion q) =
      SolidTorus.boundaryInclusion ((F.gluing i₀).symm q) := by
    rw [Homeomorph.symm_apply_eq, hψ, Homeomorph.apply_symm_apply]
  rw [hψsymm, ← F.exteriorEmbedding_exteriorBoundaryInclusion, Homeomorph.apply_symm_apply]

private theorem deleteExteriorMap_inter (F : LinkDehnFilling h s Y) (i₀ : ι)
    {ψ : SolidTorus ≃ₜ SolidTorus}
    (hψ : ∀ q, ψ (SolidTorus.boundaryInclusion q) =
      SolidTorus.boundaryInclusion (F.gluing i₀ q))
    (x : linkExterior Φ) (p : SolidTorus)
    (hxp : F.exteriorEmbedding x = F.solidTorusEmbedding i₀ (ψ.symm p)) :
    h.complSublinkExteriorInclusion i₀ x = h.complSublinkTorusInclusion i₀ p := by
  obtain ⟨q, hq, rfl⟩ := F.exteriorEmbedding_eq_solidTorusEmbedding_iff.1 hxp
  have hp : p = SolidTorus.boundaryInclusion (F.gluing i₀ q) := by
    rw [← hψ, ← hq, Homeomorph.apply_symm_apply]
  subst hp
  exact Subtype.ext (by simp)

/-- **Component deletion for a link Dehn filling along an extendable gluing.** Given a link Dehn
filling `F : LinkDehnFilling h s Y` and a self-homeomorphism `ψ` of `SolidTorus` extending
`F.gluing i₀` across the `i₀`-th solid torus, `F.deleteComponent i₀ ψ hψ` exhibits the same filled
space `Y` as a link Dehn filling of the complementary sublink `h.complSublink i₀` along the
remaining slopes `fun j ↦ s j.1`, gluing `F.exteriorEmbedding` with
`F.solidTorusEmbedding i₀ ∘ ψ.symm` on `linkExterior Φ ∪ range (Φ i₀)`. -/
def deleteComponent (F : LinkDehnFilling h s Y) (i₀ : ι)
    (ψ : SolidTorus ≃ₜ SolidTorus)
    (hψ : ∀ q, ψ (SolidTorus.boundaryInclusion q) =
      SolidTorus.boundaryInclusion (F.gluing i₀ q)) :
    LinkDehnFilling (h.complSublink i₀) (fun j ↦ s j.val) Y where
  exteriorEmbedding := ContinuousMap.glueClosedEmbeddings
    ⟨F.exteriorEmbedding, F.isClosedEmbedding_exteriorEmbedding.continuous⟩
    ⟨F.solidTorusEmbedding i₀ ∘ ψ.symm,
      (F.isClosedEmbedding_solidTorusEmbedding i₀).continuous.comp ψ.symm.continuous⟩
    (h.isClosedEmbedding_complSublinkExteriorInclusion i₀)
    (h.isClosedEmbedding_complSublinkTorusInclusion i₀)
    (h.range_complSublinkExteriorInclusion_union_range i₀)
    (deleteExteriorMap_compat F i₀ hψ)
  isClosedEmbedding_exteriorEmbedding :=
    isClosedEmbedding_glueClosedEmbeddings
      (h.isClosedEmbedding_complSublinkExteriorInclusion i₀)
      (h.isClosedEmbedding_complSublinkTorusInclusion i₀)
      (h.range_complSublinkExteriorInclusion_union_range i₀)
      F.isClosedEmbedding_exteriorEmbedding
      ((F.isClosedEmbedding_solidTorusEmbedding i₀).comp ψ.symm.isClosedEmbedding)
      (deleteExteriorMap_compat F i₀ hψ)
      (deleteExteriorMap_inter F i₀ hψ)
  solidTorusEmbedding j := F.solidTorusEmbedding j.val
  isClosedEmbedding_solidTorusEmbedding j := F.isClosedEmbedding_solidTorusEmbedding j.val
  gluing j := F.gluing j.val
  exteriorEmbedding_exteriorBoundaryInclusion j q := by
    have hj : (h.complSublink i₀).exteriorBoundaryInclusion j (F.gluing j.val q) =
        h.complSublinkExteriorInclusion i₀
          (h.exteriorBoundaryInclusion j.val (F.gluing j.val q)) := Subtype.ext (by simp)
    rw [hj, ContinuousMap.glueClosedEmbeddings_apply_left]
    exact F.exteriorEmbedding_exteriorBoundaryInclusion j.val q
  range_union_iUnion_range := by
    rw [eq_univ_iff_forall]; intro y
    obtain ⟨x, rfl⟩ | hy := F.range_union_iUnion_range.symm ▸ mem_univ y
    · exact Or.inl ⟨h.complSublinkExteriorInclusion i₀ x, by simp⟩
    · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hy
      by_cases hi : i = i₀
      · subst hi; exact Or.inl ⟨h.complSublinkTorusInclusion i (ψ p), by simp⟩
      · exact Or.inr (mem_iUnion.2 ⟨⟨i, hi⟩, p, rfl⟩)
  range_inter_range_subset j := by
    rintro y ⟨⟨w, rfl⟩, p, hp⟩
    obtain ⟨x, rfl⟩ | ⟨p₀, rfl⟩ :=
      h.range_complSublinkExteriorInclusion_union_range i₀ ▸ mem_univ w
    · simp only [ContinuousMap.glueClosedEmbeddings_apply_left, ContinuousMap.coe_mk] at hp ⊢
      exact F.range_inter_range_subset j.val ⟨⟨x, rfl⟩, p, hp⟩
    · simp only [ContinuousMap.glueClosedEmbeddings_apply_right, ContinuousMap.coe_mk,
        comp_apply] at hp
      exact False.elim ((F.pairwiseDisjoint_range j.property).ne_of_mem
        (mem_range_self p) (mem_range_self (ψ.symm p₀)) hp)
  pairwiseDisjoint_range _ _ hj := F.pairwiseDisjoint_range (Subtype.coe_ne_coe.2 hj)
  fillingSlope_gluing j := F.fillingSlope_gluing j.val

/-- On the original link exterior `linkExterior Φ`, `(F.deleteComponent i₀ ψ hψ).exteriorEmbedding`
agrees with `F.exteriorEmbedding`. -/
@[simp, grind =]
theorem deleteComponent_exteriorEmbedding_complSublinkExteriorInclusion
    (F : LinkDehnFilling h s Y) (i₀ : ι) (ψ : SolidTorus ≃ₜ SolidTorus)
    (hψ : ∀ q, ψ (SolidTorus.boundaryInclusion q) =
      SolidTorus.boundaryInclusion (F.gluing i₀ q)) (x : linkExterior Φ) :
    (F.deleteComponent i₀ ψ hψ).exteriorEmbedding (h.complSublinkExteriorInclusion i₀ x) =
      F.exteriorEmbedding x :=
  ContinuousMap.glueClosedEmbeddings_apply_left _ _ _ _ _ _ x

/-- On the absorbed solid torus `range (Φ i₀)`, `(F.deleteComponent i₀ ψ hψ).exteriorEmbedding`
acts as `F.solidTorusEmbedding i₀ ∘ ψ.symm`. -/
@[simp, grind =]
theorem deleteComponent_exteriorEmbedding_complSublinkTorusInclusion
    (F : LinkDehnFilling h s Y) (i₀ : ι) (ψ : SolidTorus ≃ₜ SolidTorus)
    (hψ : ∀ q, ψ (SolidTorus.boundaryInclusion q) =
      SolidTorus.boundaryInclusion (F.gluing i₀ q)) (p : SolidTorus) :
    (F.deleteComponent i₀ ψ hψ).exteriorEmbedding (h.complSublinkTorusInclusion i₀ p) =
      F.solidTorusEmbedding i₀ (ψ.symm p) :=
  ContinuousMap.glueClosedEmbeddings_apply_right _ _ _ _ _ _ p

/-- On every remaining component `j ≠ i₀`, `deleteComponent` preserves `solidTorusEmbedding`. -/
@[simp, grind =]
theorem deleteComponent_solidTorusEmbedding (F : LinkDehnFilling h s Y) (i₀ : ι)
    (ψ : SolidTorus ≃ₜ SolidTorus)
    (hψ : ∀ q, ψ (SolidTorus.boundaryInclusion q) =
      SolidTorus.boundaryInclusion (F.gluing i₀ q)) (j : {j : ι // j ≠ i₀}) :
    (F.deleteComponent i₀ ψ hψ).solidTorusEmbedding j = F.solidTorusEmbedding j.val := by rfl

/-- On every remaining component `j ≠ i₀`, `deleteComponent` preserves `gluing`. -/
@[simp, grind =]
theorem deleteComponent_gluing (F : LinkDehnFilling h s Y) (i₀ : ι)
    (ψ : SolidTorus ≃ₜ SolidTorus)
    (hψ : ∀ q, ψ (SolidTorus.boundaryInclusion q) =
      SolidTorus.boundaryInclusion (F.gluing i₀ q)) (j : {j : ι // j ≠ i₀}) :
    (F.deleteComponent i₀ ψ hψ).gluing j = F.gluing j.val := by rfl

/-- **Deleting a trivially-glued (`Homeomorph.refl`) component.** When `F.gluing i₀` is the
identity homeomorphism of `Circle × Circle`, component `i₀` is deleted canonically using
`Homeomorph.refl SolidTorus`. -/
def deleteOfGluingRefl (F : LinkDehnFilling h s Y) (i₀ : ι)
    (hrefl : F.gluing i₀ = Homeomorph.refl (Circle × Circle)) :
    LinkDehnFilling (h.complSublink i₀) (fun j ↦ s j.val) Y :=
  F.deleteComponent i₀ (Homeomorph.refl SolidTorus) fun q ↦ by rw [hrefl]; rfl

/-- Definitional unfolding of `TauCeti.LinkDehnFilling.deleteOfGluingRefl`. -/
theorem deleteOfGluingRefl_def (F : LinkDehnFilling h s Y) (i₀ : ι)
    (hrefl : F.gluing i₀ = Homeomorph.refl (Circle × Circle)) :
    F.deleteOfGluingRefl i₀ hrefl =
      F.deleteComponent i₀ (Homeomorph.refl SolidTorus) (fun q ↦ by rw [hrefl]; rfl) := by rfl

/-- **Meridian-slope (`∞`-surgery) component deletion.** Whenever component `i₀` has the meridian
slope `s i₀ = (h.neighborhood i₀).framedBoundaryTorus.meridian` and `F.gluing i₀` is isotopic to a
`GL (Fin 2) ℤ` monomial torus homeomorphism `A.torusHomeomorph`, the filled space `Y` carries a
link Dehn filling of the complementary sublink `h.complSublink i₀` along the remaining slopes
`fun j ↦ s j.1` that agrees with `F` on `linkExterior Φ` and on all remaining filling solid tori. -/
theorem exists_deleteOfMeridianSlope (F : LinkDehnFilling h s Y) (i₀ : ι)
    (hmer : s i₀ = (h.neighborhood i₀).framedBoundaryTorus.meridian)
    {A : GL (Fin 2) ℤ}
    (hA : Isotopic (F.gluing i₀).toContinuousMap A.torusHomeomorph.toContinuousMap) :
    ∃ G : LinkDehnFilling (h.complSublink i₀) (fun j ↦ s j.val) Y,
      (∀ x : linkExterior Φ,
        G.exteriorEmbedding (h.complSublinkExteriorInclusion i₀ x) = F.exteriorEmbedding x) ∧
      ∀ j : {j : ι // j ≠ i₀}, G.solidTorusEmbedding j = F.solidTorusEmbedding j.val := by
  have hslope :
      (h.neighborhood i₀).fillingSlope A.torusHomeomorph =
        (h.neighborhood i₀).fillingSlope (1 : GL (Fin 2) ℤ).torusHomeomorph := by
    rw [← (h.neighborhood i₀).fillingSlope_eq_of_homotopic hA.homotopic, F.fillingSlope_gluing,
      hmer, Matrix.GeneralLinearGroup.torusHomeomorph_one, (h.neighborhood i₀).fillingSlope_refl]
  obtain ⟨ψ₁, hψ₁⟩ :=
    (h.neighborhood i₀).exists_homeomorph_boundaryInclusion_symm_apply_of_fillingSlope_eq hslope
  obtain ⟨ψ₂, hψ₂⟩ :=
    SolidTorus.exists_homeomorph_boundaryInclusion_symm_apply_of_isotopic hA.symm
  have hψ (q : Circle × Circle) :
      (ψ₂.trans ψ₁) (SolidTorus.boundaryInclusion q) =
        SolidTorus.boundaryInclusion (F.gluing i₀ q) := by
    rw [Homeomorph.trans_apply, hψ₂, hψ₁, Homeomorph.apply_symm_apply,
      Matrix.GeneralLinearGroup.symm_torusHomeomorph, inv_one,
      Matrix.GeneralLinearGroup.torusHomeomorph_one]
    rfl
  exact ⟨F.deleteComponent i₀ (ψ₂.trans ψ₁) hψ,
    fun x ↦ F.deleteComponent_exteriorEmbedding_complSublinkExteriorInclusion i₀ _ hψ x,
    fun j ↦ F.deleteComponent_solidTorusEmbedding i₀ _ hψ j⟩

/-- **Unconditional meridian-slope (`∞`-surgery) component deletion under torus
Dehn--Nielsen--Baer.** Assuming `Homeomorph.TorusDehnNielsenBaerProperty`, any meridian-filled
component `i₀` of `F : LinkDehnFilling h s Y` can be deleted without matrix-isotopy assumptions on
`F.gluing i₀`. -/
theorem exists_deleteOfMeridianSlope_of_torusDehnNielsenBaer
    (hDNB : Homeomorph.TorusDehnNielsenBaerProperty)
    (F : LinkDehnFilling h s Y) (i₀ : ι)
    (hmer : s i₀ = (h.neighborhood i₀).framedBoundaryTorus.meridian) :
    ∃ G : LinkDehnFilling (h.complSublink i₀) (fun j ↦ s j.val) Y,
      (∀ x : linkExterior Φ,
        G.exteriorEmbedding (h.complSublinkExteriorInclusion i₀ x) = F.exteriorEmbedding x) ∧
      ∀ j : {j : ι // j ≠ i₀}, G.solidTorusEmbedding j = F.solidTorusEmbedding j.val :=
  F.exists_deleteOfMeridianSlope i₀ hmer (hDNB.isotopic_torusMatrixHom (F.gluing i₀))

end DeleteComponent

end LinkDehnFilling

end TauCeti
