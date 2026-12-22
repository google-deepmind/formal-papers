module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.MetricSpace.Polish

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.MeasureTheory.MeasurableSpace.Selection

/-!
# One-Point Compactification Borel Structure and the Federer–Morse Borel Section Theorem

This module develops two foundational Borel-measurability constructions:

1. **Borel $\sigma$-algebra of the Alexandroff one-point compactification (`OnePoint X`)**:
   Without any separation or compactness assumptions on a topological space $X$, the canonical
   inclusion `OnePoint.some : X → OnePoint X` is an open topological embedding, hence a Borel
   `MeasurableEmbedding`, and the point at infinity `∞` is closed, hence Borel measurable. It
   follows unconditionally that $S \subseteq X^*$ is Borel measurable in `OnePoint X` if and only if
   its preimage `OnePoint.some ⁻¹' S` is Borel measurable in $X$, and that maps out of `OnePoint X`
   (as well as extensions `OnePoint.map f` and finite-valued restrictions) have Borel measurability
   governed completely by precomposition with `OnePoint.some`.

2. **The Federer–Morse Borel section theorem (`MeasureTheory.IsBorelSection`)**:
   Let $f : Z \to Y$ be a continuous map from a compact metrizable Borel space $Z$ (or more
   generally a $\sigma$-compact Polish Borel space $Z$) into a Hausdorff topological space $Y$
   whose open subsets are measurable. Every open subset of $Z$ is a countable union of compact sets,
   so its image under $f$ is a countable union of compact (hence closed, hence measurable) subsets
   of $Y$. Applying the Kuratowski–Ryll-Nardzewski measurable selection theorem to the nonempty
   closed fibers $y \mapsto f^{-1}(\{y\})$ over $\mathrm{range}(f)$ yields a measurable right
   inverse $g : \mathrm{range}(f) \to Z$ whose image $B = \mathrm{range}(g)$ equals the diagonal
   equalizer $\{z \in Z \mid g(f(z)) = z\}$ and is therefore a Borel section of $f$ (`MeasurableSet
   B`, `f '' B = Set.range f`, and `Set.InjOn f B`). We also derive the surjective global measurable
   right-inverse corollary, bundled Borel isomorphisms when $Y$ carries its Borel $\sigma$-algebra,
   concrete base-case witnesses, and a Vitali-involution counterexample on $[0, 1]$ showing that
   continuity of $f$ cannot be dropped even for bijections.

## Main declarations

- **One-point compactification Borel API (`OnePoint`)**:
  `OnePoint.measurable_coe`, `OnePoint.measurableEmbedding_coe`,
  `OnePoint.measurableSet_range_coe`, `OnePoint.measurableSet_infty`,
  `OnePoint.measurableSet_image_coe`, `OnePoint.measurableSet_iff_preimage_some`,
  `OnePoint.measurable_of_measurable_preimage_some`, `OnePoint.measurable_iff_comp_coe`,
  `OnePoint.measurable_map_iff`, `OnePoint.measurable_of_coe_eq`,
  `OnePoint.exists_measurable_eq_coe_of_forall_ne_infty`.
- **Borel sections (`MeasureTheory.IsBorelSection`)**:
  `MeasureTheory.IsBorelSection`, `MeasureTheory.isBorelSection_def`,
  `MeasureTheory.isBorelSection_iff`, `MeasureTheory.IsBorelSection.measurableSet`,
  `MeasureTheory.IsBorelSection.image_eq_range`, `MeasureTheory.IsBorelSection.injOn`,
  `MeasureTheory.IsBorelSection.bijOn_range`,
  `MeasureTheory.IsBorelSection.existsUnique_mem_of_mem_range`.
- **Federer–Morse Borel section theorems & extracted selectors**:
  `MeasureTheory.exists_isBorelSection_of_sigmaCompact`,
  `MeasureTheory.exists_isBorelSection_of_continuous`,
  `MeasureTheory.federerMorseSelector`, `MeasureTheory.federerMorseSection`,
  `MeasureTheory.isBorelSection_federerMorseSection`,
  `MeasureTheory.measurable_federerMorseSelector`,
  `MeasureTheory.federerMorseMeasurableEquiv`,
  `MeasureTheory.exists_measurable_rightInverse_of_sigmaCompact`,
  `MeasureTheory.exists_measurable_rightInverse_of_continuous_surjective`.
- **Base cases & sharpness counterexamples**:
  `MeasureTheory.isBorelSection_univ_of_injective`, `MeasureTheory.isBorelSection_univ_iff`,
  `MeasureTheory.isBorelSection_sq_Icc_nonneg`, `MeasureTheory.not_isBorelSection_sq_Icc_univ`,
  `MeasureTheory.exists_bijective_not_exists_measurable_rightInverse`.

## References

- H. Federer and A. P. Morse, *Some properties of measurable functions*, Bull. Amer. Math. Soc.
  **49** (1943), 270–277.
- V. I. Bogachev, *Measure Theory*, Vol. II, Springer, 2007, Theorem 6.9.7.
* Hoang Phuc Hau Luu, Hanlin Yu, Bernardo Williams, Petrus Mikkola, Marcelo Hartmann, et al.,
  *Non-geodesically-convex optimization in the Wasserstein space*, arXiv:2406.00502 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

section OnePointBorel

open Set Topology

namespace OnePoint

section SingleSpace

variable (X : Type*) [TopologicalSpace X]

/-- For any topological space $X$ with Borel measurable structure on `OnePoint X`, the singleton
`{∞}` at infinity is Borel measurable because its complement is the open image of $X$. -/
theorem measurableSet_infty [MeasurableSpace (OnePoint X)] [BorelSpace (OnePoint X)] :
    MeasurableSet ({(∞ : OnePoint X)} : Set (OnePoint X)) :=
  isClosed_infty.measurableSet

/-- For any topological space $X$ with Borel measurable structure on `OnePoint X`, the range of the
canonical inclusion `OnePoint.some : X → OnePoint X` is Borel measurable. -/
theorem measurableSet_range_coe [MeasurableSpace (OnePoint X)] [BorelSpace (OnePoint X)] :
    MeasurableSet (range ((↑) : X → OnePoint X)) :=
  isOpen_range_coe.measurableSet

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace (OnePoint X)] [BorelSpace (OnePoint X)]

/-- The canonical inclusion `OnePoint.some : X → OnePoint X` is Borel measurable on every
topological space $X$. -/
theorem measurable_coe : Measurable ((↑) : X → OnePoint X) :=
  continuous_coe.measurable

/-- The canonical inclusion `OnePoint.some : X → OnePoint X` is a Borel measurable embedding on
every topological space $X$, without any separation or compactness hypotheses. -/
theorem measurableEmbedding_coe : MeasurableEmbedding ((↑) : X → OnePoint X) :=
  isOpenEmbedding_coe.measurableEmbedding

/-- Pushing a subset $s \subseteq X$ forward along `OnePoint.some : X → OnePoint X` preserves and
reflects Borel measurability. -/
theorem measurableSet_image_coe {s : Set X} :
    MeasurableSet (((↑) : X → OnePoint X) '' s) ↔ MeasurableSet s :=
  (measurableEmbedding_coe X).measurableSet_image

/-- A subset $S \subseteq X^*$ of the one-point compactification is Borel measurable in `OnePoint X`
if and only if its preimage `OnePoint.some ⁻¹' S` is Borel measurable in $X$. -/
theorem measurableSet_iff_preimage_some {S : Set (OnePoint X)} :
    MeasurableSet S ↔ MeasurableSet (OnePoint.some ⁻¹' S) := by
  refine ⟨fun hS ↦ measurable_coe X hS, fun hpre ↦ ?_⟩
  have hdecomp : S = (((↑) : X → OnePoint X) '' (OnePoint.some ⁻¹' S)) ∪ (S ∩ {∞}) := by
    refine Subset.antisymm (fun z hz ↦ ?_) ?_
    · induction z using OnePoint.rec with
      | infty => exact Or.inr ⟨hz, rfl⟩
      | coe x => exact Or.inl ⟨x, hz, rfl⟩
    · rintro _ (⟨x, hx, rfl⟩ | ⟨hz, -⟩)
      · exact hx
      · exact hz
  rw [hdecomp]
  refine ((measurableSet_image_coe X).mpr hpre).union ?_
  by_cases hinf : (∞ : OnePoint X) ∈ S
  · have h_eq : S ∩ {∞} = {(∞ : OnePoint X)} := by
      ext z
      simp only [mem_inter_iff, mem_singleton_iff, and_iff_right_iff_imp]
      rintro rfl
      exact hinf
    rw [h_eq]
    exact measurableSet_infty X
  · have h_eq : S ∩ {∞} = ∅ := by
      ext z
      simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
      rintro hz rfl
      exact hinf hz
    rw [h_eq]
    exact MeasurableSet.empty

/-- A map $g : X^* \to Z$ from `OnePoint X` into an arbitrary measurable space $Z$ is measurable
whenever the preimage of every measurable subset of $Z$ pulls back along `OnePoint.some` to a Borel
subset of $X$. -/
theorem measurable_of_measurable_preimage_some {Z : Type*} [MeasurableSpace Z]
    {g : OnePoint X → Z}
    (hg : ∀ T : Set Z, MeasurableSet T → MeasurableSet (OnePoint.some ⁻¹' (g ⁻¹' T))) :
    Measurable g :=
  fun T hT ↦ (measurableSet_iff_preimage_some X).mpr (hg T hT)

/-- A map $g : X^* \to Z$ from `OnePoint X` into an arbitrary measurable space $Z$ is measurable if
and only if its restriction `fun x : X ↦ g x` to $X$ is measurable. -/
theorem measurable_iff_comp_coe {Z : Type*} [MeasurableSpace Z] {g : OnePoint X → Z} :
    Measurable g ↔ Measurable (fun x : X ↦ g x) :=
  ⟨fun hg ↦ hg.comp (measurable_coe X),
    fun hg ↦ measurable_of_measurable_preimage_some X fun _ hT ↦ hg hT⟩

end SingleSpace

section TwoSpaces

variable (X Y : Type*) [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace (OnePoint X)] [BorelSpace (OnePoint X)]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace (OnePoint Y)] [BorelSpace (OnePoint Y)]

/-- Extending a map $f : X \to Y$ to `OnePoint.map f : OnePoint X → OnePoint Y` by sending $\infty$
to $\infty$ preserves and reflects Borel measurability. -/
theorem measurable_map_iff {f : X → Y} :
    Measurable (OnePoint.map f) ↔ Measurable f := by
  rw [measurable_iff_comp_coe X]
  change Measurable (((↑) : Y → OnePoint Y) ∘ f) ↔ Measurable f
  exact (measurableEmbedding_coe Y).measurable_comp_iff

/-- If $g : X^* \to Y^*$ is Borel measurable and agrees on $X$ with a map $g_0 : X \to Y$ (via the
canonical inclusions), then $g_0$ is Borel measurable. -/
theorem measurable_of_coe_eq {g : OnePoint X → OnePoint Y} {g₀ : X → Y}
    (hg : Measurable g) (h : ∀ x : X, g x = g₀ x) : Measurable g₀ := by
  have hcomp : Measurable (((↑) : Y → OnePoint Y) ∘ g₀) := by
    have heq : (((↑) : Y → OnePoint Y) ∘ g₀) = fun x : X ↦ g x :=
      funext fun x ↦ (h x).symm
    rw [heq]
    exact hg.comp (measurable_coe X)
  exact (measurableEmbedding_coe Y).measurable_comp_iff.mp hcomp

/-- If $g : X^* \to Y^*$ is Borel measurable and maps every point of $X$ into $Y$ (that is,
$g(x) \neq \infty$ for all $x \in X$), then $g$ restricts to a Borel measurable map $g_0 : X \to Y$
satisfying $g(x) = g_0(x)$ for all $x \in X$. -/
theorem exists_measurable_eq_coe_of_forall_ne_infty {g : OnePoint X → OnePoint Y}
    (hg : Measurable g) (h : ∀ x : X, g x ≠ ∞) :
    ∃ g₀ : X → Y, Measurable g₀ ∧ ∀ x : X, g x = g₀ x := by
  have hex : ∀ x : X, ∃ y : Y, (y : OnePoint Y) = g x :=
    fun x ↦ ne_infty_iff_exists.mp (h x)
  choose g₀ hg₀ using hex
  exact ⟨g₀, measurable_of_coe_eq X Y hg (fun x ↦ (hg₀ x).symm), fun x ↦ (hg₀ x).symm⟩

end TwoSpaces

end OnePoint

end OnePointBorel

section FedererMorse

open Set Topology

namespace MeasureTheory

section BorelSectionDefs

variable {Z Y : Type*} [MeasurableSpace Z]

/-- Given a measurable space $Z$, a type $Y$, and a map $f : Z \to Y$, a subset $B \subseteq Z$ is a
*Borel section* (or *measurable section*) of $f$ if $B$ is measurable in $Z$, $f(B) = f(Z)$, and the
restriction of $f$ to $B$ is injective. Equivalently, $B$ is a measurable subset of $Z$ meeting
every nonempty fiber $f^{-1}(\{y\})$ ($y \in f(Z)$) in a unique point. -/
def IsBorelSection (f : Z → Y) (B : Set Z) : Prop :=
  MeasurableSet B ∧ f '' B = range f ∧ InjOn f B

/-- Definitional unfolding of `MeasureTheory.IsBorelSection`. -/
lemma isBorelSection_def (f : Z → Y) (B : Set Z) :
    IsBorelSection f B = (MeasurableSet B ∧ f '' B = range f ∧ InjOn f B) :=
  rfl

/-- Equivalence characterization of `MeasureTheory.IsBorelSection`. -/
@[simp, grind =]
lemma isBorelSection_iff {f : Z → Y} {B : Set Z} :
    IsBorelSection f B ↔ MeasurableSet B ∧ f '' B = range f ∧ InjOn f B :=
  Iff.rfl

/-- Every Borel section $B$ of $f : Z \to Y$ is a measurable subset of $Z$. -/
lemma IsBorelSection.measurableSet {f : Z → Y} {B : Set Z} (hB : IsBorelSection f B) :
    MeasurableSet B :=
  hB.1

/-- The image of a Borel section $B$ under $f$ equals the full range of $f$. -/
lemma IsBorelSection.image_eq_range {f : Z → Y} {B : Set Z} (hB : IsBorelSection f B) :
    f '' B = range f :=
  hB.2.1

/-- A map $f$ is injective on any of its Borel sections $B$. -/
lemma IsBorelSection.injOn {f : Z → Y} {B : Set Z} (hB : IsBorelSection f B) :
    InjOn f B :=
  hB.2.2

/-- A Borel section $B$ of $f : Z \to Y$ maps bijectively onto $\mathrm{range}(f)$ under $f$. -/
lemma IsBorelSection.bijOn_range {f : Z → Y} {B : Set Z} (hB : IsBorelSection f B) :
    BijOn f B (range f) :=
  ⟨mapsTo_range f B, hB.injOn, hB.image_eq_range.ge⟩

/-- Every point $y \in \mathrm{range}(f)$ has a unique preimage in any Borel section $B$ of $f$. -/
lemma IsBorelSection.existsUnique_mem_of_mem_range {f : Z → Y} {B : Set Z}
    (hB : IsBorelSection f B) {y : Y} (hy : y ∈ range f) :
    ∃! z : Z, z ∈ B ∧ f z = y := by
  rw [← hB.image_eq_range] at hy
  obtain ⟨z, hzB, rfl⟩ := hy
  exact ⟨z, ⟨hzB, rfl⟩, fun z' ⟨hz'B, hz'⟩ ↦ hB.injOn hz'B hzB hz'⟩

/-- The full domain `Set.univ` is a Borel section of any injective map $f : Z \to Y$. -/
theorem isBorelSection_univ_of_injective {f : Z → Y} (hf : Function.Injective f) :
    IsBorelSection f univ :=
  ⟨MeasurableSet.univ, image_univ, hf.injOn⟩

/-- The full domain `Set.univ` is a Borel section of $f : Z \to Y$ if and only if $f$ is
injective. -/
theorem isBorelSection_univ_iff {f : Z → Y} :
    IsBorelSection f univ ↔ Function.Injective f :=
  ⟨fun h ↦ injOn_univ.mp h.injOn, isBorelSection_univ_of_injective⟩

end BorelSectionDefs

section FedererMorseTheorem

/-- Internal helper proving the Federer–Morse measurable selector existence when $Y$ carries its
exact Borel $\sigma$-algebra `BorelSpace Y`. -/
private lemma exists_selector_of_sigmaCompact_borel
    {Z : Type*} [TopologicalSpace Z] [PolishSpace Z] [SigmaCompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : Z → Y} (hf : Continuous f) :
    ∃ g : range f → Z, Measurable g ∧ (∀ y : range f, f (g y) = y.val) ∧
      MeasurableSet (range g) := by
  let M : range f → Set Z := fun y ↦ f ⁻¹' {y.val}
  have hclosed : ∀ y : range f, IsClosed (M y) :=
    fun y ↦ isClosed_singleton.preimage hf
  have hne : ∀ y : range f, (M y).Nonempty := fun y ↦ y.property
  have hM : ∀ U : Set Z, IsOpen U → MeasurableSet {y : range f | (M y ∩ U).Nonempty} := by
    intro U hU
    let _ : PseudoMetricSpace Z := TopologicalSpace.pseudoMetrizableSpacePseudoMetric Z
    obtain ⟨C, hCc, -, hCU, -⟩ := hU.exists_iUnion_isClosed
    let K : ℕ → ℕ → Set Z := fun n m ↦ C n ∩ compactCovering Z m
    have hKc : ∀ n m, IsCompact (K n m) :=
      fun n m ↦ (isCompact_compactCovering Z m).inter_left (hCc n)
    have hKU : ⋃ n, ⋃ m, K n m = U := by
      calc
        ⋃ n, ⋃ m, C n ∩ compactCovering Z m
            = ⋃ n, (C n ∩ ⋃ m, compactCovering Z m) := by simp_rw [← inter_iUnion]
        _ = ⋃ n, C n := by simp [iUnion_compactCovering]
        _ = U := hCU
    have hfU : MeasurableSet (f '' U) := by
      rw [← hKU, image_iUnion]
      refine MeasurableSet.iUnion fun n ↦ ?_
      rw [image_iUnion]
      exact MeasurableSet.iUnion fun m ↦ ((hKc n m).image hf).isClosed.measurableSet
    have hpre : {y : range f | (M y ∩ U).Nonempty} = (Subtype.val : range f → Y) ⁻¹' (f '' U) := by
      ext y
      simp only [M, mem_ofPred_eq, Set.Nonempty, mem_inter_iff, mem_preimage, mem_singleton_iff,
        mem_image]
      exact ⟨fun ⟨z, hfz, hzU⟩ ↦ ⟨z, hzU, hfz⟩, fun ⟨z, hzU, hfz⟩ ↦ ⟨z, hfz, hzU⟩⟩
    rw [hpre]
    exact measurable_subtypeVal hfU
  obtain ⟨g, hg_meas, hg_mem⟩ := TauCeti.exists_measurable_forall_mem hclosed hne hM
  have hfg : ∀ y : range f, f (g y) = y.val := fun y ↦ hg_mem y
  have hrange_eq : range g = {z : Z | g (rangeFactorization f z) = z} := by
    ext z
    simp only [mem_range, mem_ofPred_eq]
    refine ⟨?_, fun hz ↦ ⟨rangeFactorization f z, hz⟩⟩
    rintro ⟨y, rfl⟩
    have hy : rangeFactorization f (g y) = y := Subtype.ext (hfg y)
    rw [hy]
  have hrange_meas : MeasurableSet (range g) := by
    rw [hrange_eq]
    exact measurableSet_eq_fun (hg_meas.comp hf.measurable.rangeFactorization) measurable_id
  exact ⟨g, hg_meas, hfg, hrange_meas⟩

/-- Internal helper packaging the full Borel section and inverse properties from a measurable
selector $g : \mathrm{range}(f) \to Z$ with measurable range. -/
private lemma package_borelSection_of_selector
    {Z : Type*} [MeasurableSpace Z] {Y : Type*} [MeasurableSpace Y]
    {f : Z → Y} {g : range f → Z}
    (hg_meas : Measurable g) (hfg : ∀ y : range f, f (g y) = y.val)
    (hrange_meas : MeasurableSet (range g)) :
    IsBorelSection f (range g) ∧
      Measurable ((range g).codRestrict g fun y ↦ ⟨y, rfl⟩) ∧
      Function.LeftInverse ((range g).codRestrict g fun y ↦ ⟨y, rfl⟩)
        (rangeFactorization f ∘ Subtype.val) ∧
      Function.RightInverse ((range g).codRestrict g fun y ↦ ⟨y, rfl⟩)
        (rangeFactorization f ∘ Subtype.val) := by
  have himg : f '' range g = range f := by
    ext y
    simp only [mem_image, mem_range]
    refine ⟨?_, fun hy ↦ ⟨g ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩, hfg ⟨y, hy⟩⟩⟩
    rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨g w, rfl⟩
  have hinj : InjOn f (range g) := by
    rintro _ ⟨y₁, rfl⟩ _ ⟨y₂, rfl⟩ h_eq
    have hy : y₁ = y₂ := Subtype.ext ((hfg y₁).symm.trans (h_eq.trans (hfg y₂)))
    rw [hy]
  have hleft : Function.LeftInverse ((range g).codRestrict g fun y ↦ ⟨y, rfl⟩)
      (rangeFactorization f ∘ Subtype.val) := by
    rintro ⟨z, y, rfl⟩
    apply Subtype.ext
    have hy : rangeFactorization f (g y) = y := Subtype.ext (hfg y)
    change (((range g).codRestrict g (fun w ↦ ⟨w, rfl⟩)) (rangeFactorization f (g y)) : Z) = g y
    rw [hy]
    rfl
  have hright : Function.RightInverse ((range g).codRestrict g fun y ↦ ⟨y, rfl⟩)
      (rangeFactorization f ∘ Subtype.val) := by
    intro y
    exact Subtype.ext (hfg y)
  exact ⟨⟨hrange_meas, himg, hinj⟩, hg_meas.subtype_mk, hleft, hright⟩

/-- **Federer–Morse Borel section theorem ($\sigma$-compact Polish form)**: let $Z$ be a
$\sigma$-compact Polish space equipped with its Borel $\sigma$-algebra, let $Y$ be a Hausdorff
topological space whose open subsets are measurable, and let $f : Z \to Y$ be continuous. Then there
exist a Borel section $B \subseteq Z$ of $f$ and a measurable selector $g : \mathrm{range}(f) \to Z$
with $\mathrm{range}(g) = B$ and $f(g(y)) = y$ for all $y \in \mathrm{range}(f)$, whose
corestriction $\mathrm{range}(f) \to B$ is measurable and two-sided inverse to
$\mathrm{rangeFactorization}(f) \circ \mathrm{Subtype.val} : B \to \mathrm{range}(f)$. -/
theorem exists_isBorelSection_of_sigmaCompact
    {Z : Type*} [TopologicalSpace Z] [PolishSpace Z] [SigmaCompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [mY : MeasurableSpace Y] [OpensMeasurableSpace Y]
    {f : Z → Y} (hf : Continuous f) :
    ∃ (B : Set Z) (g : range f → Z) (hgB : ∀ y, g y ∈ B),
      IsBorelSection f B ∧
      Measurable g ∧
      range g = B ∧
      (∀ y : range f, f (g y) = y.val) ∧
      Measurable (B.codRestrict g hgB) ∧
      Function.LeftInverse (B.codRestrict g hgB) (rangeFactorization f ∘ Subtype.val) ∧
      Function.RightInverse (B.codRestrict g hgB) (rangeFactorization f ∘ Subtype.val) := by
  obtain ⟨g, hg_borel, hfg, hrange_meas⟩ :=
    @exists_selector_of_sigmaCompact_borel Z _ _ _ _ _ Y _ _ (borel Y)
      (@BorelSpace.mk Y _ (borel Y) rfl) f hf
  have hg_meas : Measurable g := fun s hs ↦ by
    obtain ⟨t, ht, hpre⟩ := hg_borel hs
    exact ⟨t, @OpensMeasurableSpace.borel_le Y _ mY _ t ht, hpre⟩
  obtain ⟨hsec, hcod, hleft, hright⟩ := package_borelSection_of_selector hg_meas hfg hrange_meas
  exact ⟨range g, g, fun y ↦ ⟨y, rfl⟩, hsec, hg_meas, rfl, hfg, hcod, hleft, hright⟩

/-- **Federer–Morse Borel section theorem**: let $Z$ be a compact metrizable space (including any
compact metric space) equipped with its Borel $\sigma$-algebra, let $Y$ be a Hausdorff topological
space whose open subsets are measurable, and let $f : Z \to Y$ be continuous. Then there exist a
Borel section $B \subseteq Z$ of $f$ and a measurable selector $g : \mathrm{range}(f) \to Z$ with
$\mathrm{range}(g) = B$ and $f(g(y)) = y$ for all $y \in \mathrm{range}(f)$, whose corestriction
$\mathrm{range}(f) \to B$ is measurable and two-sided inverse to
$\mathrm{rangeFactorization}(f) \circ \mathrm{Subtype.val} : B \to \mathrm{range}(f)$. -/
theorem exists_isBorelSection_of_continuous
    {Z : Type*} [TopologicalSpace Z] [TopologicalSpace.MetrizableSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {f : Z → Y} (hf : Continuous f) :
    ∃ (B : Set Z) (g : range f → Z) (hgB : ∀ y, g y ∈ B),
      IsBorelSection f B ∧
      Measurable g ∧
      range g = B ∧
      (∀ y : range f, f (g y) = y.val) ∧
      Measurable (B.codRestrict g hgB) ∧
      Function.LeftInverse (B.codRestrict g hgB) (rangeFactorization f ∘ Subtype.val) ∧
      Function.RightInverse (B.codRestrict g hgB) (rangeFactorization f ∘ Subtype.val) := by
  let _ : MetricSpace Z := TopologicalSpace.metrizableSpaceMetric Z
  exact exists_isBorelSection_of_sigmaCompact hf

section ExtractedSelector

variable {Z : Type*} [TopologicalSpace Z] [TopologicalSpace.MetrizableSpace Z] [CompactSpace Z]
  [MeasurableSpace Z] [BorelSpace Z]
  {Y : Type*} [TopologicalSpace Y] [T2Space Y]

/-- Given a continuous map $f : Z \to Y$ from a compact metrizable Borel space $Z$ into a Hausdorff
space $Y$ with measurable open sets, `MeasureTheory.federerMorseSelector` extracts a measurable
right inverse $\mathrm{range}(f) \to Z$ whose range is a Borel section of $f$. -/
noncomputable def federerMorseSelector [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {f : Z → Y} (hf : Continuous f) : range f → Z :=
  (exists_isBorelSection_of_continuous hf).choose_spec.choose

/-- Definitional formula for `MeasureTheory.federerMorseSelector`. -/
lemma federerMorseSelector_def [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {f : Z → Y} (hf : Continuous f) :
    federerMorseSelector hf = (exists_isBorelSection_of_continuous hf).choose_spec.choose :=
  rfl

/-- Given a continuous map $f : Z \to Y$ from a compact metrizable Borel space $Z$ into a Hausdorff
space $Y$ with measurable open sets, `MeasureTheory.federerMorseSection` is the Borel section
$\mathrm{range}(\mathrm{federerMorseSelector}(hf)) \subseteq Z$ of $f$. -/
noncomputable def federerMorseSection [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {f : Z → Y} (hf : Continuous f) : Set Z :=
  (exists_isBorelSection_of_continuous hf).choose

/-- Definitional formula for `MeasureTheory.federerMorseSection`. -/
lemma federerMorseSection_def [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {f : Z → Y} (hf : Continuous f) :
    federerMorseSection hf = (exists_isBorelSection_of_continuous hf).choose :=
  rfl

/-- `MeasureTheory.federerMorseSection` is a Borel section of $f$. -/
theorem isBorelSection_federerMorseSection [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {f : Z → Y} (hf : Continuous f) :
    IsBorelSection f (federerMorseSection hf) :=
  (exists_isBorelSection_of_continuous hf).choose_spec.choose_spec.choose_spec.1

/-- `MeasureTheory.federerMorseSection` is Borel measurable in $Z$. -/
lemma measurableSet_federerMorseSection [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {f : Z → Y} (hf : Continuous f) :
    MeasurableSet (federerMorseSection hf) :=
  (isBorelSection_federerMorseSection hf).measurableSet

/-- `MeasureTheory.federerMorseSelector` is measurable from $\mathrm{range}(f)$ into $Z$. -/
lemma measurable_federerMorseSelector [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {f : Z → Y} (hf : Continuous f) :
    Measurable (federerMorseSelector hf) :=
  (exists_isBorelSection_of_continuous hf).choose_spec.choose_spec.choose_spec.2.1

/-- The range of `MeasureTheory.federerMorseSelector` equals `MeasureTheory.federerMorseSection`. -/
@[simp, grind =]
lemma range_federerMorseSelector [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {f : Z → Y} (hf : Continuous f) :
    range (federerMorseSelector hf) = federerMorseSection hf :=
  (exists_isBorelSection_of_continuous hf).choose_spec.choose_spec.choose_spec.2.2.1

/-- Every value of `MeasureTheory.federerMorseSelector` lies in
`MeasureTheory.federerMorseSection`. -/
@[simp]
lemma federerMorseSelector_mem [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {f : Z → Y} (hf : Continuous f) (y : range f) :
    federerMorseSelector hf y ∈ federerMorseSection hf :=
  (exists_isBorelSection_of_continuous hf).choose_spec.choose_spec.choose y

/-- Evaluating $f$ at `MeasureTheory.federerMorseSelector hf y` recovers $y$. -/
lemma apply_federerMorseSelector [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {f : Z → Y} (hf : Continuous f) (y : range f) :
    f (federerMorseSelector hf y) = y.val :=
  (exists_isBorelSection_of_continuous hf).choose_spec.choose_spec.choose_spec.2.2.2.1 y

/-- When $Y$ carries its Borel $\sigma$-algebra, restricting $f$ to
`MeasureTheory.federerMorseSection hf` yields a Borel isomorphism (`MeasurableEquiv`) onto
$\mathrm{range}(f)$ with inverse given by corestricting `MeasureTheory.federerMorseSelector hf`. -/
noncomputable def federerMorseMeasurableEquiv [MeasurableSpace Y] [BorelSpace Y]
    {f : Z → Y} (hf : Continuous f) :
    federerMorseSection hf ≃ᵐ range f where
  toFun := rangeFactorization f ∘ Subtype.val
  invFun := (federerMorseSection hf).codRestrict (federerMorseSelector hf)
    (exists_isBorelSection_of_continuous hf).choose_spec.choose_spec.choose
  left_inv :=
    (exists_isBorelSection_of_continuous hf).choose_spec.choose_spec.choose_spec.2.2.2.2.2.1
  right_inv :=
    (exists_isBorelSection_of_continuous hf).choose_spec.choose_spec.choose_spec.2.2.2.2.2.2
  measurable_toFun := hf.measurable.rangeFactorization.comp measurable_subtypeVal
  measurable_invFun :=
    (exists_isBorelSection_of_continuous hf).choose_spec.choose_spec.choose_spec.2.2.2.2.1

/-- Forward evaluation of `MeasureTheory.federerMorseMeasurableEquiv` applies $f$. -/
@[simp, grind =]
lemma federerMorseMeasurableEquiv_apply [MeasurableSpace Y] [BorelSpace Y]
    {f : Z → Y} (hf : Continuous f) (z : federerMorseSection hf) :
    (federerMorseMeasurableEquiv hf z : Y) = f z.val :=
  rfl

/-- Inverse evaluation of `MeasureTheory.federerMorseMeasurableEquiv` applies
`MeasureTheory.federerMorseSelector`. -/
@[simp, grind =]
lemma federerMorseMeasurableEquiv_symm_apply [MeasurableSpace Y] [BorelSpace Y]
    {f : Z → Y} (hf : Continuous f) (y : range f) :
    ((federerMorseMeasurableEquiv hf).symm y : Z) = federerMorseSelector hf y :=
  rfl

end ExtractedSelector

section SurjectiveRightInverse

/-- **Surjective Federer–Morse right-inverse theorem ($\sigma$-compact Polish form)**: let $Z$ be a
$\sigma$-compact Polish Borel space, let $Y$ be a Hausdorff space whose open subsets are measurable,
and let $f : Z \to Y$ be a continuous surjection. Then there exist a Borel section $B \subseteq Z$
of $f$ and a measurable right inverse $s : Y \to Z$ with $\mathrm{range}(s) = B$ and $f(s(y)) = y$
for all $y \in Y$. -/
theorem exists_measurable_rightInverse_of_sigmaCompact
    {Z : Type*} [TopologicalSpace Z] [PolishSpace Z] [SigmaCompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {f : Z → Y} (hf : Continuous f) (hsurj : Function.Surjective f) :
    ∃ (B : Set Z) (s : Y → Z),
      IsBorelSection f B ∧ Measurable s ∧ range s = B ∧ Function.RightInverse s f := by
  obtain ⟨B, g, -, hB, hg_meas, hrange_g, hfg, -, -, -⟩ :=
    exists_isBorelSection_of_sigmaCompact hf
  let r : Y → range f := fun y ↦ ⟨y, hsurj y⟩
  have hr_surj : Function.Surjective r := fun ⟨y, _⟩ ↦ ⟨y, rfl⟩
  refine ⟨B, g ∘ r, hB, hg_meas.comp measurable_id.subtype_mk, ?_, fun y ↦ hfg (r y)⟩
  exact (hr_surj.range_comp g).trans hrange_g

/-- **Surjective Federer–Morse right-inverse theorem**: let $Z$ be a compact metrizable Borel space
(including any compact metric space), let $Y$ be a Hausdorff space whose open subsets are
measurable, and let $f : Z \to Y$ be a continuous surjection. Then there exist a Borel section
$B \subseteq Z$ of $f$ and a measurable right inverse $s : Y \to Z$ with $\mathrm{range}(s) = B$
and $f(s(y)) = y$ for all $y \in Y$. -/
theorem exists_measurable_rightInverse_of_continuous_surjective
    {Z : Type*} [TopologicalSpace Z] [TopologicalSpace.MetrizableSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {f : Z → Y} (hf : Continuous f) (hsurj : Function.Surjective f) :
    ∃ (B : Set Z) (s : Y → Z),
      IsBorelSection f B ∧ Measurable s ∧ range s = B ∧ Function.RightInverse s f := by
  let _ : MetricSpace Z := TopologicalSpace.metrizableSpaceMetric Z
  exact exists_measurable_rightInverse_of_sigmaCompact hf hsurj

end SurjectiveRightInverse

end FedererMorseTheorem

section ExamplesAndSharpness

/-- For the continuous non-injective squaring map $z \mapsto z^2$ on the compact interval
$[-1, 1]$, the nonnegative half $\{z \in [-1, 1] \mid 0 \le z\}$ is an explicit Borel section. -/
theorem isBorelSection_sq_Icc_nonneg :
    IsBorelSection (fun z : Icc (-1 : ℝ) 1 ↦ z.val ^ 2) {z : Icc (-1 : ℝ) 1 | 0 ≤ z.val} := by
  refine ⟨(isClosed_Ici.preimage continuous_subtypeVal).measurableSet, ?_, ?_⟩
  · refine Subset.antisymm (image_subset_range _ _) ?_
    rintro _ ⟨⟨x, hx₁, hx₂⟩, rfl⟩
    have habs : |x| ∈ Icc (-1 : ℝ) 1 := by
      refine ⟨by linarith [abs_nonneg x], abs_le.mpr ⟨hx₁, hx₂⟩⟩
    exact ⟨⟨|x|, habs⟩, abs_nonneg x, sq_abs x⟩
  · intro z₁ hz₁ z₂ hz₂ hsq
    apply Subtype.ext
    have hz₁' : 0 ≤ z₁.val := hz₁
    have hz₂' : 0 ≤ z₂.val := hz₂
    exact (sq_eq_sq₀ hz₁' hz₂').mp hsq

/-- For the continuous squaring map $z \mapsto z^2$ on $[-1, 1]$, the full interval `Set.univ` is
not a Borel section because $-1$ and $1$ lie in the same fiber. -/
theorem not_isBorelSection_sq_Icc_univ :
    ¬ IsBorelSection (fun z : Icc (-1 : ℝ) 1 ↦ z.val ^ 2) univ := by
  rw [isBorelSection_univ_iff]
  intro hinj
  have h_eq : (⟨-1, by norm_num⟩ : Icc (-1 : ℝ) 1) = ⟨1, by norm_num⟩ :=
    hinj (by norm_num)
  have hval : (-1 : ℝ) = 1 := congrArg Subtype.val h_eq
  norm_num at hval

/-- Vitali construction of a subset $V \subseteq (0, 1/2)$ that is not Borel measurable in
$\mathbb{R}$. -/
private lemma exists_not_measurableSet_subset_Ioo :
    ∃ V : Set ℝ, V ⊆ Ioo (0 : ℝ) (1 / 2) ∧ ¬ MeasurableSet V := by
  let Q : AddSubgroup ℝ := (Rat.castHom ℝ).toAddMonoidHom.range
  have hex : ∀ c : ℝ ⧸ Q, ∃ v : ℝ, v ∈ Ioo (0 : ℝ) (1 / 2) ∧ (v : ℝ ⧸ Q) = c := by
    intro c
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
    obtain ⟨q, hq₁, hq₂⟩ :=
      exists_rat_btwn (lt_add_of_pos_right (-x) (by norm_num : (0 : ℝ) < 1 / 2))
    refine ⟨x + q, ⟨by linarith, by linarith⟩, ?_⟩
    rw [QuotientAddGroup.eq]
    refine ⟨-q, ?_⟩
    simp
  choose sel hsel_mem hsel_eq using hex
  refine ⟨range sel, ?_, ?_⟩
  · rintro _ ⟨c, rfl⟩
    exact hsel_mem c
  · intro hV_meas
    let S := {q : ℚ // |(q : ℝ)| < 1 / 2}
    let T : S → Set ℝ := fun q ↦ (fun x : ℝ ↦ x - (q.val : ℝ)) ⁻¹' range sel
    have hT_meas : ∀ q : S, MeasurableSet (T q) :=
      fun q ↦ (measurable_id.sub measurable_const) hV_meas
    have hT_vol : ∀ q : S, volume (T q) = volume (range sel) := by
      intro q
      simp [T, sub_eq_add_neg]
    have hT_disj : Pairwise fun q₁ q₂ ↦ Disjoint (T q₁) (T q₂) := by
      intro q₁ q₂ hne
      rw [Set.disjoint_left]
      rintro y ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
      apply hne
      apply Subtype.ext
      have hquot : (c₁ : ℝ ⧸ Q) = c₂ := by
        rw [← hsel_eq c₁, ← hsel_eq c₂, hc₁, hc₂, QuotientAddGroup.eq]
        have hdiff : -(y - (q₁.val : ℝ)) + (y - (q₂.val : ℝ)) = ((q₁.val - q₂.val : ℚ) : ℝ) := by
          push_cast
          ring
        rw [hdiff]
        exact ⟨q₁.val - q₂.val, rfl⟩
      subst hquot
      have hsub : y - (q₁.val : ℝ) = y - (q₂.val : ℝ) := hc₁.symm.trans hc₂
      exact Rat.cast_injective (α := ℝ) (by linarith)
    have hcov : Icc (0 : ℝ) (1 / 2) ⊆ ⋃ q : S, T q := by
      intro x ⟨hx₀, hx₁⟩
      let c : ℝ ⧸ Q := x
      have hquot : ((sel c : ℝ) : ℝ ⧸ Q) = (x : ℝ ⧸ Q) := hsel_eq c
      rw [QuotientAddGroup.eq] at hquot
      obtain ⟨q, hq⟩ := hquot
      have hxq : (q : ℝ) = x - sel c := by
        change (q : ℝ) = -(sel c) + x at hq
        linarith
      have hsel_bounds := hsel_mem c
      have habs : |(q : ℝ)| < 1 / 2 := by
        rw [hxq, abs_lt]
        exact ⟨by linarith [hsel_bounds.1, hsel_bounds.2],
          by linarith [hsel_bounds.1, hsel_bounds.2]⟩
      refine mem_iUnion.mpr ⟨⟨q, habs⟩, ?_⟩
      refine ⟨c, ?_⟩
      linarith
    have hsub_bound : (⋃ q : S, T q) ⊆ Icc (-1 / 2 : ℝ) 1 := by
      rintro y hy
      obtain ⟨q, c, hc⟩ := mem_iUnion.mp hy
      have hsel_bounds := hsel_mem c
      have hq_bounds := abs_lt.mp q.property
      exact ⟨by linarith [hsel_bounds.1, hq_bounds.1], by linarith [hsel_bounds.2, hq_bounds.2]⟩
    have hvol_ne_zero : volume (range sel) ≠ 0 := by
      intro hzero
      have hIcc_zero : volume (Icc (0 : ℝ) (1 / 2)) = 0 :=
        nonpos_iff_eq_zero.mp <| calc
          volume (Icc (0 : ℝ) (1 / 2)) ≤ volume (⋃ q : S, T q) := measure_mono hcov
          _ ≤ ∑' q : S, volume (T q) := measure_iUnion_le T
          _ = 0 := by simp [hT_vol, hzero]
      rw [Real.volume_Icc] at hIcc_zero
      norm_num at hIcc_zero
    let ι : ℕ → S := fun n ↦ ⟨1 / ((n : ℚ) + 3), by
      have hpos : (0 : ℝ) < (n : ℝ) + 3 := by positivity
      rw [Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_natCast, Rat.cast_ofNat,
        abs_of_pos (div_pos one_pos hpos)]
      rw [div_lt_iff₀ hpos]
      linarith⟩
    have hι_inj : Function.Injective ι := by
      intro m n hmn
      have hq : (1 : ℚ) / ((m : ℚ) + 3) = 1 / ((n : ℚ) + 3) := congrArg Subtype.val hmn
      have hm_pos : ((m : ℚ) + 3) ≠ 0 := by positivity
      have hn_pos : ((n : ℚ) + 3) ≠ 0 := by positivity
      rw [div_eq_div_iff hm_pos hn_pos, one_mul, one_mul, add_left_inj] at hq
      exact Nat.cast_injective hq.symm
    have h_inf : (⊤ : ENNReal) ≤ volume (Icc (-1 / 2 : ℝ) 1) := by
      calc
        (⊤ : ENNReal) = ∑' _ : ℕ, volume (range sel) :=
          (ENNReal.tsum_const_eq_top_of_ne_zero hvol_ne_zero).symm
        _ = ∑' n : ℕ, volume (T (ι n)) := by simp_rw [hT_vol]
        _ = volume (⋃ n : ℕ, T (ι n)) :=
          (measure_iUnion (hT_disj.comp_of_injective hι_inj) fun n ↦ hT_meas (ι n)).symm
        _ ≤ volume (⋃ q : S, T q) :=
          measure_mono (iUnion_subset fun n ↦ subset_iUnion T (ι n))
        _ ≤ volume (Icc (-1 / 2 : ℝ) 1) := measure_mono hsub_bound
    rw [Real.volume_Icc] at h_inf
    exact ENNReal.ofReal_ne_top (top_unique h_inf)

/-- **Continuity hypothesis sharpness in the Federer–Morse theorem**: on the compact metric Borel
space $[0, 1]$, there exists a bijection $f : [0, 1] \to [0, 1]$ (dropping continuity of $f$) for
which no Borel measurable right inverse $s : [0, 1] \to [0, 1]$ exists. -/
theorem exists_bijective_not_exists_measurable_rightInverse :
    ∃ f : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1,
      Function.Bijective f ∧
        ¬ ∃ s : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1,
          Measurable s ∧ Function.RightInverse s f := by
  classical
  obtain ⟨V, hV_sub, hV_not_meas⟩ := exists_not_measurableSet_subset_Ioo
  let φ : ℝ → ℝ := fun x ↦
    if x ∈ V then x + 2⁻¹ else if x - 2⁻¹ ∈ V then x - 2⁻¹ else x
  have hφ_invol : Function.Involutive φ := by
    intro x
    by_cases hxV : x ∈ V
    · have hx_bounds := hV_sub hxV
      have hnot : x + 2⁻¹ ∉ V := fun h ↦ by linarith [(hV_sub h).2, hx_bounds.1]
      have hsub : (x + 2⁻¹) - 2⁻¹ = x := by ring
      simp only [φ, hxV, ↓reduceIte, hnot, hsub]
    · by_cases hxsub : x - 2⁻¹ ∈ V
      · simp only [φ, hxV, ↓reduceIte, hxsub]
        ring
      · simp only [φ, hxV, hxsub, ↓reduceIte]
  have hφ_mem : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → φ x ∈ Icc (0 : ℝ) 1 := by
    intro x hx
    by_cases hxV : x ∈ V
    · have hb := hV_sub hxV
      simp only [φ, hxV, ↓reduceIte, mem_Icc]
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    · by_cases hxsub : x - 2⁻¹ ∈ V
      · have hb := hV_sub hxsub
        simp only [φ, hxV, hxsub, ↓reduceIte, mem_Icc]
        exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
      · simp only [φ, hxV, hxsub, ↓reduceIte]
        exact hx
  let f : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun z ↦ ⟨φ z.val, hφ_mem z.property⟩
  have hf_invol : Function.Involutive f := fun z ↦ Subtype.ext (hφ_invol z.val)
  refine ⟨f, hf_invol.bijective, ?_⟩
  rintro ⟨s, hs_meas, hs_rinv⟩
  have hs_eq : s = f := funext fun y ↦ by
    calc
      s y = f (f (s y)) := (hf_invol (s y)).symm
      _ = f y := congrArg f (hs_rinv y)
  rw [hs_eq] at hs_meas
  let A : Set (Icc (0 : ℝ) 1) := {z : Icc (0 : ℝ) 1 | 1 / 2 ≤ z.val}
  have hA_meas : MeasurableSet A :=
    (isClosed_Ici.preimage continuous_subtypeVal).measurableSet
  have himg_meas : MeasurableSet ((Subtype.val '' (f ⁻¹' A)) ∩ Ioo (0 : ℝ) (1 / 2)) :=
    ((MeasurableEmbedding.subtypeVal measurableSet_Icc).measurableSet_image.mpr
      (hs_meas hA_meas)).inter measurableSet_Ioo
  have himg_eq : (Subtype.val '' (f ⁻¹' A)) ∩ Ioo (0 : ℝ) (1 / 2) = V := by
    ext x
    simp only [mem_inter_iff, mem_image, mem_preimage, Subtype.exists, exists_and_right,
      exists_eq_right, A, mem_ofPred_eq]
    refine ⟨?_, fun hxV ↦ ?_⟩
    · rintro ⟨⟨hxIcc, hfx⟩, hxIoo⟩
      by_contra hxnotV
      have hxsub_notV : x - 2⁻¹ ∉ V := fun h ↦ by linarith [(hV_sub h).1, hxIoo.2]
      have hφx : φ x = x := by simp only [φ, hxnotV, hxsub_notV, ↓reduceIte]
      change 1 / 2 ≤ φ x at hfx
      linarith [hxIoo.2]
    · have hb := hV_sub hxV
      refine ⟨⟨⟨by linarith [hb.1], by linarith [hb.2]⟩, ?_⟩, hb⟩
      change 1 / 2 ≤ φ x
      simp only [φ, hxV, ↓reduceIte]
      linarith [hb.1]
  rw [himg_eq] at himg_meas
  exact hV_not_meas himg_meas

end ExamplesAndSharpness

end MeasureTheory

end FedererMorse
