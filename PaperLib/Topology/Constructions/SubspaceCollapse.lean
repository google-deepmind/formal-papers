module

public import PaperLib.Topology.Maps.OpenQuotient
public import TauCeti.Topology.Homotopy.Extension.Collapse

import PaperLib.Topology.Maps.Proper
import TauCeti.Topology.Constructions.FiniteGluing

/-!
# Properness of Finite-Set Gluings and Unpointed Subspace Collapses

This module develops two general-topological quotient constructions extending
`TauCeti.Topology.Constructions.Basic`, `TauCeti.Topology.Constructions.FiniteGluing`,
`TauCeti.Topology.Homotopy.Extension.Collapse`, `PaperLib.Topology.Maps.Proper`, and
`PaperLib.Topology.Maps.OpenQuotient`:

1. **Properness, separation, and metrizability of finite-set gluings (`PaperLib.Setoid.*`)**: for
   an equivalence relation `s` on `X` identifying only points of a finite set `t`, every
   point-fiber `Quotient.mk s ⁻¹' {q}` is finite
   (`PaperLib.Setoid.finite_preimage_quotient_mk_singleton`), without any topology on `X`. When
   `X` is a `T₁` topological space, `Quotient.mk s` is Bourbaki-proper
   (`PaperLib.Setoid.isProperMap_quotient_mk`), and proper-surjection descent transfers `T₁`,
   regularity, `T₃`, normality, `T₄`, weak local compactness, local compactness, second
   countability, and metrizability (`PaperLib.Setoid.t1Space_quotient`,
   `PaperLib.Setoid.regularSpace_quotient`, `PaperLib.Setoid.t3Space_quotient`,
   `PaperLib.Setoid.normalSpace_quotient`, `PaperLib.Setoid.t4Space_quotient`,
   `PaperLib.Setoid.weaklyLocallyCompactSpace_quotient`,
   `PaperLib.Setoid.locallyCompactSpace_quotient`,
   `PaperLib.Setoid.secondCountableTopology_quotient`,
   `PaperLib.Setoid.metrizableSpace_quotient`,
   `PaperLib.Setoid.metrizableSpace_quotient_of_separableSpace`).
2. **Unpointed subspace collapse `PaperLib.SubspaceCollapse A` (`X /_{\mathrm{col}} A`)**:
   quotient of a type or topological space `X` by the equivalence relation
   `PaperLib.Setoid.collapse A` identifying all points of `A` with one another and leaving
   `X \ A` unglued:
   - Universal descent (`PaperLib.SubspaceCollapse.lift`), functorial pair pushforwards
     (`PaperLib.SubspaceCollapse.map`, `PaperLib.SubspaceCollapse.mapEquiv`,
     `PaperLib.SubspaceCollapse.mapHomeomorph`), subsingleton/empty homeomorphisms
     (`PaperLib.SubspaceCollapse.subsingletonHomeomorph`,
     `PaperLib.SubspaceCollapse.emptyHomeomorph`), and open-complement embeddings for closed `A`
     (`PaperLib.SubspaceCollapse.image_mk_compl`,
     `PaperLib.SubspaceCollapse.isOpenEmbedding_domRestrict_mk`).
   - Explicit saturation formulas
     (`PaperLib.SubspaceCollapse.preimage_mk_image_mk_of_nonempty`,
     `PaperLib.SubspaceCollapse.preimage_mk_image_mk_of_disjoint`), separation-free closedness
     for closed `A` (`PaperLib.SubspaceCollapse.isClosedMap_mk`,
     `PaperLib.SubspaceCollapse.isClosedQuotientMap_mk`), normal and `T₄` descent
     (`PaperLib.SubspaceCollapse.normalSpace`, `PaperLib.SubspaceCollapse.t4Space`), and the
     sharp `T₁` characterization (`PaperLib.SubspaceCollapse.t1Space_iff`).
   - Properness for closed compact `A` and compact `A` in Hausdorff spaces
     (`PaperLib.SubspaceCollapse.isProperMap_mk_of_isClosed_of_isCompact`,
     `PaperLib.SubspaceCollapse.isProperMap_mk`), with `T₂`, `T₃`, weak/strong local compactness,
     second countability, and metrizability inheritance (`PaperLib.SubspaceCollapse.t2Space`,
     `PaperLib.SubspaceCollapse.t3Space`,
     `PaperLib.SubspaceCollapse.weaklyLocallyCompactSpace`,
     `PaperLib.SubspaceCollapse.locallyCompactSpace`,
     `PaperLib.SubspaceCollapse.secondCountableTopology`,
     `PaperLib.SubspaceCollapse.metrizableSpace`).
   - Contractible collapse homotopy equivalence (`PaperLib.SubspaceCollapse.homotopyEquiv`) for
     contractible subspaces satisfying `TauCeti.HasHomotopyExtensionProperty`, and concrete
     nontrivial real-line witnesses contrasting `Set.Icc (0 : ℝ) 1` with
     `PaperLib.SubspaceCollapse.intRange`.

## Main declarations

- `PaperLib.Setoid.finite_preimage_quotient_mk_singleton`,
  `PaperLib.Setoid.isProperMap_quotient_mk`, `PaperLib.Setoid.t1Space_quotient`,
  `PaperLib.Setoid.regularSpace_quotient`, `PaperLib.Setoid.t3Space_quotient`,
  `PaperLib.Setoid.normalSpace_quotient`, `PaperLib.Setoid.t4Space_quotient`,
  `PaperLib.Setoid.weaklyLocallyCompactSpace_quotient`,
  `PaperLib.Setoid.locallyCompactSpace_quotient`,
  `PaperLib.Setoid.secondCountableTopology_quotient`, `PaperLib.Setoid.metrizableSpace_quotient`,
  `PaperLib.Setoid.metrizableSpace_quotient_of_separableSpace`: finite fibers, Bourbaki
  properness, and separation/local-compactness/metrizability transfer for finite-set gluings.
- `PaperLib.Setoid.collapse`, `PaperLib.SubspaceCollapse`, `PaperLib.SubspaceCollapse.mk`,
  `PaperLib.SubspaceCollapse.lift`, `PaperLib.SubspaceCollapse.map`,
  `PaperLib.SubspaceCollapse.mapEquiv`, `PaperLib.SubspaceCollapse.mapHomeomorph`:
  subspace-collapse setoid, quotient carrier, universal descent, and pair functoriality.
- `PaperLib.SubspaceCollapse.subsingletonHomeomorph`,
  `PaperLib.SubspaceCollapse.emptyHomeomorph`, `PaperLib.SubspaceCollapse.image_mk_compl`,
  `PaperLib.SubspaceCollapse.isOpenEmbedding_domRestrict_mk`: trivial-locus homeomorphisms and
  open-complement embedding for closed `A`.
- `PaperLib.SubspaceCollapse.preimage_mk_image_mk_of_nonempty`,
  `PaperLib.SubspaceCollapse.preimage_mk_image_mk_of_disjoint`,
  `PaperLib.SubspaceCollapse.isClosedMap_mk`,
  `PaperLib.SubspaceCollapse.isClosedQuotientMap_mk`, `PaperLib.SubspaceCollapse.normalSpace`,
  `PaperLib.SubspaceCollapse.t1Space_iff`, `PaperLib.SubspaceCollapse.t4Space`: saturation,
  closedness, normality, `T₁` characterization, and `T₄` preservation.
- `PaperLib.SubspaceCollapse.isProperMap_mk_of_isClosed_of_isCompact`,
  `PaperLib.SubspaceCollapse.isProperMap_mk`, `PaperLib.SubspaceCollapse.t2Space`,
  `PaperLib.SubspaceCollapse.t3Space`, `PaperLib.SubspaceCollapse.weaklyLocallyCompactSpace`,
  `PaperLib.SubspaceCollapse.locallyCompactSpace`,
  `PaperLib.SubspaceCollapse.secondCountableTopology`,
  `PaperLib.SubspaceCollapse.metrizableSpace`: compact properness and
  Hausdorff/local-compactness/metrizability inheritance.
- `PaperLib.SubspaceCollapse.homotopyEquiv`: homotopy equivalence
  `X ≃ₕ PaperLib.SubspaceCollapse A` for contractible `A` with the homotopy extension property.
- `PaperLib.SubspaceCollapse.isProperMap_mk_Icc_zero_one`,
  `PaperLib.SubspaceCollapse.t2Space_Icc_zero_one`, `PaperLib.SubspaceCollapse.intRange`,
  `PaperLib.SubspaceCollapse.isClosedMap_mk_intRange`,
  `PaperLib.SubspaceCollapse.t4Space_intRange`,
  `PaperLib.SubspaceCollapse.not_isProperMap_mk_intRange`,
  `PaperLib.SubspaceCollapse.isClosedMap_and_t4Space_and_not_isProperMap_mk_intRange`: concrete
  real-line witnesses separating closed `T₄` collapses from proper collapses.
-/

public section

open ContinuousMap Filter Function Set Topology TopologicalSpace

namespace PaperLib

/-! ### Private local-compactness helper for proper surjections -/

section ProperLocallyCompactHelper

/-- Any proper surjective map from a `LocallyCompactSpace` preserves `LocallyCompactSpace`, without
requiring Hausdorffness or `R₁` separation. Each point of a compact fiber `f ⁻¹' {y}` has a compact
neighborhood inside `f ⁻¹' n`, finitely many of their interiors cover `f ⁻¹' {y}`, and the closed
map `f` pushes the union's interior to a neighborhood of `y` via `Set.kernImage`. -/
private lemma locallyCompactSpace_of_isProperMap {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} [LocallyCompactSpace X] (hf : IsProperMap f)
    (hsurj : Surjective f) : LocallyCompactSpace Y where
  local_compact_nhds y n hn := by
    choose K hK using fun x : f ⁻¹' {y} ↦
      local_compact_nhds (hf.continuous.continuousAt (mem_singleton_iff.mp x.property ▸ hn))
    obtain ⟨I, _, hIfin, hIcov⟩ :=
      (hf.isCompact_preimage isCompact_singleton).elim_finite_subcover_image
        (b := (univ : Set (f ⁻¹' {y}))) (c := fun x ↦ interior (K x))
        (fun _ _ ↦ isOpen_interior) fun x hx ↦
          mem_biUnion (mem_univ (⟨x, hx⟩ : f ⁻¹' {y}))
            (mem_interior_iff_mem_nhds.mpr (hK ⟨x, hx⟩).1)
    let C : Set X := ⋃ x ∈ I, K x
    have hCc : IsCompact C := hIfin.isCompact_biUnion fun x _ ↦ (hK x).2.2
    have hCsub : C ⊆ f ⁻¹' n := iUnion₂_subset fun x _ ↦ (hK x).2.1
    have hfib : f ⁻¹' {y} ⊆ interior C := hIcov.trans <|
      iUnion₂_subset fun x hx ↦ interior_mono (subset_iUnion₂ (s := fun x _ ↦ K x) x hx)
    refine ⟨f '' C, ?_, image_subset_iff.mpr hCsub, hCc.image hf.continuous⟩
    refine mem_of_superset
      ((isClosedMap_iff_kernImage.mp hf.isClosedMap isOpen_interior).mem_nhds
        (subset_kernImage_iff.mpr hfib (mem_singleton y)))
      fun z hz ↦ ?_
    obtain ⟨x, rfl⟩ := hsurj z
    exact mem_image_of_mem f (interior_subset (hz rfl))

end ProperLocallyCompactHelper

/-! ### Part 1: Properness, separation, and metrizability of finite-set gluings -/

namespace Setoid

section FiniteGluingFibers

variable {X : Type*} (s : _root_.Setoid X) {t : Set X}

/-- If an equivalence relation `s` on a set `X` identifies only points belonging to a finite subset
`t` (`s x y` and `x ≠ y` imply `x ∈ t`), then every equivalence class `(Quotient.mk s) ⁻¹' {q}` is
finite. -/
theorem finite_preimage_quotient_mk_singleton (ht : t.Finite)
    (hst : ∀ ⦃x y⦄, s x y → x ≠ y → x ∈ t) (q : Quotient s) :
    ((Quotient.mk s) ⁻¹' {q}).Finite := by
  induction q using Quotient.inductionOn with | h x => ?_
  refine (ht.insert x).subset fun y hy ↦ ?_
  have hxy : s y x := Quotient.exact hy
  by_cases hne : y = x
  · exact mem_insert_iff.mpr (.inl hne)
  · exact mem_insert_iff.mpr (.inr (hst hxy hne))

end FiniteGluingFibers

section FiniteGluingProperAndSeparation

variable {X : Type*} (s : _root_.Setoid X) {t : Set X} [TopologicalSpace X]
  (ht : t.Finite) (hst : ∀ ⦃x y⦄, s x y → x ≠ y → x ∈ t)
include ht hst

/-- If an equivalence relation `s` on a `T₁` topological space `X` identifies only points of a
finite set `t`, then the canonical quotient map `Quotient.mk s : X → Quotient s` is Bourbaki-proper.
-/
theorem isProperMap_quotient_mk [T1Space X] : IsProperMap (Quotient.mk s) :=
  isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨continuous_quotient_mk', _root_.Setoid.isClosedMap_quotient_mk s ht hst,
      fun q ↦ (finite_preimage_quotient_mk_singleton s ht hst q).isCompact⟩

/-- If an equivalence relation `s` on a `T₁` space `X` identifies only points of a finite set `t`,
then `Quotient s` is a `T₁` space. -/
theorem t1Space_quotient [T1Space X] : T1Space (Quotient s) :=
  (isProperMap_quotient_mk s ht hst).t1Space Quotient.mk_surjective

/-- If an equivalence relation `s` on a `T₃` space `X` identifies only points of a finite set `t`,
then `Quotient s` is a regular space. -/
theorem regularSpace_quotient [T3Space X] : RegularSpace (Quotient s) :=
  (isProperMap_quotient_mk s ht hst).regularSpace Quotient.mk_surjective

/-- If an equivalence relation `s` on a `T₃` space `X` identifies only points of a finite set `t`,
then `Quotient s` is a `T₃` space. -/
theorem t3Space_quotient [T3Space X] : T3Space (Quotient s) :=
  (isProperMap_quotient_mk s ht hst).t3Space Quotient.mk_surjective

/-- If an equivalence relation `s` on a `T₄` space `X` identifies only points of a finite set `t`,
then `Quotient s` is a normal space. -/
theorem normalSpace_quotient [T4Space X] : NormalSpace (Quotient s) :=
  (isProperMap_quotient_mk s ht hst).normalSpace Quotient.mk_surjective

/-- If an equivalence relation `s` on a `T₄` space `X` identifies only points of a finite set `t`,
then `Quotient s` is a `T₄` space. -/
theorem t4Space_quotient [T4Space X] : T4Space (Quotient s) :=
  (isProperMap_quotient_mk s ht hst).t4Space Quotient.mk_surjective

/-- If an equivalence relation `s` on a weakly locally compact `T₁` space `X` identifies only
points of a finite set `t`, then `Quotient s` is weakly locally compact. -/
theorem weaklyLocallyCompactSpace_quotient [T1Space X] [WeaklyLocallyCompactSpace X] :
    WeaklyLocallyCompactSpace (Quotient s) :=
  (isProperMap_quotient_mk s ht hst).weaklyLocallyCompactSpace Quotient.mk_surjective

/-- If an equivalence relation `s` on a locally compact `T₁` space `X` identifies only points of a
finite set `t`, then `Quotient s` is locally compact. -/
theorem locallyCompactSpace_quotient [T1Space X] [LocallyCompactSpace X] :
    LocallyCompactSpace (Quotient s) :=
  locallyCompactSpace_of_isProperMap (isProperMap_quotient_mk s ht hst) Quotient.mk_surjective

/-- If an equivalence relation `s` on a second-countable `T₁` space `X` identifies only points of a
finite set `t`, then `Quotient s` is second-countable. -/
theorem secondCountableTopology_quotient [T1Space X] [SecondCountableTopology X] :
    SecondCountableTopology (Quotient s) :=
  (isProperMap_quotient_mk s ht hst).secondCountableTopology Quotient.mk_surjective

/-- If an equivalence relation `s` on a second-countable `T₃` space `X` identifies only points of a
finite set `t`, then `Quotient s` is metrizable. -/
theorem metrizableSpace_quotient [SecondCountableTopology X] [T3Space X] :
    MetrizableSpace (Quotient s) :=
  (isProperMap_quotient_mk s ht hst).metrizableSpace Quotient.mk_surjective

/-- If an equivalence relation `s` on a separable metrizable space `X` identifies only points of a
finite set `t`, then `Quotient s` is metrizable. -/
theorem metrizableSpace_quotient_of_separableSpace [SeparableSpace X] [MetrizableSpace X] :
    MetrizableSpace (Quotient s) :=
  (isProperMap_quotient_mk s ht hst).metrizableSpace_of_separableSpace Quotient.mk_surjective

end FiniteGluingProperAndSeparation

/-! ### Part 2: Unpointed subspace collapse `SubspaceCollapse A` -/

section CollapseSetoid

variable {X : Type*}

/-- The equivalence relation on `X` collapsing a subset `A ⊆ X` into a single equivalence class and
leaving every point outside `A` in a singleton equivalence class: `x` and `y` are related if and
only if `x = y` or both `x ∈ A` and `y ∈ A`. -/
@[expose]
def collapse (A : Set X) : _root_.Setoid X where
  r x y := x = y ∨ x ∈ A ∧ y ∈ A
  iseqv :=
    { refl := fun _ ↦ .inl rfl
      symm := by
        rintro _ _ (rfl | ⟨hx, hy⟩)
        · exact .inl rfl
        · exact .inr ⟨hy, hx⟩
      trans := by
        rintro _ _ _ (rfl | ⟨hx, hy⟩) (rfl | ⟨hy', hz⟩)
        · exact .inl rfl
        · exact .inr ⟨hy', hz⟩
        · exact .inr ⟨hx, hy⟩
        · exact .inr ⟨hx, hz⟩ }

/-- Definitional expansion of the underlying relation of `PaperLib.Setoid.collapse`. -/
lemma collapse_def (A : Set X) :
    (collapse A).r = fun x y ↦ x = y ∨ x ∈ A ∧ y ∈ A :=
  rfl

/-- Two points are related by `PaperLib.Setoid.collapse A` if and only if they are equal or both
lie in `A`. Not tagged `@[grind =]` because `Setoid.r (collapse A) x y` leaves `A : Set X`
uninstantiable in `grind` E-matching (`PaperLib.SubspaceCollapse.mk_eq_mk_iff` carries
`@[simp, grind =]` on the quotient). -/
@[simp]
lemma collapse_r_iff {A : Set X} {x y : X} :
    collapse A x y ↔ x = y ∨ x ∈ A ∧ y ∈ A :=
  Iff.rfl

end CollapseSetoid

end Setoid

/-- The unpointed subspace collapse $X /_{\mathrm{col}} A$, defined as the quotient of `X` by
`PaperLib.Setoid.collapse A`. Points of `A` are identified to a single point whenever `A` is
nonempty, while for `A = ∅` no extra point is adjoined and `X` is left unchanged. -/
@[expose]
def SubspaceCollapse {X : Type*} (A : Set X) : Type _ :=
  Quotient (Setoid.collapse A)

namespace SubspaceCollapse

/-! #### Set-theoretic projection, universal descent, and pair functoriality -/

section Basic

variable {X Y Z : Type*}

/-- Canonical quotient projection $\pi_A : X \to X /_{\mathrm{col}} A$. -/
@[expose]
def mk (A : Set X) (x : X) : SubspaceCollapse A :=
  Quotient.mk (Setoid.collapse A) x

/-- Definitional expansion of `PaperLib.SubspaceCollapse.mk`. -/
lemma mk_def (A : Set X) (x : X) :
    mk A x = Quotient.mk (Setoid.collapse A) x :=
  rfl

/-- The canonical projection `PaperLib.SubspaceCollapse.mk A` is surjective. -/
theorem mk_surjective (A : Set X) : Surjective (mk A) :=
  Quotient.mk_surjective

/-- Quotient induction principle for `PaperLib.SubspaceCollapse A`. -/
@[elab_as_elim]
lemma ind {A : Set X} {motive : SubspaceCollapse A → Prop}
    (h : ∀ x, motive (mk A x)) (q : SubspaceCollapse A) : motive q :=
  Quotient.ind h q

/-- Two points have equal images in `PaperLib.SubspaceCollapse A` if and only if they are equal or
both belong to `A`. -/
@[simp, grind =]
lemma mk_eq_mk_iff {A : Set X} {x y : X} :
    mk A x = mk A y ↔ x = y ∨ x ∈ A ∧ y ∈ A :=
  Quotient.eq

/-- Any two elements of `A` have the same image under `PaperLib.SubspaceCollapse.mk A`. -/
lemma mk_eq_mk_of_mem {A : Set X} {x y : X} (hx : x ∈ A) (hy : y ∈ A) :
    mk A x = mk A y :=
  mk_eq_mk_iff.mpr (.inr ⟨hx, hy⟩)

/-- Universal set-theoretic descent out of `PaperLib.SubspaceCollapse A`: any function `f : X → Y`
constant on `A` descends to `SubspaceCollapse A → Y`. -/
@[expose]
def lift (A : Set X) (f : X → Y) (hf : ∀ x ∈ A, ∀ y ∈ A, f x = f y) :
    SubspaceCollapse A → Y :=
  Quotient.lift f fun x y hxy ↦ by
    rcases Setoid.collapse_r_iff.mp hxy with rfl | ⟨hx, hy⟩
    · rfl
    · exact hf x hx y hy

/-- Definitional expansion of `PaperLib.SubspaceCollapse.lift`. -/
lemma lift_def (A : Set X) (f : X → Y) (hf : ∀ x ∈ A, ∀ y ∈ A, f x = f y) :
    lift A f hf = Quotient.lift f (fun x y hxy ↦ by
      rcases Setoid.collapse_r_iff.mp hxy with rfl | ⟨hx, hy⟩
      · rfl
      · exact hf x hx y hy) :=
  rfl

/-- Evaluating `PaperLib.SubspaceCollapse.lift` on `PaperLib.SubspaceCollapse.mk A x` recovers
`f x`. -/
@[simp, grind =]
lemma lift_mk (A : Set X) (f : X → Y) (hf : ∀ x ∈ A, ∀ y ∈ A, f x = f y) (x : X) :
    lift A f hf (mk A x) = f x :=
  rfl

/-- Uniqueness in the universal property of `PaperLib.SubspaceCollapse A`: a map
`g : SubspaceCollapse A → Y` satisfying `g (mk A x) = f x` for all `x` equals `lift A f hf`. -/
theorem lift_unique {A : Set X} {f : X → Y} (hf : ∀ x ∈ A, ∀ y ∈ A, f x = f y)
    {g : SubspaceCollapse A → Y} (hg : ∀ x, g (mk A x) = f x) :
    g = lift A f hf := by
  ext q
  induction q using ind with
  | h x => exact hg x

/-- The subspace collapse of a subsingleton type is a subsingleton. -/
@[expose]
instance instSubsingleton (A : Set X) [Subsingleton X] : Subsingleton (SubspaceCollapse A) :=
  inferInstanceAs (Subsingleton (Quotient (Setoid.collapse A)))

/-- The subspace collapse of a nonempty type is nonempty. -/
@[expose]
instance instNonempty (A : Set X) [Nonempty X] : Nonempty (SubspaceCollapse A) :=
  Nonempty.map (mk A) inferInstance

/-- Canonical `Inhabited` instance on `PaperLib.SubspaceCollapse A` inherited from
`Inhabited X`. -/
instance instInhabited (A : Set X) [Inhabited X] : Inhabited (SubspaceCollapse A) :=
  ⟨mk A default⟩

/-- Functorial pushforward $\overline{f}_{A, B} : X /_{\mathrm{col}} A \to Y /_{\mathrm{col}} B$
associated to a map of pairs `f : X → Y` satisfying `Set.MapsTo f A B`. -/
@[expose]
def map (A : Set X) (B : Set Y) (f : X → Y) (hf : MapsTo f A B) :
    SubspaceCollapse A → SubspaceCollapse B :=
  lift A (mk B ∘ f) fun _ hx _ hy ↦ mk_eq_mk_of_mem (hf hx) (hf hy)

/-- Definitional expansion of `PaperLib.SubspaceCollapse.map`. -/
lemma map_def (A : Set X) (B : Set Y) (f : X → Y) (hf : MapsTo f A B) :
    map A B f hf = lift A (mk B ∘ f) (fun _ hx _ hy ↦ mk_eq_mk_of_mem (hf hx) (hf hy)) :=
  rfl

/-- Evaluating `PaperLib.SubspaceCollapse.map` on `PaperLib.SubspaceCollapse.mk A x` gives
`mk B (f x)`. -/
@[simp, grind =]
lemma map_mk (A : Set X) (B : Set Y) (f : X → Y) (hf : MapsTo f A B) (x : X) :
    map A B f hf (mk A x) = mk B (f x) :=
  rfl

/-- Uniqueness of the pair pushforward `PaperLib.SubspaceCollapse.map`. -/
theorem map_unique {A : Set X} {B : Set Y} {f : X → Y} (hf : MapsTo f A B)
    {g : SubspaceCollapse A → SubspaceCollapse B} (hg : ∀ x, g (mk A x) = mk B (f x)) :
    g = map A B f hf :=
  lift_unique _ hg

/-- Pushing forward along the identity map on `(X, A)` fixes every point of
`PaperLib.SubspaceCollapse A`. -/
@[simp, grind =]
lemma map_id (A : Set X) (q : SubspaceCollapse A) :
    map A A id (mapsTo_id A) q = q := by
  induction q using ind with
  | h x => rfl

/-- Point-free identity law for `PaperLib.SubspaceCollapse.map`. -/
@[simp]
lemma map_id_fun (A : Set X) :
    map A A id (mapsTo_id A) = id := by
  ext q
  exact map_id A q

/-- Pair pushforwards `PaperLib.SubspaceCollapse.map` compose functorially on elements. -/
@[simp, grind =]
lemma map_comp {A : Set X} {B : Set Y} {C : Set Z} {f : X → Y} {g : Y → Z}
    (hf : MapsTo f A B) (hg : MapsTo g B C) (q : SubspaceCollapse A) :
    map B C g hg (map A B f hf q) = map A C (g ∘ f) (hg.comp hf) q := by
  induction q using ind with
  | h x => rfl

/-- Point-free composition law for `PaperLib.SubspaceCollapse.map`. -/
lemma map_comp_fun {A : Set X} {B : Set Y} {C : Set Z} {f : X → Y} {g : Y → Z}
    (hf : MapsTo f A B) (hg : MapsTo g B C) :
    map B C g hg ∘ map A B f hf = map A C (g ∘ f) (hg.comp hf) := by
  ext q
  exact map_comp hf hg q

/-- Equivalence `SubspaceCollapse A ≃ SubspaceCollapse B` induced by a bijection `e : X ≃ Y`
carrying `A` onto `B` (`e '' A = B`). -/
@[expose]
def mapEquiv {A : Set X} {B : Set Y} (e : X ≃ Y) (he : e '' A = B) :
    SubspaceCollapse A ≃ SubspaceCollapse B where
  toFun := map A B e (mapsTo_iff_image_subset.mpr he.le)
  invFun := map B A e.symm (mapsTo_iff_image_subset.mpr (he ▸ e.symm_image_image A).le)
  left_inv q := by
    rw [map_comp]
    induction q using ind with
    | h x => simp
  right_inv q := by
    rw [map_comp]
    induction q using ind with
    | h y => simp

/-- Definitional expansion of `PaperLib.SubspaceCollapse.mapEquiv`. -/
lemma mapEquiv_def {A : Set X} {B : Set Y} (e : X ≃ Y) (he : e '' A = B) :
    mapEquiv e he =
      { toFun := map A B e (mapsTo_iff_image_subset.mpr he.le)
        invFun := map B A e.symm (mapsTo_iff_image_subset.mpr (he ▸ e.symm_image_image A).le)
        left_inv := fun q ↦ by
          rw [map_comp]
          induction q using ind with
          | h x => simp
        right_inv := fun q ↦ by
          rw [map_comp]
          induction q using ind with
          | h y => simp } :=
  rfl

/-- Forward evaluation of `PaperLib.SubspaceCollapse.mapEquiv` on `mk A x`. -/
@[simp, grind =]
lemma mapEquiv_apply {A : Set X} {B : Set Y} (e : X ≃ Y) (he : e '' A = B) (x : X) :
    mapEquiv e he (mk A x) = mk B (e x) :=
  rfl

/-- Inverse evaluation of `PaperLib.SubspaceCollapse.mapEquiv` on `mk B y`. -/
@[simp, grind =]
lemma mapEquiv_symm_apply {A : Set X} {B : Set Y} (e : X ≃ Y) (he : e '' A = B) (y : Y) :
    (mapEquiv e he).symm (mk B y) = mk A (e.symm y) :=
  rfl

/-- `PaperLib.SubspaceCollapse.mapEquiv` sends the identity equivalence on `X` to `Equiv.refl`. -/
@[simp, grind =]
lemma mapEquiv_refl (A : Set X) :
    mapEquiv (Equiv.refl X) (by simp) = Equiv.refl (SubspaceCollapse A) := by
  ext q
  induction q using ind with
  | h x => rfl

/-- Symmetry of `PaperLib.SubspaceCollapse.mapEquiv` commutes with `Equiv.symm`. -/
@[simp, grind =]
lemma mapEquiv_symm {A : Set X} {B : Set Y} (e : X ≃ Y) (he : e '' A = B) :
    (mapEquiv e he).symm = mapEquiv e.symm (he ▸ e.symm_image_image A) := by
  ext q
  induction q using ind with
  | h y => rfl

/-- Transitivity of `PaperLib.SubspaceCollapse.mapEquiv` commutes with `Equiv.trans`. -/
@[simp, grind =]
lemma mapEquiv_trans {A : Set X} {B : Set Y} {C : Set Z} (e₁ : X ≃ Y) (he₁ : e₁ '' A = B)
    (e₂ : Y ≃ Z) (he₂ : e₂ '' B = C) :
    (mapEquiv e₁ he₁).trans (mapEquiv e₂ he₂) =
      mapEquiv (e₁.trans e₂) (by rw [Equiv.coe_trans, image_comp, he₁, he₂]) := by
  ext q
  induction q using ind with
  | h x => rfl

/-- The image of the complement `Aᶜ` under `PaperLib.SubspaceCollapse.mk A` equals the complement
of the image of `A`. -/
theorem image_mk_compl (A : Set X) :
    mk A '' Aᶜ = (mk A '' A)ᶜ :=
  _root_.Setoid.image_quotient_mk_compl (Setoid.collapse A) fun _ _ hxy hne ↦
    (hxy.resolve_left hne).1

/-- Saturation formula when `S` meets `A`: the `mk A`-saturation `mk A ⁻¹' (mk A '' S)` equals
`S ∪ A`. -/
theorem preimage_mk_image_mk_of_nonempty {A S : Set X} (hSA : (S ∩ A).Nonempty) :
    mk A ⁻¹' (mk A '' S) = S ∪ A := by
  ext y
  simp only [mem_preimage, mem_image, mk_eq_mk_iff, mem_union]
  constructor
  · rintro ⟨x, hxS, rfl | ⟨_, hyA⟩⟩
    · exact .inl hxS
    · exact .inr hyA
  · rintro (hyS | hyA)
    · exact ⟨y, hyS, .inl rfl⟩
    · obtain ⟨x, hxS, hxA⟩ := hSA
      exact ⟨x, hxS, .inr ⟨hxA, hyA⟩⟩

/-- Saturation formula when `S` is disjoint from `A`: `S` is already saturated under `mk A`, so
`mk A ⁻¹' (mk A '' S) = S`. -/
theorem preimage_mk_image_mk_of_disjoint {A S : Set X} (hSA : Disjoint S A) :
    mk A ⁻¹' (mk A '' S) = S := by
  ext y
  simp only [mem_preimage, mem_image, mk_eq_mk_iff]
  constructor
  · rintro ⟨x, hxS, rfl | ⟨hxA, _⟩⟩
    · exact hxS
    · exact (disjoint_left.mp hSA hxS hxA).elim
  · intro hyS
    exact ⟨y, hyS, .inl rfl⟩

end Basic

/-! #### Quotient topology, structural homeomorphisms, separation, properness, and homotopy -/

section Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Quotient topology on `PaperLib.SubspaceCollapse A` coinduced along
`PaperLib.SubspaceCollapse.mk A`. -/
instance instTopologicalSpace (A : Set X) : TopologicalSpace (SubspaceCollapse A) :=
  inferInstanceAs (TopologicalSpace (Quotient (Setoid.collapse A)))

/-- The canonical projection `PaperLib.SubspaceCollapse.mk A : X → SubspaceCollapse A` is
continuous. -/
@[fun_prop]
theorem continuous_mk (A : Set X) : Continuous (mk A) :=
  continuous_quotient_mk'

/-- The canonical projection `PaperLib.SubspaceCollapse.mk A : X → SubspaceCollapse A` is a
topological quotient map. -/
theorem isQuotientMap_mk (A : Set X) : IsQuotientMap (mk A) :=
  isQuotientMap_quotient_mk'

/-- Universal topological property of `PaperLib.SubspaceCollapse A`: `lift A f hf` is continuous
if and only if `f : X → Y` is continuous. -/
@[simp]
theorem continuous_lift_iff {A : Set X} {f : X → Y} (hf : ∀ x ∈ A, ∀ y ∈ A, f x = f y) :
    Continuous (lift A f hf) ↔ Continuous f :=
  (isQuotientMap_mk A).continuous_iff

/-- A continuous map `f : X → Y` constant on `A` descends to a continuous map
`PaperLib.SubspaceCollapse.lift A f hf : SubspaceCollapse A → Y`. -/
theorem continuous_lift {A : Set X} {f : X → Y} (hf : ∀ x ∈ A, ∀ y ∈ A, f x = f y)
    (hcont : Continuous f) : Continuous (lift A f hf) :=
  (continuous_lift_iff hf).mpr hcont

/-- Functorial continuity: any continuous map `f : X → Y` mapping `A` into `B` induces a continuous
map `PaperLib.SubspaceCollapse.map A B f hf : SubspaceCollapse A → SubspaceCollapse B`. -/
theorem continuous_map {A : Set X} {B : Set Y} {f : X → Y} (hf : MapsTo f A B)
    (hcont : Continuous f) : Continuous (map A B f hf) :=
  continuous_lift _ ((continuous_mk B).comp hcont)

/-- Homeomorphism `SubspaceCollapse A ≃ₜ SubspaceCollapse B` induced by a homeomorphism
`e : X ≃ₜ Y` satisfying `e '' A = B`. -/
@[expose]
def mapHomeomorph {A : Set X} {B : Set Y} (e : X ≃ₜ Y) (he : e '' A = B) :
    SubspaceCollapse A ≃ₜ SubspaceCollapse B where
  toEquiv := mapEquiv e.toEquiv he
  continuous_toFun := continuous_map (mapsTo_iff_image_subset.mpr he.le) e.continuous
  continuous_invFun := continuous_map
    (mapsTo_iff_image_subset.mpr (he ▸ e.toEquiv.symm_image_image A).le) e.symm.continuous

/-- Definitional expansion of `PaperLib.SubspaceCollapse.mapHomeomorph`. -/
lemma mapHomeomorph_def {A : Set X} {B : Set Y} (e : X ≃ₜ Y) (he : e '' A = B) :
    mapHomeomorph e he =
      { toEquiv := mapEquiv e.toEquiv he
        continuous_toFun := continuous_map (mapsTo_iff_image_subset.mpr he.le) e.continuous
        continuous_invFun := continuous_map
          (mapsTo_iff_image_subset.mpr (he ▸ e.toEquiv.symm_image_image A).le)
          e.symm.continuous } :=
  rfl

/-- Forward evaluation of `PaperLib.SubspaceCollapse.mapHomeomorph` on `mk A x`. -/
@[simp, grind =]
lemma mapHomeomorph_apply {A : Set X} {B : Set Y} (e : X ≃ₜ Y) (he : e '' A = B) (x : X) :
    mapHomeomorph e he (mk A x) = mk B (e x) :=
  rfl

/-- Inverse evaluation of `PaperLib.SubspaceCollapse.mapHomeomorph` on `mk B y`. -/
@[simp, grind =]
lemma mapHomeomorph_symm_apply {A : Set X} {B : Set Y} (e : X ≃ₜ Y) (he : e '' A = B) (y : Y) :
    (mapHomeomorph e he).symm (mk B y) = mk A (e.symm y) :=
  rfl

/-- Any subspace collapse of a compact space is compact. -/
@[expose]
instance instCompactSpace (A : Set X) [CompactSpace X] : CompactSpace (SubspaceCollapse A) :=
  inferInstanceAs (CompactSpace (Quotient (Setoid.collapse A)))

/-- When `A` has at most one element (`A.Subsingleton`), no distinct points are glued and
`PaperLib.SubspaceCollapse.mk A` upgrades to a homeomorphism `X ≃ₜ SubspaceCollapse A` with
inverse `lift A id _`. -/
@[expose]
def subsingletonHomeomorph {A : Set X} (hA : A.Subsingleton) : X ≃ₜ SubspaceCollapse A where
  toFun := mk A
  invFun := lift A id fun _ hx _ hy ↦ hA hx hy
  left_inv _ := rfl
  right_inv q := by
    induction q using ind with
    | h x => rfl
  continuous_toFun := continuous_mk A
  continuous_invFun := continuous_lift _ continuous_id

/-- Definitional expansion of `PaperLib.SubspaceCollapse.subsingletonHomeomorph`. -/
lemma subsingletonHomeomorph_def {A : Set X} (hA : A.Subsingleton) :
    subsingletonHomeomorph hA =
      { toFun := mk A
        invFun := lift A id fun _ hx _ hy ↦ hA hx hy
        left_inv := fun _ ↦ rfl
        right_inv := fun q ↦ by
          induction q using ind with
          | h x => rfl
        continuous_toFun := continuous_mk A
        continuous_invFun := continuous_lift _ continuous_id } :=
  rfl

/-- Forward evaluation of `PaperLib.SubspaceCollapse.subsingletonHomeomorph`. -/
@[simp, grind =]
lemma subsingletonHomeomorph_apply {A : Set X} (hA : A.Subsingleton) (x : X) :
    subsingletonHomeomorph hA x = mk A x :=
  rfl

/-- Inverse evaluation of `PaperLib.SubspaceCollapse.subsingletonHomeomorph` on `mk A x`. -/
@[simp, grind =]
lemma subsingletonHomeomorph_symm_mk {A : Set X} (hA : A.Subsingleton) (x : X) :
    (subsingletonHomeomorph hA).symm (mk A x) = x :=
  rfl

/-- Collapsing the empty subset `∅ : Set X` leaves `X` unchanged up to canonical homeomorphism
`X ≃ₜ SubspaceCollapse (∅ : Set X)`. -/
@[expose]
def emptyHomeomorph : X ≃ₜ SubspaceCollapse (∅ : Set X) :=
  subsingletonHomeomorph subsingleton_empty

/-- Definitional expansion of `PaperLib.SubspaceCollapse.emptyHomeomorph`. -/
lemma emptyHomeomorph_def :
    (emptyHomeomorph : X ≃ₜ SubspaceCollapse (∅ : Set X)) =
      subsingletonHomeomorph subsingleton_empty :=
  rfl

/-- Forward evaluation of `PaperLib.SubspaceCollapse.emptyHomeomorph`. -/
@[simp, grind =]
lemma emptyHomeomorph_apply (x : X) :
    emptyHomeomorph x = mk (∅ : Set X) x :=
  rfl

/-- Inverse evaluation of `PaperLib.SubspaceCollapse.emptyHomeomorph` on `mk ∅ x`. -/
@[simp, grind =]
lemma emptyHomeomorph_symm_mk (x : X) :
    emptyHomeomorph.symm (mk (∅ : Set X) x) = x :=
  rfl

/-- When `A` is closed in `X`, restricting `PaperLib.SubspaceCollapse.mk A` to the complement
`Aᶜ` yields an open embedding `Aᶜ → SubspaceCollapse A` with image `(mk A '' A)ᶜ`
(`image_mk_compl`). -/
theorem isOpenEmbedding_domRestrict_mk {A : Set X} (hA : IsClosed A) :
    IsOpenEmbedding (Aᶜ.domRestrict (mk A)) :=
  _root_.Setoid.isOpenEmbedding_domRestrict_quotient_mk_of_isOpen (Setoid.collapse A)
    hA.isOpen_compl fun _ _ hx hxy ↦ hxy.resolve_right fun h ↦ hx h.1

/-- Without any separation assumption on `X`, if `A ⊆ X` is closed, then
`PaperLib.SubspaceCollapse.mk A` is a closed map. -/
theorem isClosedMap_mk {A : Set X} (hA : IsClosed A) : IsClosedMap (mk A) := by
  intro F hF
  rw [← (isQuotientMap_mk A).isClosed_preimage]
  by_cases hFA : (F ∩ A).Nonempty
  · rw [preimage_mk_image_mk_of_nonempty hFA]
    exact hF.union hA
  · rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hFA
    rwa [preimage_mk_image_mk_of_disjoint hFA]

/-- Without any separation assumption on `X`, if `A ⊆ X` is closed, then
`PaperLib.SubspaceCollapse.mk A` is a closed quotient map. -/
theorem isClosedQuotientMap_mk {A : Set X} (hA : IsClosed A) :
    IsClosedQuotientMap (mk A) :=
  .of_isClosedMap_isQuotientMap (isClosedMap_mk hA) (isQuotientMap_mk A)

/-- Collapsing a closed subset `A` of a normal space `X` yields a normal space. -/
theorem normalSpace {A : Set X} (hA : IsClosed A) [NormalSpace X] :
    NormalSpace (SubspaceCollapse A) :=
  (isClosedQuotientMap_mk hA).normalSpace

/-- Sharp `T₁` criterion on a `T₁` ambient space `X`: `PaperLib.SubspaceCollapse A` is `T₁` if
and only if `A` is closed in `X` or `A` has at most one element (`A.Subsingleton`). -/
theorem t1Space_iff {A : Set X} [T1Space X] :
    T1Space (SubspaceCollapse A) ↔ IsClosed A ∨ A.Subsingleton := by
  constructor
  · intro hT1
    by_cases hsub : A.Subsingleton
    · exact .inr hsub
    · obtain ⟨a₀, ha₀, _, _, _⟩ := not_subsingleton_iff.mp hsub
      refine .inl ?_
      have hcl : IsClosed (mk A ⁻¹' {mk A a₀}) :=
        (@isClosed_singleton _ _ hT1 (mk A a₀)).preimage (continuous_mk A)
      have hpre : mk A ⁻¹' {mk A a₀} = A := by
        ext x
        simp only [mem_preimage, mem_singleton_iff, mk_eq_mk_iff]
        exact ⟨fun h ↦ h.elim (fun hxeq ↦ hxeq ▸ ha₀) And.left, fun hx ↦ .inr ⟨hx, ha₀⟩⟩
      rwa [hpre] at hcl
  · rintro (hA | hsub)
    · exact (isClosedQuotientMap_mk hA).t1Space
    · exact (subsingletonHomeomorph hsub).t1Space

/-- Collapsing a closed subset `A` of a `T₄` space `X` yields a `T₄` space (hence `T₃` and
Hausdorff). -/
theorem t4Space {A : Set X} (hA : IsClosed A) [T4Space X] :
    T4Space (SubspaceCollapse A) :=
  (isClosedQuotientMap_mk hA).t4Space

/-- When `A ⊆ X` is both closed and compact (with no separation assumption on `X`), the collapse
projection `PaperLib.SubspaceCollapse.mk A : X → SubspaceCollapse A` is Bourbaki-proper. -/
theorem isProperMap_mk_of_isClosed_of_isCompact {A : Set X} (hAc : IsClosed A)
    (hAk : IsCompact A) : IsProperMap (mk A) := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨continuous_mk A, isClosedMap_mk hAc, fun q ↦ ?_⟩
  induction q using ind with
  | h x =>
    by_cases hxA : x ∈ A
    · have hpre : mk A ⁻¹' {mk A x} = A := by
        simpa only [image_singleton, singleton_union, insert_eq_of_mem hxA] using
          preimage_mk_image_mk_of_nonempty (S := {x}) ⟨x, mem_singleton x, hxA⟩
      rwa [hpre]
    · have hpre : mk A ⁻¹' {mk A x} = {x} := by
        simpa only [image_singleton] using
          preimage_mk_image_mk_of_disjoint (S := {x}) (disjoint_singleton_left.mpr hxA)
      rw [hpre]
      exact isCompact_singleton

/-- In a Hausdorff space `X`, collapsing any compact subset `A` yields a Bourbaki-proper projection
`PaperLib.SubspaceCollapse.mk A : X → SubspaceCollapse A`. -/
theorem isProperMap_mk {A : Set X} [T2Space X] (hAk : IsCompact A) :
    IsProperMap (mk A) :=
  isProperMap_mk_of_isClosed_of_isCompact hAk.isClosed hAk

/-- Collapsing a compact subset `A` of a Hausdorff space `X` yields a Hausdorff space. -/
theorem t2Space {A : Set X} [T2Space X] (hAk : IsCompact A) :
    T2Space (SubspaceCollapse A) :=
  (isProperMap_mk hAk).t2Space (mk_surjective A)

/-- Collapsing a compact subset `A` of a `T₃` space `X` yields a `T₃` space. -/
theorem t3Space {A : Set X} [T3Space X] (hAk : IsCompact A) :
    T3Space (SubspaceCollapse A) :=
  (isProperMap_mk hAk).t3Space (mk_surjective A)

/-- Collapsing a compact subset `A` of a weakly locally compact Hausdorff space `X` yields a weakly
locally compact space. -/
theorem weaklyLocallyCompactSpace {A : Set X} [T2Space X] [WeaklyLocallyCompactSpace X]
    (hAk : IsCompact A) : WeaklyLocallyCompactSpace (SubspaceCollapse A) :=
  (isProperMap_mk hAk).weaklyLocallyCompactSpace (mk_surjective A)

/-- Collapsing a compact subset `A` of a locally compact Hausdorff space `X` yields a locally
compact space. -/
theorem locallyCompactSpace {A : Set X} [T2Space X] [LocallyCompactSpace X]
    (hAk : IsCompact A) : LocallyCompactSpace (SubspaceCollapse A) :=
  locallyCompactSpace_of_isProperMap (isProperMap_mk hAk) (mk_surjective A)

/-- Collapsing a compact subset `A` of a second-countable Hausdorff space `X` yields a
second-countable space. -/
theorem secondCountableTopology {A : Set X} [T2Space X] [SecondCountableTopology X]
    (hAk : IsCompact A) : SecondCountableTopology (SubspaceCollapse A) :=
  (isProperMap_mk hAk).secondCountableTopology (mk_surjective A)

/-- Collapsing a compact subset `A` of a second-countable `T₃` space `X` yields a metrizable space.
-/
theorem metrizableSpace {A : Set X} [SecondCountableTopology X] [T3Space X]
    (hAk : IsCompact A) : MetrizableSpace (SubspaceCollapse A) :=
  (isProperMap_mk hAk).metrizableSpace (mk_surjective A)

/-- **Contractible subspace collapse homotopy equivalence**: if `A ⊆ X` is contractible and has the
homotopy extension property (`TauCeti.HasHomotopyExtensionProperty A`), then the canonical collapse
projection `PaperLib.SubspaceCollapse.mk A` upgrades to a homotopy equivalence
`X ≃ₕ SubspaceCollapse A`. -/
@[expose]
noncomputable def homotopyEquiv {A : Set X} [ContractibleSpace A]
    (hA : TauCeti.HasHomotopyExtensionProperty A) : X ≃ₕ SubspaceCollapse A :=
  hA.collapseHomotopyEquiv (q := ⟨mk A, continuous_mk A⟩) (isQuotientMap_mk A)
    fun _ _ ↦ mk_eq_mk_iff

/-- Definitional expansion of `PaperLib.SubspaceCollapse.homotopyEquiv`. -/
lemma homotopyEquiv_def {A : Set X} [ContractibleSpace A]
    (hA : TauCeti.HasHomotopyExtensionProperty A) :
    homotopyEquiv hA =
      hA.collapseHomotopyEquiv (q := ⟨mk A, continuous_mk A⟩) (isQuotientMap_mk A)
        (fun _ _ ↦ mk_eq_mk_iff) :=
  rfl

/-- The forward map of `PaperLib.SubspaceCollapse.homotopyEquiv` is
`PaperLib.SubspaceCollapse.mk A`. -/
@[simp]
lemma homotopyEquiv_apply {A : Set X} [ContractibleSpace A]
    (hA : TauCeti.HasHomotopyExtensionProperty A) (x : X) :
    homotopyEquiv hA x = mk A x :=
  hA.collapseHomotopyEquiv_apply (q := ⟨mk A, continuous_mk A⟩) (isQuotientMap_mk A)
    (fun _ _ ↦ mk_eq_mk_iff) x

/-- The homotopy inverse of `PaperLib.SubspaceCollapse.homotopyEquiv` maps the collapsed image of
`A` back into `A`. -/
theorem homotopyEquiv_symm_apply_mem {A : Set X} [ContractibleSpace A]
    (hA : TauCeti.HasHomotopyExtensionProperty A) {a : X} (ha : a ∈ A) :
    (homotopyEquiv hA).symm (mk A a) ∈ A :=
  hA.collapseHomotopyEquiv_symm_apply_mem (q := ⟨mk A, continuous_mk A⟩) (isQuotientMap_mk A)
    (fun _ _ ↦ mk_eq_mk_iff) ha

end Topology

/-! #### Concrete nontrivial witnesses on `ℝ` -/

section RealWitnesses

/-- `PaperLib.SubspaceCollapse (Set.Icc (0 : ℝ) 1)` is nontrivial because `0` and `2` remain
distinct in the quotient. -/
@[expose]
instance instNontrivialIccZeroOne : Nontrivial (SubspaceCollapse (Set.Icc (0 : ℝ) 1)) :=
  ⟨mk (Set.Icc (0 : ℝ) 1) 0, mk (Set.Icc (0 : ℝ) 1) 2, fun h ↦ by
    rcases mk_eq_mk_iff.mp h with heq | ⟨_, h2⟩
    · norm_num at heq
    · norm_num [Set.mem_Icc] at h2⟩

/-- Collapsing the compact unit interval `[0, 1] ⊆ ℝ` yields a Bourbaki-proper quotient projection
`mk (Set.Icc (0 : ℝ) 1) : ℝ → SubspaceCollapse (Set.Icc (0 : ℝ) 1)`. -/
theorem isProperMap_mk_Icc_zero_one :
    IsProperMap (mk (Set.Icc (0 : ℝ) 1)) :=
  isProperMap_mk isCompact_Icc

/-- Collapsing `[0, 1] ⊆ ℝ` yields a Hausdorff space `SubspaceCollapse (Set.Icc (0 : ℝ) 1)`. -/
theorem t2Space_Icc_zero_one :
    T2Space (SubspaceCollapse (Set.Icc (0 : ℝ) 1)) :=
  t2Space isCompact_Icc

/-- The closed subgroup `ℤ ⊆ ℝ` realized as `Set.range (Int.cast : ℤ → ℝ)`. -/
@[expose]
def intRange : Set ℝ :=
  Set.range (Int.cast : ℤ → ℝ)

/-- Definitional expansion of `PaperLib.SubspaceCollapse.intRange`. -/
lemma intRange_def : intRange = Set.range (Int.cast : ℤ → ℝ) :=
  rfl

/-- Membership in `PaperLib.SubspaceCollapse.intRange` holds if and only if `x` is an integer
cast. -/
@[grind =]
lemma mem_intRange_iff {x : ℝ} : x ∈ intRange ↔ ∃ n : ℤ, (n : ℝ) = x :=
  Iff.rfl

/-- `PaperLib.SubspaceCollapse intRange` is nontrivial because `0 ∈ ℤ` and `1 / 2 ∉ ℤ` remain
distinct. -/
@[expose]
instance instNontrivialIntRange : Nontrivial (SubspaceCollapse intRange) :=
  ⟨mk intRange 0, mk intRange (1 / 2 : ℝ), fun h ↦ by
    rcases mk_eq_mk_iff.mp h with heq | ⟨_, n, hn⟩
    · norm_num at heq
    · have hmul : (2 : ℝ) * (n : ℝ) = 1 := by linarith
      have hint : (2 : ℤ) * n = 1 := by exact_mod_cast hmul
      omega⟩

/-- The integer locus `PaperLib.SubspaceCollapse.intRange` is closed in `ℝ`. -/
theorem isClosed_intRange : IsClosed intRange :=
  Int.isClosedEmbedding_coe_real.isClosed_range

/-- Collapsing `ℤ ⊆ ℝ` yields a closed quotient map `mk intRange : ℝ → SubspaceCollapse intRange`.
-/
theorem isClosedMap_mk_intRange : IsClosedMap (mk intRange) :=
  isClosedMap_mk isClosed_intRange

/-- Collapsing the closed subset `ℤ ⊆ ℝ` of the `T₄` space `ℝ` yields a `T₄` (hence Hausdorff)
quotient space `SubspaceCollapse intRange` (the Hawaiian bouquet of countably many circles). -/
theorem t4Space_intRange : T4Space (SubspaceCollapse intRange) :=
  t4Space isClosed_intRange

/-- Collapsing `ℤ ⊆ ℝ` is not Bourbaki-proper because the fiber over `mk intRange 0` is the
unbounded noncompact subset `intRange`. -/
theorem not_isProperMap_mk_intRange : ¬ IsProperMap (mk intRange) := by
  intro hprop
  have h0 : (0 : ℝ) ∈ intRange := ⟨0, Int.cast_zero⟩
  have hpre : mk intRange ⁻¹' {mk intRange 0} = intRange := by
    simpa only [image_singleton, singleton_union, insert_eq_of_mem h0] using
      preimage_mk_image_mk_of_nonempty (S := {(0 : ℝ)}) ⟨0, mem_singleton 0, h0⟩
  have hcomp : IsCompact intRange :=
    hpre ▸ hprop.isCompact_preimage (isCompact_singleton (x := mk intRange 0))
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hcomp.isBounded
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hle : dist ((n : ℤ) : ℝ) ((0 : ℤ) : ℝ) ≤ C := hC ⟨n, rfl⟩ ⟨0, rfl⟩
  rw [Int.cast_natCast, Int.cast_zero, Real.dist_eq, sub_zero, abs_of_nonneg (Nat.cast_nonneg n)]
    at hle
  linarith

/-- Concrete separation between closed `T₄` collapses and proper collapses on `ℝ`: `mk intRange` is
a closed map onto a `T₄` space, yet `mk intRange` is not Bourbaki-proper. -/
theorem isClosedMap_and_t4Space_and_not_isProperMap_mk_intRange :
    IsClosedMap (mk intRange) ∧ T4Space (SubspaceCollapse intRange) ∧
      ¬ IsProperMap (mk intRange) :=
  ⟨isClosedMap_mk_intRange, t4Space_intRange, not_isProperMap_mk_intRange⟩

end RealWitnesses

end SubspaceCollapse

end PaperLib
