module

public import PaperLib.Dynamics.Topological.Expansivity
public import PaperLib.Dynamics.Topological.Recurrence
public import PaperLib.Topology.Homeomorph.Conjugacy
public import Mathlib.Algebra.Ring.Periodic

/-!
# Dynamical Embeddings, Forward Orbit Closures, and Space-Time Diagrams

This module develops closed forward-invariant subsets, topological dynamical embeddings, forward
orbits and forward orbit closures, space-time diagrams and column sequences on dependent product
spaces, exact least positive periods guarding `Function.minimalPeriod`, and algebraic conjugacy
tools for products and continuous additive group isomorphisms:

1. **Product and additive-isomorphism conjugacies**: product preservation for
   `Homeomorph.IsTopologicalConjugacy` and `Dynamics.IsTopologicallyConjugate`, together with
   conjugacy of right translations `(· + a)` and `(· + b)` under any continuous additive group
   isomorphism `e : G ≃ₜ+ H` mapping `a` to `b`.
2. **Closed forward-invariant subsets** (`Dynamics.IsClosedInvariant`): restriction maps, iterate
   commutation, intersection and product closure, minimal-subset invariance, and `[Nontrivial]`
   witnesses on `ZMod 2`.
3. **Dynamical embeddings** (`Dynamics.DynamicalEmbedsIn`): characterization via closed topological
   embeddings intertwining the maps (`Topology.IsClosedEmbedding`), preorder and conjugacy
   invariance, product closure, the compact-to-Hausdorff closed-embedding conjugacy theorem onto the
   range (`Dynamics.homeomorphRangeOfInjectiveEquivariant`), and strict separation witnesses on
   `ZMod 2` vs `ZMod 3`.
4. **Forward orbits and closures** (`Dynamics.forwardOrbit`, `Dynamics.forwardOrbitClosure`):
   basic membership and invariance API, density of the forward orbit inside its closure subtype,
   identification with minimal subsets containing the seed, and orbit-closure embedding reduction.
5. **Space-time diagrams and exact least periods** (`Dynamics.spaceTimeDiagram`,
   `Dynamics.spaceTimeColumn`, `Dynamics.HasLeastPeriod`, `Dynamics.seqMinimalPeriod`,
   `Dynamics.columnMinimalPeriod`): shift-periodicity equivalence with `Dynamics.oneSidedShift`,
   positivity-guarded bridges to `Function.minimalPeriod`, shift-tail divisibility, and
   `[Nontrivial]` witnesses on `Bool`.

## Main declarations

- `Homeomorph.IsTopologicalConjugacy.prod`, `Dynamics.IsTopologicallyConjugate.prod`,
  `ContinuousAddEquiv.isTopologicalConjugacy_addRight`,
  `ContinuousAddEquiv.isTopologicallyConjugate_addRight`: product and topological-group
  conjugacy bridges.
- `Dynamics.IsClosedInvariant`, `Dynamics.IsClosedInvariant.restrict`,
  `Dynamics.IsClosedInvariant.inter`, `Dynamics.IsClosedInvariant.prod`,
  `Dynamics.IsMinimalSubset.isClosedInvariant`: closed forward-invariant subsets and restrictions.
- `Dynamics.DynamicalEmbedsIn`, `Dynamics.dynamicalEmbedsIn_iff_exists_isClosedEmbedding`,
  `Dynamics.DynamicalEmbedsIn.refl`, `Dynamics.DynamicalEmbedsIn.trans`,
  `Dynamics.DynamicalEmbedsIn.prod`, `Dynamics.homeomorphRangeOfInjectiveEquivariant`,
  `Dynamics.dynamicalEmbedsIn_of_continuous_injective_equivariant`: topological dynamical
  embeddings and compact-to-Hausdorff range conjugacies.
- `Dynamics.forwardOrbit`, `Dynamics.forwardOrbitClosure`,
  `Dynamics.isClosedInvariant_forwardOrbitClosure`, `Dynamics.denseRange_forwardOrbit_subtype`,
  `Dynamics.IsMinimalSubset.eq_forwardOrbitClosure_of_mem`,
  `Dynamics.dynamicalEmbedsIn_of_isTopologicallyConjugate_forwardOrbitClosure`: forward orbits,
  forward orbit closures, and minimal-set / embedding links.
- `Dynamics.spaceTimeDiagram`, `Dynamics.spaceTimeColumn`, `Dynamics.HasLeastPeriod`,
  `Dynamics.isPeriodicPt_oneSidedShift_iff_periodic`, `Dynamics.seqMinimalPeriod`,
  `Dynamics.hasLeastPeriod_iff_minimalPeriod_eq`,
  `Dynamics.seqMinimalPeriod_dvd_sub_of_forall_add_eq`, `Dynamics.columnMinimalPeriod`,
  `Dynamics.hasLeastPeriod_spaceTimeColumn_iff_columnMinimalPeriod_eq`: space-time diagrams,
  column sequences, exact least positive periods, and shift minimal-period bridges.
-/

@[expose] public section

section ConjugacyExtensions

namespace Homeomorph

/-- Product of two topological conjugacies: `h₁.prodCongr h₂` conjugates `Prod.map f₁ f₂` to
`Prod.map g₁ g₂`. -/
theorem IsTopologicalConjugacy.prod {X₁ X₂ Y₁ Y₂ : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    {h₁ : X₁ ≃ₜ Y₁} {h₂ : X₂ ≃ₜ Y₂} {f₁ : X₁ → X₁} {f₂ : X₂ → X₂}
    {g₁ : Y₁ → Y₁} {g₂ : Y₂ → Y₂}
    (hh₁ : h₁.IsTopologicalConjugacy f₁ g₁) (hh₂ : h₂.IsTopologicalConjugacy f₂ g₂) :
    (h₁.prodCongr h₂).IsTopologicalConjugacy (Prod.map f₁ f₂) (Prod.map g₁ g₂) := by
  rw [isTopologicalConjugacy_iff]
  intro ⟨x₁, x₂⟩
  simp only [coe_prodCongr, Prod.map_apply]
  exact Prod.ext (hh₁.eq x₁) (hh₂.eq x₂)

end Homeomorph

namespace ContinuousAddEquiv

/-- A continuous additive equivalence `e : G ≃ₜ+ H` mapping `a` to `b` yields a topological
conjugacy `e.toHomeomorph` from `(· + a)` to `(· + b)`. -/
theorem isTopologicalConjugacy_addRight {G H : Type*} [TopologicalSpace G] [TopologicalSpace H]
    [Add G] [Add H] (e : G ≃ₜ+ H) {a : G} {b : H} (hab : e a = b) :
    e.toHomeomorph.IsTopologicalConjugacy (· + a) (· + b) := by
  rw [Homeomorph.isTopologicalConjugacy_iff]
  intro x
  change e (x + a) = e x + b
  rw [map_add, hab]

/-- If a continuous additive equivalence `e : G ≃ₜ+ H` satisfies `e a = b`, then right translations
`(· + a)` on `G` and `(· + b)` on `H` are topologically conjugate. -/
theorem isTopologicallyConjugate_addRight {G H : Type*} [TopologicalSpace G] [TopologicalSpace H]
    [Add G] [Add H] (e : G ≃ₜ+ H) {a : G} {b : H} (hab : e a = b) :
    Dynamics.IsTopologicallyConjugate (· + a : G → G) (· + b : H → H) :=
  Dynamics.isTopologicallyConjugate_iff.mpr
    ⟨e.toHomeomorph, e.isTopologicalConjugacy_addRight hab⟩

end ContinuousAddEquiv

namespace Dynamics

/-- Product of topologically conjugate systems is topologically conjugate. -/
theorem IsTopologicallyConjugate.prod {X₁ X₂ Y₁ Y₂ : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    {f₁ : X₁ → X₁} {f₂ : X₂ → X₂} {g₁ : Y₁ → Y₁} {g₂ : Y₂ → Y₂}
    (h₁ : IsTopologicallyConjugate f₁ g₁) (h₂ : IsTopologicallyConjugate f₂ g₂) :
    IsTopologicallyConjugate (Prod.map f₁ f₂) (Prod.map g₁ g₂) := by
  rcases h₁ with ⟨e₁, he₁⟩
  rcases h₂ with ⟨e₂, he₂⟩
  exact isTopologicallyConjugate_iff.mpr ⟨e₁.prodCongr e₂, he₁.prod he₂⟩

end Dynamics

end ConjugacyExtensions

namespace Dynamics

/-! ### Closed forward-invariant subsets -/

section ClosedInvariant

variable {X : Type*} [TopologicalSpace X]

/-- A subset `S ⊆ X` is closed and forward-invariant under `f : X → X` if `S` is closed in `X`
and `Set.MapsTo f S S`. -/
def IsClosedInvariant (f : X → X) (S : Set X) : Prop :=
  IsClosed S ∧ Set.MapsTo f S S

/-- Definitional unfolding of `Dynamics.IsClosedInvariant`. -/
lemma isClosedInvariant_def (f : X → X) (S : Set X) :
    IsClosedInvariant f S = (IsClosed S ∧ Set.MapsTo f S S) := rfl

/-- Characterization of `Dynamics.IsClosedInvariant`. -/
@[simp, grind =]
lemma isClosedInvariant_iff {f : X → X} {S : Set X} :
    IsClosedInvariant f S ↔ IsClosed S ∧ Set.MapsTo f S S := Iff.rfl

/-- A closed forward-invariant subset is closed. -/
lemma IsClosedInvariant.isClosed {f : X → X} {S : Set X} (hS : IsClosedInvariant f S) :
    IsClosed S := hS.1

/-- A closed forward-invariant subset is mapped into itself by `f`. -/
lemma IsClosedInvariant.mapsTo {f : X → X} {S : Set X} (hS : IsClosedInvariant f S) :
    Set.MapsTo f S S := hS.2

/-- The restricted self-map `S → S` induced by `f` on a closed forward-invariant subset `S`. -/
def IsClosedInvariant.restrict {f : X → X} {S : Set X} (hS : IsClosedInvariant f S) : S → S :=
  hS.mapsTo.restrict f S S

/-- Continuity of the restriction `hS.restrict` when `f` is continuous. -/
theorem IsClosedInvariant.continuous_restrict {f : X → X} {S : Set X}
    (hS : IsClosedInvariant f S) (hf : Continuous f) : Continuous hS.restrict :=
  (hf.comp continuous_subtypeVal).subtype_mk _

/-- Coercing `hS.restrict x` back to `X` yields `f x`. -/
@[simp, grind =]
lemma IsClosedInvariant.coe_restrict_apply {f : X → X} {S : Set X}
    (hS : IsClosedInvariant f S) (x : S) :
    (hS.restrict x : X) = f x := rfl

/-- Coercing the `n`-th iterate `(hS.restrict)^[n] x` back to `X` yields `f^[n] x`. -/
@[simp]
lemma IsClosedInvariant.coe_restrict_iterate_apply {f : X → X} {S : Set X}
    (hS : IsClosedInvariant f S) (n : ℕ) (x : S) :
    ((hS.restrict)^[n] x : X) = f^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      IsClosedInvariant.coe_restrict_apply, ih]

/-- The ambient space `Set.univ` is closed and forward-invariant under any self-map `f`. -/
theorem isClosedInvariant_univ (f : X → X) : IsClosedInvariant f Set.univ :=
  ⟨isClosed_univ, Set.mapsTo_univ f Set.univ⟩

/-- The empty set `∅` is closed and forward-invariant under any self-map `f`. -/
theorem isClosedInvariant_empty (f : X → X) : IsClosedInvariant f ∅ :=
  ⟨isClosed_empty, Set.mapsTo_empty f ∅⟩

/-- Closed forward-invariant subsets are closed under binary intersection. -/
theorem IsClosedInvariant.inter {f : X → X} {S T : Set X}
    (hS : IsClosedInvariant f S) (hT : IsClosedInvariant f T) :
    IsClosedInvariant f (S ∩ T) :=
  ⟨hS.isClosed.inter hT.isClosed, hS.mapsTo.inter_inter hT.mapsTo⟩

/-- Closed forward-invariant subsets are closed under Cartesian products. -/
theorem IsClosedInvariant.prod {Y : Type*} [TopologicalSpace Y]
    {f : X → X} {g : Y → Y} {S : Set X} {T : Set Y}
    (hS : IsClosedInvariant f S) (hT : IsClosedInvariant g T) :
    IsClosedInvariant (Prod.map f g) (S ×ˢ T) :=
  ⟨hS.isClosed.prod hT.isClosed, hS.mapsTo.prodMap hT.mapsTo⟩

/-- Every minimal closed forward-invariant subset (`Dynamics.IsMinimalSubset`) satisfies
`Dynamics.IsClosedInvariant`. -/
theorem IsMinimalSubset.isClosedInvariant {f : X → X} {M : Set X} (hM : IsMinimalSubset f M) :
    IsClosedInvariant f M :=
  ⟨hM.isClosed, hM.mapsTo⟩

/-- Positive `[Nontrivial]` non-vacuity witness for `Dynamics.IsClosedInvariant`: on `ZMod 2`,
`{0}` is a nonempty proper closed invariant subset under the constant zero map. -/
theorem exists_isClosedInvariant_nontrivial :
    ∃ (X : Type) (_ : Nontrivial X) (_ : TopologicalSpace X) (f : X → X) (S : Set X),
      Continuous f ∧ S.Nonempty ∧ S ≠ Set.univ ∧ IsClosedInvariant f S := by
  refine ⟨ZMod 2, ⟨0, 1, by decide⟩, inferInstance, fun _ ↦ 0, {0},
    continuous_of_discreteTopology, Set.singleton_nonempty 0, ?_,
    isClosed_discrete _, fun _ hx ↦ by simp at hx ⊢⟩
  intro h
  have h1 : (1 : ZMod 2) ∈ ({0} : Set (ZMod 2)) := h ▸ Set.mem_univ 1
  simp only [Set.mem_singleton_iff] at h1
  exact absurd h1 (by decide)

/-- Negative `[Nontrivial]` non-tautology witness for `Dynamics.IsClosedInvariant`: on `ZMod 2`,
`{0}` is nonempty and closed yet fails to be invariant under `x ↦ x + 1`. -/
theorem exists_not_isClosedInvariant_nontrivial :
    ∃ (X : Type) (_ : Nontrivial X) (_ : TopologicalSpace X) (f : X → X) (S : Set X),
      Continuous f ∧ S.Nonempty ∧ IsClosed S ∧ ¬ IsClosedInvariant f S := by
  refine ⟨ZMod 2, ⟨0, 1, by decide⟩, inferInstance, fun x : ZMod 2 ↦ x + 1, {0},
    continuous_of_discreteTopology, Set.singleton_nonempty 0, isClosed_discrete _, fun h ↦ ?_⟩
  have hmem : (1 : ZMod 2) ∈ ({0} : Set (ZMod 2)) := by
    simpa using h.mapsTo (Set.mem_singleton (0 : ZMod 2))
  simp only [Set.mem_singleton_iff] at hmem
  exact absurd hmem (by decide)

end ClosedInvariant

/-! ### Dynamical embeddings -/

section DynamicalEmbedding

/-- A discrete dynamical system `(X, f)` embeds dynamically into `(Y, g)` if there exists a closed
`g`-invariant subset `S ⊆ Y` such that `(X, f)` is topologically conjugate to `(S, g|_S)`. -/
def DynamicalEmbedsIn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → X) (g : Y → Y) : Prop :=
  ∃ (S : Set Y) (hS : IsClosedInvariant g S), IsTopologicallyConjugate f hS.restrict

/-- Definitional unfolding of `Dynamics.DynamicalEmbedsIn`. -/
lemma dynamicalEmbedsIn_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → X) (g : Y → Y) :
    DynamicalEmbedsIn f g =
      ∃ (S : Set Y) (hS : IsClosedInvariant g S), IsTopologicallyConjugate f hS.restrict := rfl

/-- Characterization of `Dynamics.DynamicalEmbedsIn`. -/
@[simp, grind =]
lemma dynamicalEmbedsIn_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → X} {g : Y → Y} :
    DynamicalEmbedsIn f g ↔
      ∃ (S : Set Y) (hS : IsClosedInvariant g S), IsTopologicallyConjugate f hS.restrict := Iff.rfl

/-- Characterization of `Dynamics.DynamicalEmbedsIn`: `(X, f)` embeds dynamically in `(Y, g)` if
and only if there exists a closed topological embedding `φ : X → Y` intertwining `f` and `g`. -/
theorem dynamicalEmbedsIn_iff_exists_isClosedEmbedding
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → X} {g : Y → Y} :
    DynamicalEmbedsIn f g ↔
      ∃ φ : X → Y, Topology.IsClosedEmbedding φ ∧ Function.Semiconj φ f g := by
  constructor
  · rintro ⟨S, hS, hconj⟩
    rcases isTopologicallyConjugate_iff.mp hconj with ⟨h, hh⟩
    refine ⟨Subtype.val ∘ h, hS.isClosed.isClosedEmbedding_subtypeVal.comp h.isClosedEmbedding,
      fun x ↦ ?_⟩
    simpa [Function.comp_apply, IsClosedInvariant.coe_restrict_apply] using
      congrArg Subtype.val (hh.eq x)
  · rintro ⟨φ, hφ, hsemi⟩
    have hS : IsClosedInvariant g (Set.range φ) :=
      ⟨hφ.isClosed_range, by rintro _ ⟨x, rfl⟩; exact ⟨f x, hsemi.eq x⟩⟩
    refine ⟨Set.range φ, hS, isTopologicallyConjugate_iff.mpr ⟨hφ.isEmbedding.toHomeomorph, ?_⟩⟩
    rw [Homeomorph.isTopologicalConjugacy_iff]
    intro x
    apply Subtype.ext
    simpa [IsClosedInvariant.coe_restrict_apply] using hsemi.eq x

/-- Any pair of topologically conjugate systems embeds dynamically in one another. -/
theorem IsTopologicallyConjugate.dynamicalEmbedsIn
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → X} {g : Y → Y}
    (hfg : IsTopologicallyConjugate f g) : DynamicalEmbedsIn f g := by
  rcases isTopologicallyConjugate_iff.mp hfg with ⟨h, hh⟩
  exact dynamicalEmbedsIn_iff_exists_isClosedEmbedding.mpr ⟨h, h.isClosedEmbedding, hh⟩

/-- Reflexivity of `Dynamics.DynamicalEmbedsIn`. -/
@[refl]
theorem DynamicalEmbedsIn.refl {X : Type*} [TopologicalSpace X] (f : X → X) :
    DynamicalEmbedsIn f f :=
  (IsTopologicallyConjugate.refl f).dynamicalEmbedsIn

/-- Transitivity of `Dynamics.DynamicalEmbedsIn`. -/
theorem DynamicalEmbedsIn.trans {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X → X} {g : Y → Y} {k : Z → Z}
    (hfg : DynamicalEmbedsIn f g) (hgk : DynamicalEmbedsIn g k) :
    DynamicalEmbedsIn f k := by
  rw [dynamicalEmbedsIn_iff_exists_isClosedEmbedding] at hfg hgk ⊢
  rcases hfg with ⟨φ₁, hφ₁, hs₁⟩
  rcases hgk with ⟨φ₂, hφ₂, hs₂⟩
  exact ⟨φ₂ ∘ φ₁, hφ₂.comp hφ₁, hs₂.comp_left hs₁⟩

/-- Invariance of `Dynamics.DynamicalEmbedsIn` under topological conjugacy on the source. -/
theorem IsTopologicallyConjugate.dynamicalEmbedsIn_iff_left {X₁ X₂ Y : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace Y]
    {f₁ : X₁ → X₁} {f₂ : X₂ → X₂} {g : Y → Y} (h₁₂ : IsTopologicallyConjugate f₁ f₂) :
    DynamicalEmbedsIn f₁ g ↔ DynamicalEmbedsIn f₂ g :=
  ⟨fun h ↦ h₁₂.symm.dynamicalEmbedsIn.trans h, fun h ↦ h₁₂.dynamicalEmbedsIn.trans h⟩

/-- Invariance of `Dynamics.DynamicalEmbedsIn` under topological conjugacy on the target. -/
theorem IsTopologicallyConjugate.dynamicalEmbedsIn_iff_right {X Y₁ Y₂ : Type*}
    [TopologicalSpace X] [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    {f : X → X} {g₁ : Y₁ → Y₁} {g₂ : Y₂ → Y₂} (h₁₂ : IsTopologicallyConjugate g₁ g₂) :
    DynamicalEmbedsIn f g₁ ↔ DynamicalEmbedsIn f g₂ :=
  ⟨fun h ↦ h.trans h₁₂.dynamicalEmbedsIn, fun h ↦ h.trans h₁₂.symm.dynamicalEmbedsIn⟩

/-- Dynamical embeddings are preserved under Cartesian products. -/
theorem DynamicalEmbedsIn.prod {X₁ X₂ Y₁ Y₂ : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    {f₁ : X₁ → X₁} {f₂ : X₂ → X₂} {g₁ : Y₁ → Y₁} {g₂ : Y₂ → Y₂}
    (h₁ : DynamicalEmbedsIn f₁ g₁) (h₂ : DynamicalEmbedsIn f₂ g₂) :
    DynamicalEmbedsIn (Prod.map f₁ f₂) (Prod.map g₁ g₂) := by
  rw [dynamicalEmbedsIn_iff_exists_isClosedEmbedding] at h₁ h₂ ⊢
  rcases h₁ with ⟨φ₁, hφ₁, hs₁⟩
  rcases h₂ with ⟨φ₂, hφ₂, hs₂⟩
  exact ⟨Prod.map φ₁ φ₂, hφ₁.prodMap hφ₂, fun ⟨x₁, x₂⟩ ↦ Prod.ext (hs₁ x₁) (hs₂ x₂)⟩

section CompactToT2

variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]

/-- For a continuous equivariant map `φ : X → Y` from a compact space `X` to a Hausdorff space `Y`,
the range `Set.range φ` is closed and `g`-invariant. -/
theorem isClosedInvariant_range_of_equivariant {φ : X → Y} {f : X → X} {g : Y → Y}
    (hφ : Continuous φ) (hsemi : Function.Semiconj φ f g) :
    IsClosedInvariant g (Set.range φ) :=
  ⟨hφ.isClosedMap.isClosed_range, by rintro _ ⟨x, rfl⟩; exact ⟨f x, hsemi.eq x⟩⟩

/-- Homeomorphism `X ≃ₜ Set.range φ` induced by a continuous injective map `φ : X → Y` from a
compact space `X` to a Hausdorff space `Y`. -/
noncomputable def homeomorphRangeOfInjectiveEquivariant {φ : X → Y}
    (hφ : Continuous φ) (hinj : Function.Injective φ) : X ≃ₜ Set.range φ :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective φ hinj)
    (hφ.subtype_mk Set.mem_range_self)

/-- Forward evaluation of `Dynamics.homeomorphRangeOfInjectiveEquivariant`. -/
@[simp]
lemma homeomorphRangeOfInjectiveEquivariant_apply {φ : X → Y}
    (hφ : Continuous φ) (hinj : Function.Injective φ) (x : X) :
    homeomorphRangeOfInjectiveEquivariant hφ hinj x = ⟨φ x, Set.mem_range_self x⟩ := rfl

/-- Inverse evaluation of `Dynamics.homeomorphRangeOfInjectiveEquivariant` at `⟨φ x, _⟩`. -/
@[simp]
lemma homeomorphRangeOfInjectiveEquivariant_symm_apply {φ : X → Y}
    (hφ : Continuous φ) (hinj : Function.Injective φ) (x : X) :
    (homeomorphRangeOfInjectiveEquivariant hφ hinj).symm ⟨φ x, Set.mem_range_self x⟩ = x :=
  (homeomorphRangeOfInjectiveEquivariant hφ hinj).injective (by simp)

/-- On compact-to-Hausdorff spaces, a continuous injective map intertwining `f` and `g` makes
`homeomorphRangeOfInjectiveEquivariant` a topological conjugacy onto `Set.range φ`. -/
theorem isTopologicalConjugacy_range_of_injective_equivariant {φ : X → Y} {f : X → X} {g : Y → Y}
    (hφ : Continuous φ) (hinj : Function.Injective φ) (hsemi : Function.Semiconj φ f g) :
    (homeomorphRangeOfInjectiveEquivariant hφ hinj).IsTopologicalConjugacy f
      (isClosedInvariant_range_of_equivariant hφ hsemi).restrict := by
  rw [Homeomorph.isTopologicalConjugacy_iff]
  intro x
  apply Subtype.ext
  simp only [homeomorphRangeOfInjectiveEquivariant_apply, IsClosedInvariant.coe_restrict_apply]
  exact hsemi.eq x

/-- Compact-to-Hausdorff criterion: if `φ : X → Y` is continuous, injective, and semiconjugates `f`
to `g` from a compact space `X` to a Hausdorff space `Y`, then `(X, f)` embeds in `(Y, g)`. -/
theorem dynamicalEmbedsIn_of_continuous_injective_equivariant {φ : X → Y} {f : X → X} {g : Y → Y}
    (hφ : Continuous φ) (hinj : Function.Injective φ) (hsemi : Function.Semiconj φ f g) :
    DynamicalEmbedsIn f g :=
  ⟨Set.range φ, isClosedInvariant_range_of_equivariant hφ hsemi,
    isTopologicallyConjugate_iff.mpr
      ⟨homeomorphRangeOfInjectiveEquivariant hφ hinj,
        isTopologicalConjugacy_range_of_injective_equivariant hφ hinj hsemi⟩⟩

end CompactToT2

/-- Positive `[Nontrivial]` witness for `Dynamics.DynamicalEmbedsIn`: the 2-cycle `x ↦ x + 1` on
`ZMod 2` embeds dynamically (without being topologically conjugate) into a 2-cycle-plus-fixed-point
map on `ZMod 3`. -/
theorem exists_dynamicalEmbedsIn_nontrivial :
    ∃ (X Y : Type) (_ : Nontrivial X) (_ : Nontrivial Y)
      (_ : TopologicalSpace X) (_ : TopologicalSpace Y) (f : X → X) (g : Y → Y),
      Continuous f ∧ Continuous g ∧ ¬ IsTopologicallyConjugate f g ∧ DynamicalEmbedsIn f g := by
  let f : ZMod 2 → ZMod 2 := fun x ↦ x + 1
  let g : ZMod 3 → ZMod 3 := fun y ↦ if y = 2 then 2 else 1 - y
  let φ : ZMod 2 → ZMod 3 := fun x ↦ (x.val : ZMod 3)
  refine ⟨ZMod 2, ZMod 3, ⟨0, 1, by decide⟩, ⟨0, 1, by decide⟩, inferInstance, inferInstance,
    f, g, continuous_of_discreteTopology, continuous_of_discreteTopology, ?_, ?_⟩
  · rintro ⟨h, _⟩
    have hcard := Fintype.card_congr h.toEquiv
    simp at hcard
  · refine dynamicalEmbedsIn_of_continuous_injective_equivariant (φ := φ)
      continuous_of_discreteTopology ?_ ?_
    · intro x₁ x₂ hx
      fin_cases x₁ <;> fin_cases x₂ <;> first | rfl | exact absurd hx (by decide)
    · intro x
      fin_cases x <;> decide

/-- Negative `[Nontrivial]` non-tautology witness for `Dynamics.DynamicalEmbedsIn`: no map on
`ZMod 3` can embed dynamically into a map on `ZMod 2`. -/
theorem exists_not_dynamicalEmbedsIn_nontrivial :
    ∃ (X Y : Type) (_ : Nontrivial X) (_ : Nontrivial Y)
      (_ : TopologicalSpace X) (_ : TopologicalSpace Y) (f : X → X) (g : Y → Y),
      Continuous f ∧ Continuous g ∧ ¬ DynamicalEmbedsIn f g := by
  refine ⟨ZMod 3, ZMod 2, ⟨0, 1, by decide⟩, ⟨0, 1, by decide⟩, inferInstance, inferInstance,
    fun x : ZMod 3 ↦ x + 1, fun y : ZMod 2 ↦ y + 1, continuous_of_discreteTopology,
    continuous_of_discreteTopology, fun h ↦ ?_⟩
  rcases dynamicalEmbedsIn_iff_exists_isClosedEmbedding.mp h with ⟨φ, hφ, _⟩
  have hle := Fintype.card_le_of_injective φ hφ.injective
  simp at hle

end DynamicalEmbedding

/-! ### Forward orbits and forward orbit closures -/

section ForwardOrbits

/-- The forward `f`-orbit `{f^[j] x | j : ℕ}` of a point `x : X` under a self-map `f : X → X`. -/
def forwardOrbit {X : Type*} (f : X → X) (x : X) : Set X :=
  Set.range fun j : ℕ ↦ f^[j] x

/-- Definitional unfolding of `Dynamics.forwardOrbit`. -/
lemma forwardOrbit_def {X : Type*} (f : X → X) (x : X) :
    forwardOrbit f x = Set.range fun j : ℕ ↦ f^[j] x := rfl

/-- Membership characterization for `Dynamics.forwardOrbit`. -/
@[simp, grind =]
lemma mem_forwardOrbit_iff {X : Type*} {f : X → X} {x y : X} :
    y ∈ forwardOrbit f x ↔ ∃ j : ℕ, f^[j] x = y := Iff.rfl

/-- Every point belongs to its own forward orbit. -/
lemma mem_forwardOrbit_self {X : Type*} (f : X → X) (x : X) : x ∈ forwardOrbit f x :=
  ⟨0, rfl⟩

/-- Every forward iterate `f^[j] x` belongs to `Dynamics.forwardOrbit f x`. -/
lemma iterate_mem_forwardOrbit {X : Type*} (f : X → X) (x : X) (j : ℕ) :
    f^[j] x ∈ forwardOrbit f x :=
  ⟨j, rfl⟩

/-- The forward orbit of `x` under `f` is forward-invariant under `f`. -/
theorem mapsTo_forwardOrbit {X : Type*} (f : X → X) (x : X) :
    Set.MapsTo f (forwardOrbit f x) (forwardOrbit f x) := by
  rintro _ ⟨j, rfl⟩
  exact ⟨j + 1, Function.iterate_succ_apply' f j x⟩

/-- Any closed `f`-invariant subset containing `x` contains `Dynamics.forwardOrbit f x`. -/
theorem IsClosedInvariant.forwardOrbit_subset {X : Type*} [TopologicalSpace X]
    {f : X → X} {S : Set X} (hS : IsClosedInvariant f S) {x : X} (hx : x ∈ S) :
    forwardOrbit f x ⊆ S := by
  rintro _ ⟨j, rfl⟩
  exact hS.mapsTo.iterate j hx

/-- The closure of the forward `f`-orbit of `x : X` in a topological space `X`. -/
def forwardOrbitClosure {X : Type*} [TopologicalSpace X] (f : X → X) (x : X) : Set X :=
  closure (forwardOrbit f x)

/-- Definitional unfolding of `Dynamics.forwardOrbitClosure`. -/
lemma forwardOrbitClosure_def {X : Type*} [TopologicalSpace X] (f : X → X) (x : X) :
    forwardOrbitClosure f x = closure (forwardOrbit f x) := rfl

/-- The forward orbit is contained in its forward orbit closure. -/
lemma subset_forwardOrbitClosure {X : Type*} [TopologicalSpace X] (f : X → X) (x : X) :
    forwardOrbit f x ⊆ forwardOrbitClosure f x :=
  subset_closure

/-- Every point belongs to its own forward orbit closure. -/
lemma mem_forwardOrbitClosure_self {X : Type*} [TopologicalSpace X] (f : X → X) (x : X) :
    x ∈ forwardOrbitClosure f x :=
  subset_closure (mem_forwardOrbit_self f x)

/-- Every forward iterate `f^[j] x` belongs to `Dynamics.forwardOrbitClosure f x`. -/
lemma iterate_mem_forwardOrbitClosure {X : Type*} [TopologicalSpace X]
    (f : X → X) (x : X) (j : ℕ) :
    f^[j] x ∈ forwardOrbitClosure f x :=
  subset_closure (iterate_mem_forwardOrbit f x j)

/-- Every forward orbit closure is closed. -/
lemma isClosed_forwardOrbitClosure {X : Type*} [TopologicalSpace X] (f : X → X) (x : X) :
    IsClosed (forwardOrbitClosure f x) :=
  isClosed_closure

/-- Under a continuous map `f : X → X`, every forward orbit closure is forward-invariant. -/
theorem mapsTo_forwardOrbitClosure {X : Type*} [TopologicalSpace X]
    {f : X → X} (hf : Continuous f) (x : X) :
    Set.MapsTo f (forwardOrbitClosure f x) (forwardOrbitClosure f x) :=
  (mapsTo_forwardOrbit f x).closure hf

/-- Under a continuous map `f : X → X`, the forward orbit closure of any point `x` is closed and
forward-invariant. -/
theorem isClosedInvariant_forwardOrbitClosure {X : Type*} [TopologicalSpace X]
    {f : X → X} (hf : Continuous f) (x : X) :
    IsClosedInvariant f (forwardOrbitClosure f x) :=
  ⟨isClosed_forwardOrbitClosure f x, mapsTo_forwardOrbitClosure hf x⟩

/-- Any closed `f`-invariant subset containing `x` contains `Dynamics.forwardOrbitClosure f x`. -/
theorem IsClosedInvariant.forwardOrbitClosure_subset {X : Type*} [TopologicalSpace X]
    {f : X → X} {S : Set X} (hS : IsClosedInvariant f S) {x : X} (hx : x ∈ S) :
    forwardOrbitClosure f x ⊆ S :=
  closure_minimal (hS.forwardOrbit_subset hx) hS.isClosed

/-- The forward orbit sequence `j ↦ ⟨f^[j] x, _⟩` has dense range inside the subtype
`forwardOrbitClosure f x` (without requiring continuity of `f`). -/
theorem denseRange_forwardOrbit_subtype {X : Type*} [TopologicalSpace X]
    (f : X → X) (x : X) :
    DenseRange fun j : ℕ ↦
      (⟨f^[j] x, iterate_mem_forwardOrbitClosure f x j⟩ : forwardOrbitClosure f x) := by
  rw [denseRange_iff_closure_range]
  apply Set.eq_univ_of_forall
  rintro ⟨y, hy⟩
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
  have himg : Subtype.val '' Set.range (fun j : ℕ ↦
      (⟨f^[j] x, iterate_mem_forwardOrbitClosure f x j⟩ : forwardOrbitClosure f x)) =
      forwardOrbit f x := by
    ext z
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, mem_forwardOrbit_iff]
  rwa [himg]

/-- For a continuous map `f : X → X`, any minimal subset `M` containing `x` coincides with the
forward orbit closure of `x`. -/
theorem IsMinimalSubset.eq_forwardOrbitClosure_of_mem {X : Type*} [TopologicalSpace X]
    {f : X → X} {M : Set X} (hf : Continuous f) (hM : IsMinimalSubset f M)
    {x : X} (hx : x ∈ M) :
    M = forwardOrbitClosure f x :=
  (hM.closure_orbit_eq hf hx).symm

/-- If `(X, f)` is topologically conjugate to the restriction of a continuous map `g : Y → Y` to
the forward orbit closure of some `y : Y`, then `(X, f)` embeds dynamically in `(Y, g)`. -/
theorem dynamicalEmbedsIn_of_isTopologicallyConjugate_forwardOrbitClosure
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → X} {g : Y → Y} (hg : Continuous g) (y : Y)
    (hconj : IsTopologicallyConjugate f (isClosedInvariant_forwardOrbitClosure hg y).restrict) :
    DynamicalEmbedsIn f g :=
  ⟨forwardOrbitClosure g y, isClosedInvariant_forwardOrbitClosure hg y, hconj⟩

end ForwardOrbits

/-! ### Space-time diagrams, column sequences, and exact least periods -/

section SpaceTimeAndLeastPeriods

/-- The space-time diagram of `f : (∀ i, A i) → (∀ i, A i)` with seed `x : ∀ i, A i`, whose
`(j, i)`-th entry is `(f^[j] x) i`. -/
def spaceTimeDiagram {ι : Type*} {A : ι → Type*}
    (f : (∀ i, A i) → (∀ i, A i)) (x : ∀ i, A i) (j : ℕ) (i : ι) : A i :=
  (f^[j] x) i

/-- Definitional unfolding of `Dynamics.spaceTimeDiagram`. -/
lemma spaceTimeDiagram_def {ι : Type*} {A : ι → Type*}
    (f : (∀ i, A i) → (∀ i, A i)) (x : ∀ i, A i) :
    spaceTimeDiagram f x = fun j i ↦ (f^[j] x) i := rfl

/-- Pointwise evaluation of `Dynamics.spaceTimeDiagram`. -/
@[simp, grind =]
lemma spaceTimeDiagram_apply {ι : Type*} {A : ι → Type*}
    (f : (∀ i, A i) → (∀ i, A i)) (x : ∀ i, A i) (j : ℕ) (i : ι) :
    spaceTimeDiagram f x j i = (f^[j] x) i := rfl

/-- The `i`-th column sequence `j ↦ (f^[j] x) i` in the space-time diagram of `f` with seed `x`. -/
def spaceTimeColumn {ι : Type*} {A : ι → Type*}
    (f : (∀ i, A i) → (∀ i, A i)) (x : ∀ i, A i) (i : ι) (j : ℕ) : A i :=
  (f^[j] x) i

/-- Definitional unfolding of `Dynamics.spaceTimeColumn`. -/
lemma spaceTimeColumn_def {ι : Type*} {A : ι → Type*}
    (f : (∀ i, A i) → (∀ i, A i)) (x : ∀ i, A i) (i : ι) :
    spaceTimeColumn f x i = fun j ↦ (f^[j] x) i := rfl

/-- Pointwise evaluation of `Dynamics.spaceTimeColumn`. -/
@[simp, grind =]
lemma spaceTimeColumn_apply {ι : Type*} {A : ι → Type*}
    (f : (∀ i, A i) → (∀ i, A i)) (x : ∀ i, A i) (i : ι) (j : ℕ) :
    spaceTimeColumn f x i j = (f^[j] x) i := rfl

/-- At time `j = 0`, the `i`-th space-time column of `x` equals `x i`. -/
@[simp]
lemma spaceTimeColumn_zero {ι : Type*} {A : ι → Type*}
    (f : (∀ i, A i) → (∀ i, A i)) (x : ∀ i, A i) (i : ι) :
    spaceTimeColumn f x i 0 = x i := rfl

/-- Time-shift identity `spaceTimeColumn f x i (j + k) = spaceTimeColumn f (f^[k] x) i j`. -/
theorem spaceTimeColumn_add {ι : Type*} {A : ι → Type*}
    (f : (∀ i, A i) → (∀ i, A i)) (x : ∀ i, A i) (i : ι) (j k : ℕ) :
    spaceTimeColumn f x i (j + k) = spaceTimeColumn f (f^[k] x) i j := by
  simp only [spaceTimeColumn_apply, Function.iterate_add_apply]

/-- Relation between `Dynamics.spaceTimeDiagram` and `Dynamics.spaceTimeColumn`. -/
theorem spaceTimeDiagram_eq_spaceTimeColumn {ι : Type*} {A : ι → Type*}
    (f : (∀ i, A i) → (∀ i, A i)) (x : ∀ i, A i) (j : ℕ) (i : ι) :
    spaceTimeDiagram f x j i = spaceTimeColumn f x i j := rfl

/-- Exact least positive period predicate on sequences `c : ℕ → A`, guarding against the `0`
sentinel value of `Function.minimalPeriod`. -/
def HasLeastPeriod {A : Type*} (c : ℕ → A) (m : ℕ) : Prop :=
  0 < m ∧ Function.Periodic c m ∧ ∀ k : ℕ, 0 < k → Function.Periodic c k → m ≤ k

/-- Definitional unfolding of `Dynamics.HasLeastPeriod`. -/
lemma hasLeastPeriod_def {A : Type*} (c : ℕ → A) (m : ℕ) :
    HasLeastPeriod c m =
      (0 < m ∧ Function.Periodic c m ∧ ∀ k : ℕ, 0 < k → Function.Periodic c k → m ≤ k) := rfl

/-- Characterization of `Dynamics.HasLeastPeriod`. -/
@[simp, grind =]
lemma hasLeastPeriod_iff {A : Type*} {c : ℕ → A} {m : ℕ} :
    HasLeastPeriod c m ↔
      0 < m ∧ Function.Periodic c m ∧ ∀ k : ℕ, 0 < k → Function.Periodic c k → m ≤ k := Iff.rfl

/-- An exact least positive period is strictly positive. -/
lemma HasLeastPeriod.pos {A : Type*} {c : ℕ → A} {m : ℕ} (h : HasLeastPeriod c m) : 0 < m :=
  h.1

/-- An exact least positive period is a period of the sequence. -/
lemma HasLeastPeriod.periodic {A : Type*} {c : ℕ → A} {m : ℕ} (h : HasLeastPeriod c m) :
    Function.Periodic c m :=
  h.2.1

/-- An exact least positive period is at most every positive period of the sequence. -/
lemma HasLeastPeriod.le_of_periodic {A : Type*} {c : ℕ → A} {m : ℕ} (h : HasLeastPeriod c m)
    {k : ℕ} (hk : 0 < k) (hper : Function.Periodic c k) : m ≤ k :=
  h.2.2 k hk hper

/-- Uniqueness of the exact least positive period of a sequence. -/
theorem HasLeastPeriod.unique {A : Type*} {c : ℕ → A} {m₁ m₂ : ℕ}
    (h₁ : HasLeastPeriod c m₁) (h₂ : HasLeastPeriod c m₂) : m₁ = m₂ :=
  le_antisymm (h₁.le_of_periodic h₂.pos h₂.periodic) (h₂.le_of_periodic h₁.pos h₁.periodic)

/-- An exact least positive period divides every period `k : ℕ` of the sequence. -/
theorem HasLeastPeriod.dvd_of_periodic {A : Type*} {c : ℕ → A} {m : ℕ}
    (h : HasLeastPeriod c m) {k : ℕ} (hper : Function.Periodic c k) : m ∣ k := by
  refine Nat.dvd_of_mod_eq_zero ?_
  by_contra hmod
  have hmod_pos : 0 < k % m := Nat.pos_of_ne_zero hmod
  have hmod_per : Function.Periodic c (k % m) := fun j ↦ by
    have hmul := h.periodic.nat_mul (k / m) (j + k % m)
    simp only [Nat.cast_id] at hmul
    have hadd : j + k % m + (k / m) * m = j + k := by
      calc j + k % m + (k / m) * m
          = j + (m * (k / m) + k % m) := by ring
        _ = j + k := by rw [Nat.div_add_mod]
    rw [hadd, hper j] at hmul
    exact hmul.symm
  exact (h.le_of_periodic hmod_pos hmod_per).not_gt (Nat.mod_lt k h.pos)

/-- Positive `[Nontrivial]` witness for `Dynamics.HasLeastPeriod`: on `Bool`, the alternating
sequence `j ↦ decide (j % 2 = 0)` has exact least positive period `2`. -/
theorem exists_hasLeastPeriod_nontrivial :
    ∃ (A : Type) (_ : Nontrivial A) (c : ℕ → A) (m : ℕ), 1 < m ∧ HasLeastPeriod c m := by
  refine ⟨Bool, ⟨true, false, by decide⟩, fun j ↦ decide (j % 2 = 0), 2, by decide,
    by decide, fun j ↦ by simp [Nat.add_mod_right], fun k hk hper ↦ ?_⟩
  by_contra! hlt
  have hk1 : k = 1 := by omega
  subst hk1
  have h0 := hper 0
  simp at h0

/-- Negative `[Nontrivial]` non-tautology witness for `Dynamics.HasLeastPeriod`: on `Bool`, the
indicator sequence `j ↦ decide (j = 0)` admits no exact least positive period. -/
theorem exists_not_hasLeastPeriod_nontrivial :
    ∃ (A : Type) (_ : Nontrivial A) (c : ℕ → A), ∀ m : ℕ, ¬ HasLeastPeriod c m := by
  refine ⟨Bool, ⟨true, false, by decide⟩, fun j ↦ decide (j = 0), fun m hm ↦ ?_⟩
  have hpos := hm.pos
  have h0 := hm.periodic 0
  simp at h0
  omega

/-- Shift periodicity of `c : ℕ → A` under `Dynamics.oneSidedShift` is equivalent to
`Function.Periodic c m`. -/
theorem isPeriodicPt_oneSidedShift_iff_periodic {A : Type*} {m : ℕ} {c : ℕ → A} :
    Function.IsPeriodicPt (oneSidedShift (A := A)) m c ↔ Function.Periodic c m := by
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, funext_iff,
    oneSidedShift_iterate_apply, Function.Periodic]

/-- Minimal period of a sequence `c : ℕ → A` with respect to `Dynamics.oneSidedShift`, returning
`0` if `c` is not periodic. -/
noncomputable abbrev seqMinimalPeriod {A : Type*} (c : ℕ → A) : ℕ :=
  Function.minimalPeriod (oneSidedShift (A := A)) c

/-- A sequence is periodic with period `seqMinimalPeriod c` (vacuously at `0` when aperiodic). -/
theorem periodic_seqMinimalPeriod {A : Type*} (c : ℕ → A) :
    Function.Periodic c (seqMinimalPeriod c) :=
  isPeriodicPt_oneSidedShift_iff_periodic.mp (Function.isPeriodicPt_minimalPeriod _ c)

/-- A sequence `c : ℕ → A` has period `m : ℕ` if and only if `seqMinimalPeriod c ∣ m`. -/
theorem periodic_iff_seqMinimalPeriod_dvd {A : Type*} {c : ℕ → A} {m : ℕ} :
    Function.Periodic c m ↔ seqMinimalPeriod c ∣ m :=
  isPeriodicPt_oneSidedShift_iff_periodic.symm.trans Function.isPeriodicPt_iff_minimalPeriod_dvd

/-- If `c : ℕ → A` has a positive period `m > 0`, then `0 < seqMinimalPeriod c`. -/
theorem seqMinimalPeriod_pos_of_periodic {A : Type*} {c : ℕ → A} {m : ℕ}
    (hm : 0 < m) (hper : Function.Periodic c m) :
    0 < seqMinimalPeriod c :=
  (isPeriodicPt_oneSidedShift_iff_periodic.mpr hper).minimalPeriod_pos hm

/-- `seqMinimalPeriod c` is strictly positive if and only if `c` admits some positive period. -/
theorem seqMinimalPeriod_pos_iff {A : Type*} {c : ℕ → A} :
    0 < seqMinimalPeriod c ↔ ∃ m : ℕ, 0 < m ∧ Function.Periodic c m := by
  rw [Function.minimalPeriod_pos_iff_mem_periodicPts, Function.mem_periodicPts]
  exact exists_congr fun m ↦ and_congr_right fun _ ↦ isPeriodicPt_oneSidedShift_iff_periodic

/-- If `c` is `m`-periodic and `m` divides `seqMinimalPeriod c`, then `seqMinimalPeriod c = m`. -/
theorem seqMinimalPeriod_eq_of_periodic_of_dvd {A : Type*} {c : ℕ → A} {m : ℕ}
    (hper : Function.Periodic c m) (hdvd : m ∣ seqMinimalPeriod c) :
    seqMinimalPeriod c = m :=
  Nat.dvd_antisymm (periodic_iff_seqMinimalPeriod_dvd.mp hper) hdvd

/-- Positivity-guarded equivalence between `Dynamics.HasLeastPeriod c m` and
`seqMinimalPeriod c = m`. -/
theorem hasLeastPeriod_iff_minimalPeriod_eq {A : Type*} {c : ℕ → A} {m : ℕ} (hm : 0 < m) :
    HasLeastPeriod c m ↔ seqMinimalPeriod c = m := by
  constructor
  · intro h
    have hdvd : seqMinimalPeriod c ∣ m := periodic_iff_seqMinimalPeriod_dvd.mp h.periodic
    have hpos : 0 < seqMinimalPeriod c := seqMinimalPeriod_pos_of_periodic hm h.periodic
    exact le_antisymm (Nat.le_of_dvd hm hdvd)
      (h.le_of_periodic hpos (periodic_seqMinimalPeriod c))
  · rintro rfl
    refine ⟨hm, periodic_seqMinimalPeriod c, fun k hk hper ↦ ?_⟩
    exact Nat.le_of_dvd hk (periodic_iff_seqMinimalPeriod_dvd.mp hper)

/-- Whenever `0 < seqMinimalPeriod c`, `seqMinimalPeriod c` is the exact least positive period of
`c`. -/
theorem hasLeastPeriod_seqMinimalPeriod_of_pos {A : Type*} {c : ℕ → A}
    (hpos : 0 < seqMinimalPeriod c) :
    HasLeastPeriod c (seqMinimalPeriod c) :=
  (hasLeastPeriod_iff_minimalPeriod_eq hpos).mpr rfl

/-- If `c` is genuinely periodic (`0 < seqMinimalPeriod c`), `j₁ ≤ j₂`, and the shifted tails from
`j₁` and `j₂` agree everywhere, then `seqMinimalPeriod c ∣ j₂ - j₁`. -/
theorem seqMinimalPeriod_dvd_sub_of_forall_add_eq {A : Type*} {c : ℕ → A} {j₁ j₂ : ℕ}
    (hpos : 0 < seqMinimalPeriod c) (hle : j₁ ≤ j₂)
    (heq : ∀ k : ℕ, c (k + j₁) = c (k + j₂)) :
    seqMinimalPeriod c ∣ j₂ - j₁ := by
  refine periodic_iff_seqMinimalPeriod_dvd.mp fun t ↦ ?_
  have hper : Function.Periodic c (j₁ * seqMinimalPeriod c) :=
    (periodic_seqMinimalPeriod c).nat_mul j₁
  have hle_mul : j₁ ≤ j₁ * seqMinimalPeriod c := Nat.le_mul_of_pos_right j₁ hpos
  let k : ℕ := t + (j₁ * seqMinimalPeriod c - j₁)
  have hk1 : k + j₁ = t + j₁ * seqMinimalPeriod c := by omega
  have hk2 : k + j₂ = t + (j₂ - j₁) + j₁ * seqMinimalPeriod c := by omega
  calc c (t + (j₂ - j₁))
      = c (t + (j₂ - j₁) + j₁ * seqMinimalPeriod c) := (hper (t + (j₂ - j₁))).symm
    _ = c (k + j₂) := by rw [hk2]
    _ = c (k + j₁) := (heq k).symm
    _ = c (t + j₁ * seqMinimalPeriod c) := by rw [hk1]
    _ = c t := hper t

/-- Minimal period of the `i`-th space-time column of `f` with seed `x` (or `0` if aperiodic). -/
noncomputable def columnMinimalPeriod {ι : Type*} {A : ι → Type*}
    (f : (∀ i, A i) → (∀ i, A i)) (x : ∀ i, A i) (i : ι) : ℕ :=
  seqMinimalPeriod (spaceTimeColumn f x i)

/-- Definitional unfolding of `Dynamics.columnMinimalPeriod`. -/
lemma columnMinimalPeriod_def {ι : Type*} {A : ι → Type*}
    (f : (∀ i, A i) → (∀ i, A i)) (x : ∀ i, A i) (i : ι) :
    columnMinimalPeriod f x i = seqMinimalPeriod (spaceTimeColumn f x i) := rfl

/-- The `i`-th space-time column of `x` under `f` is `m`-periodic if and only if
`columnMinimalPeriod f x i ∣ m`. -/
theorem periodic_spaceTimeColumn_iff_columnMinimalPeriod_dvd {ι : Type*} {A : ι → Type*}
    {f : (∀ i, A i) → (∀ i, A i)} {x : ∀ i, A i} {i : ι} {m : ℕ} :
    Function.Periodic (spaceTimeColumn f x i) m ↔ columnMinimalPeriod f x i ∣ m :=
  periodic_iff_seqMinimalPeriod_dvd

/-- Positivity-guarded equivalence between `HasLeastPeriod (spaceTimeColumn f x i) m` and
`columnMinimalPeriod f x i = m`. -/
theorem hasLeastPeriod_spaceTimeColumn_iff_columnMinimalPeriod_eq {ι : Type*} {A : ι → Type*}
    {f : (∀ i, A i) → (∀ i, A i)} {x : ∀ i, A i} {i : ι} {m : ℕ} (hm : 0 < m) :
    HasLeastPeriod (spaceTimeColumn f x i) m ↔ columnMinimalPeriod f x i = m :=
  hasLeastPeriod_iff_minimalPeriod_eq hm

/-- The `i`-th space-time column is periodic with period `columnMinimalPeriod f x i`. -/
theorem periodic_columnMinimalPeriod {ι : Type*} {A : ι → Type*}
    (f : (∀ i, A i) → (∀ i, A i)) (x : ∀ i, A i) (i : ι) :
    Function.Periodic (spaceTimeColumn f x i) (columnMinimalPeriod f x i) :=
  periodic_seqMinimalPeriod _

/-- If the `i`-th space-time column admits a positive period `m > 0`, then
`0 < columnMinimalPeriod f x i`. -/
theorem columnMinimalPeriod_pos_of_periodic {ι : Type*} {A : ι → Type*}
    {f : (∀ i, A i) → (∀ i, A i)} {x : ∀ i, A i} {i : ι} {m : ℕ}
    (hm : 0 < m) (hper : Function.Periodic (spaceTimeColumn f x i) m) :
    0 < columnMinimalPeriod f x i :=
  seqMinimalPeriod_pos_of_periodic hm hper

/-- Whenever `0 < columnMinimalPeriod f x i`, `columnMinimalPeriod f x i` is the exact least
positive period of the `i`-th space-time column. -/
theorem hasLeastPeriod_spaceTimeColumn_of_pos {ι : Type*} {A : ι → Type*}
    {f : (∀ i, A i) → (∀ i, A i)} {x : ∀ i, A i} {i : ι}
    (hpos : 0 < columnMinimalPeriod f x i) :
    HasLeastPeriod (spaceTimeColumn f x i) (columnMinimalPeriod f x i) :=
  hasLeastPeriod_seqMinimalPeriod_of_pos hpos

/-- Shift-tail divisibility for `Dynamics.columnMinimalPeriod`. -/
theorem columnMinimalPeriod_dvd_sub_of_forall_add_eq {ι : Type*} {A : ι → Type*}
    {f : (∀ i, A i) → (∀ i, A i)} {x : ∀ i, A i} {i : ι} {j₁ j₂ : ℕ}
    (hpos : 0 < columnMinimalPeriod f x i) (hle : j₁ ≤ j₂)
    (heq : ∀ k : ℕ, spaceTimeColumn f x i (k + j₁) = spaceTimeColumn f x i (k + j₂)) :
    columnMinimalPeriod f x i ∣ j₂ - j₁ :=
  seqMinimalPeriod_dvd_sub_of_forall_add_eq hpos hle heq

end SpaceTimeAndLeastPeriods

end Dynamics
