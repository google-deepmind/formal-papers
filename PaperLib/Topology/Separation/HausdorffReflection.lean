module

public import PaperLib.Topology.Separation.HausdorffQuotient
public import Mathlib.CategoryTheory.Adjunction.Reflective
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Connected.PathConnected

import Mathlib.Data.List.Chain
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Separation Reflections and the Hausdorff Quotient

This module develops general topological separation reflections following Morita and Nagata
(*Topics in General Topology*, North-Holland, 1989), develops the Sharpe–Beattie–Marsden three-stage
relation hierarchy $R_1 \subseteq R_2 \subseteq R_3$ (*Canad. Math. Bull.* **9** (1966), 201–207),
consolidates $R_3$ and the Hausdorff reflection $X_H$ onto Mathlib's `t2Setoid` and `T2Quotient`,
and establishes the categorical reflector and adjunction exhibiting Hausdorff spaces as a reflective
full subcategory of `TopCat`, all under standard Lean axioms.

## Main declarations

- `TopologicalSpace.IsTopologicalReflection`, `TopologicalSpace.IsSurjectiveTopologicalReflection`,
  `TopologicalSpace.isSurjectiveTopologicalReflection_of_surjective`,
  `TopologicalSpace.IsTopologicalReflection.homeomorph`,
  `TopologicalSpace.IsTopologicalReflection.homeomorphUnique`,
  `TopologicalSpace.IsTopologicalReflection.existsUnique_homeomorph_comp_eq`:
  general topological $P$-reflections, surjective reflections, and canonical uniqueness up to a
  unique commuting homeomorphism.
- `TopologicalSpace.nhdsInseparable`, `TopologicalSpace.nhdsInseparable_iff_forall_mem_nhds`,
  `TopologicalSpace.nhdsInseparable_iff_forall_isOpen`, `TopologicalSpace.nhdsChainSetoid`,
  `TopologicalSpace.nhdsChainSetoid_r_iff_exists_isChain`,
  `TopologicalSpace.exists_nhdsInseparable_not_trans`, `TopologicalSpace.hausdorffSetoid`,
  `TopologicalSpace.hausdorffSetoid_apply_eq`, `TopologicalSpace.hausdorffSetoid_iff_forall_univ`,
  `TopologicalSpace.nhdsInseparable.hausdorffSetoid`,
  `TopologicalSpace.nhdsChain_le_hausdorffSetoid`, `Specializes.hausdorffSetoid`,
  `TopologicalSpace.hausdorffSetoid_eq_t2Setoid`:
  the Sharpe–Beattie–Marsden relations $R_1, R_2, R_3$, neighborhood and finite-chain
  characterizations, a 3-point witness to non-transitivity of $R_1$, universe-independent descent,
  containment $R_1 \subseteq R_2 \subseteq R_3$, and identification with `t2Setoid`.
- `TopologicalSpace.HausdorffReflection`, `TopologicalSpace.HausdorffReflection.mk`,
  `TopologicalSpace.HausdorffReflection.desc`, `TopologicalSpace.HausdorffReflection.instT2Space`,
  `TopologicalSpace.HausdorffReflection.isSurjectiveTopologicalReflection`,
  `TopologicalSpace.HausdorffReflection.homeomorphOfQuotientMap`,
  `TopologicalSpace.HausdorffReflection.homeomorphOfUniversal`:
  the Hausdorff reflection $X_H$ (consolidated onto Mathlib's `T2Quotient X`), universal
  continuous descent into arbitrary Hausdorff spaces, $T_2$ separation, topological permanence,
  and quotient/universal recognition homeomorphisms.
- `TopologicalSpace.HausdorffReflection.map`, `Homeomorph.hausdorffReflectionCongr`,
  `TopologicalSpace.HausdorffReflection.homeomorphSelf`,
  `TopologicalSpace.HausdorffReflection.instDiscreteTopologyOfFinite`,
  `TopologicalSpace.LineWithTwoOrigins.hausdorffReflectionHomeomorphReal`:
  functoriality, homeomorphism $X_H \simeq_t X$ for Hausdorff $X$, discrete collapse on finite
  spaces, and explicit identification $L_H \simeq_t \mathbb{R}$ for the line with two origins.
- `TopCat.HausCat`, `TopCat.hausdorffInclusion`, `TopCat.hausdorffReflector`,
  `TopCat.hausdorffAdjunction`, `TopCat.instReflectiveHausdorffInclusion`:
  the full subcategory of Hausdorff spaces and its left-adjoint reflector onto `T2Quotient` from
  `TopCat`.

## References

* Diego Mondéjar, *Hausdorff reflection preserves shape*, arXiv:2412.06942 (2024) (source
  licensed under CC0 1.0).
-/

public section

universe u v w

namespace TopologicalSpace

open Filter Set Topology

section TopologicalReflection

/-- A continuous map $\mu : X \to X_P$ is a *topological $P$-reflection* of $X$ (with respect to a
class `P : ObjectProperty TopCat.{u}` of topological spaces in universe `u`) if $X_P$ satisfies $P$
and every continuous map $f : X \to Z$ into a topological space $Z$ satisfying $P$ factors uniquely
through $\mu$. -/
def IsTopologicalReflection (P : CategoryTheory.ObjectProperty TopCat.{u})
    {X X_P : Type u} [TopologicalSpace X] [TopologicalSpace X_P] (μ : C(X, X_P)) : Prop :=
  P (TopCat.of X_P) ∧ ∀ {Z : Type u} [TopologicalSpace Z], P (TopCat.of Z) →
    ∀ f : C(X, Z), ∃! g : C(X_P, Z), g.comp μ = f

/-- Explicit equational unfolding of `TopologicalSpace.IsTopologicalReflection`. -/
lemma isTopologicalReflection_def (P : CategoryTheory.ObjectProperty TopCat.{u})
    {X X_P : Type u} [TopologicalSpace X] [TopologicalSpace X_P] (μ : C(X, X_P)) :
    IsTopologicalReflection P μ =
      (P (TopCat.of X_P) ∧ ∀ {Z : Type u} [TopologicalSpace Z], P (TopCat.of Z) →
        ∀ f : C(X, Z), ∃! g : C(X_P, Z), g.comp μ = f) := by
  rfl

@[simp, grind =]
theorem isTopologicalReflection_iff {P : CategoryTheory.ObjectProperty TopCat.{u}}
    {X X_P : Type u} [TopologicalSpace X] [TopologicalSpace X_P] {μ : C(X, X_P)} :
    IsTopologicalReflection P μ ↔
      P (TopCat.of X_P) ∧ ∀ {Z : Type u} [TopologicalSpace Z], P (TopCat.of Z) →
        ∀ f : C(X, Z), ∃! g : C(X_P, Z), g.comp μ = f :=
  Iff.rfl

/-- A continuous map $\mu : X \to X_P$ is a *surjective topological $P$-reflection* if it is a
topological $P$-reflection of $X$ and is surjective. -/
def IsSurjectiveTopologicalReflection (P : CategoryTheory.ObjectProperty TopCat.{u})
    {X X_P : Type u} [TopologicalSpace X] [TopologicalSpace X_P] (μ : C(X, X_P)) : Prop :=
  IsTopologicalReflection P μ ∧ Function.Surjective μ

/-- Explicit equational unfolding of `TopologicalSpace.IsSurjectiveTopologicalReflection`. -/
lemma isSurjectiveTopologicalReflection_def (P : CategoryTheory.ObjectProperty TopCat.{u})
    {X X_P : Type u} [TopologicalSpace X] [TopologicalSpace X_P] (μ : C(X, X_P)) :
    IsSurjectiveTopologicalReflection P μ =
      (IsTopologicalReflection P μ ∧ Function.Surjective μ) := by
  rfl

@[simp, grind =]
theorem isSurjectiveTopologicalReflection_iff {P : CategoryTheory.ObjectProperty TopCat.{u}}
    {X X_P : Type u} [TopologicalSpace X] [TopologicalSpace X_P] {μ : C(X, X_P)} :
    IsSurjectiveTopologicalReflection P μ ↔
      IsTopologicalReflection P μ ∧ Function.Surjective μ :=
  Iff.rfl

/-- Morita–Nagata criterion for surjective reflections: if $X_P$ satisfies $P$, $\mu : X \to X_P$
is continuous and surjective, and every continuous map into a space satisfying $P$ factors
continuously through $\mu$, then the factorization is unique and $\mu$ is a surjective topological
$P$-reflection. -/
theorem isSurjectiveTopologicalReflection_of_surjective
    {P : CategoryTheory.ObjectProperty TopCat.{u}}
    {X X_P : Type u} [TopologicalSpace X] [TopologicalSpace X_P] {μ : C(X, X_P)}
    (hP : P (TopCat.of X_P)) (hsurj : Function.Surjective μ)
    (hex : ∀ {Z : Type u} [TopologicalSpace Z], P (TopCat.of Z) →
      ∀ f : C(X, Z), ∃ g : C(X_P, Z), g.comp μ = f) :
    IsSurjectiveTopologicalReflection P μ := by
  refine ⟨⟨hP, fun {_} _ hZ f ↦ ?_⟩, hsurj⟩
  obtain ⟨g, hg⟩ := hex hZ f
  refine ⟨g, hg, fun g' hg' ↦ ?_⟩
  ext y
  obtain ⟨x, rfl⟩ := hsurj y
  exact (DFunLike.congr_fun hg' x).trans (DFunLike.congr_fun hg x).symm

namespace IsTopologicalReflection

section API

variable {P : CategoryTheory.ObjectProperty TopCat.{u}}
  {X Y Y₁ Y₂ : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Y₁] [TopologicalSpace Y₂]
  {μ : C(X, Y)} {μ₁ : C(X, Y₁)} {μ₂ : C(X, Y₂)}

/-- Target property $P(Y)$ carried by a topological $P$-reflection $\mu : X \to Y$. -/
theorem prop (h : IsTopologicalReflection P μ) : P (TopCat.of Y) :=
  h.1

/-- Unique factorization of $f : C(X, Z)$ along a topological $P$-reflection $\mu : X \to Y$. -/
theorem existsUnique_lift (h : IsTopologicalReflection P μ) {Z : Type u} [TopologicalSpace Z]
    (hZ : P (TopCat.of Z)) (f : C(X, Z)) :
    ∃! g : C(Y, Z), g.comp μ = f :=
  h.2 hZ f

/-- The canonical continuous lift $g : C(Y, Z)$ of $f : C(X, Z)$ across a topological
$P$-reflection $\mu : X \to Y$. -/
noncomputable def lift (h : IsTopologicalReflection P μ) {Z : Type u} [TopologicalSpace Z]
    (hZ : P (TopCat.of Z)) (f : C(X, Z)) : C(Y, Z) :=
  (h.existsUnique_lift hZ f).choose

@[simp, grind =]
theorem lift_comp (h : IsTopologicalReflection P μ) {Z : Type u} [TopologicalSpace Z]
    (hZ : P (TopCat.of Z)) (f : C(X, Z)) :
    (h.lift hZ f).comp μ = f :=
  (h.existsUnique_lift hZ f).choose_spec.1

@[simp, grind =]
theorem lift_apply (h : IsTopologicalReflection P μ) {Z : Type u} [TopologicalSpace Z]
    (hZ : P (TopCat.of Z)) (f : C(X, Z)) (x : X) :
    h.lift hZ f (μ x) = f x :=
  DFunLike.congr_fun (h.lift_comp hZ f) x

/-- Uniqueness of continuous lifts across a topological $P$-reflection. -/
theorem eq_lift_of_comp_eq (h : IsTopologicalReflection P μ) {Z : Type u} [TopologicalSpace Z]
    (hZ : P (TopCat.of Z)) {f : C(X, Z)} {g : C(Y, Z)} (hg : g.comp μ = f) :
    g = h.lift hZ f :=
  (h.existsUnique_lift hZ f).choose_spec.2 g hg

/-- Two continuous maps out of a $P$-reflection $Y$ into a space satisfying $P$ agree whenever
their precompositions with $\mu$ agree. -/
theorem hom_ext (h : IsTopologicalReflection P μ) {Z : Type u} [TopologicalSpace Z]
    (hZ : P (TopCat.of Z)) {g₁ g₂ : C(Y, Z)} (hg : g₁.comp μ = g₂.comp μ) :
    g₁ = g₂ :=
  (h.eq_lift_of_comp_eq hZ hg).trans (h.eq_lift_of_comp_eq hZ rfl).symm

/-- Canonical homeomorphism $Y_1 \simeq_t Y_2$ between any two topological $P$-reflections
$\mu_1 : X \to Y_1$ and $\mu_2 : X \to Y_2$ of the same space $X$. -/
noncomputable def homeomorph (h₁ : IsTopologicalReflection P μ₁)
    (h₂ : IsTopologicalReflection P μ₂) : Y₁ ≃ₜ Y₂ where
  toFun := h₁.lift h₂.prop μ₂
  invFun := h₂.lift h₁.prop μ₁
  left_inv y := by
    have hcomp : (h₂.lift h₁.prop μ₁).comp (h₁.lift h₂.prop μ₂) = ContinuousMap.id Y₁ :=
      h₁.hom_ext h₁.prop (by rw [ContinuousMap.comp_assoc, h₁.lift_comp, h₂.lift_comp,
        ContinuousMap.id_comp])
    exact DFunLike.congr_fun hcomp y
  right_inv y := by
    have hcomp : (h₁.lift h₂.prop μ₂).comp (h₂.lift h₁.prop μ₁) = ContinuousMap.id Y₂ :=
      h₂.hom_ext h₂.prop (by rw [ContinuousMap.comp_assoc, h₂.lift_comp, h₁.lift_comp,
        ContinuousMap.id_comp])
    exact DFunLike.congr_fun hcomp y
  continuous_toFun := (h₁.lift h₂.prop μ₂).continuous
  continuous_invFun := (h₂.lift h₁.prop μ₁).continuous

lemma toContinuousMap_homeomorph (h₁ : IsTopologicalReflection P μ₁)
    (h₂ : IsTopologicalReflection P μ₂) :
    (h₁.homeomorph h₂).toContinuousMap = h₁.lift h₂.prop μ₂ := by
  rfl

@[simp, grind =]
theorem homeomorph_comp (h₁ : IsTopologicalReflection P μ₁)
    (h₂ : IsTopologicalReflection P μ₂) :
    (h₁.homeomorph h₂).toContinuousMap.comp μ₁ = μ₂ :=
  h₁.lift_comp h₂.prop μ₂

@[simp, grind =]
theorem homeomorph_apply (h₁ : IsTopologicalReflection P μ₁)
    (h₂ : IsTopologicalReflection P μ₂) (x : X) :
    h₁.homeomorph h₂ (μ₁ x) = μ₂ x :=
  h₁.lift_apply h₂.prop μ₂ x

@[simp, grind =]
theorem homeomorph_symm (h₁ : IsTopologicalReflection P μ₁)
    (h₂ : IsTopologicalReflection P μ₂) :
    (h₁.homeomorph h₂).symm = h₂.homeomorph h₁ := by
  rfl

/-- Any homeomorphism $e : Y_1 \simeq_t Y_2$ commuting with the reflection maps $\mu_1$ and $\mu_2$
coincides with `IsTopologicalReflection.homeomorph h₁ h₂`. -/
theorem homeomorphUnique (h₁ : IsTopologicalReflection P μ₁)
    (h₂ : IsTopologicalReflection P μ₂) {e : Y₁ ≃ₜ Y₂}
    (he : e.toContinuousMap.comp μ₁ = μ₂) :
    e = h₁.homeomorph h₂ := by
  have heq : e.toContinuousMap = h₁.lift h₂.prop μ₂ := h₁.eq_lift_of_comp_eq h₂.prop he
  ext y
  exact DFunLike.congr_fun heq y

@[simp, grind =]
theorem homeomorph_refl (h : IsTopologicalReflection P μ) :
    h.homeomorph h = Homeomorph.refl Y :=
  (h.homeomorphUnique h (by simp)).symm

/-- Existence and uniqueness of a homeomorphism $e : Y_1 \simeq_t Y_2$ satisfying
$e \circ \mu_1 = \mu_2$ between two topological $P$-reflections of $X$. -/
theorem existsUnique_homeomorph_comp_eq (h₁ : IsTopologicalReflection P μ₁)
    (h₂ : IsTopologicalReflection P μ₂) :
    ∃! e : Y₁ ≃ₜ Y₂, e.toContinuousMap.comp μ₁ = μ₂ :=
  ⟨h₁.homeomorph h₂, h₁.homeomorph_comp h₂, fun _ he ↦ h₁.homeomorphUnique h₂ he⟩

end API

end IsTopologicalReflection

end TopologicalReflection

section SharpeBeattieMarsdenRelations

/-- The Sharpe–Beattie–Marsden neighborhood inseparability relation $R_1(X)$: two points
$x, y \in X$ satisfy `nhdsInseparable X x y` if `{x}` and `{y}` do not admit disjoint open
neighborhoods (`¬ SeparatedNhds {x} {y}`). -/
def nhdsInseparable (X : Type u) [TopologicalSpace X] (x y : X) : Prop :=
  ¬ SeparatedNhds ({x} : Set X) ({y} : Set X)

/-- Explicit equational unfolding of `TopologicalSpace.nhdsInseparable`. -/
lemma nhdsInseparable_def (X : Type u) [TopologicalSpace X] (x y : X) :
    nhdsInseparable X x y = ¬ SeparatedNhds ({x} : Set X) ({y} : Set X) := by
  rfl

@[simp, grind =]
theorem nhdsInseparable_iff {X : Type u} [TopologicalSpace X] {x y : X} :
    nhdsInseparable X x y ↔ ¬ SeparatedNhds ({x} : Set X) ({y} : Set X) :=
  Iff.rfl

/-- Neighborhood inseparability $R_1(X)$ is reflexive. -/
@[refl]
theorem nhdsInseparable_refl (X : Type u) [TopologicalSpace X] (x : X) :
    nhdsInseparable X x x :=
  fun h ↦ Set.disjoint_left.mp h.disjoint rfl rfl

/-- `Std.Refl` instance for `TopologicalSpace.nhdsInseparable`. -/
instance instStdReflNhdsInseparable (X : Type u) [TopologicalSpace X] :
    Std.Refl (nhdsInseparable X) :=
  ⟨nhdsInseparable_refl X⟩

/-- Neighborhood inseparability $R_1(X)$ is symmetric. -/
@[symm]
theorem nhdsInseparable_symm {X : Type u} [TopologicalSpace X] {x y : X}
    (h : nhdsInseparable X x y) : nhdsInseparable X y x :=
  fun hsep ↦ h hsep.symm

/-- Symmetry equivalence for `TopologicalSpace.nhdsInseparable`. -/
theorem nhdsInseparable_comm {X : Type u} [TopologicalSpace X] {x y : X} :
    nhdsInseparable X x y ↔ nhdsInseparable X y x :=
  ⟨nhdsInseparable_symm, nhdsInseparable_symm⟩

/-- `Std.Symm` instance for `TopologicalSpace.nhdsInseparable`. -/
instance instStdSymmNhdsInseparable (X : Type u) [TopologicalSpace X] :
    Std.Symm (nhdsInseparable X) :=
  ⟨fun _ _ ↦ nhdsInseparable_symm⟩

/-- Two points satisfy `nhdsInseparable X x y` iff their neighborhood filters `𝓝 x` and `𝓝 y` are
not disjoint. -/
theorem nhdsInseparable_iff_not_disjoint_nhds {X : Type u} [TopologicalSpace X] {x y : X} :
    nhdsInseparable X x y ↔ ¬ Disjoint (𝓝 x) (𝓝 y) := by
  rw [nhdsInseparable_def, separatedNhds_iff_disjoint, nhdsSet_singleton, nhdsSet_singleton]

/-- Two points satisfy `nhdsInseparable X x y` iff `𝓝 x ⊓ 𝓝 y` is nontrivial. -/
theorem nhdsInseparable_iff_neBot_inf_nhds {X : Type u} [TopologicalSpace X] {x y : X} :
    nhdsInseparable X x y ↔ (𝓝 x ⊓ 𝓝 y).NeBot := by
  rw [nhdsInseparable_iff_not_disjoint_nhds, disjoint_iff, neBot_iff]

/-- Characterization of $R_1(X)$ via all pairs of neighborhoods: `nhdsInseparable X x y` holds iff
every neighborhood $U \in \mathcal{N}(x)$ meets every neighborhood $V \in \mathcal{N}(y)$. -/
theorem nhdsInseparable_iff_forall_mem_nhds {X : Type u} [TopologicalSpace X] {x y : X} :
    nhdsInseparable X x y ↔ ∀ U ∈ 𝓝 x, ∀ V ∈ 𝓝 y, (U ∩ V).Nonempty := by
  rw [nhdsInseparable_iff_not_disjoint_nhds, Filter.disjoint_iff]
  push Not
  simp only [Set.not_disjoint_iff_nonempty_inter]

/-- Characterization of $R_1(X)$ via open neighborhoods: `nhdsInseparable X x y` holds iff every
pair of open sets $U \ni x$ and $V \ni y$ has nonempty intersection. -/
theorem nhdsInseparable_iff_forall_isOpen {X : Type u} [TopologicalSpace X] {x y : X} :
    nhdsInseparable X x y ↔
      ∀ U V : Set X, IsOpen U → IsOpen V → x ∈ U → y ∈ V → (U ∩ V).Nonempty := by
  rw [nhdsInseparable_def, SeparatedNhds]
  push Not
  simp only [Set.singleton_subset_iff, Set.not_disjoint_iff_nonempty_inter]

/-- A topological space $X$ is Hausdorff (`T2Space`) iff neighborhood inseparability $R_1(X)$ is
the equality relation. -/
theorem t2Space_iff_nhdsInseparable_eq (X : Type u) [TopologicalSpace X] :
    T2Space X ↔ ∀ x y : X, nhdsInseparable X x y → x = y := by
  rw [t2_iff_nhds]
  exact ⟨fun h x y hxy ↦ h (nhdsInseparable_iff_neBot_inf_nhds.mp hxy),
    fun h x y hne ↦ h x y (nhdsInseparable_iff_neBot_inf_nhds.mpr hne)⟩

/-- The Sharpe–Beattie–Marsden chain equivalence relation $R_2(X)$, defined as the equivalence
relation generated by `nhdsInseparable X`. -/
@[instance_reducible]
def nhdsChainSetoid (X : Type u) [TopologicalSpace X] : Setoid X :=
  Relation.EqvGen.setoid (nhdsInseparable X)

/-- Explicit equational unfolding of `TopologicalSpace.nhdsChainSetoid`. -/
lemma nhdsChainSetoid_def (X : Type u) [TopologicalSpace X] :
    nhdsChainSetoid X = Relation.EqvGen.setoid (nhdsInseparable X) := by
  rfl

@[simp, grind =]
theorem nhdsChainSetoid_r_iff {X : Type u} [TopologicalSpace X] {x y : X} :
    (nhdsChainSetoid X).r x y ↔ Relation.EqvGen (nhdsInseparable X) x y :=
  Iff.rfl

/-- Inclusion $R_1(X) \subseteq R_2(X)$: neighborhood-inseparable points are related under
`nhdsChainSetoid X`. -/
theorem nhdsInseparable.nhdsChain {X : Type u} [TopologicalSpace X] {x y : X}
    (h : nhdsInseparable X x y) : (nhdsChainSetoid X).r x y :=
  Relation.EqvGen.rel x y h

/-- Explicit finite-chain characterization of $R_2(X)$: two points $x, y \in X$ satisfy
`(nhdsChainSetoid X).r x y` iff there exists a finite `nhdsInseparable X`-chain starting at `x`
and ending at `y`. -/
theorem nhdsChainSetoid_r_iff_exists_isChain {X : Type u} [TopologicalSpace X] {x y : X} :
    (nhdsChainSetoid X).r x y ↔
      ∃ l : List X, (x :: l).IsChain (nhdsInseparable X) ∧
        (x :: l).getLast (List.cons_ne_nil x l) = y := by
  change Relation.EqvGen (nhdsInseparable X) x y ↔ _
  rw [Relation.eqvGen_eq_reflTransGen]
  exact ⟨List.exists_isChain_cons_of_relationReflTransGen,
    fun ⟨l, hl₁, hl₂⟩ ↦ List.relationReflTransGen_of_exists_isChain_cons l hl₁ hl₂⟩

/-- Three-point topology on `ULift.{u} (Fin 3)` whose open sets are characterized by
`ULift.up 1 ∈ U → U = Set.univ`, i.e., `∅, {0}, {2}, {0, 2}, {0, 1, 2}`. -/
@[instance_reducible]
private def threePointNonTransTopology : TopologicalSpace (ULift.{u} (Fin 3)) where
  IsOpen U := ULift.up (1 : Fin 3) ∈ U → U = Set.univ
  isOpen_univ _ := rfl
  isOpen_inter s t hs ht := fun ⟨h1s, h1t⟩ ↦ by rw [hs h1s, ht h1t, Set.univ_inter]
  isOpen_sUnion S hS := fun ⟨t, htS, h1t⟩ ↦
    Set.eq_univ_of_subset (Set.subset_sUnion_of_mem htS) (hS t htS h1t)

/-- Neighborhood inseparability $R_1$ is not transitive in general: on the 3-point space with opens
`∅, {0}, {2}, {0, 2}, {0, 1, 2}`, one has `(0, 1) ∈ R_1` and `(1, 2) ∈ R_1` but `(0, 2) ∉ R_1`. -/
theorem exists_nhdsInseparable_not_trans :
    ∃ (X : Type u) (t : TopologicalSpace X) (x y z : X),
      @nhdsInseparable X t x y ∧ @nhdsInseparable X t y z ∧ ¬ @nhdsInseparable X t x z := by
  let _ : TopologicalSpace (ULift.{u} (Fin 3)) := threePointNonTransTopology.{u}
  refine ⟨ULift.{u} (Fin 3), inferInstance, ULift.up 0, ULift.up 1, ULift.up 2, ?_, ?_, ?_⟩
  · rw [nhdsInseparable_iff_forall_isOpen]
    intro U V _ hVo h0U h1V
    have hV : V = Set.univ := hVo h1V
    exact ⟨ULift.up 0, h0U, hV ▸ Set.mem_univ _⟩
  · rw [nhdsInseparable_iff_forall_isOpen]
    intro U V hUo _ h1U h2V
    have hU : U = Set.univ := hUo h1U
    exact ⟨ULift.up 2, hU ▸ Set.mem_univ _, h2V⟩
  · rw [nhdsInseparable_def, not_not]
    refine ⟨{ULift.up 0}, {ULift.up 2}, ?_, ?_, Subset.rfl, Subset.rfl, ?_⟩
    · intro h10
      have hne : (1 : Fin 3) ≠ 0 := by decide
      exact False.elim (hne (ULift.up.inj (Set.mem_singleton_iff.mp h10)))
    · intro h12
      have hne : (1 : Fin 3) ≠ 2 := by decide
      exact False.elim (hne (ULift.up.inj (Set.mem_singleton_iff.mp h12)))
    · rw [Set.disjoint_singleton]
      intro h02
      have hne : (0 : Fin 3) ≠ 2 := by decide
      exact hne (ULift.up.inj h02)

/-- Strict inclusion $R_1 \subsetneq R_2$ in general: there exists a topological space with points
related under `nhdsChainSetoid` that are separated by disjoint open neighborhoods. -/
theorem exists_nhdsChain_not_nhdsInseparable :
    ∃ (X : Type u) (t : TopologicalSpace X) (x z : X),
      (@nhdsChainSetoid X t).r x z ∧ ¬ @nhdsInseparable X t x z := by
  obtain ⟨X, t, x, y, z, hxy, hyz, hxz⟩ := exists_nhdsInseparable_not_trans.{u}
  let _ : TopologicalSpace X := t
  exact ⟨X, t, x, z, (nhdsChainSetoid X).trans hxy.nhdsChain hyz.nhdsChain, hxz⟩

/-- The Sharpe–Beattie–Marsden Hausdorff setoid $R_3(X)$, consolidated onto Mathlib's
`t2Setoid X` (identifying $x, y \in X$ iff $f(x) = f(y)$ for every Hausdorff space $Z$ in `Type u`
and every continuous map $f : C(X, Z)$). -/
abbrev hausdorffSetoid (X : Type u) [TopologicalSpace X] : Setoid X :=
  t2Setoid X

/-- Characterization of `hausdorffSetoid X` via continuous maps into Hausdorff spaces in
`Type u`. -/
theorem hausdorffSetoid_r_iff {X : Type u} [TopologicalSpace X] {x y : X} :
    (hausdorffSetoid X).r x y ↔
      ∀ (Z : Type u) [TopologicalSpace Z] [T2Space Z] (f : C(X, Z)), f x = f y :=
  ⟨fun h _ _ _ f ↦ T2Quotient.compatible f.continuous x y h,
    fun h ↦ Quotient.eq.mp (h (T2Quotient X) ⟨T2Quotient.mk, T2Quotient.continuous_mk X⟩)⟩

/-- Explicit equational unfolding of the relation of `TopologicalSpace.hausdorffSetoid`. -/
lemma hausdorffSetoid_def (X : Type u) [TopologicalSpace X] (x y : X) :
    (hausdorffSetoid X).r x y =
      (∀ (Z : Type u) [TopologicalSpace Z] [T2Space Z] (f : C(X, Z)), f x = f y) :=
  propext hausdorffSetoid_r_iff

/-- Universe-independent evaluation for $R_3(X)$: if `(hausdorffSetoid X).r x y` holds, then
`f x = f y` holds for every Hausdorff (`T2Space`) space `Z : Type v` in *any* universe `v` and
every continuous map `f : C(X, Z)`. -/
theorem hausdorffSetoid_apply_eq {X : Type u} {Z : Type v} [TopologicalSpace X]
    [TopologicalSpace Z] [T2Space Z] {x y : X} (h : (hausdorffSetoid X).r x y) (f : C(X, Z)) :
    f x = f y :=
  T2Quotient.compatible f.continuous x y h

/-- Universe-polymorphic characterization of `hausdorffSetoid`: `(hausdorffSetoid X).r x y` holds
iff `f x = f y` for all Hausdorff spaces `Z : Type (max u v)` and all `f : C(X, Z)`. -/
theorem hausdorffSetoid_iff_forall_univ {X : Type u} [TopologicalSpace X] {x y : X} :
    (hausdorffSetoid X).r x y ↔
      ∀ (Z : Type (max u v)) [TopologicalSpace Z] [T2Space Z] (f : C(X, Z)), f x = f y := by
  refine ⟨fun h Z _ _ f ↦ hausdorffSetoid_apply_eq h f, fun h ↦ hausdorffSetoid_r_iff.mpr ?_⟩
  intro Z _ _ f
  let f' : C(X, ULift.{v, u} Z) := ⟨ULift.up ∘ f, continuous_uliftUp.comp f.continuous⟩
  exact ULift.up.inj (h (ULift.{v, u} Z) f')

/-- Inclusion $R_1(X) \subseteq R_3(X)$: neighborhood-inseparable points cannot be separated by any
continuous map into a Hausdorff space. -/
theorem nhdsInseparable.hausdorffSetoid {X : Type u} [TopologicalSpace X] {x y : X}
    (h : nhdsInseparable X x y) : (hausdorffSetoid X).r x y := by
  rw [hausdorffSetoid_r_iff]
  intro Z _ _ f
  by_contra hne
  obtain ⟨U, V, hUo, hVo, hfxU, hfyV, hdisj⟩ := t2_separation hne
  exact h ⟨f ⁻¹' U, f ⁻¹' V, hUo.preimage f.continuous, hVo.preimage f.continuous,
    Set.singleton_subset_iff.mpr hfxU, Set.singleton_subset_iff.mpr hfyV, hdisj.preimage f⟩

/-- Inclusion $R_2(X) \subseteq R_3(X)$: the neighborhood-chain equivalence relation is contained
in the Hausdorff setoid. -/
theorem nhdsChain_le_hausdorffSetoid (X : Type u) [TopologicalSpace X] :
    nhdsChainSetoid X ≤ hausdorffSetoid X :=
  Relation.eqvGen_le (r' := (hausdorffSetoid X).r) fun _ _ h ↦ h.hausdorffSetoid

/-- The Sharpe–Beattie–Marsden relation `hausdorffSetoid X` coincides with the minimal Hausdorff
quotient equivalence relation `t2Setoid X`. -/
theorem hausdorffSetoid_eq_t2Setoid (X : Type u) [TopologicalSpace X] :
    hausdorffSetoid X = t2Setoid X :=
  rfl

end SharpeBeattieMarsdenRelations

end TopologicalSpace

/-- If $x$ specializes to $y$ ($x \rightsquigarrow y$), then $x$ and $y$ are neighborhood
inseparable ($R_1$). -/
theorem Specializes.nhdsInseparable {X : Type u} [TopologicalSpace X] {x y : X} (h : x ⤳ y) :
    TopologicalSpace.nhdsInseparable X x y :=
  TopologicalSpace.nhdsInseparable_iff_forall_isOpen.mpr fun _ _ _ hVo hxU hyV ↦
    ⟨x, hxU, h.mem_open hVo hyV⟩

/-- If $x$ specializes to $y$ ($x \rightsquigarrow y$), then $(x, y)$ belongs to the Hausdorff
setoid `TopologicalSpace.hausdorffSetoid X`. -/
theorem Specializes.hausdorffSetoid {X : Type u} [TopologicalSpace X] {x y : X} (h : x ⤳ y) :
    (TopologicalSpace.hausdorffSetoid X).r x y :=
  TopologicalSpace.hausdorffSetoid_r_iff.mpr fun _ _ _ f ↦ (h.map f.continuous).eq

namespace TopologicalSpace

open Filter Set Topology

section HausdorffReflection

/-- The *Hausdorff reflection* $X_H$ of a topological space $X$, consolidated onto Mathlib's
`T2Quotient X`. -/
abbrev HausdorffReflection (X : Type u) [TopologicalSpace X] : Type u :=
  T2Quotient X

namespace HausdorffReflection

/-- Quotient topology on `TopologicalSpace.HausdorffReflection X`
(`T2Quotient.instTopologicalSpace`). -/
@[expose, instance_reducible]
def instTopologicalSpace (X : Type u) [TopologicalSpace X] :
    TopologicalSpace (HausdorffReflection X) :=
  T2Quotient.instTopologicalSpace

/-- Canonical bundled quotient map $\mu_X : C(X, X_H)$ onto the Hausdorff reflection. -/
@[expose] def mk (X : Type u) [TopologicalSpace X] : C(X, HausdorffReflection X) :=
  ⟨T2Quotient.mk, T2Quotient.continuous_mk X⟩

/-- Explicit equational unfolding of `HausdorffReflection.mk` on points. -/
lemma mk_def (X : Type u) [TopologicalSpace X] (x : X) :
    (mk X x : HausdorffReflection X) = Quotient.mk (hausdorffSetoid X) x := by
  rfl

@[simp, grind =]
theorem mk_eq_mk_iff {X : Type u} [TopologicalSpace X] {x y : X} :
    mk X x = mk X y ↔ (hausdorffSetoid X).r x y :=
  Quotient.eq

/-- The canonical projection `HausdorffReflection.mk X` is surjective. -/
theorem surjective_mk (X : Type u) [TopologicalSpace X] :
    Function.Surjective (mk X) :=
  T2Quotient.surjective_mk X

/-- The canonical projection `HausdorffReflection.mk X` is a topological quotient map. -/
theorem isQuotientMap_mk (X : Type u) [TopologicalSpace X] :
    Topology.IsQuotientMap (mk X) :=
  isQuotientMap_quotient_mk'

/-- Induction principle for `HausdorffReflection X`. -/
@[elab_as_elim, induction_eliminator]
protected theorem ind {X : Type u} [TopologicalSpace X]
    {motive : HausdorffReflection X → Prop} (h : ∀ x : X, motive (mk X x))
    (p : HausdorffReflection X) : motive p :=
  Quotient.ind h p

/-- Binary induction principle for `HausdorffReflection X` and `HausdorffReflection Y`. -/
@[elab_as_elim]
protected theorem ind₂ {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {motive : HausdorffReflection X → HausdorffReflection Y → Prop}
    (h : ∀ (x : X) (y : Y), motive (mk X x) (mk Y y))
    (p : HausdorffReflection X) (q : HausdorffReflection Y) : motive p q :=
  Quotient.ind₂ h p q

/-- `T2Quotient X` is empty when `X` is empty. -/
instance instIsEmpty (X : Type u) [TopologicalSpace X] [IsEmpty X] :
    IsEmpty (HausdorffReflection X) :=
  ⟨fun q ↦ T2Quotient.inductionOn q isEmptyElim⟩

/-- `T2Quotient X` is nonempty when `X` is nonempty (provided by
`PaperLib.TopologicalSpace.instNonemptyHausdorffQuotient`). -/
theorem instNonempty (X : Type u) [TopologicalSpace X] [Nonempty X] :
    Nonempty (HausdorffReflection X) :=
  inferInstance

/-- `T2Quotient X` is inhabited when `X` is inhabited (provided by
`PaperLib.TopologicalSpace.instInhabitedHausdorffQuotient`). -/
@[expose, instance_reducible]
def instInhabited (X : Type u) [TopologicalSpace X] [Inhabited X] :
    Inhabited (HausdorffReflection X) :=
  inferInstance

/-- `T2Quotient X` is a subsingleton when `X` is a subsingleton (provided by
`PaperLib.TopologicalSpace.instSubsingletonHausdorffQuotient`). -/
theorem instSubsingleton (X : Type u) [TopologicalSpace X] [Subsingleton X] :
    Subsingleton (HausdorffReflection X) :=
  inferInstance

/-- `T2Quotient X` is compact when `X` is compact (provided by
`PaperLib.TopologicalSpace.instCompactSpaceHausdorffQuotient`). -/
theorem instCompactSpace (X : Type u) [TopologicalSpace X] [CompactSpace X] :
    CompactSpace (HausdorffReflection X) :=
  inferInstance

/-- `T2Quotient X` is preconnected when `X` is preconnected (provided by
`PaperLib.TopologicalSpace.instPreconnectedSpaceHausdorffQuotient`). -/
theorem instPreconnectedSpace (X : Type u) [TopologicalSpace X] [PreconnectedSpace X] :
    PreconnectedSpace (HausdorffReflection X) :=
  inferInstance

/-- `T2Quotient X` is connected when `X` is connected (provided by
`PaperLib.TopologicalSpace.instConnectedSpaceHausdorffQuotient`). -/
theorem instConnectedSpace (X : Type u) [TopologicalSpace X] [ConnectedSpace X] :
    ConnectedSpace (HausdorffReflection X) :=
  inferInstance

/-- `T2Quotient X` is path-connected when `X` is path-connected. -/
instance instPathConnectedSpace (X : Type u) [TopologicalSpace X] [PathConnectedSpace X] :
    PathConnectedSpace (HausdorffReflection X) :=
  inferInstanceAs (PathConnectedSpace (Quotient (t2Setoid X)))

/-- Universal continuous descent: every continuous map `f : C(X, Z)` into a Hausdorff (`T2Space`)
space `Z : Type v` (in any universe `v`) descends to a continuous map
`desc f : C(HausdorffReflection X, Z)`. -/
@[expose] def desc {X : Type u} {Z : Type v} [TopologicalSpace X] [TopologicalSpace Z] [T2Space Z]
    (f : C(X, Z)) : C(HausdorffReflection X, Z) where
  toFun := T2Quotient.lift f.continuous
  continuous_toFun := T2Quotient.continuous_lift f.continuous

/-- Explicit equational unfolding of `HausdorffReflection.desc`. -/
lemma desc_def {X : Type u} {Z : Type v} [TopologicalSpace X] [TopologicalSpace Z] [T2Space Z]
    (f : C(X, Z)) (p : HausdorffReflection X) :
    desc f p =
      Quotient.lift (s := hausdorffSetoid X) f (fun _ _ h ↦ hausdorffSetoid_apply_eq h f) p := by
  rfl

@[simp, grind =]
theorem desc_mk {X : Type u} {Z : Type v} [TopologicalSpace X] [TopologicalSpace Z] [T2Space Z]
    (f : C(X, Z)) (x : X) :
    desc f (mk X x) = f x :=
  T2Quotient.lift_mk f.continuous x

@[simp, grind =]
theorem desc_comp_mk {X : Type u} {Z : Type v} [TopologicalSpace X] [TopologicalSpace Z]
    [T2Space Z] (f : C(X, Z)) :
    (desc f).comp (mk X) = f :=
  ContinuousMap.ext fun x ↦ desc_mk f x

/-- Two continuous maps out of `HausdorffReflection X` are equal if their precompositions with
`HausdorffReflection.mk X` are equal. -/
theorem hom_ext {X : Type u} {Z : Type v} [TopologicalSpace X] [TopologicalSpace Z]
    {g₁ g₂ : C(HausdorffReflection X, Z)} (h : g₁.comp (mk X) = g₂.comp (mk X)) :
    g₁ = g₂ := by
  ext p
  induction p with
  | _ x => exact DFunLike.congr_fun h x

/-- Two continuous maps out of `HausdorffReflection X` are equal if and only if their
precompositions with `HausdorffReflection.mk X` are equal. -/
theorem hom_ext_iff {X : Type u} {Z : Type v} [TopologicalSpace X] [TopologicalSpace Z]
    {g₁ g₂ : C(HausdorffReflection X, Z)} :
    g₁ = g₂ ↔ g₁.comp (mk X) = g₂.comp (mk X) :=
  ⟨fun h ↦ h ▸ rfl, hom_ext⟩

/-- Uniqueness of continuous factorizations through `HausdorffReflection.mk X`. -/
theorem eq_desc_of_comp_mk_eq {X : Type u} {Z : Type v} [TopologicalSpace X] [TopologicalSpace Z]
    [T2Space Z] {f : C(X, Z)} {g : C(HausdorffReflection X, Z)} (hg : g.comp (mk X) = f) :
    g = desc f :=
  hom_ext (hg.trans (desc_comp_mk f).symm)

/-- Universe-polymorphic universal property of `HausdorffReflection`: every continuous map
`f : C(X, Z)` into a Hausdorff space `Z : Type v` factors uniquely through `mk X`. -/
theorem existsUnique_desc {X : Type u} {Z : Type v} [TopologicalSpace X] [TopologicalSpace Z]
    [T2Space Z] (f : C(X, Z)) :
    ∃! g : C(HausdorffReflection X, Z), g.comp (mk X) = f :=
  ⟨desc f, desc_comp_mk f, fun _ hg ↦ eq_desc_of_comp_mk_eq hg⟩

/-- Precomposition with `mk X` establishes a bijection `C(HausdorffReflection X, Z) ≃ C(X, Z)` for
every Hausdorff space `Z`. -/
def descEquiv (X : Type u) (Z : Type v) [TopologicalSpace X] [TopologicalSpace Z] [T2Space Z] :
    C(HausdorffReflection X, Z) ≃ C(X, Z) where
  toFun g := g.comp (mk X)
  invFun := desc
  left_inv _ := (eq_desc_of_comp_mk_eq rfl).symm
  right_inv := desc_comp_mk

@[simp, grind =]
theorem descEquiv_apply {X : Type u} {Z : Type v} [TopologicalSpace X] [TopologicalSpace Z]
    [T2Space Z] (g : C(HausdorffReflection X, Z)) :
    descEquiv X Z g = g.comp (mk X) := by
  rfl

@[simp, grind =]
theorem descEquiv_symm_apply {X : Type u} {Z : Type v} [TopologicalSpace X] [TopologicalSpace Z]
    [T2Space Z] (f : C(X, Z)) :
    (descEquiv X Z).symm f = desc f := by
  rfl

/-- `T2Quotient X` is a Hausdorff (`T2Space`) topological space (`T2Quotient.instT2Space`). -/
theorem instT2Space (X : Type u) [TopologicalSpace X] : T2Space (HausdorffReflection X) :=
  T2Quotient.instT2Space

@[simp, grind =]
theorem desc_mk_self (X : Type u) [TopologicalSpace X] :
    desc (mk X) = ContinuousMap.id (HausdorffReflection X) :=
  hom_ext rfl

/-- `HausdorffReflection.mk X` is a topological Hausdorff reflection of `X`. -/
theorem isTopologicalReflection (X : Type u) [TopologicalSpace X] :
    IsTopologicalReflection (fun Z : TopCat.{u} ↦ T2Space Z) (mk X) :=
  ⟨inferInstance, fun {_} _ hZ f ↦ @existsUnique_desc X _ _ _ hZ f⟩

/-- `HausdorffReflection.mk X` is a surjective topological Hausdorff reflection of `X`. -/
theorem isSurjectiveTopologicalReflection (X : Type u) [TopologicalSpace X] :
    IsSurjectiveTopologicalReflection (fun Z : TopCat.{u} ↦ T2Space Z) (mk X) :=
  ⟨isTopologicalReflection X, surjective_mk X⟩

/-- Quotient recognition theorem for `HausdorffReflection`: if `Y : Type v` is Hausdorff and
`q : C(X, Y)` is a topological quotient map whose kernel is contained in `hausdorffSetoid X`, then
`desc q` upgrades to a homeomorphism `HausdorffReflection X ≃ₜ Y`. -/
noncomputable def homeomorphOfQuotientMap {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {q : C(X, Y)}
    (hq : Topology.IsQuotientMap q)
    (hker : ∀ x₁ x₂ : X, q x₁ = q x₂ → (hausdorffSetoid X).r x₁ x₂) :
    HausdorffReflection X ≃ₜ Y := by
  have hbij : Function.Bijective (desc q) := by
    refine ⟨?_, fun y ↦ ?_⟩
    · intro p₁ p₂ hp
      induction p₁, p₂ using HausdorffReflection.ind₂ with
      | _ x₁ x₂ => exact mk_eq_mk_iff.mpr (hker x₁ x₂ hp)
    · obtain ⟨x, rfl⟩ := hq.surjective y
      exact ⟨mk X x, rfl⟩
  have hquot : Topology.IsQuotientMap (desc q) := by
    refine Topology.IsQuotientMap.of_comp (mk X).continuous (desc q).continuous ?_
    change Topology.IsQuotientMap (⇑((desc q).comp (mk X)))
    rw [desc_comp_mk]
    exact hq
  exact (Equiv.ofBijective (desc q) hbij).toHomeomorphOfContinuousOpen (desc q).continuous
    (hquot.isCoinducing.isOpenMap_of_injective hbij.1)

@[simp, grind =]
theorem homeomorphOfQuotientMap_apply_mk {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {q : C(X, Y)}
    (hq : Topology.IsQuotientMap q)
    (hker : ∀ x₁ x₂ : X, q x₁ = q x₂ → (hausdorffSetoid X).r x₁ x₂) (x : X) :
    homeomorphOfQuotientMap hq hker (mk X x) = q x := by
  rfl

@[simp, grind =]
theorem homeomorphOfQuotientMap_symm_apply_apply_mk {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {q : C(X, Y)}
    (hq : Topology.IsQuotientMap q)
    (hker : ∀ x₁ x₂ : X, q x₁ = q x₂ → (hausdorffSetoid X).r x₁ x₂) (x : X) :
    (homeomorphOfQuotientMap hq hker).symm (q x) = mk X x :=
  (homeomorphOfQuotientMap hq hker).injective (by simp)

/-- Universal-property recognition homeomorphism: if `Y : Type u` is Hausdorff and `q : C(X, Y)`
satisfies the universal Hausdorff factorization property in `Type u`, then there is a canonical
homeomorphism `HausdorffReflection X ≃ₜ Y` commuting with `mk X` and `q`. -/
noncomputable def homeomorphOfUniversal {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {q : C(X, Y)}
    (huniv : ∀ {Z : Type u} [TopologicalSpace Z] [T2Space Z] (f : C(X, Z)),
      ∃! g : C(Y, Z), g.comp q = f) :
    HausdorffReflection X ≃ₜ Y :=
  (isTopologicalReflection X).homeomorph ⟨‹T2Space Y›, fun {_} _ hZ f ↦ @huniv _ _ hZ f⟩

@[simp, grind =]
theorem homeomorphOfUniversal_comp_mk {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {q : C(X, Y)}
    (huniv : ∀ {Z : Type u} [TopologicalSpace Z] [T2Space Z] (f : C(X, Z)),
      ∃! g : C(Y, Z), g.comp q = f) :
    (homeomorphOfUniversal huniv).toContinuousMap.comp (mk X) = q :=
  (isTopologicalReflection X).homeomorph_comp _

@[simp, grind =]
theorem homeomorphOfUniversal_apply_mk {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {q : C(X, Y)}
    (huniv : ∀ {Z : Type u} [TopologicalSpace Z] [T2Space Z] (f : C(X, Z)),
      ∃! g : C(Y, Z), g.comp q = f) (x : X) :
    homeomorphOfUniversal huniv (mk X x) = q x :=
  (isTopologicalReflection X).homeomorph_apply _ x

@[simp, grind =]
theorem homeomorphOfUniversal_symm_apply_apply_mk {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {q : C(X, Y)}
    (huniv : ∀ {Z : Type u} [TopologicalSpace Z] [T2Space Z] (f : C(X, Z)),
      ∃! g : C(Y, Z), g.comp q = f) (x : X) :
    (homeomorphOfUniversal huniv).symm (q x) = mk X x :=
  (homeomorphOfUniversal huniv).injective (by simp)

/-- Canonical homeomorphism identifying `HausdorffReflection X` with `T2Quotient X`. -/
@[expose] def homeomorphT2Quotient (X : Type u) [TopologicalSpace X] :
    HausdorffReflection X ≃ₜ T2Quotient X :=
  Homeomorph.refl (T2Quotient X)

@[simp, grind =]
theorem homeomorphT2Quotient_mk (X : Type u) [TopologicalSpace X] (x : X) :
    homeomorphT2Quotient X (mk X x) = T2Quotient.mk x := by
  rfl

/-- Functorial action of `HausdorffReflection` on continuous maps: `f : C(X, Y)` induces
`map f : C(HausdorffReflection X, HausdorffReflection Y)`. -/
@[expose] def map {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : C(HausdorffReflection X, HausdorffReflection Y) :=
  desc ((mk Y).comp f)

/-- Explicit equational unfolding of `HausdorffReflection.map`. -/
lemma map_def {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    map f = desc ((mk Y).comp f) := by
  rfl

@[simp, grind =]
theorem map_mk {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) :
    map f (mk X x) = mk Y (f x) := by
  rfl

@[simp, grind =]
theorem map_comp_mk {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) :
    (map f).comp (mk X) = (mk Y).comp f := by
  rfl

@[simp, grind =]
theorem map_id (X : Type u) [TopologicalSpace X] :
    map (ContinuousMap.id X) = ContinuousMap.id (HausdorffReflection X) :=
  hom_ext rfl

/-- Functoriality of `HausdorffReflection.map` under composition of continuous maps. -/
theorem map_comp {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (g : C(Y, Z)) (f : C(X, Y)) :
    map (g.comp f) = (map g).comp (map f) :=
  hom_ext (by ext x; simp)

/-- When `X` is already Hausdorff (`T2Space X`), `HausdorffReflection X` is canonically
homeomorphic to `X` via universal descent of the identity map. -/
def homeomorphSelf (X : Type u) [TopologicalSpace X] [T2Space X] :
    HausdorffReflection X ≃ₜ X where
  toFun := desc (ContinuousMap.id X)
  invFun := mk X
  left_inv p := by
    induction p with
    | _ _ => rfl
  right_inv _ := rfl
  continuous_toFun := (desc (ContinuousMap.id X)).continuous
  continuous_invFun := (mk X).continuous

@[simp, grind =]
theorem homeomorphSelf_mk (X : Type u) [TopologicalSpace X] [T2Space X] (x : X) :
    homeomorphSelf X (mk X x) = x := by
  rfl

@[simp, grind =]
theorem homeomorphSelf_symm_apply (X : Type u) [TopologicalSpace X] [T2Space X] (x : X) :
    (homeomorphSelf X).symm x = mk X x := by
  rfl

/-- `T2Quotient X` is finite whenever `X` is finite. -/
instance instFinite (X : Type u) [TopologicalSpace X] [Finite X] :
    Finite (HausdorffReflection X) :=
  Finite.of_surjective T2Quotient.mk (T2Quotient.surjective_mk X)

/-- For every finite topological space `X`, `HausdorffReflection X` carries the discrete topology
(since every finite Hausdorff, hence $T_1$, space is discrete). -/
instance instDiscreteTopologyOfFinite (X : Type u) [TopologicalSpace X] [Finite X] :
    DiscreteTopology (HausdorffReflection X) :=
  Finite.instDiscreteTopology

end HausdorffReflection

/-- The Hausdorff setoid `hausdorffSetoid X` is trivial (`⊥`) if and only if `X` is Hausdorff
(`T2Space X`). -/
theorem hausdorffSetoid_eq_bot_iff (X : Type u) [TopologicalSpace X] :
    hausdorffSetoid X = ⊥ ↔ T2Space X := by
  refine ⟨fun hbot ↦ ?_, fun _ ↦ ?_⟩
  · have hbij : Function.Bijective (HausdorffReflection.mk X) :=
      ⟨fun x₁ x₂ h ↦ by
        have hr : (hausdorffSetoid X).r x₁ x₂ := HausdorffReflection.mk_eq_mk_iff.mp h
        change (hausdorffSetoid X).r x₁ x₂ at hr
        rwa [hbot] at hr,
        HausdorffReflection.surjective_mk X⟩
    have hopen : IsOpenMap (HausdorffReflection.mk X) :=
      (HausdorffReflection.isQuotientMap_mk X).isCoinducing.isOpenMap_of_injective hbij.1
    let e : X ≃ₜ HausdorffReflection X :=
      (Equiv.ofBijective (HausdorffReflection.mk X) hbij).toHomeomorphOfContinuousOpen
        (HausdorffReflection.mk X).continuous hopen
    exact e.isEmbedding.t2Space
  · ext x y
    simp only [hausdorffSetoid_r_iff, Setoid.bot_def]
    exact ⟨fun h ↦ h X (ContinuousMap.id X), fun h _ _ _ f ↦ h ▸ rfl⟩

end HausdorffReflection

end TopologicalSpace

/-- Any homeomorphism `X ≃ₜ Y` induces a homeomorphism
`HausdorffReflection X ≃ₜ HausdorffReflection Y`. -/
def Homeomorph.hausdorffReflectionCongr {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    TopologicalSpace.HausdorffReflection X ≃ₜ TopologicalSpace.HausdorffReflection Y where
  toFun := TopologicalSpace.HausdorffReflection.map e.toContinuousMap
  invFun := TopologicalSpace.HausdorffReflection.map e.symm.toContinuousMap
  left_inv p := by
    induction p with
    | _ x => simp
  right_inv q := by
    induction q with
    | _ y => simp
  continuous_toFun := (TopologicalSpace.HausdorffReflection.map e.toContinuousMap).continuous
  continuous_invFun := (TopologicalSpace.HausdorffReflection.map e.symm.toContinuousMap).continuous

@[simp, grind =]
theorem Homeomorph.hausdorffReflectionCongr_mk {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) :
    e.hausdorffReflectionCongr (TopologicalSpace.HausdorffReflection.mk X x) =
      TopologicalSpace.HausdorffReflection.mk Y (e x) := by
  rfl

@[simp, grind =]
theorem Homeomorph.hausdorffReflectionCongr_symm {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    e.hausdorffReflectionCongr.symm = e.symm.hausdorffReflectionCongr := by
  rfl

@[simp, grind =]
theorem Homeomorph.hausdorffReflectionCongr_refl (X : Type u) [TopologicalSpace X] :
    (Homeomorph.refl X).hausdorffReflectionCongr =
      Homeomorph.refl (TopologicalSpace.HausdorffReflection X) := by
  ext p
  induction p with
  | _ _ => rfl

namespace TopologicalSpace.LineWithTwoOrigins

open Set Topology

/-- The two origins `origin false` and `origin true` of `LineWithTwoOrigins` are neighborhood
inseparable ($R_1$). -/
theorem nhdsInseparable_origin_false_origin_true :
    nhdsInseparable LineWithTwoOrigins (origin false) (origin true) := by
  rw [nhdsInseparable_iff_forall_isOpen]
  intro V₀ V₁ hV₀ hV₁ ho₀ ho₁
  have hW : IsOpen (chart false ⁻¹' V₀ ∩ chart true ⁻¹' V₁) :=
    (hV₀.preimage (continuous_chart false)).inter (hV₁.preimage (continuous_chart true))
  have ho₀' : (0 : ℝ) ∈ chart false ⁻¹' V₀ := by
    change chart false 0 ∈ V₀
    rwa [chart_zero]
  have ho₁' : (0 : ℝ) ∈ chart true ⁻¹' V₁ := by
    change chart true 0 ∈ V₁
    rwa [chart_zero]
  have h0 : (0 : ℝ) ∈ chart false ⁻¹' V₀ ∩ chart true ⁻¹' V₁ := ⟨ho₀', ho₁'⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW 0 h0
  have ht_pos : 0 < ε / 2 := half_pos hε
  have ht_mem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact half_lt_self hε
  obtain ⟨ht₀, ht₁⟩ := hball ht_mem
  have heq : chart false (ε / 2) = chart true (ε / 2) :=
    chart_eq_of_ne_zero ht_pos.ne' false true
  exact ⟨chart false (ε / 2), ht₀, heq.symm ▸ ht₁⟩

/-- The two origins of `LineWithTwoOrigins` map to the same point in
`HausdorffReflection LineWithTwoOrigins`. -/
@[simp, grind =]
theorem hausdorffReflection_mk_origin_eq :
    HausdorffReflection.mk LineWithTwoOrigins (origin false) =
      HausdorffReflection.mk LineWithTwoOrigins (origin true) :=
  HausdorffReflection.mk_eq_mk_iff.mpr nhdsInseparable_origin_false_origin_true.hausdorffSetoid

/-- The coordinate projection `LineWithTwoOrigins.proj : LineWithTwoOrigins → ℝ` is a topological
quotient map. -/
theorem isQuotientMap_proj : Topology.IsQuotientMap proj :=
  Topology.IsQuotientMap.of_inverse (continuous_chart false) continuous_proj (proj_chart false)

/-- Canonical homeomorphism `T2Quotient LineWithTwoOrigins ≃ₜ ℝ` collapsing the two origins of the
line with two origins to `0 : ℝ`, delegated to
`PaperLib.TopologicalSpace.lineWithTwoOriginsHausdorffQuotientHomeomorph`. -/
@[expose] def hausdorffReflectionHomeomorphReal :
    HausdorffReflection LineWithTwoOrigins ≃ₜ ℝ :=
  PaperLib.TopologicalSpace.lineWithTwoOriginsHausdorffQuotientHomeomorph

@[simp, grind =]
theorem hausdorffReflectionHomeomorphReal_mk (q : LineWithTwoOrigins) :
    hausdorffReflectionHomeomorphReal (HausdorffReflection.mk LineWithTwoOrigins q) = proj q :=
  PaperLib.TopologicalSpace.lineWithTwoOriginsHausdorffQuotientHomeomorph_mk q

@[grind =]
theorem hausdorffReflectionHomeomorphReal_mk_chart (b : Bool) (x : ℝ) :
    hausdorffReflectionHomeomorphReal
      (HausdorffReflection.mk LineWithTwoOrigins (chart b x)) = x := by
  rw [hausdorffReflectionHomeomorphReal_mk, proj_chart]

@[grind =]
theorem hausdorffReflectionHomeomorphReal_mk_origin (b : Bool) :
    hausdorffReflectionHomeomorphReal
      (HausdorffReflection.mk LineWithTwoOrigins (origin b)) = 0 := by
  rw [hausdorffReflectionHomeomorphReal_mk, proj_origin]

end TopologicalSpace.LineWithTwoOrigins

namespace TopCat

open CategoryTheory TopologicalSpace

/-- The category of Hausdorff (`T2Space`) topological spaces in universe `u`, defined as the full
subcategory of `TopCat.{u}` cut out by `T2Space`. -/
abbrev HausCat : Type (u + 1) :=
  ObjectProperty.FullSubcategory (fun X : TopCat.{u} ↦ T2Space X)

namespace HausCat

/-- Underlying carrier type of an object of `TopCat.HausCat`. -/
@[expose, reducible]
def carrier (X : HausCat.{u}) : Type u :=
  X.obj.carrier

attribute [coe] carrier

/-- Coercion from an object of `TopCat.HausCat` to its underlying carrier type. -/
instance instCoeSort : CoeSort HausCat.{u} (Type u) :=
  ⟨carrier⟩

/-- Topological space structure on an object of `TopCat.HausCat`. -/
instance instTopologicalSpace (X : HausCat.{u}) : TopologicalSpace X :=
  X.obj.str

/-- Hausdorff separation on an object of `TopCat.HausCat`. -/
instance instT2Space (X : HausCat.{u}) : T2Space X :=
  X.property

/-- Bundle a Hausdorff topological space as an object of `TopCat.HausCat`. -/
@[expose]
def of (X : Type u) [TopologicalSpace X] [T2Space X] : HausCat.{u} :=
  ⟨TopCat.of X, ‹T2Space X›⟩

/-- `TopCat.HausCat` is inhabited by the empty Hausdorff space. -/
instance instInhabited : Inhabited HausCat.{u} :=
  ⟨of PEmpty⟩

end HausCat

/-- The full subcategory inclusion functor `HausCat.{u} ⥤ TopCat.{u}` forgetting the Hausdorff
axiom. -/
@[expose]
def hausdorffInclusion : HausCat.{u} ⥤ TopCat.{u} :=
  ObjectProperty.ι (fun X : TopCat.{u} ↦ T2Space X)

@[simp, grind =]
lemma hausdorffInclusion_obj (Y : HausCat.{u}) :
    hausdorffInclusion.obj Y = Y.obj :=
  rfl

@[simp, grind =]
lemma hausdorffInclusion_map {Y₁ Y₂ : HausCat.{u}} (f : Y₁ ⟶ Y₂) :
    hausdorffInclusion.map f = f.hom :=
  rfl

/-- Witness that `TopCat.hausdorffInclusion` is fully faithful. -/
@[expose]
def fullyFaithfulHausdorffInclusion : hausdorffInclusion.{u}.FullyFaithful :=
  ObjectProperty.fullyFaithfulι (fun X : TopCat.{u} ↦ T2Space X)

/-- `TopCat.hausdorffInclusion` is a full functor. -/
instance instFullHausdorffInclusion : hausdorffInclusion.{u}.Full :=
  fullyFaithfulHausdorffInclusion.full

/-- `TopCat.hausdorffInclusion` is a faithful functor. -/
instance instFaithfulHausdorffInclusion : hausdorffInclusion.{u}.Faithful :=
  fullyFaithfulHausdorffInclusion.faithful

/-- The Hausdorff reflector functor `TopCat.{u} ⥤ HausCat.{u}` sending a topological space `X` to
`T2Quotient X` and a morphism `f` to `T2Quotient.lift ((T2Quotient.continuous_mk _).comp
f.hom.continuous)`. -/
@[expose]
def hausdorffReflector : TopCat.{u} ⥤ HausCat.{u} where
  obj X := ⟨TopCat.of (T2Quotient X), inferInstanceAs (T2Space (T2Quotient X))⟩
  map f := ObjectProperty.homMk (TopCat.ofHom
    ⟨T2Quotient.lift ((T2Quotient.continuous_mk _).comp f.hom.continuous),
      T2Quotient.continuous_lift _⟩)
  map_id X := by
    apply ObjectProperty.hom_ext
    ext p
    refine T2Quotient.inductionOn p fun x ↦ ?_
    exact T2Quotient.lift_mk ((T2Quotient.continuous_mk X).comp continuous_id) x
  map_comp {X Y Z} f g := by
    apply ObjectProperty.hom_ext
    ext p
    refine T2Quotient.inductionOn p fun x ↦ ?_
    change T2Quotient.lift ((T2Quotient.continuous_mk Z).comp (f ≫ g).hom.continuous)
        (T2Quotient.mk x) =
      T2Quotient.lift ((T2Quotient.continuous_mk Z).comp g.hom.continuous)
        (T2Quotient.lift ((T2Quotient.continuous_mk Y).comp f.hom.continuous) (T2Quotient.mk x))
    rw [T2Quotient.lift_mk ((T2Quotient.continuous_mk Z).comp (f ≫ g).hom.continuous) x,
      T2Quotient.lift_mk ((T2Quotient.continuous_mk Y).comp f.hom.continuous) x]
    dsimp only [Function.comp_apply]
    rw [T2Quotient.lift_mk ((T2Quotient.continuous_mk Z).comp g.hom.continuous)]
    rfl

@[simp, grind =]
lemma hausdorffReflector_obj (X : TopCat.{u}) :
    hausdorffReflector.obj X =
      ⟨TopCat.of (HausdorffReflection X), inferInstanceAs (T2Space (HausdorffReflection X))⟩ :=
  rfl

@[simp, grind =]
lemma hausdorffReflector_map_hom {X Y : TopCat.{u}} (f : X ⟶ Y) :
    (hausdorffReflector.map f).hom = TopCat.ofHom (HausdorffReflection.map f.hom) :=
  rfl

/-- The reflection adjunction `hausdorffReflector.{u} ⊣ hausdorffInclusion.{u}` exhibiting
`T2Quotient` as left adjoint to the inclusion of Hausdorff spaces into `TopCat`. -/
@[expose] def hausdorffAdjunction : hausdorffReflector.{u} ⊣ hausdorffInclusion.{u} where
  unit := {
    app X := TopCat.ofHom ⟨T2Quotient.mk, T2Quotient.continuous_mk X⟩
    naturality _ _ f := by
      ext x
      exact (T2Quotient.lift_mk ((T2Quotient.continuous_mk _).comp f.hom.continuous) x).symm
  }
  counit := {
    app Y := ObjectProperty.homMk
      (TopCat.ofHom ⟨@T2Quotient.lift Y.obj Y.obj _ _ Y.property id continuous_id,
        @T2Quotient.continuous_lift Y.obj Y.obj _ _ Y.property id continuous_id⟩)
    naturality Y₁ Y₂ g := by
      apply ObjectProperty.hom_ext
      ext p
      refine T2Quotient.inductionOn (X := Y₁.obj) p fun x ↦ ?_
      change @T2Quotient.lift Y₂.obj Y₂.obj _ _ Y₂.property id continuous_id
          (T2Quotient.lift ((T2Quotient.continuous_mk Y₂.obj).comp g.hom.hom.continuous)
            (T2Quotient.mk x)) =
        g.hom.hom (@T2Quotient.lift Y₁.obj Y₁.obj _ _ Y₁.property id continuous_id
          (T2Quotient.mk x))
      rw [T2Quotient.lift_mk ((T2Quotient.continuous_mk Y₂.obj).comp g.hom.hom.continuous) x]
      dsimp only [Function.comp_apply]
      rw [@T2Quotient.lift_mk Y₂.obj Y₂.obj _ _ Y₂.property id continuous_id,
        @T2Quotient.lift_mk Y₁.obj Y₁.obj _ _ Y₁.property id continuous_id]
      rfl
  }
  left_triangle_components X := by
    apply ObjectProperty.hom_ext
    ext p
    refine T2Quotient.inductionOn (X := X) p fun x ↦ ?_
    change T2Quotient.lift (X := T2Quotient X) continuous_id
        (T2Quotient.lift ((T2Quotient.continuous_mk (T2Quotient X)).comp
          (T2Quotient.continuous_mk X)) (T2Quotient.mk x)) = T2Quotient.mk x
    rw [T2Quotient.lift_mk ((T2Quotient.continuous_mk (T2Quotient X)).comp
      (T2Quotient.continuous_mk X)) x]
    dsimp only [Function.comp_apply]
    exact T2Quotient.lift_mk (X := T2Quotient X) continuous_id (T2Quotient.mk x)
  right_triangle_components Y := by
    ext y
    exact @T2Quotient.lift_mk Y.obj Y.obj _ _ Y.property id continuous_id y

@[simp, grind =]
theorem hausdorffAdjunction_unit_app_hom (X : TopCat.{u}) :
    (hausdorffAdjunction.unit.app X).hom = HausdorffReflection.mk X := by
  rfl

/-- The full subcategory `HausCat.{u}` of Hausdorff spaces is a reflective subcategory of
`TopCat.{u}`. -/
instance instReflectiveHausdorffInclusion : Reflective hausdorffInclusion.{u} where
  L := hausdorffReflector.{u}
  adj := hausdorffAdjunction.{u}

end TopCat
