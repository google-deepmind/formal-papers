module

public import Mathlib.Topology.Algebra.ProperAction.Basic
public import Mathlib.Topology.Sets.Opens
public import PaperLib.Topology.Constructions.Quotient.GoodQuotient

import TauCeti.Topology.Algebra.ProperAction.Basic
import TauCeti.Topology.Algebra.ProperAction.Orbit

/-!
# Closed-Orbit Upgrade, Orbit-Closure Separation, and Target Restriction of Good Quotients

This module establishes the three structural properties of good quotients
(`PaperLib.MulAction.IsGoodQuotient`) governing closed orbits, orbit closures, and restriction to
target subsets:

1. **Closed-orbit separation and geometric upgrade**: along a good quotient $\pi : X \to Y$, any two
   closed $G$-orbits with the same image in $Y$ coincide. When every $G$-orbit in $X$ is closed (in
   particular, for proper actions of topological groups via `ProperSMul.isClosed_orbit`, and for
   continuous actions of compact topological groups on Hausdorff spaces via
   `TauCeti.properSMul_of_compactSpace`), $\pi$ upgrades to a geometric and set-theoretic
   categorical quotient, $Y$ is $T_1$ (and $T_2$ in the proper and compact settings), and the
   induced orbit map $X/G \to Y$ is a homeomorphism. More generally, $\pi$ is both a good quotient
   and a geometric quotient if and only if $\pi$ is both a topological quotient map and a geometric
   quotient.
2. **Orbit-closure separation**: when $G$ acts by homeomorphisms (`ContinuousConstSMul G X`), a good
   quotient separates points with disjoint orbit closures; when $Y$ is also $T_1$, two points of $X$
   have the same image in $Y$ if and only if their orbit closures intersect.
3. **Target restriction**: for any $G$-invariant map $\pi : X \to Y$ and subset $V \subseteq Y$,
   restricting $\pi$ to the invariant preimage $\pi^{-1}(V)$ defines a $G$-invariant map
   `PaperLib.MulAction.IsInvariantMap.restrictPreimage`. When $\pi$ is a good quotient, this
   restriction is a good quotient unconditionally for closed $V \subseteq Y$, and for arbitrary
   subsets $V \subseteq Y$ (in particular, bundled open subsets `TopologicalSpace.Opens Y`) whenever
   $G$ acts by homeomorphisms and $Y$ is $T_1$.

All results are proved unconditionally under standard Lean axioms.

## Main declarations

- `PaperLib.MulAction.IsGoodQuotient.orbit_eq_of_isClosed`,
  `PaperLib.MulAction.IsGoodQuotient.isGeometricQuotient_of_isClosed_orbit`,
  `PaperLib.MulAction.IsGoodQuotient.isSetCategoricalQuotient_of_isClosed_orbit`,
  `PaperLib.MulAction.IsGoodQuotient.t1Space_of_isClosed_orbit`,
  `PaperLib.MulAction.IsGoodQuotient.orbitHomeomorphOfIsClosedOrbit`: closed-orbit separation,
  geometric and categorical upgrade, $T_1$ target separation, and canonical orbit homeomorphism
  $X/G \simeq_t Y$.
- `PaperLib.MulAction.IsGoodQuotient.isGeometricQuotient_of_properSMul`,
  `PaperLib.MulAction.IsGoodQuotient.t1Space_of_properSMul`,
  `PaperLib.MulAction.IsGoodQuotient.t2Space_of_properSMul`,
  `PaperLib.MulAction.IsGoodQuotient.orbitHomeomorphOfProperSMul`,
  `PaperLib.MulAction.IsGoodQuotient.isGeometricQuotient_of_compactSpace`,
  `PaperLib.MulAction.IsGoodQuotient.t1Space_of_compactSpace`,
  `PaperLib.MulAction.IsGoodQuotient.t2Space_of_compactSpace`,
  `PaperLib.MulAction.IsGoodQuotient.orbitHomeomorphOfCompactSpace`: specializations to proper group
  actions and compact group actions on Hausdorff spaces.
- `PaperLib.MulAction.IsGeometricQuotient.isGoodQuotient_of_isQuotientMap`,
  `PaperLib.MulAction.IsGeometricQuotient.isGoodQuotient_iff_isQuotientMap`, and
  `isGoodQuotient_and_isGeometricQuotient_iff_isQuotientMap_and_isGeometricQuotient` (in
  `PaperLib.MulAction`): equivalence between good geometric quotients and quotient-map geometric
  quotients.
- `PaperLib.MulAction.IsGoodQuotient.ne_of_disjoint_closure_orbit`,
  `PaperLib.MulAction.IsGoodQuotient.nonempty_inter_closure_orbit_of_eq`,
  `PaperLib.MulAction.IsGoodQuotient.eq_of_nonempty_inter_closure_orbit`,
  `PaperLib.MulAction.IsGoodQuotient.eq_iff_nonempty_inter_closure_orbit`,
  `PaperLib.MulAction.IsGoodQuotient.eq_iff_not_disjoint_closure_orbit`: orbit-closure separation
  and exact fiber characterization over $T_1$ targets.
- `PaperLib.MulAction.isInvariantSet_subMulAction_iff_image_val`,
  `PaperLib.MulAction.IsInvariantMap.restrictPreimage`,
  `PaperLib.MulAction.IsGoodQuotient.restrictPreimage_of_isClosed`,
  `PaperLib.MulAction.IsGoodQuotient.restrictPreimage_of_t1Space`,
  `PaperLib.MulAction.IsGoodQuotient.restrictPreimage_opens`: invariance on `SubMulAction`s and
  restriction of good quotients to closed, arbitrary, and open subsets of the target.

## References

- D. Mumford, J. Fogarty, and F. Kirwan, *Geometric Invariant Theory*, 3rd ed., Springer, 1994
  (ISBN 978-3-642-57916-5).
- G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972
  (ISBN 978-0-12-128850-1).
- N. Bourbaki, *Elements of Mathematics. General Topology. Part 1*, Hermann / Addison-Wesley, 1966.
-/

public section

namespace PaperLib.MulAction

open _root_.MulAction PaperLib.Set PaperLib.Topology

section OrbitImage

/-- Under a $G$-invariant map $\pi : X \to Y$ for a monoid action of $G$ on $X$, the direct image of
every orbit $G \cdot x$ is the singleton $\{\pi(x)\}$. -/
lemma IsInvariantMap.image_orbit_eq_singleton {G X Y : Type*} [Monoid G] [MulAction G X]
    {π : X → Y} (hinv : IsInvariantMap G π) (x : X) :
    π '' orbit G x = {π x} := by
  refine Set.Subset.antisymm (fun y hy ↦ ?_)
    (Set.singleton_subset_iff.mpr ⟨x, mem_orbit_self x, rfl⟩)
  obtain ⟨z, hz, rfl⟩ := hy
  obtain ⟨g, rfl⟩ := mem_orbit_iff.mp hz
  exact Set.mem_singleton_iff.mpr (hinv.map_smul g x)

end OrbitImage

section ClosedOrbitUpgrade

variable {G X Y : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [TopologicalSpace Y]
  {π : X → Y}

/-- Along a good quotient $\pi : X \to Y$, any two closed $G$-orbits $G \cdot x_1$ and
$G \cdot x_2$ with $\pi(x_1) = \pi(x_2)$ are equal. -/
theorem IsGoodQuotient.orbit_eq_of_isClosed (hπ : IsGoodQuotient G π) {x₁ x₂ : X}
    (horb₁ : IsClosed (orbit G x₁)) (horb₂ : IsClosed (orbit G x₂)) (heq : π x₁ = π x₂) :
    orbit G x₁ = orbit G x₂ := by
  have hnot_disj : ¬ Disjoint (orbit G x₁) (orbit G x₂) := by
    intro hdisj
    have hdisj_img :=
      hπ.disjoint_image horb₁ horb₂ (isInvariantSet_orbit x₁) (isInvariantSet_orbit x₂) hdisj
    exact Set.disjoint_left.mp hdisj_img
      ⟨x₁, mem_orbit_self x₁, rfl⟩ ⟨x₂, mem_orbit_self x₂, heq.symm⟩
  obtain ⟨z, hz₁, hz₂⟩ := Set.not_disjoint_iff.mp hnot_disj
  exact (orbit_eq_iff.mpr hz₁).symm.trans (orbit_eq_iff.mpr hz₂)

/-- Along a good quotient $\pi : X \to Y$, distinct closed $G$-orbits have distinct images in
$Y$. -/
lemma IsGoodQuotient.ne_of_orbit_ne_of_isClosed (hπ : IsGoodQuotient G π) {x₁ x₂ : X}
    (horb₁ : IsClosed (orbit G x₁)) (horb₂ : IsClosed (orbit G x₂))
    (hne : orbit G x₁ ≠ orbit G x₂) :
    π x₁ ≠ π x₂ :=
  mt (hπ.orbit_eq_of_isClosed horb₁ horb₂) hne

/-- Along a good quotient $\pi : X \to Y$, if $G \cdot x_1$ and $G \cdot x_2$ are closed in $X$ and
$\pi(x_1) = \pi(x_2)$, then $x_1 \in G \cdot x_2$. -/
theorem IsGoodQuotient.mem_orbit_of_isClosed (hπ : IsGoodQuotient G π) {x₁ x₂ : X}
    (horb₁ : IsClosed (orbit G x₁)) (horb₂ : IsClosed (orbit G x₂)) (heq : π x₁ = π x₂) :
    x₁ ∈ orbit G x₂ :=
  hπ.orbit_eq_of_isClosed horb₁ horb₂ heq ▸ mem_orbit_self x₁

/-- Along a good quotient $\pi : X \to Y$, two points $x_1, x_2 \in X$ with closed $G$-orbits have
the same image under $\pi$ if and only if $x_1 \in G \cdot x_2$. -/
lemma IsGoodQuotient.eq_iff_mem_orbit_of_isClosed (hπ : IsGoodQuotient G π) {x₁ x₂ : X}
    (horb₁ : IsClosed (orbit G x₁)) (horb₂ : IsClosed (orbit G x₂)) :
    π x₁ = π x₂ ↔ x₁ ∈ orbit G x₂ :=
  ⟨hπ.mem_orbit_of_isClosed horb₁ horb₂, fun hmem ↦ by
    obtain ⟨g, rfl⟩ := mem_orbit_iff.mp hmem
    exact hπ.isInvariantMap.map_smul g x₂⟩

/-- Every good quotient $\pi : X \to Y$ on a space $X$ in which all $G$-orbits are closed is a
geometric quotient. -/
theorem IsGoodQuotient.isGeometricQuotient_of_isClosed_orbit (hπ : IsGoodQuotient G π)
    (horb : ∀ x : X, IsClosed (orbit G x)) :
    IsGeometricQuotient G π :=
  isGeometricQuotient_iff.mpr
    ⟨hπ.surjective, fun x₁ x₂ ↦ hπ.eq_iff_mem_orbit_of_isClosed (horb x₁) (horb x₂)⟩

/-- If $\pi : X \to Y$ is a good quotient and every $G$-orbit in $X$ is closed, then the target
space $Y$ is a $T_1$ space. -/
theorem IsGoodQuotient.t1Space_of_isClosed_orbit (hπ : IsGoodQuotient G π)
    (horb : ∀ x : X, IsClosed (orbit G x)) :
    T1Space Y := by
  refine ⟨fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hπ.surjective y
  rw [← hπ.isInvariantMap.image_orbit_eq_singleton x]
  exact hπ.isClosed_image (horb x) (isInvariantSet_orbit x)

/-- Canonical homeomorphism $X/G \simeq_t Y$ induced by a good quotient $\pi : X \to Y$ when every
$G$-orbit in $X$ is closed. -/
noncomputable def IsGoodQuotient.orbitHomeomorphOfIsClosedOrbit (hπ : IsGoodQuotient G π)
    (horb : ∀ x : X, IsClosed (orbit G x)) :
    orbitRel.Quotient G X ≃ₜ Y :=
  (hπ.isGeometricQuotient_of_isClosed_orbit horb).orbitHomeomorph hπ.isQuotientMap

/-- Explicit equational unfolding of
`PaperLib.MulAction.IsGoodQuotient.orbitHomeomorphOfIsClosedOrbit`. -/
lemma IsGoodQuotient.orbitHomeomorphOfIsClosedOrbit_def (hπ : IsGoodQuotient G π)
    (horb : ∀ x : X, IsClosed (orbit G x)) :
    hπ.orbitHomeomorphOfIsClosedOrbit horb =
      (hπ.isGeometricQuotient_of_isClosed_orbit horb).orbitHomeomorph hπ.isQuotientMap := by
  rfl

/-- Underlying equivalence of `PaperLib.MulAction.IsGoodQuotient.orbitHomeomorphOfIsClosedOrbit`. -/
@[simp]
lemma IsGoodQuotient.orbitHomeomorphOfIsClosedOrbit_toEquiv (hπ : IsGoodQuotient G π)
    (horb : ∀ x : X, IsClosed (orbit G x)) :
    (hπ.orbitHomeomorphOfIsClosedOrbit horb).toEquiv =
      (hπ.isGeometricQuotient_of_isClosed_orbit horb).orbitEquiv :=
  (hπ.isGeometricQuotient_of_isClosed_orbit horb).orbitHomeomorph_toEquiv hπ.isQuotientMap

/-- Evaluating `PaperLib.MulAction.IsGoodQuotient.orbitHomeomorphOfIsClosedOrbit` on the orbit class
$\llbracket x \rrbracket$ yields $\pi(x)$. -/
@[simp, grind =]
lemma IsGoodQuotient.orbitHomeomorphOfIsClosedOrbit_mk (hπ : IsGoodQuotient G π)
    (horb : ∀ x : X, IsClosed (orbit G x)) (x : X) :
    hπ.orbitHomeomorphOfIsClosedOrbit horb ⟦x⟧ = π x :=
  (hπ.isGeometricQuotient_of_isClosed_orbit horb).orbitHomeomorph_mk hπ.isQuotientMap x

/-- Evaluating the inverse of `PaperLib.MulAction.IsGoodQuotient.orbitHomeomorphOfIsClosedOrbit` at
$\pi(x)$ yields the orbit class $\llbracket x \rrbracket$. -/
@[simp]
lemma IsGoodQuotient.orbitHomeomorphOfIsClosedOrbit_symm_apply (hπ : IsGoodQuotient G π)
    (horb : ∀ x : X, IsClosed (orbit G x)) (x : X) :
    (hπ.orbitHomeomorphOfIsClosedOrbit horb).symm (π x) = ⟦x⟧ :=
  (hπ.isGeometricQuotient_of_isClosed_orbit horb).orbitHomeomorph_symm_apply hπ.isQuotientMap x

/-- Composing `PaperLib.MulAction.IsGoodQuotient.orbitHomeomorphOfIsClosedOrbit` with the canonical
orbit projection recovers $\pi$. -/
lemma IsGoodQuotient.orbitHomeomorphOfIsClosedOrbit_comp_quotientMk (hπ : IsGoodQuotient G π)
    (horb : ∀ x : X, IsClosed (orbit G x)) :
    hπ.orbitHomeomorphOfIsClosedOrbit horb ∘ Quotient.mk (orbitRel G X) = π :=
  funext (hπ.orbitHomeomorphOfIsClosedOrbit_mk horb)

end ClosedOrbitUpgrade

section ClosedOrbitSetCategorical

universe u

/-- Every good quotient $\pi : X \to Y$ between topological spaces in the same universe on which all
$G$-orbits are closed is a set-theoretic categorical quotient. -/
theorem IsGoodQuotient.isSetCategoricalQuotient_of_isClosed_orbit {G : Type*} {X Y : Type u}
    [Group G] [MulAction G X] [TopologicalSpace X] [TopologicalSpace Y] {π : X → Y}
    (hπ : IsGoodQuotient G π) (horb : ∀ x : X, IsClosed (orbit G x)) :
    IsSetCategoricalQuotient G π :=
  (hπ.isGeometricQuotient_of_isClosed_orbit horb).isSetCategoricalQuotient

end ClosedOrbitSetCategorical

section ProperActionUpgrade

section GeneralUniverses

variable {G X Y : Type*} [Group G] [MulAction G X] [TopologicalSpace G] [TopologicalSpace X]
  [TopologicalSpace Y] {π : X → Y}

/-- Every good quotient $\pi : X \to Y$ for a proper group action (`ProperSMul G X`) is a geometric
quotient. -/
theorem IsGoodQuotient.isGeometricQuotient_of_properSMul [ProperSMul G X]
    (hπ : IsGoodQuotient G π) :
    IsGeometricQuotient G π :=
  hπ.isGeometricQuotient_of_isClosed_orbit ProperSMul.isClosed_orbit

/-- Every good quotient $\pi : X \to Y$ for a proper group action (`ProperSMul G X`) has a $T_1$
target space $Y$. -/
theorem IsGoodQuotient.t1Space_of_properSMul [ProperSMul G X] (hπ : IsGoodQuotient G π) :
    T1Space Y :=
  hπ.t1Space_of_isClosed_orbit ProperSMul.isClosed_orbit

variable [ProperSMul G X]

/-- Canonical homeomorphism $X/G \simeq_t Y$ induced by a good quotient $\pi : X \to Y$ for a proper
group action (`ProperSMul G X`). -/
noncomputable def IsGoodQuotient.orbitHomeomorphOfProperSMul (hπ : IsGoodQuotient G π) :
    orbitRel.Quotient G X ≃ₜ Y :=
  hπ.isGeometricQuotient_of_properSMul.orbitHomeomorph hπ.isQuotientMap

/-- Explicit equational unfolding of
`PaperLib.MulAction.IsGoodQuotient.orbitHomeomorphOfProperSMul`. -/
lemma IsGoodQuotient.orbitHomeomorphOfProperSMul_def (hπ : IsGoodQuotient G π) :
    hπ.orbitHomeomorphOfProperSMul =
      hπ.isGeometricQuotient_of_properSMul.orbitHomeomorph hπ.isQuotientMap := by
  rfl

/-- Underlying equivalence of `PaperLib.MulAction.IsGoodQuotient.orbitHomeomorphOfProperSMul`. -/
@[simp]
lemma IsGoodQuotient.orbitHomeomorphOfProperSMul_toEquiv (hπ : IsGoodQuotient G π) :
    hπ.orbitHomeomorphOfProperSMul.toEquiv = hπ.isGeometricQuotient_of_properSMul.orbitEquiv :=
  hπ.isGeometricQuotient_of_properSMul.orbitHomeomorph_toEquiv hπ.isQuotientMap

/-- Evaluating `PaperLib.MulAction.IsGoodQuotient.orbitHomeomorphOfProperSMul` on the orbit class
$\llbracket x \rrbracket$ yields $\pi(x)$. -/
@[simp, grind =]
lemma IsGoodQuotient.orbitHomeomorphOfProperSMul_mk (hπ : IsGoodQuotient G π) (x : X) :
    hπ.orbitHomeomorphOfProperSMul ⟦x⟧ = π x :=
  hπ.isGeometricQuotient_of_properSMul.orbitHomeomorph_mk hπ.isQuotientMap x

/-- Evaluating the inverse of `PaperLib.MulAction.IsGoodQuotient.orbitHomeomorphOfProperSMul` at
$\pi(x)$ yields the orbit class $\llbracket x \rrbracket$. -/
@[simp]
lemma IsGoodQuotient.orbitHomeomorphOfProperSMul_symm_apply (hπ : IsGoodQuotient G π) (x : X) :
    hπ.orbitHomeomorphOfProperSMul.symm (π x) = ⟦x⟧ :=
  hπ.isGeometricQuotient_of_properSMul.orbitHomeomorph_symm_apply hπ.isQuotientMap x

/-- Composing `PaperLib.MulAction.IsGoodQuotient.orbitHomeomorphOfProperSMul` with the canonical
orbit projection recovers $\pi$. -/
lemma IsGoodQuotient.orbitHomeomorphOfProperSMul_comp_quotientMk (hπ : IsGoodQuotient G π) :
    hπ.orbitHomeomorphOfProperSMul ∘ Quotient.mk (orbitRel G X) = π :=
  funext hπ.orbitHomeomorphOfProperSMul_mk

omit [ProperSMul G X] in
/-- Every good quotient $\pi : X \to Y$ for a proper group action (`ProperSMul G X`) has a Hausdorff
($T_2$) target space $Y$. -/
theorem IsGoodQuotient.t2Space_of_properSMul [ProperSMul G X] (hπ : IsGoodQuotient G π) :
    T2Space Y :=
  hπ.orbitHomeomorphOfProperSMul.t2Space

end GeneralUniverses

section SameUniverse

universe u

/-- Every good quotient $\pi : X \to Y$ between spaces in the same universe for a proper group
action (`ProperSMul G X`) is a set-theoretic categorical quotient. -/
theorem IsGoodQuotient.isSetCategoricalQuotient_of_properSMul {G : Type*} {X Y : Type u}
    [Group G] [MulAction G X] [TopologicalSpace G] [TopologicalSpace X] [ProperSMul G X]
    [TopologicalSpace Y] {π : X → Y} (hπ : IsGoodQuotient G π) :
    IsSetCategoricalQuotient G π :=
  hπ.isGeometricQuotient_of_properSMul.isSetCategoricalQuotient

end SameUniverse

end ProperActionUpgrade

section CompactActionUpgrade

section GeneralUniverses

variable {G X Y : Type*} [Group G] [MulAction G X] [TopologicalSpace G]
  [TopologicalSpace X] [TopologicalSpace Y] {π : X → Y}

/-- Every good quotient $\pi : X \to Y$ for a continuous action of a compact group $G$ on a
Hausdorff space $X$ is a geometric quotient. -/
theorem IsGoodQuotient.isGeometricQuotient_of_compactSpace [CompactSpace G] [T2Space X]
    [ContinuousSMul G X] (hπ : IsGoodQuotient G π) :
    IsGeometricQuotient G π := by
  have : ProperSMul G X := TauCeti.properSMul_of_compactSpace G X
  exact hπ.isGeometricQuotient_of_properSMul

/-- Every good quotient $\pi : X \to Y$ for a continuous action of a compact group $G$ on a
Hausdorff space $X$ has a $T_1$ target space $Y$. -/
theorem IsGoodQuotient.t1Space_of_compactSpace [CompactSpace G] [T2Space X]
    [ContinuousSMul G X] (hπ : IsGoodQuotient G π) :
    T1Space Y := by
  have : ProperSMul G X := TauCeti.properSMul_of_compactSpace G X
  exact hπ.t1Space_of_properSMul

variable [CompactSpace G] [T2Space X] [ContinuousSMul G X]

/-- Canonical homeomorphism $X/G \simeq_t Y$ induced by a good quotient $\pi : X \to Y$ for a
continuous action of a compact group $G$ on a Hausdorff space $X$. -/
noncomputable def IsGoodQuotient.orbitHomeomorphOfCompactSpace (hπ : IsGoodQuotient G π) :
    orbitRel.Quotient G X ≃ₜ Y :=
  hπ.isGeometricQuotient_of_compactSpace.orbitHomeomorph hπ.isQuotientMap

/-- Explicit equational unfolding of
`PaperLib.MulAction.IsGoodQuotient.orbitHomeomorphOfCompactSpace`. -/
lemma IsGoodQuotient.orbitHomeomorphOfCompactSpace_def (hπ : IsGoodQuotient G π) :
    hπ.orbitHomeomorphOfCompactSpace =
      hπ.isGeometricQuotient_of_compactSpace.orbitHomeomorph hπ.isQuotientMap := by
  rfl

/-- Underlying equivalence of `PaperLib.MulAction.IsGoodQuotient.orbitHomeomorphOfCompactSpace`. -/
@[simp]
lemma IsGoodQuotient.orbitHomeomorphOfCompactSpace_toEquiv (hπ : IsGoodQuotient G π) :
    hπ.orbitHomeomorphOfCompactSpace.toEquiv = hπ.isGeometricQuotient_of_compactSpace.orbitEquiv :=
  hπ.isGeometricQuotient_of_compactSpace.orbitHomeomorph_toEquiv hπ.isQuotientMap

/-- Evaluating `PaperLib.MulAction.IsGoodQuotient.orbitHomeomorphOfCompactSpace` on the orbit class
$\llbracket x \rrbracket$ yields $\pi(x)$. -/
@[simp, grind =]
lemma IsGoodQuotient.orbitHomeomorphOfCompactSpace_mk (hπ : IsGoodQuotient G π) (x : X) :
    hπ.orbitHomeomorphOfCompactSpace ⟦x⟧ = π x :=
  hπ.isGeometricQuotient_of_compactSpace.orbitHomeomorph_mk hπ.isQuotientMap x

/-- Evaluating the inverse of `PaperLib.MulAction.IsGoodQuotient.orbitHomeomorphOfCompactSpace` at
$\pi(x)$ yields the orbit class $\llbracket x \rrbracket$. -/
@[simp]
lemma IsGoodQuotient.orbitHomeomorphOfCompactSpace_symm_apply (hπ : IsGoodQuotient G π) (x : X) :
    hπ.orbitHomeomorphOfCompactSpace.symm (π x) = ⟦x⟧ :=
  hπ.isGeometricQuotient_of_compactSpace.orbitHomeomorph_symm_apply hπ.isQuotientMap x

/-- Composing `PaperLib.MulAction.IsGoodQuotient.orbitHomeomorphOfCompactSpace` with the canonical
orbit projection recovers $\pi$. -/
lemma IsGoodQuotient.orbitHomeomorphOfCompactSpace_comp_quotientMk (hπ : IsGoodQuotient G π) :
    hπ.orbitHomeomorphOfCompactSpace ∘ Quotient.mk (orbitRel G X) = π :=
  funext hπ.orbitHomeomorphOfCompactSpace_mk

omit [CompactSpace G] [T2Space X] [ContinuousSMul G X] in
/-- Every good quotient $\pi : X \to Y$ for a continuous action of a compact group $G$ on a
Hausdorff space $X$ has a Hausdorff ($T_2$) target space $Y$. -/
theorem IsGoodQuotient.t2Space_of_compactSpace [CompactSpace G] [T2Space X]
    [ContinuousSMul G X] (hπ : IsGoodQuotient G π) :
    T2Space Y := by
  have : ProperSMul G X := TauCeti.properSMul_of_compactSpace G X
  exact hπ.t2Space_of_properSMul

end GeneralUniverses

section SameUniverse

universe u

/-- Every good quotient $\pi : X \to Y$ between spaces in the same universe for a continuous action
of a compact group $G$ on a Hausdorff space $X$ is a set-theoretic categorical quotient. -/
theorem IsGoodQuotient.isSetCategoricalQuotient_of_compactSpace {G : Type*} {X Y : Type u}
    [Group G] [MulAction G X] [TopologicalSpace G] [CompactSpace G] [TopologicalSpace X]
    [T2Space X] [ContinuousSMul G X] [TopologicalSpace Y] {π : X → Y}
    (hπ : IsGoodQuotient G π) :
    IsSetCategoricalQuotient G π :=
  hπ.isGeometricQuotient_of_compactSpace.isSetCategoricalQuotient

end SameUniverse

end CompactActionUpgrade

section GoodAndGeometricEquivalence

variable {G X Y : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [TopologicalSpace Y]
  {π : X → Y}

/-- Every geometric quotient $\pi : X \to Y$ that is also a topological quotient map is a good
quotient. -/
theorem IsGeometricQuotient.isGoodQuotient_of_isQuotientMap (hgeom : IsGeometricQuotient G π)
    (hquot : _root_.Topology.IsQuotientMap π) :
    IsGoodQuotient G π :=
  isGoodQuotient_iff.mpr
    ⟨hquot.continuous, hgeom.isInvariantMap, hquot.surjective,
      fun _ hWc hWinv ↦
        (PaperLib.Topology.IsQuotientMap.isClosed_image_iff_of_isSaturated hquot
          (isSaturated_iff_preimage_image_eq.mpr
            (hgeom.preimage_image_eq_of_isInvariantSet hWinv))).mpr hWc,
      fun _ _ _ _ hW₁inv _ hdisj ↦
        (isSaturated_iff_preimage_image_eq.mpr
          (hgeom.preimage_image_eq_of_isInvariantSet hW₁inv)).disjoint_image_iff.mpr hdisj⟩

/-- Along a geometric quotient $\pi : X \to Y$, $\pi$ is a good quotient if and only if $\pi$ is a
topological quotient map. -/
theorem IsGeometricQuotient.isGoodQuotient_iff_isQuotientMap (hgeom : IsGeometricQuotient G π) :
    IsGoodQuotient G π ↔ _root_.Topology.IsQuotientMap π :=
  ⟨IsGoodQuotient.isQuotientMap, hgeom.isGoodQuotient_of_isQuotientMap⟩

/-- A map $\pi : X \to Y$ is simultaneously a good quotient and a geometric quotient if and only if
$\pi$ is simultaneously a topological quotient map and a geometric quotient. -/
theorem isGoodQuotient_and_isGeometricQuotient_iff_isQuotientMap_and_isGeometricQuotient :
    IsGoodQuotient G π ∧ IsGeometricQuotient G π ↔
      _root_.Topology.IsQuotientMap π ∧ IsGeometricQuotient G π :=
  and_congr_left fun hgeom ↦ hgeom.isGoodQuotient_iff_isQuotientMap

end GoodAndGeometricEquivalence

section OrbitClosureSeparation

section DisjointOrbitClosures

variable {G X Y : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [ContinuousConstSMul G X]
  [TopologicalSpace Y] {π : X → Y}

/-- When $G$ acts on $X$ by homeomorphisms (`ContinuousConstSMul G X`), a good quotient
$\pi : X \to Y$ separates any two points $x_1, x_2 \in X$ whose orbit closures
$\overline{G \cdot x_1}$ and $\overline{G \cdot x_2}$ are disjoint. -/
theorem IsGoodQuotient.ne_of_disjoint_closure_orbit (hπ : IsGoodQuotient G π) {x₁ x₂ : X}
    (hdisj : Disjoint (closure (orbit G x₁)) (closure (orbit G x₂))) :
    π x₁ ≠ π x₂ := by
  intro heq
  have hdisj_img :=
    hπ.disjoint_image isClosed_closure isClosed_closure
      (isInvariantSet_closure_orbit x₁) (isInvariantSet_closure_orbit x₂) hdisj
  exact Set.disjoint_left.mp hdisj_img
    ⟨x₁, subset_closure (mem_orbit_self x₁), rfl⟩
    ⟨x₂, subset_closure (mem_orbit_self x₂), heq.symm⟩

/-- When $G$ acts on $X$ by homeomorphisms and $\pi : X \to Y$ is a good quotient, any two points
$x_1, x_2 \in X$ with $\pi(x_1) = \pi(x_2)$ have non-disjoint orbit closures. -/
lemma IsGoodQuotient.not_disjoint_closure_orbit_of_eq (hπ : IsGoodQuotient G π) {x₁ x₂ : X}
    (heq : π x₁ = π x₂) :
    ¬ Disjoint (closure (orbit G x₁)) (closure (orbit G x₂)) :=
  fun hdisj ↦ hπ.ne_of_disjoint_closure_orbit hdisj heq

/-- When $G$ acts on $X$ by homeomorphisms and $\pi : X \to Y$ is a good quotient, any two points
$x_1, x_2 \in X$ with $\pi(x_1) = \pi(x_2)$ satisfy
$\overline{G \cdot x_1} \cap \overline{G \cdot x_2} \neq \emptyset$. -/
theorem IsGoodQuotient.nonempty_inter_closure_orbit_of_eq (hπ : IsGoodQuotient G π) {x₁ x₂ : X}
    (heq : π x₁ = π x₂) :
    (closure (orbit G x₁) ∩ closure (orbit G x₂)).Nonempty :=
  Set.not_disjoint_iff_nonempty_inter.mp (hπ.not_disjoint_closure_orbit_of_eq heq)

end DisjointOrbitClosures

section T1OrbitClosureConverse

/-- Any continuous $G$-invariant map $\pi : X \to Y$ into a $T_1$ space $Y$ is constant across the
closure $\overline{G \cdot x}$ of every orbit of a monoid action on $X$. -/
lemma IsInvariantMap.apply_eq_of_mem_closure_orbit {G X Y : Type*} [Monoid G] [MulAction G X]
    [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y] {π : X → Y}
    (hinv : IsInvariantMap G π) (hcont : Continuous π) {z x : X}
    (hz : z ∈ closure (orbit G x)) :
    π z = π x := by
  have hsub : orbit G x ⊆ π ⁻¹' {π x} := by
    intro w hw
    obtain ⟨g, rfl⟩ := mem_orbit_iff.mp hw
    exact Set.mem_singleton_iff.mpr (hinv.map_smul g x)
  exact Set.mem_singleton_iff.mp (closure_minimal hsub (isClosed_singleton.preimage hcont) hz)

/-- Along a good quotient $\pi : X \to Y$ into a $T_1$ space $Y$, if the orbit closures
$\overline{G \cdot x_1}$ and $\overline{G \cdot x_2}$ intersect, then $\pi(x_1) = \pi(x_2)$. -/
theorem IsGoodQuotient.eq_of_nonempty_inter_closure_orbit {G X Y : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y] {π : X → Y}
    (hπ : IsGoodQuotient G π) {x₁ x₂ : X}
    (hne : (closure (orbit G x₁) ∩ closure (orbit G x₂)).Nonempty) :
    π x₁ = π x₂ := by
  obtain ⟨z, hz₁, hz₂⟩ := hne
  exact (hπ.isInvariantMap.apply_eq_of_mem_closure_orbit hπ.continuous hz₁).symm.trans
    (hπ.isInvariantMap.apply_eq_of_mem_closure_orbit hπ.continuous hz₂)

end T1OrbitClosureConverse

section T1OrbitClosureIff

variable {G X Y : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [ContinuousConstSMul G X]
  [TopologicalSpace Y] [T1Space Y] {π : X → Y}

/-- When $G$ acts on $X$ by homeomorphisms and $\pi : X \to Y$ is a good quotient into a $T_1$
space $Y$, two points $x_1, x_2 \in X$ have the same image under $\pi$ if and only if their orbit
closures $\overline{G \cdot x_1}$ and $\overline{G \cdot x_2}$ have nonempty intersection. -/
theorem IsGoodQuotient.eq_iff_nonempty_inter_closure_orbit (hπ : IsGoodQuotient G π) {x₁ x₂ : X} :
    π x₁ = π x₂ ↔ (closure (orbit G x₁) ∩ closure (orbit G x₂)).Nonempty :=
  ⟨hπ.nonempty_inter_closure_orbit_of_eq, hπ.eq_of_nonempty_inter_closure_orbit⟩

/-- When $G$ acts on $X$ by homeomorphisms and $\pi : X \to Y$ is a good quotient into a $T_1$
space $Y$, two points $x_1, x_2 \in X$ have the same image under $\pi$ if and only if their orbit
closures $\overline{G \cdot x_1}$ and $\overline{G \cdot x_2}$ are not disjoint. -/
theorem IsGoodQuotient.eq_iff_not_disjoint_closure_orbit (hπ : IsGoodQuotient G π) {x₁ x₂ : X} :
    π x₁ = π x₂ ↔ ¬ Disjoint (closure (orbit G x₁)) (closure (orbit G x₂)) :=
  hπ.eq_iff_nonempty_inter_closure_orbit.trans Set.not_disjoint_iff_nonempty_inter.symm

end T1OrbitClosureIff

end OrbitClosureSeparation

section TargetRestriction

section SubMulActionRestrict

/-- On a `SubMulAction G X`, a subset $W \subseteq U$ is $G$-invariant for the restricted action on
$U$ if and only if its ambient image `(Subtype.val '' W : Set X)` is $G$-invariant in $X$. -/
lemma isInvariantSet_subMulAction_iff_image_val {G X : Type*} [SMul G X]
    {U : SubMulAction G X} {W : Set U} :
    IsInvariantSet G W ↔ IsInvariantSet G ((Subtype.val : U → X) '' W) := by
  rw [isInvariantSet_iff, isInvariantSet_iff]
  constructor
  · rintro hW g _ ⟨u, hu, rfl⟩
    exact ⟨g • u, hW g hu, SubMulAction.val_smul g u⟩
  · intro himg g u hu
    obtain ⟨u', hu', hu'_eq⟩ := himg g ⟨u, hu, rfl⟩
    have heq : u' = g • u := Subtype.ext (hu'_eq.trans (SubMulAction.val_smul g u).symm)
    exact heq ▸ hu'

/-- Restriction of a $G$-invariant map $\pi : X \to Y$ to the $G$-invariant preimage
`(hinv.isInvariantSet_preimage V).toSubMulAction` of a target subset $V \subseteq Y$, landing in
the subtype $V$. -/
@[expose]
def IsInvariantMap.restrictPreimage {G X Y : Type*} [SMul G X] {π : X → Y}
    (hinv : IsInvariantMap G π) (V : Set Y)
    (x : (hinv.isInvariantSet_preimage V).toSubMulAction) : V :=
  ⟨π x.val, x.property⟩

/-- Explicit function-level unfolding of `PaperLib.MulAction.IsInvariantMap.restrictPreimage`. -/
lemma IsInvariantMap.restrictPreimage_def {G X Y : Type*} [SMul G X] {π : X → Y}
    (hinv : IsInvariantMap G π) (V : Set Y) :
    hinv.restrictPreimage V =
      fun x : (hinv.isInvariantSet_preimage V).toSubMulAction ↦ ⟨π x.val, x.property⟩ :=
  rfl

/-- Underlying value in $Y$ of `PaperLib.MulAction.IsInvariantMap.restrictPreimage`. -/
@[simp, grind =]
lemma IsInvariantMap.coe_restrictPreimage {G X Y : Type*} [SMul G X] {π : X → Y}
    (hinv : IsInvariantMap G π) (V : Set Y)
    (x : (hinv.isInvariantSet_preimage V).toSubMulAction) :
    (hinv.restrictPreimage V x : Y) = π x.val :=
  rfl

/-- For any $G$-invariant map $\pi : X \to Y$ and subset $V \subseteq Y$, the restricted map
`hinv.restrictPreimage V` is $G$-invariant for the restricted action on $\pi^{-1}(V)$. -/
lemma IsInvariantMap.isInvariantMap_restrictPreimage {G X Y : Type*} [SMul G X] {π : X → Y}
    (hinv : IsInvariantMap G π) (V : Set Y) :
    IsInvariantMap G (hinv.restrictPreimage V) := by
  refine isInvariantMap_iff.mpr fun g x ↦ Subtype.ext ?_
  rw [hinv.coe_restrictPreimage V (g • x), hinv.coe_restrictPreimage V x, SubMulAction.val_smul,
    hinv.map_smul]

/-- If $\pi : X \to Y$ is continuous and $G$-invariant, then its target restriction
`hinv.restrictPreimage V` is continuous for the subspace topologies on $\pi^{-1}(V)$ and $V$. -/
lemma IsInvariantMap.continuous_restrictPreimage {G X Y : Type*} [SMul G X]
    [TopologicalSpace X] [TopologicalSpace Y] {π : X → Y}
    (hinv : IsInvariantMap G π) (V : Set Y) (hcont : Continuous π) :
    Continuous (hinv.restrictPreimage V) :=
  (hcont.comp continuous_subtypeVal).subtype_mk fun x ↦ x.property

/-- If $\pi : X \to Y$ is surjective and $G$-invariant, then its target restriction
`hinv.restrictPreimage V` is surjective onto $V$ for every subset $V \subseteq Y$. -/
lemma IsInvariantMap.surjective_restrictPreimage {G X Y : Type*} [SMul G X] {π : X → Y}
    (hinv : IsInvariantMap G π) (V : Set Y) (hsurj : Function.Surjective π) :
    Function.Surjective (hinv.restrictPreimage V) := by
  rintro ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := hsurj y
  have hx : x ∈ (hinv.isInvariantSet_preimage V).toSubMulAction :=
    (hinv.isInvariantSet_preimage V).mem_toSubMulAction.mpr hy
  exact ⟨⟨x, hx⟩, Subtype.ext (hinv.coe_restrictPreimage V ⟨x, hx⟩)⟩

/-- Direct-image compatibility for `PaperLib.MulAction.IsInvariantMap.restrictPreimage`: pushing a
subset $W$ of $\pi^{-1}(V)$ forward along `hinv.restrictPreimage V` and coercing to $Y$ equals
applying $\pi$ to the ambient image of $W$ in $X$. -/
lemma IsInvariantMap.image_val_image_restrictPreimage {G X Y : Type*} [SMul G X] {π : X → Y}
    (hinv : IsInvariantMap G π) (V : Set Y)
    (W : Set (hinv.isInvariantSet_preimage V).toSubMulAction) :
    (Subtype.val : V → Y) '' (hinv.restrictPreimage V '' W) =
      π '' ((Subtype.val : (hinv.isInvariantSet_preimage V).toSubMulAction → X) '' W) := by
  rw [← Set.image_comp, ← Set.image_comp]
  rfl

end SubMulActionRestrict

section GoodQuotientRestrict

private lemma disjoint_image_iff_of_injective {α β : Type*} {f : α → β}
    (hf : Function.Injective f) {s t : Set α} :
    Disjoint (f '' s) (f '' t) ↔ Disjoint s t :=
  ⟨fun h ↦ Set.disjoint_left.mpr fun x hxs hxt ↦
    Set.disjoint_left.mp h ⟨x, hxs, rfl⟩ ⟨x, hxt, rfl⟩,
   fun h ↦ Set.disjoint_left.mpr <| by
    rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
    exact Set.disjoint_left.mp h hx₁ (hf heq ▸ hx₂)⟩

private lemma image_val_inter_eq_inter {G X : Type*} [SMul G X] {U : SubMulAction G X}
    {W : Set U} {C F : Set X} (hF_sub : F ⊆ (U : Set X))
    (hC_pre : (Subtype.val : U → X) ⁻¹' C = W) :
    (Subtype.val : U → X) '' W ∩ F = C ∩ F := by
  ext z
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, hzF⟩
    rw [← hC_pre] at hu
    exact ⟨hu, hzF⟩
  · rintro ⟨hzC, hzF⟩
    have hzU : z ∈ U := hF_sub hzF
    have huW : (⟨z, hzU⟩ : U) ∈ W := by
      rw [← hC_pre]
      exact hzC
    exact ⟨⟨⟨z, hzU⟩, huW, rfl⟩, hzF⟩

/-- Restricting a good quotient $\pi : X \to Y$ to the preimage $\pi^{-1}(V) \to V$ of any closed
subset $V \subseteq Y$ yields a good quotient unconditionally. -/
theorem IsGoodQuotient.restrictPreimage_of_isClosed {G X Y : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] [TopologicalSpace Y] {π : X → Y}
    (hπ : IsGoodQuotient G π) {V : Set Y} (hV : IsClosed V) :
    IsGoodQuotient G (hπ.isInvariantMap.restrictPreimage V) := by
  let U := (hπ.isInvariantMap.isInvariantSet_preimage V).toSubMulAction
  have hU_closed : IsClosed (U : Set X) := by
    rw [(hπ.isInvariantMap.isInvariantSet_preimage V).coe_toSubMulAction]
    exact hV.preimage hπ.continuous
  have hU_emb : _root_.Topology.IsClosedEmbedding (Subtype.val : U → X) :=
    hU_closed.isClosedEmbedding_subtypeVal
  refine isGoodQuotient_iff.mpr
    ⟨hπ.isInvariantMap.continuous_restrictPreimage V hπ.continuous,
      hπ.isInvariantMap.isInvariantMap_restrictPreimage V,
      hπ.isInvariantMap.surjective_restrictPreimage V hπ.surjective,
      fun W hWc hWinv ↦ ?_,
      fun W₁ W₂ hW₁c hW₂c hW₁inv hW₂inv hdisj ↦ ?_⟩
  · rw [hV.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed,
      hπ.isInvariantMap.image_val_image_restrictPreimage V W]
    exact hπ.isClosed_image (hU_emb.isClosedMap W hWc)
      (isInvariantSet_subMulAction_iff_image_val.mp hWinv)
  · rw [← disjoint_image_iff_of_injective Subtype.val_injective,
      hπ.isInvariantMap.image_val_image_restrictPreimage V W₁,
      hπ.isInvariantMap.image_val_image_restrictPreimage V W₂]
    exact hπ.disjoint_image (hU_emb.isClosedMap W₁ hW₁c) (hU_emb.isClosedMap W₂ hW₂c)
      (isInvariantSet_subMulAction_iff_image_val.mp hW₁inv)
      (isInvariantSet_subMulAction_iff_image_val.mp hW₂inv)
      ((disjoint_image_iff_of_injective Subtype.val_injective).mpr hdisj)

/-- When $G$ acts on $X$ by homeomorphisms (`ContinuousConstSMul G X`) and $Y$ is a $T_1$ space,
restricting a good quotient $\pi : X \to Y$ to the preimage $\pi^{-1}(V) \to V$ yields a good
quotient for every subset $V \subseteq Y$. -/
theorem IsGoodQuotient.restrictPreimage_of_t1Space {G X Y : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] [ContinuousConstSMul G X] [TopologicalSpace Y] [T1Space Y] {π : X → Y}
    (hπ : IsGoodQuotient G π) (V : Set Y) :
    IsGoodQuotient G (hπ.isInvariantMap.restrictPreimage V) := by
  let U := (hπ.isInvariantMap.isInvariantSet_preimage V).toSubMulAction
  refine isGoodQuotient_iff.mpr
    ⟨hπ.isInvariantMap.continuous_restrictPreimage V hπ.continuous,
      hπ.isInvariantMap.isInvariantMap_restrictPreimage V,
      hπ.isInvariantMap.surjective_restrictPreimage V hπ.surjective,
      fun W hWc hWinv ↦ ?_,
      fun W₁ W₂ hW₁c hW₂c hW₁inv hW₂inv hdisj ↦ ?_⟩
  · let S : Set X := (Subtype.val : U → X) '' W
    have hW_pre : (Subtype.val : U → X) ⁻¹' closure S = W :=
      (_root_.Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image W).symm.trans
        hWc.closure_eq
    have hS_inv : IsInvariantSet G (closure S) :=
      (isInvariantSet_subMulAction_iff_image_val.mp hWinv).closure
    have himg_eq :
        hπ.isInvariantMap.restrictPreimage V '' W =
          (Subtype.val : V → Y) ⁻¹' (π '' closure S) := by
      ext ⟨y, hy⟩
      constructor
      · rintro ⟨u, hu, huv⟩
        have hy_eq : π u.val = y := congrArg Subtype.val huv
        exact ⟨u.val, subset_closure ⟨u, hu, rfl⟩, hy_eq⟩
      · rintro ⟨z, hz, rfl⟩
        have hzU : z ∈ U := (hπ.isInvariantMap.isInvariantSet_preimage V).mem_toSubMulAction.mpr hy
        have hzW : (⟨z, hzU⟩ : U) ∈ W := by
          rw [← hW_pre]
          exact hz
        exact ⟨⟨z, hzU⟩, hzW, rfl⟩
    rw [himg_eq]
    exact (hπ.isClosed_image isClosed_closure hS_inv).preimage continuous_subtypeVal
  · refine Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    obtain ⟨u₁, hu₁, huv₁⟩ := hv₁
    obtain ⟨u₂, hu₂, huv₂⟩ := hv₂
    let y : Y := v.val
    have hyV : y ∈ V := v.property
    have hu₁_y : π u₁.val = y := congrArg Subtype.val huv₁
    have hu₂_y : π u₂.val = y := congrArg Subtype.val huv₂
    let F : Set X := π ⁻¹' {y}
    have hF_closed : IsClosed F := isClosed_singleton.preimage hπ.continuous
    have hF_inv : IsInvariantSet G F := hπ.isInvariantMap.isInvariantSet_preimage {y}
    have hF_sub : F ⊆ (U : Set X) := by
      rw [(hπ.isInvariantMap.isInvariantSet_preimage V).coe_toSubMulAction]
      intro z hz
      change π z ∈ V
      rwa [Set.mem_singleton_iff.mp hz]
    obtain ⟨C₁, hC₁, hC₁_pre⟩ := isClosed_induced_iff.mp hW₁c
    obtain ⟨C₂, hC₂, hC₂_pre⟩ := isClosed_induced_iff.mp hW₂c
    let K₁ : Set X := (Subtype.val : U → X) '' W₁ ∩ F
    let K₂ : Set X := (Subtype.val : U → X) '' W₂ ∩ F
    have hK₁_closed : IsClosed K₁ := by
      rw [show K₁ = C₁ ∩ F from image_val_inter_eq_inter hF_sub hC₁_pre]
      exact hC₁.inter hF_closed
    have hK₂_closed : IsClosed K₂ := by
      rw [show K₂ = C₂ ∩ F from image_val_inter_eq_inter hF_sub hC₂_pre]
      exact hC₂.inter hF_closed
    have hK₁_inv : IsInvariantSet G K₁ :=
      (isInvariantSet_subMulAction_iff_image_val.mp hW₁inv).inter hF_inv
    have hK₂_inv : IsInvariantSet G K₂ :=
      (isInvariantSet_subMulAction_iff_image_val.mp hW₂inv).inter hF_inv
    have hK_disj : Disjoint K₁ K₂ :=
      (((disjoint_image_iff_of_injective Subtype.val_injective).mpr hdisj).mono
        Set.inter_subset_left Set.inter_subset_left)
    have himg_disj := hπ.disjoint_image hK₁_closed hK₂_closed hK₁_inv hK₂_inv hK_disj
    exact Set.disjoint_left.mp himg_disj
      ⟨u₁.val, ⟨⟨u₁, hu₁, rfl⟩, hu₁_y⟩, hu₁_y⟩
      ⟨u₂.val, ⟨⟨u₂, hu₂, rfl⟩, hu₂_y⟩, hu₂_y⟩

/-- When $G$ acts on $X$ by homeomorphisms (`ContinuousConstSMul G X`) and $Y$ is a $T_1$ space,
restricting a good quotient $\pi : X \to Y$ to the preimage $\pi^{-1}(V) \to V$ of any bundled open
subset `V : TopologicalSpace.Opens Y` yields a good quotient. -/
theorem IsGoodQuotient.restrictPreimage_opens {G X Y : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] [ContinuousConstSMul G X] [TopologicalSpace Y] [T1Space Y] {π : X → Y}
    (hπ : IsGoodQuotient G π) (V : TopologicalSpace.Opens Y) :
    IsGoodQuotient G (hπ.isInvariantMap.restrictPreimage (V : Set Y)) :=
  hπ.restrictPreimage_of_t1Space (V : Set Y)

end GoodQuotientRestrict

end TargetRestriction

end PaperLib.MulAction
