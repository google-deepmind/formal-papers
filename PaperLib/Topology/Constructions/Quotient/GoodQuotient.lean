module

public import Mathlib.Topology.Instances.Real.Lemmas
public import PaperLib.Topology.Constructions.Quotient.GeometricQuotient
public import PaperLib.Topology.Constructions.Quotient.Saturated

import TauCeti.GroupTheory.GroupAction.Orbit.IntUnits

/-!
# Good Quotients, Universal Continuous Descent, and Euclidean Reflection Quotients

This module defines *good quotients* (`PaperLib.MulAction.IsGoodQuotient`) for group actions on
topological spaces: continuous, $G$-invariant, surjective maps $\pi : X \to Y$ that send
$G$-invariant closed subsets to closed subsets and preserve disjointness of $G$-invariant closed
subsets. We establish that every good quotient is a topological quotient map, that the canonical
orbit projection `Quotient.mk (MulAction.orbitRel G X)` is unconditionally a good quotient, and we
construct the Euclidean sign-reflection positive and negative witnesses on
$\mathbb{R} \to \{y : \mathbb{R} // 0 \le y\}$ under $\mathbb{Z}^\times = \{\pm 1\}$.

Furthermore, we prove universal continuous descent of continuous $G$-invariant maps $f : X \to Z$
into any $T_1$ target space $Z$ along a good quotient $\pi : X \to Y$
(`PaperLib.MulAction.IsGoodQuotient.descend`), canonical uniqueness of good quotients onto $T_1$
spaces up to unique compatible homeomorphism (`PaperLib.MulAction.goodQuotientHomeomorph`), and
sharpness of the $T_1$ target hypothesis via Mathlib's canonical two-point Sierpiński space `Prop`
(`sierpinskiSpace`). All results are proved unconditionally under standard Lean axioms.

## Main declarations

- `PaperLib.MulAction.IsGoodQuotient`: good quotient predicate for a group action on a topological
  space, with `PaperLib.MulAction.isGoodQuotient_def`, `PaperLib.MulAction.isGoodQuotient_iff`,
  projections, and `PaperLib.MulAction.IsGoodQuotient.isInvariantSet_of_isSaturated`.
- `PaperLib.MulAction.IsGoodQuotient.isQuotientMap`,
  `PaperLib.MulAction.isGoodQuotient_quotientMk`: quotient-map property of good quotients and
  unconditional good-quotient property of the orbit projection (for closedness under compact
  continuous actions, see `PaperLib.Topology.Algebra.OrbitSpaceCompact.ProperProjection`).
- `PaperLib.MulAction.realAbsQuotientMap`, `PaperLib.MulAction.realAbsOrbitHomeomorph`,
  `PaperLib.MulAction.clampedAbsQuotientMap`,
  `PaperLib.MulAction.exists_nontrivial_isGoodQuotient`,
  `PaperLib.MulAction.exists_nontrivial_not_isGoodQuotient`: Euclidean
  $\mathbb{Z}^\times$-reflection quotients vs. orbit-collapsing projections on $\mathbb{R}$.
- `PaperLib.MulAction.IsGoodQuotient.factorsThrough_of_t1Space`,
  `PaperLib.MulAction.IsGoodQuotient.descend`,
  `PaperLib.MulAction.IsGoodQuotient.existsUnique_continuous_factor`,
  `PaperLib.MulAction.IsGoodQuotient.existsUnique_factor_of_t1Space`,
  `PaperLib.MulAction.IsGoodQuotient.existsUnique_map_factor_of_t1Space`: universal continuous
  factorization into $T_1$ target spaces (unique even among all maps $Y \to Z$).
- `PaperLib.MulAction.goodQuotientHomeomorph`,
  `PaperLib.MulAction.existsUnique_goodQuotientHomeomorph`: unique compatible homeomorphism
  $Y_1 \simeq_t Y_2$ between any two good quotients onto $T_1$ spaces.
- `PaperLib.MulAction.not_t1Space_sierpinski`, `PaperLib.MulAction.isGoodQuotient_sierpinski_punit`,
  `PaperLib.MulAction.isGoodQuotient_sierpinski_id`,
  `PaperLib.MulAction.not_exists_factor_sierpinski_id`,
  `PaperLib.MulAction.isEmpty_sierpinski_homeomorph_punit`: Sierpiński-space counterexamples on
  `Prop` (`sierpinskiSpace`) proving necessity of the $T_1$ target hypothesis for continuous descent
  and target uniqueness.

## References

- D. Mumford, J. Fogarty, and F. Kirwan, *Geometric Invariant Theory*, 3rd ed., Springer, 1994
  (ISBN 978-3-642-57916-5).
- A. Białynicki-Birula, *Quotients by Actions of Groups*, in *Algebraic Quotients. Torus Actions
  and Cohomology*, Springer, 2002 (DOI 10.1007/978-3-662-05071-2_1).
- G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972
  (ISBN 978-0-12-128850-1).
-/

public section

namespace PaperLib.MulAction

open _root_.MulAction PaperLib.Set PaperLib.Topology

section GoodQuotientDefs

/-- Let a group $G$ act on a topological space $X$, and let $Y$ be a topological space. A map
$\pi : X \to Y$ is a good quotient for the action of $G$ on $X$ if $\pi$ is continuous,
$G$-invariant, and surjective, sends every $G$-invariant closed subset of $X$ to a closed subset of
$Y$, and sends disjoint $G$-invariant closed subsets of $X$ to disjoint subsets of $Y$. -/
@[expose]
def IsGoodQuotient (G : Type*) {X Y : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] [TopologicalSpace Y] (π : X → Y) : Prop :=
  Continuous π ∧ IsInvariantMap G π ∧ Function.Surjective π ∧
    (∀ W : Set X, IsClosed W → IsInvariantSet G W → IsClosed (π '' W)) ∧
    (∀ W₁ W₂ : Set X, IsClosed W₁ → IsClosed W₂ → IsInvariantSet G W₁ →
      IsInvariantSet G W₂ → Disjoint W₁ W₂ → Disjoint (π '' W₁) (π '' W₂))

/-- Explicit equational unfolding of `PaperLib.MulAction.IsGoodQuotient`. -/
lemma isGoodQuotient_def (G : Type*) {X Y : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] [TopologicalSpace Y] (π : X → Y) :
    IsGoodQuotient G π =
      (Continuous π ∧ IsInvariantMap G π ∧ Function.Surjective π ∧
        (∀ W : Set X, IsClosed W → IsInvariantSet G W → IsClosed (π '' W)) ∧
        (∀ W₁ W₂ : Set X, IsClosed W₁ → IsClosed W₂ → IsInvariantSet G W₁ →
          IsInvariantSet G W₂ → Disjoint W₁ W₂ → Disjoint (π '' W₁) (π '' W₂))) :=
  rfl

/-- Five-axiom characterization of `PaperLib.MulAction.IsGoodQuotient`. -/
@[grind =]
lemma isGoodQuotient_iff {G X Y : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] [TopologicalSpace Y] {π : X → Y} :
    IsGoodQuotient G π ↔
      Continuous π ∧ IsInvariantMap G π ∧ Function.Surjective π ∧
        (∀ W : Set X, IsClosed W → IsInvariantSet G W → IsClosed (π '' W)) ∧
        (∀ W₁ W₂ : Set X, IsClosed W₁ → IsClosed W₂ → IsInvariantSet G W₁ →
          IsInvariantSet G W₂ → Disjoint W₁ W₂ → Disjoint (π '' W₁) (π '' W₂)) :=
  Iff.rfl

section Projections

variable {G X Y : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [TopologicalSpace Y]
  {π : X → Y}

/-- Every good quotient $\pi : X \to Y$ is continuous. -/
lemma IsGoodQuotient.continuous (hπ : IsGoodQuotient G π) : Continuous π :=
  hπ.1

/-- Every good quotient $\pi : X \to Y$ is $G$-invariant. -/
lemma IsGoodQuotient.isInvariantMap (hπ : IsGoodQuotient G π) : IsInvariantMap G π :=
  hπ.2.1

/-- Every good quotient $\pi : X \to Y$ is surjective. -/
lemma IsGoodQuotient.surjective (hπ : IsGoodQuotient G π) : Function.Surjective π :=
  hπ.2.2.1

/-- A good quotient $\pi : X \to Y$ maps every $G$-invariant closed subset $W \subseteq X$ to a
closed subset $\pi(W) \subseteq Y$. -/
lemma IsGoodQuotient.isClosed_image (hπ : IsGoodQuotient G π) {W : Set X}
    (hW_closed : IsClosed W) (hW_inv : IsInvariantSet G W) :
    IsClosed (π '' W) :=
  hπ.2.2.2.1 W hW_closed hW_inv

/-- A good quotient $\pi : X \to Y$ maps disjoint $G$-invariant closed subsets
$W_1, W_2 \subseteq X$ to disjoint subsets $\pi(W_1), \pi(W_2) \subseteq Y$. -/
lemma IsGoodQuotient.disjoint_image (hπ : IsGoodQuotient G π) {W₁ W₂ : Set X}
    (hW₁_closed : IsClosed W₁) (hW₂_closed : IsClosed W₂)
    (hW₁_inv : IsInvariantSet G W₁) (hW₂_inv : IsInvariantSet G W₂)
    (hdisj : Disjoint W₁ W₂) :
    Disjoint (π '' W₁) (π '' W₂) :=
  hπ.2.2.2.2 W₁ W₂ hW₁_closed hW₂_closed hW₁_inv hW₂_inv hdisj

/-- Along a good quotient $\pi : X \to Y$, every $\pi$-saturated subset $W \subseteq X$ is
$G$-invariant. -/
lemma IsGoodQuotient.isInvariantSet_of_isSaturated {W : Set X}
    (hπ : IsGoodQuotient G π) (hW : IsSaturated π W) :
    IsInvariantSet G W :=
  isInvariantSet_iff.mpr fun g _ hx ↦ isSaturated_iff.mp hW hx (hπ.isInvariantMap.map_smul g _)

/-- Every good quotient $\pi : X \to Y$ is a topological quotient map. -/
theorem IsGoodQuotient.isQuotientMap (hπ : IsGoodQuotient G π) :
    _root_.Topology.IsQuotientMap π :=
  isQuotientMap_iff_isClosed_image_isSaturated.mpr
    ⟨hπ.continuous, hπ.surjective, fun _ hWc hWs ↦
      hπ.isClosed_image hWc (hπ.isInvariantSet_of_isSaturated hWs)⟩

end Projections

/-- For any group $G$ acting on a topological space $X$, the canonical orbit projection
`Quotient.mk (MulAction.orbitRel G X)` onto $X/G$ with the quotient topology is unconditionally a
good quotient. -/
theorem isGoodQuotient_quotientMk {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] :
    IsGoodQuotient G (Quotient.mk (orbitRel G X)) := by
  have hquot : _root_.Topology.IsQuotientMap (Quotient.mk (orbitRel G X)) :=
    isQuotientMap_quot_mk
  have hgeom : IsGeometricQuotient G (Quotient.mk (orbitRel G X)) :=
    isGeometricQuotient_quotientMk
  refine ⟨hquot.continuous, isInvariantMap_quotientMk, hquot.surjective,
    fun W hWc hWinv ↦ ?_, fun W₁ W₂ _ _ hW₁inv _ hdisj ↦ ?_⟩
  · have hWsat : IsSaturated (Quotient.mk (orbitRel G X)) W :=
      isSaturated_iff_preimage_image_eq.mpr (hgeom.preimage_image_eq_of_isInvariantSet hWinv)
    exact (PaperLib.Topology.IsQuotientMap.isClosed_image_iff_of_isSaturated hquot hWsat).mpr hWc
  · have hW₁sat : IsSaturated (Quotient.mk (orbitRel G X)) W₁ :=
      isSaturated_iff_preimage_image_eq.mpr (hgeom.preimage_image_eq_of_isInvariantSet hW₁inv)
    exact hW₁sat.disjoint_image_iff.mpr hdisj

end GoodQuotientDefs

section EuclideanReflectionWitnesses

/-- The Euclidean absolute-value quotient map $\mathbb{R} \to \{y : \mathbb{R} // 0 \le y\}$ given
by $x \mapsto |x|$. -/
@[expose]
noncomputable def realAbsQuotientMap (x : ℝ) : {y : ℝ // 0 ≤ y} :=
  ⟨|x|, abs_nonneg x⟩

/-- Explicit function-level unfolding of `PaperLib.MulAction.realAbsQuotientMap`. -/
lemma realAbsQuotientMap_def :
    realAbsQuotientMap = fun x : ℝ ↦ (⟨|x|, abs_nonneg x⟩ : {y : ℝ // 0 ≤ y}) :=
  rfl

/-- Underlying real value of `PaperLib.MulAction.realAbsQuotientMap x`. -/
@[simp, grind =]
lemma coe_realAbsQuotientMap (x : ℝ) :
    (realAbsQuotientMap x : ℝ) = |x| :=
  rfl

/-- The orbit-collapsing clamped absolute-value map
$\mathbb{R} \to \{y : \mathbb{R} // 0 \le y\}$ given by $x \mapsto \max(|x| - 1, 0)$. -/
@[expose]
noncomputable def clampedAbsQuotientMap (x : ℝ) : {y : ℝ // 0 ≤ y} :=
  ⟨max (|x| - 1) 0, le_max_right _ _⟩

/-- Explicit function-level unfolding of `PaperLib.MulAction.clampedAbsQuotientMap`. -/
lemma clampedAbsQuotientMap_def :
    clampedAbsQuotientMap =
      fun x : ℝ ↦ (⟨max (|x| - 1) 0, le_max_right _ _⟩ : {y : ℝ // 0 ≤ y}) :=
  rfl

/-- Underlying real value of `PaperLib.MulAction.clampedAbsQuotientMap x`. -/
@[simp, grind =]
lemma coe_clampedAbsQuotientMap (x : ℝ) :
    (clampedAbsQuotientMap x : ℝ) = max (|x| - 1) 0 :=
  rfl

/-- `PaperLib.MulAction.realAbsQuotientMap` is continuous. -/
lemma continuous_realAbsQuotientMap : Continuous realAbsQuotientMap :=
  continuous_abs.subtype_mk fun x ↦ abs_nonneg x

/-- `PaperLib.MulAction.realAbsQuotientMap` is a closed map onto $\{y : \mathbb{R} // 0 \le y\}$. -/
theorem isClosedMap_realAbsQuotientMap : IsClosedMap realAbsQuotientMap := by
  intro F hF
  have hEq : realAbsQuotientMap '' F = Subtype.val ⁻¹' (F ∪ Neg.neg ⁻¹' F) := by
    ext ⟨y, hy⟩
    simp only [Set.mem_image, Subtype.ext_iff, coe_realAbsQuotientMap, Set.mem_preimage,
      Set.mem_union]
    constructor
    · rintro ⟨x, hx, hxy⟩
      rcases abs_cases x with ⟨habs, _⟩ | ⟨hneg, _⟩
      · refine Or.inl ?_
        have hyx : y = x := hxy.symm.trans habs
        exact hyx ▸ hx
      · refine Or.inr ?_
        have hnx : -y = x := by
          rw [← hxy, hneg, neg_neg]
        exact hnx ▸ hx
    · rintro (hyF | hnyF)
      · exact ⟨y, hyF, abs_of_nonneg hy⟩
      · exact ⟨-y, hnyF, by rw [abs_neg, abs_of_nonneg hy]⟩
  rw [hEq]
  exact (hF.union (hF.preimage continuous_neg)).preimage continuous_subtypeVal

/-- `PaperLib.MulAction.realAbsQuotientMap` is a topological quotient map. -/
theorem isQuotientMap_realAbsQuotientMap : _root_.Topology.IsQuotientMap realAbsQuotientMap :=
  isClosedMap_realAbsQuotientMap.isQuotientMap continuous_realAbsQuotientMap fun ⟨y, hy⟩ ↦
    ⟨y, Subtype.ext (abs_of_nonneg hy)⟩

/-- `PaperLib.MulAction.realAbsQuotientMap` is invariant under the sign action of
$\mathbb{Z}^\times$ on $\mathbb{R}$. -/
lemma isInvariantMap_realAbsQuotientMap : IsInvariantMap ℤˣ realAbsQuotientMap := by
  intro u x
  apply Subtype.ext
  rw [coe_realAbsQuotientMap, coe_realAbsQuotientMap]
  rcases orbitRel_intUnits_iff.mp (mem_orbit x u) with h | h
  · rw [h]
  · rw [h, abs_neg]

/-- For the sign action of $\mathbb{Z}^\times$ on $\mathbb{R}$,
`PaperLib.MulAction.realAbsQuotientMap` is a geometric quotient. -/
theorem isGeometricQuotient_realAbsQuotientMap :
    IsGeometricQuotient ℤˣ realAbsQuotientMap := by
  refine isGeometricQuotient_iff.mpr ⟨fun ⟨y, hy⟩ ↦ ⟨y, Subtype.ext (abs_of_nonneg hy)⟩,
    fun x₁ x₂ ↦ ?_⟩
  rw [Subtype.ext_iff, coe_realAbsQuotientMap, coe_realAbsQuotientMap, abs_eq_abs]
  exact orbitRel_intUnits_iff.symm

/-- For the sign action of $\mathbb{Z}^\times$ on $\mathbb{R}$,
`PaperLib.MulAction.realAbsQuotientMap` is a set-theoretic categorical quotient. -/
theorem isSetCategoricalQuotient_realAbsQuotientMap :
    IsSetCategoricalQuotient ℤˣ realAbsQuotientMap :=
  isGeometricQuotient_realAbsQuotientMap.isSetCategoricalQuotient

/-- For the sign action of $\mathbb{Z}^\times$ on $\mathbb{R}$,
`PaperLib.MulAction.realAbsQuotientMap` is a good quotient. -/
theorem isGoodQuotient_realAbsQuotientMap :
    IsGoodQuotient ℤˣ realAbsQuotientMap := by
  have hgeom := isGeometricQuotient_realAbsQuotientMap
  refine ⟨continuous_realAbsQuotientMap, isInvariantMap_realAbsQuotientMap, hgeom.surjective,
    fun W hWc _ ↦ isClosedMap_realAbsQuotientMap W hWc,
    fun W₁ W₂ _ _ hW₁inv _ hdisj ↦ ?_⟩
  have hW₁sat : IsSaturated realAbsQuotientMap W₁ :=
    isSaturated_iff_preimage_image_eq.mpr (hgeom.preimage_image_eq_of_isInvariantSet hW₁inv)
  exact hW₁sat.disjoint_image_iff.mpr hdisj

/-- Every $\mathbb{Z}^\times$-orbit $\{x, -x\} \subseteq \mathbb{R}$ is closed in Euclidean
$\mathbb{R}$. -/
lemma isClosed_orbit_intUnits_real (x : ℝ) : IsClosed (orbit ℤˣ x) := by
  have hEq : orbit ℤˣ x = {x} ∪ {-x} := by
    ext y
    change orbitRel ℤˣ ℝ y x ↔ y ∈ ({x} : Set ℝ) ∪ {-x}
    rw [orbitRel_intUnits_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_singleton_iff]
  rw [hEq]
  exact isClosed_singleton.union isClosed_singleton

/-- Canonical homeomorphism $\mathbb{R}/\mathbb{Z}^\times \simeq_t \{y : \mathbb{R} // 0 \le y\}$
induced by `PaperLib.MulAction.realAbsQuotientMap`. -/
noncomputable def realAbsOrbitHomeomorph :
    orbitRel.Quotient ℤˣ ℝ ≃ₜ {y : ℝ // 0 ≤ y} :=
  isGeometricQuotient_realAbsQuotientMap.orbitHomeomorph isQuotientMap_realAbsQuotientMap

/-- Evaluating `PaperLib.MulAction.realAbsOrbitHomeomorph` on the orbit class
$\llbracket x \rrbracket$ yields `realAbsQuotientMap x`. -/
@[simp, grind =]
lemma realAbsOrbitHomeomorph_mk (x : ℝ) :
    realAbsOrbitHomeomorph ⟦x⟧ = realAbsQuotientMap x :=
  isGeometricQuotient_realAbsQuotientMap.orbitHomeomorph_mk isQuotientMap_realAbsQuotientMap x

/-- Evaluating the inverse of `PaperLib.MulAction.realAbsOrbitHomeomorph` at
`realAbsQuotientMap x` yields the orbit class $\llbracket x \rrbracket$. -/
@[simp]
lemma realAbsOrbitHomeomorph_symm_apply (x : ℝ) :
    realAbsOrbitHomeomorph.symm (realAbsQuotientMap x) = ⟦x⟧ :=
  isGeometricQuotient_realAbsQuotientMap.orbitHomeomorph_symm_apply
    isQuotientMap_realAbsQuotientMap x

/-- On $\mathbb{R}$, the $\mathbb{Z}^\times$-orbit $\{\pm 1\}$ of $1$ is a
$\mathbb{Z}^\times$-invariant subset. -/
lemma isInvariantSet_orbit_one_intUnits_real :
    IsInvariantSet ℤˣ (orbit ℤˣ (1 : ℝ)) :=
  isInvariantSet_orbit (1 : ℝ)

/-- On $\mathbb{R}$, the singleton $\{1\}$ is not invariant under the sign action of
$\mathbb{Z}^\times = \{\pm 1\}$. -/
theorem not_isInvariantSet_singleton_one_intUnits_real :
    ¬ IsInvariantSet ℤˣ ({(1 : ℝ)} : Set ℝ) := by
  intro hinv
  have hmem : (-1 : ℤˣ) • (1 : ℝ) ∈ ({(1 : ℝ)} : Set ℝ) :=
    hinv.smul_mem (-1) (Set.mem_singleton (1 : ℝ))
  have heq : (-1 : ℝ) = 1 := by
    simpa [Units.smul_def] using hmem
  have hlt : (-1 : ℝ) < 1 := neg_lt_self zero_lt_one
  exact hlt.ne heq

/-- `PaperLib.MulAction.clampedAbsQuotientMap` is continuous. -/
lemma continuous_clampedAbsQuotientMap : Continuous clampedAbsQuotientMap :=
  ((continuous_abs.sub continuous_const).max continuous_const).subtype_mk fun _ ↦ le_max_right _ _

/-- `PaperLib.MulAction.clampedAbsQuotientMap` is surjective onto
$\{y : \mathbb{R} // 0 \le y\}$. -/
lemma surjective_clampedAbsQuotientMap : Function.Surjective clampedAbsQuotientMap := by
  rintro ⟨y, hy⟩
  refine ⟨y + 1, Subtype.ext ?_⟩
  have hy1 : 0 ≤ y + 1 := add_nonneg hy zero_le_one
  rw [coe_clampedAbsQuotientMap, abs_of_nonneg hy1, add_sub_cancel_right, max_eq_left hy]

/-- `PaperLib.MulAction.clampedAbsQuotientMap` is invariant under the sign action of
$\mathbb{Z}^\times$ on $\mathbb{R}$. -/
lemma isInvariantMap_clampedAbsQuotientMap : IsInvariantMap ℤˣ clampedAbsQuotientMap := by
  intro u x
  apply Subtype.ext
  rw [coe_clampedAbsQuotientMap, coe_clampedAbsQuotientMap]
  rcases orbitRel_intUnits_iff.mp (mem_orbit x u) with h | h
  · rw [h]
  · rw [h, abs_neg]

/-- `PaperLib.MulAction.clampedAbsQuotientMap` is not a good quotient for the sign action of
$\mathbb{Z}^\times$ on $\mathbb{R}$, since it collapses the disjoint $\mathbb{Z}^\times$-invariant
closed orbits of $1$ and $0$ onto $0$. -/
theorem not_isGoodQuotient_clampedAbsQuotientMap :
    ¬ IsGoodQuotient ℤˣ clampedAbsQuotientMap := by
  intro hgood
  have hdisj_orb : Disjoint (orbit ℤˣ (1 : ℝ)) (orbit ℤˣ (0 : ℝ)) := by
    refine Set.disjoint_left.mpr fun x hx1 hx0 ↦ ?_
    have h1 : x = 1 ∨ x = -1 := orbitRel_intUnits_iff.mp hx1
    have h0 : x = 0 ∨ x = -0 := orbitRel_intUnits_iff.mp hx0
    rcases h1 with rfl | rfl <;> rcases h0 with h | h
    · exact one_ne_zero h
    · exact one_ne_zero (by simpa only [neg_zero] using h)
    · exact neg_ne_zero.mpr one_ne_zero h
    · exact neg_ne_zero.mpr one_ne_zero (by simpa only [neg_zero] using h)
  have hdisj_img :=
    hgood.disjoint_image (isClosed_orbit_intUnits_real 1) (isClosed_orbit_intUnits_real 0)
      (isInvariantSet_orbit 1) (isInvariantSet_orbit 0) hdisj_orb
  have h1 : clampedAbsQuotientMap 1 = ⟨0, le_rfl⟩ := by
    apply Subtype.ext
    rw [coe_clampedAbsQuotientMap, abs_one, sub_self, max_self]
  have h0 : clampedAbsQuotientMap 0 = ⟨0, le_rfl⟩ := by
    apply Subtype.ext
    rw [coe_clampedAbsQuotientMap, abs_zero, zero_sub, max_eq_right (neg_nonpos.mpr zero_le_one)]
  exact Set.disjoint_left.mp hdisj_img ⟨1, mem_orbit_self 1, h1⟩ ⟨0, mem_orbit_self 0, h0⟩

/-- `PaperLib.MulAction.clampedAbsQuotientMap` is not a geometric quotient for the sign action of
$\mathbb{Z}^\times$ on $\mathbb{R}$. -/
theorem not_isGeometricQuotient_clampedAbsQuotientMap :
    ¬ IsGeometricQuotient ℤˣ clampedAbsQuotientMap := by
  intro hgeom
  have h01 : clampedAbsQuotientMap 1 = clampedAbsQuotientMap 0 := by
    apply Subtype.ext
    rw [coe_clampedAbsQuotientMap, coe_clampedAbsQuotientMap, abs_one, sub_self, max_self,
      abs_zero, zero_sub, max_eq_right (neg_nonpos.mpr zero_le_one)]
  have horb : (1 : ℝ) ∈ orbit ℤˣ (0 : ℝ) := hgeom.eq_iff_mem_orbit.mp h01
  rcases orbitRel_intUnits_iff.mp horb with h | h
  · exact one_ne_zero h
  · exact one_ne_zero (by simpa only [neg_zero] using h)

/-- `PaperLib.MulAction.clampedAbsQuotientMap` is not a set-theoretic categorical quotient for the
sign action of $\mathbb{Z}^\times$ on $\mathbb{R}$. -/
theorem not_isSetCategoricalQuotient_clampedAbsQuotientMap :
    ¬ IsSetCategoricalQuotient ℤˣ clampedAbsQuotientMap :=
  mt IsSetCategoricalQuotient.isGeometricQuotient not_isGeometricQuotient_clampedAbsQuotientMap

private lemma nontrivial_intUnits : Nontrivial ℤˣ :=
  ⟨1, -1, by decide⟩

private lemma nontrivial_nonnegReal : Nontrivial {y : ℝ // 0 ≤ y} :=
  ⟨⟨0, le_rfl⟩, ⟨1, zero_le_one⟩, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩

/-- Positive non-vacuity witness for `PaperLib.MulAction.IsGoodQuotient`: there exist a nontrivial
group $G$ acting on a nontrivial topological space $X$, a nontrivial topological space $Y$, and a
good quotient $\pi : X \to Y$. -/
theorem exists_nontrivial_isGoodQuotient :
    ∃ (G X Y : Type) (instG : Group G) (instAct : MulAction G X)
      (tX : TopologicalSpace X) (tY : TopologicalSpace Y) (π : X → Y),
      Nontrivial G ∧ Nontrivial X ∧ Nontrivial Y ∧
        @IsGoodQuotient G X Y instG instAct tX tY π :=
  ⟨ℤˣ, ℝ, {y : ℝ // 0 ≤ y}, inferInstance, inferInstance, inferInstance, inferInstance,
    realAbsQuotientMap, nontrivial_intUnits, inferInstance, nontrivial_nonnegReal,
    isGoodQuotient_realAbsQuotientMap⟩

/-- Negative non-tautology witness for `PaperLib.MulAction.IsGoodQuotient`: there exist a nontrivial
group $G$ acting on a nontrivial topological space $X$, a nontrivial topological space $Y$, and a
continuous surjective $G$-invariant map $\pi : X \to Y$ that is not a good quotient. -/
theorem exists_nontrivial_not_isGoodQuotient :
    ∃ (G X Y : Type) (instG : Group G) (instAct : MulAction G X)
      (tX : TopologicalSpace X) (tY : TopologicalSpace Y) (π : X → Y),
      Nontrivial G ∧ Nontrivial X ∧ Nontrivial Y ∧
        @Continuous X Y tX tY π ∧ @Function.Surjective X Y π ∧
        @IsInvariantMap G X Y instAct.toSMul π ∧
        ¬ @IsGoodQuotient G X Y instG instAct tX tY π :=
  ⟨ℤˣ, ℝ, {y : ℝ // 0 ≤ y}, inferInstance, inferInstance, inferInstance, inferInstance,
    clampedAbsQuotientMap, nontrivial_intUnits, inferInstance, nontrivial_nonnegReal,
    continuous_clampedAbsQuotientMap, surjective_clampedAbsQuotientMap,
    isInvariantMap_clampedAbsQuotientMap, not_isGoodQuotient_clampedAbsQuotientMap⟩

end EuclideanReflectionWitnesses

section GoodQuotientDescent

section UniversalFactorization

variable {G X Y Z : Type*} [Group G] [MulAction G X]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [T1Space Z]
  {π : X → Y}

/-- Along a good quotient $\pi : X \to Y$, every continuous $G$-invariant map $f : X \to Z$ into a
$T_1$ topological space $Z$ is constant on the fibers of $\pi$. -/
theorem IsGoodQuotient.factorsThrough_of_t1Space (hπ : IsGoodQuotient G π) {f : X → Z}
    (hf_cont : Continuous f) (hf_inv : IsInvariantMap G f) :
    Function.FactorsThrough f π := by
  intro x₁ x₂ hπeq
  by_contra hne
  have hW₁_closed : IsClosed (f ⁻¹' {f x₁}) := isClosed_singleton.preimage hf_cont
  have hW₂_closed : IsClosed (f ⁻¹' {f x₂}) := isClosed_singleton.preimage hf_cont
  have hW₁_inv : IsInvariantSet G (f ⁻¹' {f x₁}) := hf_inv.isInvariantSet_preimage {f x₁}
  have hW₂_inv : IsInvariantSet G (f ⁻¹' {f x₂}) := hf_inv.isInvariantSet_preimage {f x₂}
  have hdisj : Disjoint (f ⁻¹' {f x₁}) (f ⁻¹' {f x₂}) := by
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
    exact (Set.mem_singleton_iff.mp hx₁).symm.trans (Set.mem_singleton_iff.mp hx₂)
  have hdisj_img := hπ.disjoint_image hW₁_closed hW₂_closed hW₁_inv hW₂_inv hdisj
  exact Set.disjoint_left.mp hdisj_img ⟨x₁, Set.mem_singleton (f x₁), rfl⟩
    ⟨x₂, Set.mem_singleton (f x₂), hπeq.symm⟩

/-- Universal continuous descent of a continuous $G$-invariant map $f : C(X, Z)$ into a $T_1$
topological space $Z$ along a good quotient $\pi : X \to Y$. -/
noncomputable def IsGoodQuotient.descend (hπ : IsGoodQuotient G π) (f : C(X, Z))
    (hf_inv : IsInvariantMap G f) : C(Y, Z) :=
  _root_.Topology.IsQuotientMap.lift (f := ⟨π, hπ.continuous⟩) hπ.isQuotientMap f
    (hπ.factorsThrough_of_t1Space f.continuous hf_inv)

/-- Explicit equational unfolding of `PaperLib.MulAction.IsGoodQuotient.descend`. -/
lemma IsGoodQuotient.descend_def (hπ : IsGoodQuotient G π) (f : C(X, Z))
    (hf_inv : IsInvariantMap G f) :
    hπ.descend f hf_inv =
      _root_.Topology.IsQuotientMap.lift (f := ⟨π, hπ.continuous⟩) hπ.isQuotientMap f
        (hπ.factorsThrough_of_t1Space f.continuous hf_inv) := by
  rfl

/-- Evaluating `PaperLib.MulAction.IsGoodQuotient.descend` at $\pi(x)$ recovers $f(x)$. -/
@[simp]
lemma IsGoodQuotient.descend_apply (hπ : IsGoodQuotient G π) (f : C(X, Z))
    (hf_inv : IsInvariantMap G f) (x : X) :
    hπ.descend f hf_inv (π x) = f x := by
  have hcomp : (hπ.descend f hf_inv).comp ⟨π, hπ.continuous⟩ = f :=
    _root_.Topology.IsQuotientMap.lift_comp (f := ⟨π, hπ.continuous⟩) hπ.isQuotientMap f
      (hπ.factorsThrough_of_t1Space f.continuous hf_inv)
  exact DFunLike.congr_fun hcomp x

/-- Composing the underlying function of `PaperLib.MulAction.IsGoodQuotient.descend` with $\pi$
recovers $f$. -/
@[simp]
lemma IsGoodQuotient.coe_descend_comp (hπ : IsGoodQuotient G π) (f : C(X, Z))
    (hf_inv : IsInvariantMap G f) :
    (hπ.descend f hf_inv : Y → Z) ∘ π = f :=
  funext (hπ.descend_apply f hf_inv)

/-- A bundled continuous map $h : C(Y, Z)$ equals `hπ.descend f hf_inv` if and only if
$h(\pi(x)) = f(x)$ for all $x \in X$. -/
lemma IsGoodQuotient.eq_descend_iff (hπ : IsGoodQuotient G π) (f : C(X, Z))
    (hf_inv : IsInvariantMap G f) {h : C(Y, Z)} :
    h = hπ.descend f hf_inv ↔ ∀ x : X, h (π x) = f x := by
  constructor
  · rintro rfl x
    exact hπ.descend_apply f hf_inv x
  · intro hh
    ext y
    obtain ⟨x, rfl⟩ := hπ.surjective y
    rw [hh x, hπ.descend_apply]

/-- Every continuous $G$-invariant map $f : X \to Z$ into a $T_1$ space $Z$ factors through a good
quotient $\pi : X \to Y$ via a unique bundled continuous map $h : C(Y, Z)$. -/
theorem IsGoodQuotient.existsUnique_continuous_factor (hπ : IsGoodQuotient G π) {f : X → Z}
    (hf_cont : Continuous f) (hf_inv : IsInvariantMap G f) :
    ∃! h : C(Y, Z), ∀ x : X, h (π x) = f x := by
  let fC : C(X, Z) := ⟨f, hf_cont⟩
  exact ⟨hπ.descend fC hf_inv, hπ.descend_apply fC hf_inv,
    fun h hh ↦ (hπ.eq_descend_iff fC hf_inv).mpr hh⟩

/-- Every continuous $G$-invariant map $f : X \to Z$ into a $T_1$ space $Z$ factors through a good
quotient $\pi : X \to Y$ via a unique continuous map $h : Y \to Z$ satisfying $h \circ \pi = f$. -/
theorem IsGoodQuotient.existsUnique_factor_of_t1Space (hπ : IsGoodQuotient G π) {f : X → Z}
    (hf_cont : Continuous f) (hf_inv : IsInvariantMap G f) :
    ∃! h : Y → Z, h ∘ π = f ∧ Continuous h := by
  let fC : C(X, Z) := ⟨f, hf_cont⟩
  refine ⟨hπ.descend fC hf_inv, ⟨hπ.coe_descend_comp fC hf_inv, (hπ.descend fC hf_inv).continuous⟩,
    fun h ⟨hcomp, _⟩ ↦ ?_⟩
  ext y
  obtain ⟨x, rfl⟩ := hπ.surjective y
  exact (congrFun hcomp x).trans (hπ.descend_apply fC hf_inv x).symm

/-- Every continuous $G$-invariant map $f : X \to Z$ into a $T_1$ space $Z$ factors through a good
quotient $\pi : X \to Y$ via a map $h : Y \to Z$ that is unique among all set-theoretic maps
$Y \to Z$ satisfying $h \circ \pi = f$. -/
theorem IsGoodQuotient.existsUnique_map_factor_of_t1Space (hπ : IsGoodQuotient G π) {f : X → Z}
    (hf_cont : Continuous f) (hf_inv : IsInvariantMap G f) :
    ∃! h : Y → Z, h ∘ π = f := by
  let fC : C(X, Z) := ⟨f, hf_cont⟩
  refine ⟨hπ.descend fC hf_inv, hπ.coe_descend_comp fC hf_inv, fun h hcomp ↦ ?_⟩
  ext y
  obtain ⟨x, rfl⟩ := hπ.surjective y
  exact (congrFun hcomp x).trans (hπ.descend_apply fC hf_inv x).symm

end UniversalFactorization

section UniquenessOfGoodQuotients

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]

/-- Mutual continuous descents between two good quotients $\pi_1 : X \to Y_1$ and
$\pi_2 : X \to Y_2$ onto $T_1$ spaces compose to the identity on $Y_1$. -/
lemma goodQuotient_descend_leftInverse {Y₁ Y₂ : Type*} [TopologicalSpace Y₁]
    [TopologicalSpace Y₂] [T1Space Y₁] [T1Space Y₂] {π₁ : X → Y₁} {π₂ : X → Y₂}
    (h₁ : IsGoodQuotient G π₁) (h₂ : IsGoodQuotient G π₂) :
    Function.LeftInverse
      (h₂.descend ⟨π₁, h₁.continuous⟩ h₁.isInvariantMap)
      (h₁.descend ⟨π₂, h₂.continuous⟩ h₂.isInvariantMap) := by
  intro y₁
  obtain ⟨x, rfl⟩ := h₁.surjective y₁
  rw [h₁.descend_apply]
  exact h₂.descend_apply ⟨π₁, h₁.continuous⟩ h₁.isInvariantMap x

/-- Canonical homeomorphism $Y_1 \simeq_t Y_2$ relating any two good quotients $\pi_1 : X \to Y_1$
and $\pi_2 : X \to Y_2$ onto $T_1$ topological spaces for the same $G$-action on $X$. -/
noncomputable def goodQuotientHomeomorph {Y₁ Y₂ : Type*} [TopologicalSpace Y₁]
    [TopologicalSpace Y₂] [T1Space Y₁] [T1Space Y₂] {π₁ : X → Y₁} {π₂ : X → Y₂}
    (h₁ : IsGoodQuotient G π₁) (h₂ : IsGoodQuotient G π₂) : Y₁ ≃ₜ Y₂ where
  toFun := h₁.descend ⟨π₂, h₂.continuous⟩ h₂.isInvariantMap
  invFun := h₂.descend ⟨π₁, h₁.continuous⟩ h₁.isInvariantMap
  left_inv := goodQuotient_descend_leftInverse h₁ h₂
  right_inv := goodQuotient_descend_leftInverse h₂ h₁
  continuous_toFun := (h₁.descend ⟨π₂, h₂.continuous⟩ h₂.isInvariantMap).continuous
  continuous_invFun := (h₂.descend ⟨π₁, h₁.continuous⟩ h₁.isInvariantMap).continuous

/-- `PaperLib.MulAction.goodQuotientHomeomorph` intertwines $\pi_1$ with $\pi_2$. -/
@[simp]
lemma goodQuotientHomeomorph_apply {Y₁ Y₂ : Type*} [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    [T1Space Y₁] [T1Space Y₂] {π₁ : X → Y₁} {π₂ : X → Y₂}
    (h₁ : IsGoodQuotient G π₁) (h₂ : IsGoodQuotient G π₂) (x : X) :
    goodQuotientHomeomorph h₁ h₂ (π₁ x) = π₂ x :=
  h₁.descend_apply ⟨π₂, h₂.continuous⟩ h₂.isInvariantMap x

/-- The inverse of `PaperLib.MulAction.goodQuotientHomeomorph` intertwines $\pi_2$ with
$\pi_1$. -/
@[simp]
lemma goodQuotientHomeomorph_symm_apply {Y₁ Y₂ : Type*} [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    [T1Space Y₁] [T1Space Y₂] {π₁ : X → Y₁} {π₂ : X → Y₂}
    (h₁ : IsGoodQuotient G π₁) (h₂ : IsGoodQuotient G π₂) (x : X) :
    (goodQuotientHomeomorph h₁ h₂).symm (π₂ x) = π₁ x :=
  h₂.descend_apply ⟨π₁, h₁.continuous⟩ h₁.isInvariantMap x

/-- Any two good quotients $\pi_1 : X \to Y_1$ and $\pi_2 : X \to Y_2$ onto $T_1$ spaces are
related by a unique homeomorphism $e : Y_1 \simeq_t Y_2$ satisfying $e(\pi_1(x)) = \pi_2(x)$ for
all $x \in X$. -/
theorem existsUnique_goodQuotientHomeomorph {Y₁ Y₂ : Type*} [TopologicalSpace Y₁]
    [TopologicalSpace Y₂] [T1Space Y₁] [T1Space Y₂] {π₁ : X → Y₁} {π₂ : X → Y₂}
    (h₁ : IsGoodQuotient G π₁) (h₂ : IsGoodQuotient G π₂) :
    ∃! e : Y₁ ≃ₜ Y₂, ∀ x : X, e (π₁ x) = π₂ x := by
  refine ⟨goodQuotientHomeomorph h₁ h₂, goodQuotientHomeomorph_apply h₁ h₂, fun e he ↦ ?_⟩
  ext y₁
  obtain ⟨x, rfl⟩ := h₁.surjective y₁
  exact (he x).trans (goodQuotientHomeomorph_apply h₁ h₂ x).symm

/-- The canonical homeomorphism of a good quotient onto a $T_1$ space with itself is the identity
homeomorphism. -/
@[simp]
lemma goodQuotientHomeomorph_refl {Y : Type*} [TopologicalSpace Y] [T1Space Y] {π : X → Y}
    (h : IsGoodQuotient G π) :
    goodQuotientHomeomorph h h = Homeomorph.refl Y :=
  ((existsUnique_goodQuotientHomeomorph h h).unique
    (fun x ↦ congrFun (Homeomorph.refl_apply Y) (π x)) (goodQuotientHomeomorph_apply h h)).symm

/-- Inverting `PaperLib.MulAction.goodQuotientHomeomorph` swaps the two good quotients. -/
lemma goodQuotientHomeomorph_symm {Y₁ Y₂ : Type*} [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    [T1Space Y₁] [T1Space Y₂] {π₁ : X → Y₁} {π₂ : X → Y₂}
    (h₁ : IsGoodQuotient G π₁) (h₂ : IsGoodQuotient G π₂) :
    (goodQuotientHomeomorph h₁ h₂).symm = goodQuotientHomeomorph h₂ h₁ := by
  rfl

/-- Composing canonical homeomorphisms between three good quotients onto $T_1$ spaces yields the
canonical homeomorphism from the first to the third. -/
lemma goodQuotientHomeomorph_trans {Y₁ Y₂ Y₃ : Type*} [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    [TopologicalSpace Y₃] [T1Space Y₁] [T1Space Y₂] [T1Space Y₃]
    {π₁ : X → Y₁} {π₂ : X → Y₂} {π₃ : X → Y₃}
    (h₁ : IsGoodQuotient G π₁) (h₂ : IsGoodQuotient G π₂) (h₃ : IsGoodQuotient G π₃) :
    (goodQuotientHomeomorph h₁ h₂).trans (goodQuotientHomeomorph h₂ h₃) =
      goodQuotientHomeomorph h₁ h₃ :=
  (existsUnique_goodQuotientHomeomorph h₁ h₃).unique
    (fun x ↦ by simp) (goodQuotientHomeomorph_apply h₁ h₃)

end UniquenessOfGoodQuotients

end GoodQuotientDescent

section SierpinskiCounterexample

private lemma false_mem_of_isClosed_nonempty_prop {W : Set Prop}
    (hW : IsClosed W) (hne : W.Nonempty) :
    False ∈ W := by
  by_contra hF
  have hW_univ : Wᶜ = Set.univ := by
    have hmem : Wᶜ ∈ nhds False := hW.isOpen_compl.mem_nhds hF
    rwa [nhds_false, Filter.mem_top] at hmem
  obtain ⟨x, hx⟩ := hne
  exact (hW_univ.symm ▸ Set.mem_univ x) hx

/-- Mathlib's two-point Sierpiński space `Prop` (`sierpinskiSpace`) is not a $T_1$ space, because
the singleton `{True}` is not closed. -/
theorem not_t1Space_sierpinski : ¬ T1Space Prop := by
  intro ht1
  have hclosed : IsClosed ({True} : Set Prop) := isClosed_singleton
  have hF : False ∈ ({True} : Set Prop) :=
    false_mem_of_isClosed_nonempty_prop hclosed (Set.singleton_nonempty True)
  exact (Set.mem_singleton_iff.mp hF).symm ▸ trivial

/-- Under the trivial `PUnit`-action on Mathlib's Sierpiński space `Prop`, the constant map onto
`PUnit` is a good quotient, because every nonempty closed subset of `Prop` contains `False` and
hence no two nonempty closed subsets are disjoint. -/
theorem isGoodQuotient_sierpinski_punit :
    IsGoodQuotient PUnit (Function.const Prop PUnit.unit) := by
  refine ⟨continuous_const, isInvariantMap_const PUnit.unit, fun ⟨⟩ ↦ ⟨False, rfl⟩,
    fun _ _ _ ↦ isClosed_discrete _, fun W₁ W₂ hW₁ hW₂ _ _ hdisj ↦ ?_⟩
  rcases W₁.eq_empty_or_nonempty with rfl | hne₁
  · simp
  · rcases W₂.eq_empty_or_nonempty with rfl | hne₂
    · simp
    · exact False.elim (Set.disjoint_left.mp hdisj
        (false_mem_of_isClosed_nonempty_prop hW₁ hne₁)
        (false_mem_of_isClosed_nonempty_prop hW₂ hne₂))

/-- Under the trivial `PUnit`-action on Mathlib's Sierpiński space `Prop`, the identity map is a
good quotient. -/
theorem isGoodQuotient_sierpinski_id :
    IsGoodQuotient PUnit (id : Prop → Prop) := by
  refine ⟨continuous_id, fun _ _ ↦ rfl, Function.surjective_id,
    fun W hWc _ ↦ by simpa only [Set.image_id] using hWc,
    fun W₁ W₂ _ _ _ _ hdisj ↦ by simpa only [Set.image_id] using hdisj⟩

/-- The continuous `PUnit`-invariant identity map on Mathlib's Sierpiński space `Prop` does not
factor through the good quotient `Function.const Prop PUnit.unit`, demonstrating that the
`T1Space Z` hypothesis in universal good-quotient descent cannot be omitted. -/
theorem not_exists_factor_sierpinski_id :
    ¬ ∃ h : PUnit → Prop,
      h ∘ Function.const Prop PUnit.unit = (id : Prop → Prop) := by
  rintro ⟨h, hh⟩
  have hF : h PUnit.unit = False := congrFun hh False
  have hT : h PUnit.unit = True := congrFun hh True
  exact (hF.symm.trans hT).symm ▸ trivial

/-- Mathlib's Sierpiński space `Prop` and `PUnit` admit no homeomorphism, demonstrating that the
`T1Space` target hypotheses in good-quotient uniqueness cannot be omitted even though both `id` and
`Function.const Prop PUnit.unit` are good quotients for the trivial `PUnit`-action. -/
theorem isEmpty_sierpinski_homeomorph_punit :
    IsEmpty (Prop ≃ₜ PUnit) :=
  ⟨fun e ↦ (e.injective (Subsingleton.elim (e False) (e True))).symm ▸ trivial⟩

end SierpinskiCounterexample

end PaperLib.MulAction
