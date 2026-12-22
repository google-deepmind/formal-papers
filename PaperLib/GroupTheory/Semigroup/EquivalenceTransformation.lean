module

public import PaperLib.GroupTheory.Semigroup.GreenRelations
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Setoid.Partition

import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Equivalence-Preserving Transformation Monoids

This module develops the general theory of equivalence-preserving transformation monoids on an
arbitrary type $X$ equipped with an equivalence relation $E : \mathrm{Setoid}\ X$, using the
canonical opposite endomorphism monoid `(Function.End X)ᵐᵒᵖ` so that multiplication follows
diagram order $(\alpha \beta)(x) = \beta(\alpha(x))$.

We introduce the equivalence-preserving transformation monoid $T_E(X)$
(`Semigroup.equivPreserving`), its double-direction submonoid $T_{E^*}(X)$
(`Semigroup.doubleEquivPreserving`), its regular part $\mathrm{Reg}(T_{E^*}(X))$
(`Semigroup.regDoubleEquivPreserving`), and the uniform equivalence predicate `Setoid.IsUniform`.
We establish:

- The characterization of the group of units $G_E(X)$ of $T_E(X)$ as
  $T_{E^*}(X) \cap \mathrm{Sym}(X)$ and as the permutations mapping every $E$-class onto an
  $E$-class.
- Pei's characterization of von Neumann regular elements in $T_E(X)$ and Pei's global regularity
  theorem: $T_E(X)$ is regular if and only if $E = \bot$ or $E = \top$.
- The Deng–Zeng–Xu, Chen–Liu–Wang, and Sangkhanan characterizations of regular elements of
  $T_{E^*}(X)$ via nonempty class intersections, $E$-class preimages, and bijectivity of the
  induced quotient map; the finiteness criterion that $T_{E^*}(X)$ is regular iff $X / E$ is finite;
  and the regularity of the submonoid $\mathrm{Reg}(T_{E^*}(X))$ containing $G_E(X)$.
- Concrete non-vacuity and sharpness witnesses on `Fin 4`, `ℕ`, and `Fin 3`.

## Main declarations

- `Semigroup.equivPreserving`, `Semigroup.equivPreservingFun`, `Semigroup.mkEquivPreserving`,
  `Semigroup.equivPreservingQuotMap`, `Setoid.IsUniform`, `Setoid.isUniform_iff_cardinal_eq`,
  `Setoid.isUniform_iff_ncard_eq`: the equivalence-preserving monoid $T_E(X)$, evaluation and
  quotient-map API, and uniform equivalence relations.
- `Semigroup.doubleEquivPreserving`, `Semigroup.mem_doubleEquivPreserving_iff_quotMap_injective`:
  the double-direction equivalence-preserving submonoid $T_{E^*}(X)$.
- `Semigroup.isUnit_equivPreserving_iff_double_and_bijective`,
  `Semigroup.isUnit_equivPreserving_iff_bijective_and_image_mem_classes`,
  `Semigroup.unitEquivPreservingOfPerm`, `Semigroup.mem_isUnit_submonoid_equivPreserving_iff`:
  characterizations and constructors for the group of units $G_E(X)$.
- `Semigroup.isVonNeumannRegularElem_equivPreserving_iff`,
  `Semigroup.exists_not_isVonNeumannRegularElem_equivPreserving`,
  `Semigroup.isRegular_equivPreserving_iff`: Pei's elementwise and global regularity theorems for
  $T_E(X)$.
- `Semigroup.isVonNeumannRegularElem_doubleEquivPreserving_iff`,
  `Semigroup.isVonNeumannRegularElem_doubleEquivPreserving_iff_preimage_mem_classes`,
  `Semigroup.isVonNeumannRegularElem_doubleEquivPreserving_iff_bijective_quotMap`,
  `Semigroup.isRegular_doubleEquivPreserving_iff_finite_quotient`,
  `Semigroup.regDoubleEquivPreserving`, `Semigroup.isRegular_regDoubleEquivPreserving`,
  `Semigroup.isUnit_submonoid_le_regDoubleEquivPreserving`: regularity in $T_{E^*}(X)$ and the
  regular submonoid $\mathrm{Reg}(T_{E^*}(X))$.
- `Semigroup.fin4TwoBlockSetoid`,
  `Semigroup.exists_isVonNeumannRegularElem_mul_not_regular_fin4TwoBlockSetoid`,
  `Semigroup.natSuccDoubleEquivPreserving`, `Semigroup.fin3NonUniformSetoid`: concrete non-vacuity
  and sharpness witnesses.
-/

@[expose] public section

section UniformSetoid

variable {X : Type*}

/-- An equivalence relation $E$ on $X$ is *uniform* if all of its equivalence classes are
equipotent. -/
def _root_.Setoid.IsUniform (E : Setoid X) : Prop :=
  ∀ ⦃A B : Set X⦄, A ∈ E.classes → B ∈ E.classes → Nonempty (A ≃ B)

/-- Definitional unfolding of `Setoid.IsUniform`. -/
lemma _root_.Setoid.isUniform_def (E : Setoid X) :
    E.IsUniform = ∀ ⦃A B : Set X⦄, A ∈ E.classes → B ∈ E.classes → Nonempty (A ≃ B) := rfl

/-- Simp characterization of `Setoid.IsUniform`. -/
@[simp, grind =] theorem _root_.Setoid.isUniform_iff {E : Setoid X} :
    E.IsUniform ↔ ∀ ⦃A B : Set X⦄, A ∈ E.classes → B ∈ E.classes → Nonempty (A ≃ B) := Iff.rfl

/-- An equivalence relation $E$ on $X$ is uniform iff all $E$-classes have the same cardinality. -/
theorem _root_.Setoid.isUniform_iff_cardinal_eq {E : Setoid X} :
    E.IsUniform ↔
      ∀ ⦃A B : Set X⦄, A ∈ E.classes → B ∈ E.classes → Cardinal.mk A = Cardinal.mk B := by
  simp only [Setoid.isUniform_iff, Cardinal.eq]

/-- On a finite type $X$, an equivalence relation $E$ is uniform iff all $E$-classes have equal
`Set.ncard`. -/
theorem _root_.Setoid.isUniform_iff_ncard_eq [Finite X] {E : Setoid X} :
    E.IsUniform ↔ ∀ ⦃A B : Set X⦄, A ∈ E.classes → B ∈ E.classes → A.ncard = B.ncard := by
  refine ⟨fun h A B hA hB ↦ ?_, fun h A B hA hB ↦ ?_⟩
  · obtain ⟨e⟩ := h hA hB; exact Set.ncard_congr' e
  · have hcard : Nat.card A = Nat.card B := by simpa only [Nat.card_coe_set_eq] using h hA hB
    exact Finite.card_eq.mp hcard

/-- The discrete equivalence relation $\bot$ on any type $X$ is uniform. -/
theorem _root_.Setoid.isUniform_bot : (⊥ : Setoid X).IsUniform := by
  rintro A B ⟨a, rfl⟩ ⟨b, rfl⟩
  exact ⟨⟨fun _ ↦ ⟨b, rfl⟩, fun _ ↦ ⟨a, rfl⟩,
    fun ⟨_, hx⟩ ↦ Subtype.ext hx.symm, fun ⟨_, hy⟩ ↦ Subtype.ext hy.symm⟩⟩

/-- The universal equivalence relation $\top$ on any type $X$ is uniform. -/
theorem _root_.Setoid.isUniform_top : (⊤ : Setoid X).IsUniform := by
  rintro A B ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨Equiv.refl _⟩

end UniformSetoid

namespace Semigroup

section EquivPreservingMonoid

variable {X : Type*}

/-- The monoid $T_E(X)$ of all transformations on $X$ preserving an equivalence relation $E$,
realized as a submonoid of `(Function.End X)ᵐᵒᵖ` with diagram-order composition. -/
def equivPreserving (E : Setoid X) : Submonoid (Function.End X)ᵐᵒᵖ where
  carrier := {α : (Function.End X)ᵐᵒᵖ | ∀ ⦃x y : X⦄, E x y → E (α.unop x) (α.unop y)}
  one_mem' _ _ h := h
  mul_mem' hα hβ _ _ h := hβ (hα h)

/-- Definitional unfolding of `Semigroup.equivPreserving`. -/
lemma equivPreserving_def (E : Setoid X) :
    (equivPreserving E : Set (Function.End X)ᵐᵒᵖ) =
      {α : (Function.End X)ᵐᵒᵖ | ∀ ⦃x y : X⦄, E x y → E (α.unop x) (α.unop y)} := rfl

/-- Membership characterization for `Semigroup.equivPreserving`. -/
@[simp, grind =] theorem mem_equivPreserving_iff {E : Setoid X} {α : (Function.End X)ᵐᵒᵖ} :
    α ∈ equivPreserving E ↔ ∀ ⦃x y : X⦄, E x y → E (α.unop x) (α.unop y) := Iff.rfl

/-- Evaluation of an equivalence-preserving transformation $\alpha \in T_E(X)$ at $x \in X$. -/
def equivPreservingFun {E : Setoid X} (α : equivPreserving E) (x : X) : X := α.val.unop x

/-- Definitional unfolding of `Semigroup.equivPreservingFun`. -/
lemma equivPreservingFun_def {E : Setoid X} (α : equivPreserving E) (x : X) :
    equivPreservingFun α x = α.val.unop x := rfl

/-- Evaluation of the identity transformation in $T_E(X)$. -/
@[simp, grind =] theorem equivPreservingFun_one {E : Setoid X} (x : X) :
    equivPreservingFun (1 : equivPreserving E) x = x := rfl

/-- Evaluation of a product in $T_E(X)$ follows diagram order:
$(\alpha \beta)(x) = \beta(\alpha(x))$. -/
@[simp, grind =] theorem equivPreservingFun_mul {E : Setoid X} (α β : equivPreserving E) (x : X) :
    equivPreservingFun (α * β) x = equivPreservingFun β (equivPreservingFun α x) := rfl

/-- Extensionality for elements of $T_E(X)$ via pointwise evaluation. -/
theorem equivPreserving_ext {E : Setoid X} {α β : equivPreserving E}
    (h : ∀ x : X, equivPreservingFun α x = equivPreservingFun β x) : α = β :=
  Subtype.ext (MulOpposite.unop_injective (funext h))

/-- Every transformation in $T_E(X)$ preserves the equivalence relation $E$. -/
theorem equivPreservingFun_rel {E : Setoid X} (α : equivPreserving E) {x y : X} (h : E x y) :
    E (equivPreservingFun α x) (equivPreservingFun α y) := α.property h

/-- Constructs an element of $T_E(X)$ from a function $f : X \to X$ preserving $E$. -/
def mkEquivPreserving (E : Setoid X) (f : X → X) (hf : ∀ ⦃x y : X⦄, E x y → E (f x) (f y)) :
    equivPreserving E := ⟨MulOpposite.op f, hf⟩

/-- Definitional unfolding of `Semigroup.mkEquivPreserving`. -/
lemma mkEquivPreserving_def (E : Setoid X) (f : X → X)
    (hf : ∀ ⦃x y : X⦄, E x y → E (f x) (f y)) :
    mkEquivPreserving E f hf = ⟨MulOpposite.op f, hf⟩ := rfl

/-- Pointwise evaluation of `Semigroup.mkEquivPreserving`. -/
@[simp, grind =] theorem equivPreservingFun_mkEquivPreserving {E : Setoid X} (f : X → X)
    (hf : ∀ ⦃x y : X⦄, E x y → E (f x) (f y)) (x : X) :
    equivPreservingFun (mkEquivPreserving E f hf) x = f x := rfl

/-- Image of a set under a product in $T_E(X)$ composes in diagram order. -/
theorem equivPreservingFun_image_mul {E : Setoid X} (α β : equivPreserving E) (s : Set X) :
    equivPreservingFun (α * β) '' s = equivPreservingFun β '' (equivPreservingFun α '' s) := by
  ext z; simp only [Set.mem_image, equivPreservingFun_mul]
  exact ⟨fun ⟨x, hx, hxz⟩ ↦ ⟨equivPreservingFun α x, ⟨x, hx, rfl⟩, hxz⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, hxz⟩ ↦ ⟨x, hx, hxz⟩⟩

/-- Preimage of a set under a product in $T_E(X)$ pulls back in reverse order. -/
theorem equivPreservingFun_preimage_mul {E : Setoid X} (α β : equivPreserving E) (s : Set X) :
    equivPreservingFun (α * β) ⁻¹' s =
      equivPreservingFun α ⁻¹' (equivPreservingFun β ⁻¹' s) := rfl

/-- Range of a product in $T_E(X)$ equals the image of the first factor's range under the
second. -/
theorem equivPreservingFun_range_mul {E : Setoid X} (α β : equivPreserving E) :
    Set.range (equivPreservingFun (α * β)) =
      equivPreservingFun β '' Set.range (equivPreservingFun α) := by
  simpa only [Set.image_univ] using equivPreservingFun_image_mul α β Set.univ

/-- Range of a product in $T_E(X)$ is contained in the range of the right factor. -/
theorem equivPreservingFun_range_mul_subset {E : Setoid X} (α β : equivPreserving E) :
    Set.range (equivPreservingFun (α * β)) ⊆ Set.range (equivPreservingFun β) := by
  rw [equivPreservingFun_range_mul]; exact Set.image_subset_range _ _

/-- Intersection of a subset $A \subseteq X$ with the range of $\alpha \beta$ equals the image of
$(\beta^{-1}(A) \cap \mathrm{range}(\alpha))$ under $\beta$. -/
theorem equivPreservingFun_inter_range_mul {E : Setoid X} (α β : equivPreserving E) (A : Set X) :
    A ∩ Set.range (equivPreservingFun (α * β)) =
      equivPreservingFun β ''
        (equivPreservingFun β ⁻¹' A ∩ Set.range (equivPreservingFun α)) := by
  ext z
  simp only [Set.mem_inter_iff, Set.mem_range, equivPreservingFun_mul, Set.mem_image,
    Set.mem_preimage]
  refine ⟨fun ⟨hzA, x, hx⟩ ↦ ⟨equivPreservingFun α x, ⟨hx.symm ▸ hzA, x, rfl⟩, hx⟩, ?_⟩
  rintro ⟨_, ⟨hyA, x, rfl⟩, rfl⟩; exact ⟨hyA, x, rfl⟩

/-- Every transformation in $T_E(X)$ maps each $E$-class into some $E$-class. -/
theorem equivPreservingFun_image_subset_class {E : Setoid X} (α : equivPreserving E) {A : Set X}
    (hA : A ∈ E.classes) :
    ∃ B ∈ E.classes, equivPreservingFun α '' A ⊆ B := by
  rcases hA with ⟨a, rfl⟩
  refine ⟨{z : X | E z (equivPreservingFun α a)}, E.mem_classes _, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact equivPreservingFun_rel α hx

/-- The preimage of an $E$-class under $\alpha \in T_E(X)$ is saturated for $E$. -/
theorem equivPreservingFun_preimage_saturated {E : Setoid X} (α : equivPreserving E) {A : Set X}
    (hA : A ∈ E.classes) {x y : X} (hxy : E x y) (hx : x ∈ equivPreservingFun α ⁻¹' A) :
    y ∈ equivPreservingFun α ⁻¹' A := by
  rcases hA with ⟨a, rfl⟩
  exact E.trans' (equivPreservingFun_rel α (E.symm' hxy)) hx

/-- If $x$ lies in the preimage of an $E$-class $A$ under $\alpha \in T_E(X)$, then the entire
$E$-class of $x$ is contained in that preimage. -/
theorem equivPreservingFun_class_subset_preimage {E : Setoid X} (α : equivPreserving E)
    {A : Set X} (hA : A ∈ E.classes) {x : X} (hx : x ∈ equivPreservingFun α ⁻¹' A) :
    {y : X | E y x} ⊆ equivPreservingFun α ⁻¹' A :=
  fun _ hy ↦ equivPreservingFun_preimage_saturated α hA (E.symm' hy) hx

/-- The preimage of any $E$-class under $\alpha \in T_E(X)$ is the union of all $E$-classes
contained in it. -/
theorem equivPreservingFun_preimage_eq_sUnion_classes {E : Setoid X} (α : equivPreserving E)
    {A : Set X} (hA : A ∈ E.classes) :
    equivPreservingFun α ⁻¹' A =
      ⋃₀ {B ∈ E.classes | B ⊆ equivPreservingFun α ⁻¹' A} := by
  ext x
  refine ⟨fun hx ↦ Set.mem_sUnion.mpr ⟨{y : X | E y x},
    ⟨E.mem_classes x, equivPreservingFun_class_subset_preimage α hA hx⟩, E.refl' x⟩, ?_⟩
  rintro ⟨B, ⟨-, hB⟩, hxB⟩
  exact hB hxB

/-- The map on the quotient $X / E$ induced by a transformation $\alpha \in T_E(X)$. -/
def equivPreservingQuotMap {E : Setoid X} (α : equivPreserving E) : Quotient E → Quotient E :=
  Quotient.map (equivPreservingFun α) (fun _ _ h ↦ equivPreservingFun_rel α h)

/-- Definitional unfolding of `Semigroup.equivPreservingQuotMap`. -/
lemma equivPreservingQuotMap_def {E : Setoid X} (α : equivPreserving E) :
    equivPreservingQuotMap α =
      Quotient.map (equivPreservingFun α) (fun _ _ h ↦ equivPreservingFun_rel α h) := rfl

/-- Action of `Semigroup.equivPreservingQuotMap` on quotient classes. -/
@[simp, grind =] theorem equivPreservingQuotMap_mk {E : Setoid X} (α : equivPreserving E)
    (x : X) :
    equivPreservingQuotMap α (Quotient.mk E x) = Quotient.mk E (equivPreservingFun α x) := rfl

/-- The quotient map induced by the identity in $T_E(X)$ is the identity on $X / E$. -/
@[simp, grind =] theorem equivPreservingQuotMap_one {E : Setoid X} (q : Quotient E) :
    equivPreservingQuotMap (1 : equivPreserving E) q = q :=
  Quotient.inductionOn q fun _ ↦ rfl

/-- The quotient map induced by a product $\alpha \beta$ in $T_E(X)$ is the diagram-order
composite of the induced quotient maps. -/
@[simp, grind =] theorem equivPreservingQuotMap_mul {E : Setoid X} (α β : equivPreserving E)
    (q : Quotient E) :
    equivPreservingQuotMap (α * β) q =
      equivPreservingQuotMap β (equivPreservingQuotMap α q) :=
  Quotient.inductionOn q fun _ ↦ rfl

/-- Surjectivity of the quotient map induced by $\alpha \in T_E(X)$ is equivalent to every
$E$-class meeting $\mathrm{range}(\alpha)$. -/
theorem surjective_equivPreservingQuotMap_iff {E : Setoid X} {α : equivPreserving E} :
    Function.Surjective (equivPreservingQuotMap α) ↔
      ∀ A ∈ E.classes, (A ∩ Set.range (equivPreservingFun α)).Nonempty := by
  refine ⟨fun hsurj A hA ↦ ?_, fun hmeet q ↦ ?_⟩
  · rcases hA with ⟨a, rfl⟩
    obtain ⟨q, hq⟩ := hsurj (Quotient.mk E a)
    refine Quotient.inductionOn q (fun x hx ↦ ?_) hq
    exact ⟨equivPreservingFun α x, Quotient.exact hx, x, rfl⟩
  · refine Quotient.inductionOn q fun a ↦ ?_
    obtain ⟨y, hyA, x, rfl⟩ := hmeet {z : X | E z a} (E.mem_classes a)
    exact ⟨Quotient.mk E x, Quotient.sound hyA⟩

end EquivPreservingMonoid

section DoubleEquivPreservingMonoid

variable {X : Type*}

/-- The double-direction equivalence-preserving transformation monoid $T_{E^*}(X)$ as a submonoid
of $T_E(X)$. -/
def doubleEquivPreserving (E : Setoid X) : Submonoid (equivPreserving E) where
  carrier :=
    {α : equivPreserving E |
      ∀ ⦃x y : X⦄, E x y ↔ E (equivPreservingFun α x) (equivPreservingFun α y)}
  one_mem' _ _ := Iff.rfl
  mul_mem' hα hβ x y := (@hα x y).trans (@hβ _ _)

/-- Definitional unfolding of `Semigroup.doubleEquivPreserving`. -/
lemma doubleEquivPreserving_def (E : Setoid X) :
    (doubleEquivPreserving E : Set (equivPreserving E)) =
      {α : equivPreserving E |
        ∀ ⦃x y : X⦄, E x y ↔ E (equivPreservingFun α x) (equivPreservingFun α y)} := rfl

/-- Membership characterization for `Semigroup.doubleEquivPreserving`. -/
@[simp, grind =] theorem mem_doubleEquivPreserving_iff {E : Setoid X} {α : equivPreserving E} :
    α ∈ doubleEquivPreserving E ↔
      ∀ ⦃x y : X⦄, E x y ↔ E (equivPreservingFun α x) (equivPreservingFun α y) := Iff.rfl

/-- An element $\alpha \in T_E(X)$ lies in $T_{E^*}(X)$ iff its induced quotient map on $X / E$ is
injective. -/
theorem mem_doubleEquivPreserving_iff_quotMap_injective {E : Setoid X} {α : equivPreserving E} :
    α ∈ doubleEquivPreserving E ↔ Function.Injective (equivPreservingQuotMap α) := by
  refine ⟨fun h q₁ q₂ hq ↦ ?_, fun hinj x y ↦ ?_⟩
  · refine Quotient.inductionOn₂ q₁ q₂ (fun x y hxy ↦ ?_) hq
    exact Quotient.sound (h.mpr (Quotient.exact hxy))
  · exact ⟨fun hxy ↦ equivPreservingFun_rel α hxy, fun hxy ↦
      Quotient.exact (hinj (Quotient.sound hxy))⟩

end DoubleEquivPreservingMonoid

section GroupOfUnits

variable {X : Type*}

/-- **Group of units of $T_E(X)$ (double-direction form)**: an element $\alpha \in T_E(X)$ is a
unit iff $\alpha \in T_{E^*}(X)$ and $\alpha$ is bijective on $X$. -/
theorem isUnit_equivPreserving_iff_double_and_bijective {E : Setoid X} {α : equivPreserving E} :
    IsUnit α ↔ α ∈ doubleEquivPreserving E ∧ Function.Bijective (equivPreservingFun α) := by
  refine ⟨fun hunit ↦ ?_, fun ⟨hdouble, hbij⟩ ↦ ?_⟩
  · rcases hunit with ⟨u, rfl⟩
    have hleft : ∀ x : X,
        equivPreservingFun (↑u⁻¹ : equivPreserving E)
          (equivPreservingFun (u : equivPreserving E) x) = x := fun x ↦ by
      simpa only [equivPreservingFun_mul, equivPreservingFun_one] using
        congrArg (fun γ ↦ equivPreservingFun γ x) u.mul_inv
    have hright : ∀ x : X,
        equivPreservingFun (u : equivPreserving E)
          (equivPreservingFun (↑u⁻¹ : equivPreserving E) x) = x := fun x ↦ by
      simpa only [equivPreservingFun_mul, equivPreservingFun_one] using
        congrArg (fun γ ↦ equivPreservingFun γ x) u.inv_mul
    refine ⟨fun x y ↦ ⟨fun h ↦ equivPreservingFun_rel (u : equivPreserving E) h, fun h ↦ ?_⟩,
      Function.bijective_iff_has_inverse.mpr
        ⟨equivPreservingFun (↑u⁻¹ : equivPreserving E), hleft, hright⟩⟩
    simpa only [hleft] using equivPreservingFun_rel (↑u⁻¹ : equivPreserving E) h
  · let e : X ≃ X := Equiv.ofBijective (equivPreservingFun α) hbij
    have he : ∀ x : X, equivPreservingFun α (e.symm x) = x := fun x ↦ e.apply_symm_apply x
    have hsymm_rel : ∀ ⦃x y : X⦄, E x y → E (e.symm x) (e.symm y) := fun x y hxy ↦
      (mem_doubleEquivPreserving_iff.mp hdouble).mpr (by simpa only [he] using hxy)
    refine ⟨{ val := α
              inv := mkEquivPreserving E e.symm hsymm_rel
              val_inv := equivPreserving_ext fun x ↦ by
                simp only [equivPreservingFun_mul, equivPreservingFun_mkEquivPreserving,
                  equivPreservingFun_one]
                exact e.symm_apply_apply x
              inv_val := equivPreserving_ext fun x ↦ by
                simp only [equivPreservingFun_mul, equivPreservingFun_mkEquivPreserving,
                  equivPreservingFun_one]
                exact he x }, rfl⟩

/-- **Group of units of $T_E(X)$ (class-image form)**: an element $\alpha \in T_E(X)$ is a unit
iff $\alpha$ is bijective on $X$ and maps every $E$-class onto an $E$-class. -/
theorem isUnit_equivPreserving_iff_bijective_and_image_mem_classes {E : Setoid X}
    {α : equivPreserving E} :
    IsUnit α ↔
      Function.Bijective (equivPreservingFun α) ∧
        ∀ A ∈ E.classes, equivPreservingFun α '' A ∈ E.classes := by
  rw [isUnit_equivPreserving_iff_double_and_bijective]
  refine ⟨fun ⟨hdouble, hbij⟩ ↦ ⟨hbij, fun A hA ↦ ?_⟩, fun ⟨hbij, himg⟩ ↦ ⟨?_, hbij⟩⟩
  · rcases hA with ⟨a, rfl⟩
    have heq :
        equivPreservingFun α '' {x : X | E x a} = {y : X | E y (equivPreservingFun α a)} := by
      ext y
      refine ⟨?_, fun hy ↦ ?_⟩
      · rintro ⟨x, hx, rfl⟩
        exact equivPreservingFun_rel α hx
      · obtain ⟨x, rfl⟩ := hbij.2 y
        exact ⟨x, (mem_doubleEquivPreserving_iff.mp hdouble).mpr hy, rfl⟩
    rw [heq]
    exact E.mem_classes _
  · intro x y
    refine ⟨fun hxy ↦ equivPreservingFun_rel α hxy, fun hxy ↦ ?_⟩
    have hAy : {z : X | E z y} ∈ E.classes := E.mem_classes y
    have himgA : equivPreservingFun α '' {z : X | E z y} ∈ E.classes := himg _ hAy
    have heq : equivPreservingFun α '' {z : X | E z y} =
        {w : X | E w (equivPreservingFun α y)} :=
      Setoid.eq_of_mem_classes himgA ⟨y, E.refl' y, rfl⟩ (E.mem_classes _) (E.refl' _)
    have hximg : equivPreservingFun α x ∈ equivPreservingFun α '' {z : X | E z y} :=
      heq.symm ▸ hxy
    rcases hximg with ⟨z, hz, hzx⟩
    exact (hbij.1 hzx) ▸ hz

/-- Constructs a unit of $T_E(X)$ from a permutation $e \in \mathrm{Sym}(X)$ preserving $E$ in
both directions. -/
def unitEquivPreservingOfPerm {E : Setoid X} (e : Equiv.Perm X)
    (he : ∀ ⦃x y : X⦄, E x y ↔ E (e x) (e y)) : (equivPreserving E)ˣ where
  val := mkEquivPreserving E e (fun _ _ h ↦ he.mp h)
  inv := mkEquivPreserving E e.symm (fun _ _ h ↦
    he.mpr (by simpa only [Equiv.apply_symm_apply] using h))
  val_inv := equivPreserving_ext fun x ↦ by
    simp only [equivPreservingFun_mul, equivPreservingFun_mkEquivPreserving,
      equivPreservingFun_one, Equiv.symm_apply_apply]
  inv_val := equivPreserving_ext fun x ↦ by
    simp only [equivPreservingFun_mul, equivPreservingFun_mkEquivPreserving,
      equivPreservingFun_one, Equiv.apply_symm_apply]

/-- Definitional unfolding of the underlying value of `Semigroup.unitEquivPreservingOfPerm`. -/
lemma unitEquivPreservingOfPerm_def {E : Setoid X} (e : Equiv.Perm X)
    (he : ∀ ⦃x y : X⦄, E x y ↔ E (e x) (e y)) :
    (unitEquivPreservingOfPerm e he : equivPreserving E) =
      mkEquivPreserving E e (fun _ _ h ↦ he.mp h) := rfl

/-- Forward evaluation of `Semigroup.unitEquivPreservingOfPerm`. -/
@[simp, grind =] theorem equivPreservingFun_unitEquivPreservingOfPerm {E : Setoid X}
    (e : Equiv.Perm X) (he : ∀ ⦃x y : X⦄, E x y ↔ E (e x) (e y)) (x : X) :
    equivPreservingFun (unitEquivPreservingOfPerm e he : equivPreserving E) x = e x := rfl

/-- Inverse evaluation of `Semigroup.unitEquivPreservingOfPerm`. -/
@[simp, grind =] theorem equivPreservingFun_inv_unitEquivPreservingOfPerm {E : Setoid X}
    (e : Equiv.Perm X) (he : ∀ ⦃x y : X⦄, E x y ↔ E (e x) (e y)) (x : X) :
    equivPreservingFun (↑(unitEquivPreservingOfPerm e he)⁻¹ : equivPreserving E) x = e.symm x :=
  rfl

/-- Any permutation preserving $E$ in both directions defines a unit in $T_E(X)$. -/
theorem isUnit_mkEquivPreserving_of_perm {E : Setoid X} (e : Equiv.Perm X)
    (he : ∀ ⦃x y : X⦄, E x y ↔ E (e x) (e y)) :
    IsUnit (mkEquivPreserving E e (fun _ _ h ↦ he.mp h)) :=
  ⟨unitEquivPreservingOfPerm e he, rfl⟩

/-- Membership characterization for the group of units `IsUnit.submonoid (equivPreserving E)`. -/
theorem mem_isUnit_submonoid_equivPreserving_iff {E : Setoid X} {α : equivPreserving E} :
    α ∈ IsUnit.submonoid (equivPreserving E) ↔
      α ∈ doubleEquivPreserving E ∧ Function.Bijective (equivPreservingFun α) :=
  (IsUnit.mem_submonoid_iff α).trans isUnit_equivPreserving_iff_double_and_bijective

end GroupOfUnits

section PeiRegularity

variable {X : Type*}

/-- **Pei's regularity characterization in $T_E(X)$**: a transformation $\alpha \in T_E(X)$ is von
Neumann regular iff for every $E$-class $A$, there exists an $E$-class $B$ such that
$A \cap \mathrm{range}(\alpha) \subseteq \alpha(B)$. -/
theorem isVonNeumannRegularElem_equivPreserving_iff {E : Setoid X} {α : equivPreserving E} :
    IsVonNeumannRegularElem α ↔
      ∀ A ∈ E.classes, ∃ B ∈ E.classes,
        A ∩ Set.range (equivPreservingFun α) ⊆ equivPreservingFun α '' B := by
  classical
  refine ⟨fun ⟨β, hβ⟩ A hA ↦ ?_, fun hreg ↦ ?_⟩
  · obtain ⟨B, hB, hβA⟩ := equivPreservingFun_image_subset_class β hA
    refine ⟨B, hB, ?_⟩
    rintro y ⟨hyA, x, rfl⟩
    refine ⟨equivPreservingFun β (equivPreservingFun α x), hβA ⟨equivPreservingFun α x, hyA, rfl⟩,
      ?_⟩
    simpa only [equivPreservingFun_mul] using
      congrArg (fun γ ↦ equivPreservingFun γ x) hβ.eq
  · have hq : ∀ q : Quotient E,
        ∃ B ∈ E.classes,
          {z : X | Quotient.mk E z = q} ∩ Set.range (equivPreservingFun α) ⊆
            equivPreservingFun α '' B := fun q ↦
      Quotient.inductionOn q fun a ↦ by
        have hclass : {z : X | Quotient.mk E z = Quotient.mk E a} = {z : X | E z a} := by
          ext z
          exact Quotient.eq (r := E)
        rw [hclass]
        exact hreg {z : X | E z a} (E.mem_classes a)
    choose B hB_mem hB_sub using hq
    have hB_nonempty : ∀ q : Quotient E, (B q).Nonempty := fun q ↦
      Set.ne_empty_iff_nonempty.mp fun hempty ↦ Setoid.empty_notMem_classes (hempty ▸ hB_mem q)
    choose d hd using hB_nonempty
    let f : X → X := fun y ↦
      if hy : y ∈ Set.range (equivPreservingFun α) then
        Classical.choose (hB_sub (Quotient.mk E y) ⟨rfl, hy⟩)
      else
        d (Quotient.mk E y)
    have hf_mem : ∀ y : X, f y ∈ B (Quotient.mk E y) := fun y ↦ by
      by_cases hy : y ∈ Set.range (equivPreservingFun α)
      · simpa only [f, hy, ↓reduceDIte] using
          (Classical.choose_spec (hB_sub (Quotient.mk E y) ⟨rfl, hy⟩)).1
      · simpa only [f, hy, ↓reduceDIte] using hd (Quotient.mk E y)
    have hf_rel : ∀ ⦃x y : X⦄, E x y → E (f x) (f y) := fun x y hxy ↦ by
      have hqeq : Quotient.mk E x = Quotient.mk E y := Quotient.sound hxy
      exact (Setoid.rel_iff_exists_classes E).mpr
        ⟨B (Quotient.mk E y), hB_mem _, hqeq ▸ hf_mem x, hf_mem y⟩
    refine ⟨mkEquivPreserving E f hf_rel, equivPreserving_ext fun x ↦ ?_⟩
    have hy : equivPreservingFun α x ∈ Set.range (equivPreservingFun α) := ⟨x, rfl⟩
    simpa only [equivPreservingFun_mul, equivPreservingFun_mkEquivPreserving, f, hy, ↓reduceDIte]
      using (Classical.choose_spec (hB_sub (Quotient.mk E (equivPreservingFun α x)) ⟨rfl, hy⟩)).2

/-- Whenever $E$ is neither the discrete relation $\bot$ nor the universal relation $\top$, there
exists a non-regular transformation in $T_E(X)$. -/
theorem exists_not_isVonNeumannRegularElem_equivPreserving {E : Setoid X}
    (hbot : E ≠ ⊥) (htop : E ≠ ⊤) :
    ∃ α : equivPreserving E, ¬ IsVonNeumannRegularElem α := by
  classical
  have hex_rel : ∃ a b : X, E a b ∧ a ≠ b := by
    by_contra h; push Not at h
    exact hbot (Setoid.ext fun x y ↦ ⟨fun hxy ↦ h x y hxy, fun hxy ↦ hxy ▸ E.refl' x⟩)
  obtain ⟨a, b, hab, hne⟩ := hex_rel
  have hex_not_rel : ∃ c : X, ¬ E c a := by
    by_contra h; push Not at h
    exact htop (Setoid.ext fun x y ↦ ⟨fun _ ↦ trivial, fun _ ↦ E.trans' (h x) (E.symm' (h y))⟩)
  obtain ⟨c, hca⟩ := hex_not_rel
  let f : X → X := fun x ↦ if E x a then a else b
  have hf_rel : ∀ ⦃x y : X⦄, E x y → E (f x) (f y) := fun x y _ ↦ by
    by_cases hx : E x a <;> by_cases hy : E y a <;> simp only [f, hx, hy, ↓reduceIte]
    exacts [E.refl' a, hab, E.symm' hab, E.refl' b]
  refine ⟨mkEquivPreserving E f hf_rel, fun hreg ↦ ?_⟩
  obtain ⟨B, hB_mem, hB_sub⟩ :=
    isVonNeumannRegularElem_equivPreserving_iff.mp hreg {z : X | E z a} (E.mem_classes a)
  have ha_mem :
      a ∈ {z : X | E z a} ∩ Set.range (equivPreservingFun (mkEquivPreserving E f hf_rel)) :=
    ⟨E.refl' a, a, by simp only [equivPreservingFun_mkEquivPreserving, f, E.refl' a, ↓reduceIte]⟩
  have hb_mem :
      b ∈ {z : X | E z a} ∩ Set.range (equivPreservingFun (mkEquivPreserving E f hf_rel)) :=
    ⟨E.symm' hab, c, by simp only [equivPreservingFun_mkEquivPreserving, f, hca, ↓reduceIte]⟩
  obtain ⟨x₁, hx₁B, hx₁⟩ := hB_sub ha_mem
  obtain ⟨x₂, hx₂B, hx₂⟩ := hB_sub hb_mem
  have hx₁a : E x₁ a := by
    by_contra hnot
    simp only [equivPreservingFun_mkEquivPreserving, f, hnot, ↓reduceIte] at hx₁
    exact hne hx₁.symm
  have hx₂a : ¬ E x₂ a := fun hrel ↦ by
    simp only [equivPreservingFun_mkEquivPreserving, f, hrel, ↓reduceIte] at hx₂; exact hne hx₂
  have hx₁x₂ : E x₂ x₁ := (Setoid.rel_iff_exists_classes E).mpr ⟨B, hB_mem, hx₂B, hx₁B⟩
  exact hx₂a (E.trans' hx₁x₂ hx₁a)

/-- **Pei's global regularity theorem**: $T_E(X)$ is a regular semigroup iff $E = \bot$ or
$E = \top$. -/
theorem isRegular_equivPreserving_iff {E : Setoid X} :
    IsRegular (equivPreserving E) ↔ E = ⊥ ∨ E = ⊤ := by
  refine ⟨fun hreg ↦ ?_, fun hE α ↦ ?_⟩
  · by_contra h; push Not at h
    obtain ⟨α, hα⟩ := exists_not_isVonNeumannRegularElem_equivPreserving h.1 h.2
    exact hα (hreg α)
  · rw [isVonNeumannRegularElem_equivPreserving_iff]
    rcases hE with rfl | rfl
    · rintro A ⟨a, rfl⟩
      by_cases ha : a ∈ Set.range (equivPreservingFun α)
      · obtain ⟨b, hb⟩ := ha
        refine ⟨{x : X | x = b}, Setoid.mem_classes (⊥ : Setoid X) b, ?_⟩
        rintro y ⟨hy, -⟩; exact ⟨b, rfl, hb.trans hy.symm⟩
      · refine ⟨{x : X | x = a}, Setoid.mem_classes (⊥ : Setoid X) a, ?_⟩
        rintro y ⟨hy, hyr⟩; exact (ha (hy ▸ hyr)).elim
    · rintro A ⟨a, rfl⟩
      refine ⟨{x : X | (⊤ : Setoid X) x a}, Setoid.mem_classes (⊤ : Setoid X) a, ?_⟩
      rintro y ⟨-, x, rfl⟩; exact ⟨x, trivial, rfl⟩

end PeiRegularity

section DoubleEquivRegularity

variable {X : Type*}

private lemma quotMap_right_inv_of_isInnerInverse {E : Setoid X}
    {α β : doubleEquivPreserving E} (hβ : IsInnerInverse α β) :
    ∀ q : Quotient E,
      equivPreservingQuotMap α.val (equivPreservingQuotMap β.val q) = q := by
  have hα_inj : Function.Injective (equivPreservingQuotMap α.val) :=
    mem_doubleEquivPreserving_iff_quotMap_injective.mp α.property
  have hβ_inj : Function.Injective (equivPreservingQuotMap β.val) :=
    mem_doubleEquivPreserving_iff_quotMap_injective.mp β.property
  have hcomp : ∀ q : Quotient E,
      equivPreservingQuotMap α.val (equivPreservingQuotMap β.val (equivPreservingQuotMap α.val q)) =
        equivPreservingQuotMap α.val q := fun q ↦ by
    have heq : α.val * β.val * α.val = α.val := congrArg Subtype.val hβ.eq
    simpa only [equivPreservingQuotMap_mul] using
      congrArg (fun γ ↦ equivPreservingQuotMap γ q) heq
  have hleft : ∀ q : Quotient E,
      equivPreservingQuotMap β.val (equivPreservingQuotMap α.val q) = q := fun q ↦ hα_inj (hcomp q)
  exact fun q ↦ hβ_inj (hleft (equivPreservingQuotMap β.val q))

private lemma bijective_quotMap_of_isInnerInverse {E : Setoid X}
    {α β : doubleEquivPreserving E} (hβ : IsInnerInverse α β) :
    Function.Bijective (equivPreservingQuotMap α.val) ∧
      Function.Bijective (equivPreservingQuotMap β.val) := by
  have hα_inj : Function.Injective (equivPreservingQuotMap α.val) :=
    mem_doubleEquivPreserving_iff_quotMap_injective.mp α.property
  have hβ_inj : Function.Injective (equivPreservingQuotMap β.val) :=
    mem_doubleEquivPreserving_iff_quotMap_injective.mp β.property
  have hright := quotMap_right_inv_of_isInnerInverse hβ
  have hleft : ∀ q : Quotient E,
      equivPreservingQuotMap β.val (equivPreservingQuotMap α.val q) = q :=
    fun q ↦ hα_inj (by rw [hright])
  exact ⟨⟨hα_inj, fun q ↦ ⟨equivPreservingQuotMap β.val q, hright q⟩⟩,
    ⟨hβ_inj, fun q ↦ ⟨equivPreservingQuotMap α.val q, hleft q⟩⟩⟩

/-- **Regular elements of $T_{E^*}(X)$ (quotient-bijection form)**: an element
$\alpha \in T_{E^*}(X)$ is von Neumann regular in $T_{E^*}(X)$ iff its induced quotient map on
$X / E$ is bijective. -/
theorem isVonNeumannRegularElem_doubleEquivPreserving_iff_bijective_quotMap {E : Setoid X}
    {α : doubleEquivPreserving E} :
    IsVonNeumannRegularElem α ↔ Function.Bijective (equivPreservingQuotMap α.val) := by
  classical
  refine ⟨fun ⟨β, hβ⟩ ↦ (bijective_quotMap_of_isInnerInverse hβ).1, fun hbij ↦ ?_⟩
  let eQ : Quotient E ≃ Quotient E := Equiv.ofBijective (equivPreservingQuotMap α.val) hbij
  let f : X → X := fun y ↦
    if hy : y ∈ Set.range (equivPreservingFun α.val) then Classical.choose hy
    else Quotient.out (eQ.symm (Quotient.mk E y))
  have hf_quot : ∀ y : X, Quotient.mk E (f y) = eQ.symm (Quotient.mk E y) := fun y ↦ by
    by_cases hy : y ∈ Set.range (equivPreservingFun α.val)
    · have hspec : equivPreservingFun α.val (Classical.choose hy) = y := Classical.choose_spec hy
      apply eQ.injective
      change equivPreservingQuotMap α.val (Quotient.mk E (f y)) = eQ (eQ.symm (Quotient.mk E y))
      simp only [f, hy, ↓reduceDIte, equivPreservingQuotMap_mk, hspec, Equiv.apply_symm_apply]
    · simp only [f, hy, ↓reduceDIte, Quotient.out_eq]
  have hf_double : ∀ ⦃x y : X⦄, E x y ↔ E (f x) (f y) := fun x y ↦ by
    calc E x y ↔ Quotient.mk E x = Quotient.mk E y := (Quotient.eq (r := E)).symm
      _ ↔ eQ.symm (Quotient.mk E x) = eQ.symm (Quotient.mk E y) := eQ.symm.injective.eq_iff.symm
      _ ↔ Quotient.mk E (f x) = Quotient.mk E (f y) := by rw [hf_quot, hf_quot]
      _ ↔ E (f x) (f y) := Quotient.eq (r := E)
  let β₀ : equivPreserving E := mkEquivPreserving E f (fun _ _ h ↦ hf_double.mp h)
  let β : doubleEquivPreserving E := ⟨β₀, hf_double⟩
  refine ⟨β, Subtype.ext (equivPreserving_ext fun x ↦ ?_)⟩
  have hy : equivPreservingFun α.val x ∈ Set.range (equivPreservingFun α.val) := ⟨x, rfl⟩
  simpa only [Submonoid.coe_mul, equivPreservingFun_mul, β, β₀,
    equivPreservingFun_mkEquivPreserving, f, hy, ↓reduceDIte] using Classical.choose_spec hy

/-- **Regular elements of $T_{E^*}(X)$ (Deng–Zeng–Xu / Sangkhanan form)**: an element
$\alpha \in T_{E^*}(X)$ is von Neumann regular in $T_{E^*}(X)$ iff every $E$-class meets
$\mathrm{range}(\alpha)$. -/
theorem isVonNeumannRegularElem_doubleEquivPreserving_iff {E : Setoid X}
    {α : doubleEquivPreserving E} :
    IsVonNeumannRegularElem α ↔
      ∀ A ∈ E.classes, (A ∩ Set.range (equivPreservingFun α.val)).Nonempty := by
  rw [isVonNeumannRegularElem_doubleEquivPreserving_iff_bijective_quotMap,
    ← surjective_equivPreservingQuotMap_iff]
  exact ⟨And.right, fun hsurj ↦
    ⟨mem_doubleEquivPreserving_iff_quotMap_injective.mp α.property, hsurj⟩⟩

/-- **Regular elements of $T_{E^*}(X)$ (preimage-class form)**: an element
$\alpha \in T_{E^*}(X)$ is von Neumann regular in $T_{E^*}(X)$ iff the preimage of every
$E$-class under $\alpha$ is an $E$-class. -/
theorem isVonNeumannRegularElem_doubleEquivPreserving_iff_preimage_mem_classes {E : Setoid X}
    {α : doubleEquivPreserving E} :
    IsVonNeumannRegularElem α ↔
      ∀ A ∈ E.classes, equivPreservingFun α.val ⁻¹' A ∈ E.classes := by
  refine ⟨fun hreg A hA ↦ ?_, fun hpre ↦ ?_⟩
  · obtain ⟨y, hyA, b, rfl⟩ := isVonNeumannRegularElem_doubleEquivPreserving_iff.mp hreg A hA
    rcases hA with ⟨a, rfl⟩
    have heq : equivPreservingFun α.val ⁻¹' {z : X | E z a} = {x : X | E x b} := by
      ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      exact ⟨fun hx ↦ (mem_doubleEquivPreserving_iff.mp α.property).mpr (E.trans' hx (E.symm' hyA)),
        fun hxb ↦ E.trans' (equivPreservingFun_rel α.val hxb) hyA⟩
    rw [heq]; exact E.mem_classes b
  · rw [isVonNeumannRegularElem_doubleEquivPreserving_iff]
    intro A hA
    obtain ⟨x, hx⟩ := (Set.ne_empty_iff_nonempty (s := equivPreservingFun α.val ⁻¹' A)).mp
      fun hempty ↦ Setoid.empty_notMem_classes (hempty ▸ hpre A hA)
    exact ⟨equivPreservingFun α.val x, hx, x, rfl⟩

/-- **Deng–Zeng–Xu regularity theorem**: $T_{E^*}(X)$ is a regular semigroup iff the quotient
$X / E$ is finite. -/
theorem isRegular_doubleEquivPreserving_iff_finite_quotient {E : Setoid X} :
    IsRegular (doubleEquivPreserving E) ↔ Finite (Quotient E) := by
  classical
  refine ⟨fun hreg ↦ ?_, fun hfin α ↦ ?_⟩
  · by_contra hnotfin
    have hinf : Infinite (Quotient E) := not_finite_iff_infinite.mp hnotfin
    let g : ℕ ↪ Quotient E := Infinite.natEmbedding (Quotient E)
    let φ : Quotient E → Quotient E := fun q ↦
      if h : ∃ n : ℕ, g n = q then g (Classical.choose h + 1) else q
    have hφ_on : ∀ n : ℕ, φ (g n) = g (n + 1) := fun n ↦ by
      have hex : ∃ m : ℕ, g m = g n := ⟨n, rfl⟩
      have hch : Classical.choose hex = n := g.injective (Classical.choose_spec hex)
      simp only [φ, hex, ↓reduceDIte, hch]
    have hφ_off : ∀ q : Quotient E, q ∉ Set.range g → φ q = q := fun q hq ↦ by
      have hnot : ¬ ∃ n : ℕ, g n = q := hq; simp only [φ, hnot, ↓reduceDIte]
    have hφ_inj : Function.Injective φ := fun q₁ q₂ heq ↦ by
      by_cases h₁ : ∃ n : ℕ, g n = q₁ <;> by_cases h₂ : ∃ m : ℕ, g m = q₂
      · obtain ⟨n, rfl⟩ := h₁; obtain ⟨m, rfl⟩ := h₂
        rw [hφ_on, hφ_on] at heq; exact congrArg g (Nat.succ_injective (g.injective heq))
      · obtain ⟨n, rfl⟩ := h₁; rw [hφ_on, hφ_off q₂ h₂] at heq; exact (h₂ ⟨n + 1, heq⟩).elim
      · obtain ⟨m, rfl⟩ := h₂; rw [hφ_off q₁ h₁, hφ_on] at heq; exact (h₁ ⟨m + 1, heq.symm⟩).elim
      · rwa [hφ_off q₁ h₁, hφ_off q₂ h₂] at heq
    have hφ_notsurj : ¬ Function.Surjective φ := fun hsurj ↦ by
      obtain ⟨q, hq⟩ := hsurj (g 0)
      by_cases h : ∃ n : ℕ, g n = q
      · obtain ⟨n, rfl⟩ := h; rw [hφ_on] at hq; exact Nat.succ_ne_zero n (g.injective hq)
      · rw [hφ_off q h] at hq; exact h ⟨0, hq.symm⟩
    let f : X → X := fun x ↦ Quotient.out (φ (Quotient.mk E x))
    have hf_quot : ∀ x : X, Quotient.mk E (f x) = φ (Quotient.mk E x) := fun _ ↦ Quotient.out_eq _
    have hf_double : ∀ ⦃x y : X⦄, E x y ↔ E (f x) (f y) := fun x y ↦ by
      calc E x y ↔ Quotient.mk E x = Quotient.mk E y := (Quotient.eq (r := E)).symm
        _ ↔ φ (Quotient.mk E x) = φ (Quotient.mk E y) := hφ_inj.eq_iff.symm
        _ ↔ Quotient.mk E (f x) = Quotient.mk E (f y) := by rw [hf_quot, hf_quot]
        _ ↔ E (f x) (f y) := Quotient.eq (r := E)
    let α : doubleEquivPreserving E :=
      ⟨mkEquivPreserving E f (fun _ _ h ↦ hf_double.mp h), hf_double⟩
    have hqeq : equivPreservingQuotMap α.val = φ :=
      funext fun q ↦ Quotient.inductionOn q fun x ↦ hf_quot x
    have hbij : Function.Bijective (equivPreservingQuotMap α.val) :=
      isVonNeumannRegularElem_doubleEquivPreserving_iff_bijective_quotMap.mp (hreg α)
    exact hφ_notsurj (hqeq ▸ hbij.2)
  · rw [isVonNeumannRegularElem_doubleEquivPreserving_iff_bijective_quotMap]
    exact Finite.injective_iff_bijective.mp
      (mem_doubleEquivPreserving_iff_quotMap_injective.mp α.property)

/-- The regular part $\mathrm{Reg}(T_{E^*}(X))$ as a submonoid of $T_E(X)$, consisting of all
$\alpha \in T_E(X)$ for which the preimage of every $E$-class is an $E$-class. -/
def regDoubleEquivPreserving (E : Setoid X) : Submonoid (equivPreserving E) where
  carrier := {α : equivPreserving E | ∀ A ∈ E.classes, equivPreservingFun α ⁻¹' A ∈ E.classes}
  one_mem' _ hA := hA
  mul_mem' hα hβ A hA := hα _ (hβ A hA)

/-- Definitional unfolding of `Semigroup.regDoubleEquivPreserving`. -/
lemma regDoubleEquivPreserving_def (E : Setoid X) :
    (regDoubleEquivPreserving E : Set (equivPreserving E)) =
      {α : equivPreserving E | ∀ A ∈ E.classes, equivPreservingFun α ⁻¹' A ∈ E.classes} := rfl

/-- Membership characterization for `Semigroup.regDoubleEquivPreserving`. -/
@[simp, grind =] theorem mem_regDoubleEquivPreserving_iff {E : Setoid X} {α : equivPreserving E} :
    α ∈ regDoubleEquivPreserving E ↔
      ∀ A ∈ E.classes, equivPreservingFun α ⁻¹' A ∈ E.classes := Iff.rfl

/-- Every transformation in $\mathrm{Reg}(T_{E^*}(X))$ belongs to $T_{E^*}(X)$. -/
theorem regDoubleEquivPreserving_le_doubleEquivPreserving (E : Setoid X) :
    regDoubleEquivPreserving E ≤ doubleEquivPreserving E := by
  intro α hα x y
  refine ⟨fun hxy ↦ equivPreservingFun_rel α hxy, fun hxy ↦ ?_⟩
  have hpre : equivPreservingFun α ⁻¹' {z : X | E z (equivPreservingFun α y)} ∈ E.classes :=
    hα _ (E.mem_classes _)
  exact (Setoid.rel_iff_exists_classes E).mpr ⟨_, hpre, hxy, E.refl' _⟩

/-- $\mathrm{Reg}(T_{E^*}(X))$ consists precisely of the elements of $T_{E^*}(X)$ that are von
Neumann regular in $T_{E^*}(X)$. -/
theorem mem_regDoubleEquivPreserving_iff_mem_double_and_regular {E : Setoid X}
    {α : equivPreserving E} :
    α ∈ regDoubleEquivPreserving E ↔
      ∃ h : α ∈ doubleEquivPreserving E,
        IsVonNeumannRegularElem (⟨α, h⟩ : doubleEquivPreserving E) := by
  refine ⟨fun hα ↦ ⟨regDoubleEquivPreserving_le_doubleEquivPreserving E hα,
      isVonNeumannRegularElem_doubleEquivPreserving_iff_preimage_mem_classes.mpr hα⟩,
    fun ⟨_, hreg⟩ ↦
      isVonNeumannRegularElem_doubleEquivPreserving_iff_preimage_mem_classes.mp hreg⟩

/-- An element $\alpha \in T_E(X)$ lies in $\mathrm{Reg}(T_{E^*}(X))$ iff
$\alpha \in T_{E^*}(X)$ and its induced quotient map on $X / E$ is bijective. -/
theorem mem_regDoubleEquivPreserving_iff_bijective_quotMap {E : Setoid X}
    {α : equivPreserving E} :
    α ∈ regDoubleEquivPreserving E ↔
      α ∈ doubleEquivPreserving E ∧ Function.Bijective (equivPreservingQuotMap α) := by
  rw [mem_regDoubleEquivPreserving_iff_mem_double_and_regular]
  refine ⟨fun ⟨hmem, hreg⟩ ↦ ⟨hmem,
      isVonNeumannRegularElem_doubleEquivPreserving_iff_bijective_quotMap.mp hreg⟩,
    fun ⟨hmem, hbij⟩ ↦ ⟨hmem,
      isVonNeumannRegularElem_doubleEquivPreserving_iff_bijective_quotMap.mpr hbij⟩⟩

/-- **Regularity of $\mathrm{Reg}(T_{E^*}(X))$** (Chen–Liu–Wang / Sangkhanan):
$\mathrm{Reg}(T_{E^*}(X))$ is itself a regular semigroup. -/
theorem isRegular_regDoubleEquivPreserving (E : Setoid X) :
    IsRegular (regDoubleEquivPreserving E) := by
  intro α
  obtain ⟨hmem, β, hβ⟩ := mem_regDoubleEquivPreserving_iff_mem_double_and_regular.mp α.property
  have hβ_bij : Function.Bijective (equivPreservingQuotMap β.val) :=
    (bijective_quotMap_of_isInnerInverse hβ).2
  have hβ_reg : β.val ∈ regDoubleEquivPreserving E :=
    mem_regDoubleEquivPreserving_iff_bijective_quotMap.mpr ⟨β.property, hβ_bij⟩
  have hval : α.val * β.val * α.val = α.val := congrArg Subtype.val hβ.eq
  exact ⟨⟨β.val, hβ_reg⟩, Subtype.ext hval⟩

/-- Every unit of $T_E(X)$ belongs to $\mathrm{Reg}(T_{E^*}(X))$. -/
theorem isUnit_mem_regDoubleEquivPreserving {E : Setoid X} {α : equivPreserving E}
    (h : IsUnit α) : α ∈ regDoubleEquivPreserving E := by
  obtain ⟨hdouble, hbij⟩ := isUnit_equivPreserving_iff_double_and_bijective.mp h
  refine mem_regDoubleEquivPreserving_iff_bijective_quotMap.mpr ⟨hdouble,
    mem_doubleEquivPreserving_iff_quotMap_injective.mp hdouble, fun q ↦ ?_⟩
  refine Quotient.inductionOn q fun a ↦ ?_
  obtain ⟨x, hx⟩ := hbij.2 a
  exact ⟨Quotient.mk E x, by rw [equivPreservingQuotMap_mk, hx]⟩

/-- The group of units $G_E(X)$ is contained in $\mathrm{Reg}(T_{E^*}(X))$. -/
theorem isUnit_submonoid_le_regDoubleEquivPreserving (E : Setoid X) :
    IsUnit.submonoid (equivPreserving E) ≤ regDoubleEquivPreserving E :=
  fun α h ↦ isUnit_mem_regDoubleEquivPreserving ((IsUnit.mem_submonoid_iff α).mp h)

/-- When the quotient $X / E$ is finite, $\mathrm{Reg}(T_{E^*}(X))$ coincides with
$T_{E^*}(X)$. -/
theorem regDoubleEquivPreserving_eq_doubleEquivPreserving (E : Setoid X) [Finite (Quotient E)] :
    regDoubleEquivPreserving E = doubleEquivPreserving E := by
  refine le_antisymm (regDoubleEquivPreserving_le_doubleEquivPreserving E) fun α hα ↦ ?_
  have hreg : IsRegular (doubleEquivPreserving E) :=
    isRegular_doubleEquivPreserving_iff_finite_quotient.mpr inferInstance
  exact mem_regDoubleEquivPreserving_iff_mem_double_and_regular.mpr ⟨hα, hreg ⟨α, hα⟩⟩

end DoubleEquivRegularity

section Witnesses

/-- The uniform two-block equivalence relation `{{0, 1}, {2, 3}}` on `Fin 4`. -/
def fin4TwoBlockSetoid : Setoid (Fin 4) := Setoid.ker (fun i : Fin 4 ↦ i.val / 2)

/-- Definitional unfolding of `Semigroup.fin4TwoBlockSetoid`. -/
lemma fin4TwoBlockSetoid_def :
    fin4TwoBlockSetoid = Setoid.ker (fun i : Fin 4 ↦ i.val / 2) := rfl

/-- Relational characterization of `Semigroup.fin4TwoBlockSetoid`. -/
@[simp, grind =] theorem fin4TwoBlockSetoid_rel_iff {i j : Fin 4} :
    fin4TwoBlockSetoid i j ↔ i.val / 2 = j.val / 2 := Iff.rfl

/-- `fin4TwoBlockSetoid` is not the discrete equivalence relation $\bot$. -/
theorem fin4TwoBlockSetoid_ne_bot : fin4TwoBlockSetoid ≠ ⊥ := by
  intro h
  have h01 : fin4TwoBlockSetoid (0 : Fin 4) 1 := fin4TwoBlockSetoid_rel_iff.mpr (by decide)
  have hbot01 : (⊥ : Setoid (Fin 4)) (0 : Fin 4) 1 := h ▸ h01
  have heq : (0 : Fin 4) = 1 := hbot01
  exact absurd heq (by decide)

/-- `fin4TwoBlockSetoid` is not the universal equivalence relation $\top$. -/
theorem fin4TwoBlockSetoid_ne_top : fin4TwoBlockSetoid ≠ ⊤ := by
  intro h
  have h02 : fin4TwoBlockSetoid (0 : Fin 4) 2 := h.symm ▸ trivial
  exact absurd (fin4TwoBlockSetoid_rel_iff.mp h02) (by decide)

/-- `fin4TwoBlockSetoid` is a uniform equivalence relation on `Fin 4`. -/
theorem isUniform_fin4TwoBlockSetoid : fin4TwoBlockSetoid.IsUniform := by
  have hequiv : ∀ a : Fin 4, Nonempty ({x : Fin 4 | fin4TwoBlockSetoid x a} ≃ Fin 2) := fun a ↦ by
    by_cases ha : a.val / 2 = 0
    · exact ⟨⟨fun x ↦ ⟨x.val.val, by
          have hx : x.val.val / 2 = 0 :=
            (fin4TwoBlockSetoid_rel_iff.mp x.property).trans ha; omega⟩,
        fun k ↦ ⟨⟨k.val, by omega⟩, by change k.val / 2 = a.val / 2; omega⟩,
        fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩⟩
    · have ha1 : a.val / 2 = 1 := by omega
      exact ⟨⟨fun x ↦ ⟨x.val.val - 2, by
          have hx : x.val.val / 2 = 1 :=
            (fin4TwoBlockSetoid_rel_iff.mp x.property).trans ha1; omega⟩,
        fun k ↦ ⟨⟨k.val + 2, by omega⟩, by change (k.val + 2) / 2 = a.val / 2; omega⟩,
        fun ⟨⟨v, _⟩, hx⟩ ↦ Subtype.ext (Fin.ext (by
          have hv1 : v / 2 = 1 := (fin4TwoBlockSetoid_rel_iff.mp hx).trans ha1
          change (v - 2) + 2 = v; omega)),
        fun ⟨k, _⟩ ↦ Fin.ext (by change (k + 2) - 2 = k; omega)⟩⟩
  rintro A B ⟨a, rfl⟩ ⟨b, rfl⟩
  obtain ⟨ea⟩ := hequiv a; obtain ⟨eb⟩ := hequiv b; exact ⟨ea.trans eb.symm⟩

/-- On `Fin 4` with `fin4TwoBlockSetoid`, $T_E(\mathrm{Fin}\ 4)$ is not regular. -/
theorem not_isRegular_equivPreserving_fin4TwoBlockSetoid :
    ¬ IsRegular (equivPreserving fin4TwoBlockSetoid) := by
  rw [isRegular_equivPreserving_iff]
  rintro (h | h); exacts [fin4TwoBlockSetoid_ne_bot h, fin4TwoBlockSetoid_ne_top h]

/-- On `Fin 4` with `fin4TwoBlockSetoid`, $T_{E^*}(\mathrm{Fin}\ 4)$ is regular. -/
theorem isRegular_doubleEquivPreserving_fin4TwoBlockSetoid :
    IsRegular (doubleEquivPreserving fin4TwoBlockSetoid) :=
  isRegular_doubleEquivPreserving_iff_finite_quotient.mpr inferInstance

/-- On `Fin 4` with `fin4TwoBlockSetoid`, the set of von Neumann regular elements of
$T_E(\mathrm{Fin}\ 4)$ is not closed under multiplication. -/
theorem exists_isVonNeumannRegularElem_mul_not_regular_fin4TwoBlockSetoid :
    ∃ α β : equivPreserving fin4TwoBlockSetoid,
      IsVonNeumannRegularElem α ∧ IsVonNeumannRegularElem β ∧
        ¬ IsVonNeumannRegularElem (α * β) := by
  let f : Fin 4 → Fin 4 := fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2
  let g : Fin 4 → Fin 4 := fun | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 0
  let h : Fin 4 → Fin 4 := fun | 0 => 3 | 1 => 2 | 2 => 2 | 3 => 2
  have hf : ∀ ⦃x y : Fin 4⦄, fin4TwoBlockSetoid x y → fin4TwoBlockSetoid (f x) (f y) := by
    intro x y; rw [fin4TwoBlockSetoid_rel_iff, fin4TwoBlockSetoid_rel_iff]
    revert x y; decide
  have hg : ∀ ⦃x y : Fin 4⦄, fin4TwoBlockSetoid x y → fin4TwoBlockSetoid (g x) (g y) := by
    intro x y; rw [fin4TwoBlockSetoid_rel_iff, fin4TwoBlockSetoid_rel_iff]
    revert x y; decide
  have hh : ∀ ⦃x y : Fin 4⦄, fin4TwoBlockSetoid x y → fin4TwoBlockSetoid (h x) (h y) := by
    intro x y; rw [fin4TwoBlockSetoid_rel_iff, fin4TwoBlockSetoid_rel_iff]
    revert x y; decide
  let α : equivPreserving fin4TwoBlockSetoid := mkEquivPreserving fin4TwoBlockSetoid f hf
  let β : equivPreserving fin4TwoBlockSetoid := mkEquivPreserving fin4TwoBlockSetoid g hg
  have hα : IsVonNeumannRegularElem α := ⟨α, equivPreserving_ext fun x ↦ by
    simp only [α, equivPreservingFun_mul, equivPreservingFun_mkEquivPreserving]
    revert x; decide⟩
  have hβ : IsVonNeumannRegularElem β :=
    ⟨mkEquivPreserving fin4TwoBlockSetoid h hh, equivPreserving_ext fun x ↦ by
      simp only [β, equivPreservingFun_mul, equivPreservingFun_mkEquivPreserving]
      revert x; decide⟩
  refine ⟨α, β, hα, hβ, fun ⟨γ, hγ⟩ ↦ ?_⟩
  have h0 : g (f (equivPreservingFun γ 0)) = 0 := by
    simpa only [α, β, equivPreservingFun_mul, equivPreservingFun_mkEquivPreserving, f, g] using
      congrArg (fun δ ↦ equivPreservingFun δ (0 : Fin 4)) hγ.eq
  have h2 : g (f (equivPreservingFun γ 1)) = 1 := by
    simpa only [α, β, equivPreservingFun_mul, equivPreservingFun_mkEquivPreserving, f, g] using
      congrArg (fun δ ↦ equivPreservingFun δ (2 : Fin 4)) hγ.eq
  have hrel01 : (equivPreservingFun γ 0).val / 2 = (equivPreservingFun γ 1).val / 2 :=
    fin4TwoBlockSetoid_rel_iff.mp
      (equivPreservingFun_rel γ (fin4TwoBlockSetoid_rel_iff.mpr (by decide)))
  revert h0 h2 hrel01
  generalize equivPreservingFun γ 0 = u
  generalize equivPreservingFun γ 1 = v
  revert u v; decide

/-- The successor map `Nat.succ` as an element of $T_{\bot^*}(\mathbb{N})$. -/
def natSuccDoubleEquivPreserving : doubleEquivPreserving (⊥ : Setoid ℕ) :=
  ⟨mkEquivPreserving (⊥ : Setoid ℕ) Nat.succ (fun _ _ h ↦ congrArg Nat.succ h),
    fun _ _ ↦ Nat.succ_inj.symm⟩

/-- Definitional unfolding of `Semigroup.natSuccDoubleEquivPreserving`. -/
lemma natSuccDoubleEquivPreserving_def :
    natSuccDoubleEquivPreserving =
      ⟨mkEquivPreserving (⊥ : Setoid ℕ) Nat.succ (fun _ _ h ↦ congrArg Nat.succ h),
        fun _ _ ↦ Nat.succ_inj.symm⟩ := rfl

/-- Pointwise evaluation of `Semigroup.natSuccDoubleEquivPreserving`. -/
@[simp, grind =] theorem equivPreservingFun_natSuccDoubleEquivPreserving (n : ℕ) :
    equivPreservingFun natSuccDoubleEquivPreserving.val n = n + 1 := rfl

/-- The successor map `Nat.succ` is not von Neumann regular in $T_{\bot^*}(\mathbb{N})$. -/
theorem not_isVonNeumannRegularElem_natSuccDoubleEquivPreserving :
    ¬ IsVonNeumannRegularElem natSuccDoubleEquivPreserving := by
  rw [isVonNeumannRegularElem_doubleEquivPreserving_iff]
  intro h
  obtain ⟨y, hy0, n, hn⟩ := h {x : ℕ | x = 0} (Setoid.mem_classes (⊥ : Setoid ℕ) 0)
  rw [equivPreservingFun_natSuccDoubleEquivPreserving] at hn
  exact Nat.succ_ne_zero n (hn.trans hy0)

/-- Sharpness of finiteness in the Deng–Zeng–Xu theorem: $T_{\bot^*}(\mathbb{N})$ is not
regular. -/
theorem not_isRegular_doubleEquivPreserving_nat_bot :
    ¬ IsRegular (doubleEquivPreserving (⊥ : Setoid ℕ)) :=
  fun h ↦ not_isVonNeumannRegularElem_natSuccDoubleEquivPreserving
    (h natSuccDoubleEquivPreserving)

/-- The non-uniform two-block equivalence relation `{{0, 1}, {2}}` on `Fin 3`. -/
def fin3NonUniformSetoid : Setoid (Fin 3) := Setoid.ker (fun i : Fin 3 ↦ i.val / 2)

/-- Definitional unfolding of `Semigroup.fin3NonUniformSetoid`. -/
lemma fin3NonUniformSetoid_def :
    fin3NonUniformSetoid = Setoid.ker (fun i : Fin 3 ↦ i.val / 2) := rfl

/-- Relational characterization of `Semigroup.fin3NonUniformSetoid`. -/
@[simp, grind =] theorem fin3NonUniformSetoid_rel_iff {i j : Fin 3} :
    fin3NonUniformSetoid i j ↔ i.val / 2 = j.val / 2 := Iff.rfl

/-- `fin3NonUniformSetoid` is not uniform on `Fin 3`. -/
theorem not_isUniform_fin3NonUniformSetoid : ¬ fin3NonUniformSetoid.IsUniform := by
  intro hunif
  obtain ⟨e⟩ := hunif (fin3NonUniformSetoid.mem_classes (0 : Fin 3))
    (fin3NonUniformSetoid.mem_classes (2 : Fin 3))
  have h2_uniq : ∀ u : {x : Fin 3 | fin3NonUniformSetoid x 2}, u.val = 2 := by
    rintro ⟨⟨v, hv⟩, hx⟩
    have hv2 : v / 2 = 1 := fin3NonUniformSetoid_rel_iff.mp hx
    exact Fin.ext (by change v = 2; omega)
  let u0 : {x : Fin 3 | fin3NonUniformSetoid x 0} := ⟨0, fin3NonUniformSetoid_rel_iff.mpr rfl⟩
  let u1 : {x : Fin 3 | fin3NonUniformSetoid x 0} :=
    ⟨1, fin3NonUniformSetoid_rel_iff.mpr (by decide)⟩
  have he_eq : e u0 = e u1 := Subtype.ext ((h2_uniq (e u0)).trans (h2_uniq (e u1)).symm)
  exact absurd (congrArg Subtype.val (e.injective he_eq) : (0 : Fin 3) = 1) (by decide)

end Witnesses

end Semigroup
