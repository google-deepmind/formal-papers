/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Group.CanonicalHypergroup.Defs
public import Mathlib.Algebra.Free
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.Group.Fin.Basic

/-!
# Left Almost Groupoids and Left Almost Hypergroupoids

This module develops the theory of left almost groupoids ($\mathcal{LA}$-groupoids, or
Abel--Grassmann's groupoids) and left almost hypergroupoids ($\mathcal{LA}$-hypergroupoids),
together with their nonempty subset algebras, singleton embeddings, parenthesized power evaluations,
and separating countermodels. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Left almost groupoids (`PaperLib.Hyperop.IsLeftInversiveMul`,
   `PaperLib.LeftAlmostGroupoid`)**: binary magmas satisfying the left inversive identity
   $(a \cdot b) \cdot c = (c \cdot b) \cdot a$, the derived medial law
   $(a \cdot b) \cdot (c \cdot d) = (a \cdot c) \cdot (b \cdot d)$, left-identity
   left-commutativity, two-sided identity rigidity yielding a `CommMonoid`, and the embedding of
   commutative semigroups.
2. **Concrete separating models (`PaperLib.Hyperop.DiffMagma`, `PaperLib.Hyperop.LeftZeroMagma`)**:
   the reversed subtraction magma $x \star y = y - x$ on an additive abelian group (a
   non-associative $\mathcal{LA}$-groupoid whenever $\exists a,\, a + a \ne 0$) and the left-zero
   semigroup $x \cdot y = x$ on a nontrivial carrier (a semigroup failing the left inversive law).
3. **Nonempty subset algebra (`PaperLib.Hyperop.NonemptySubset`)**: the power-set algebra
   $\mathcal{P}^*(H) = \{A \subseteq H \mid A \ne \emptyset\}$ equipped with the singleton
   embedding and setwise hyperproduct multiplication.
4. **Left almost hypergroupoids (`PaperLib.Hyperop.IsLeftInversive`,
   `PaperLib.LeftAlmostHypergroupoid`)**: hypergroupoids satisfying
   $(a \circ b) * \{c\} = (c \circ b) * \{a\}$, equivalence with setwise left inversiveness on
   $\mathcal{P}(H)$ and $\mathcal{P}^*(H)$, and setwise mediality.
5. **Singleton embedding, parenthesized powers, and multivalued countermodel**: the singleton
   functor `PaperLib.Hyperop.singletonHop` /
   `PaperLib.LeftAlmostGroupoid.toLeftAlmostHypergroupoid`, tree evaluation
   `PaperLib.FreeMagma.evalConst` (with associativity invariance
   `PaperLib.FreeMagma.evalConst_eq_of_isAssoc`), and the genuinely multivalued $6$-element
   $\mathcal{LA}$-hypergroupoid `PaperLib.Hyperop.ParityShift6` witnessing power non-associativity
   at length $3$.

## Main definitions

- `PaperLib.Hyperop.IsLeftInversiveMul`, `PaperLib.LeftAlmostGroupoid`,
  `PaperLib.LeftAlmostGroupoid.toCommMonoid`, `PaperLib.CommSemigroup.toLeftAlmostGroupoid`:
  left almost groupoids, identity collapse to commutative monoids, and commutative semigroup
  embedding.
- `PaperLib.Hyperop.DiffMagma`, `PaperLib.Hyperop.LeftZeroMagma`: concrete magmas separating
  semigroups from left almost groupoids.
- `PaperLib.Hyperop.NonemptySubset`, `PaperLib.Hyperop.NonemptySubset.singleton`,
  `PaperLib.Hyperop.NonemptySubset.instMul`, `PaperLib.Hyperop.IsLeftInversive`,
  `PaperLib.LeftAlmostHypergroupoid`,
  `PaperLib.LeftAlmostHypergroupoid.instLeftAlmostGroupoidNonemptySubset`: nonempty subset algebra
  and left almost hypergroupoids.
- `PaperLib.Hyperop.singletonHop`, `PaperLib.Hyperop.singletonHypergroupoid`,
  `PaperLib.LeftAlmostGroupoid.toLeftAlmostHypergroupoid`, `PaperLib.FreeMagma.evalConst`,
  `PaperLib.Hyperop.ParityShift6`: singleton embedding, parenthesized powers, and the genuinely
  multivalued $6$-element $\mathcal{LA}$-hypergroupoid on $\mathbb{Z}/6\mathbb{Z}$.

## Main results

- `PaperLib.LeftAlmostGroupoid.mul_medial`,
  `PaperLib.LeftAlmostGroupoid.mul_left_comm_of_left_id`,
  `PaperLib.LeftAlmostGroupoid.mul_comm_of_id`, `PaperLib.LeftAlmostGroupoid.mul_assoc_of_id`:
  medial law, left-commutativity under a left identity, and commutativity/associativity under a
  two-sided identity.
- `PaperLib.Hyperop.DiffMagma.not_mul_assoc`,
  `PaperLib.Hyperop.DiffMagma.exists_nontrivial_not_semigroup`,
  `PaperLib.Hyperop.LeftZeroMagma.not_isLeftInversiveMul`,
  `PaperLib.Hyperop.LeftZeroMagma.exists_nontrivial_semigroup_not_leftAlmostGroupoid`:
  strict separation between semigroups and left almost groupoids.
- `PaperLib.Hyperop.isLeftInversive_iff_hopSet`,
  `PaperLib.Hyperop.IsLeftInversive.hopSet_medial`,
  `PaperLib.LeftAlmostHypergroupoid.hopSet_medial`,
  `PaperLib.Hypergroupoid.isLeftInversive_iff_nonemptySubset`: setwise left-inversive
  characterizations and setwise mediality.
- `PaperLib.Hyperop.isLeftInversive_singletonHop_iff`,
  `PaperLib.FreeMagma.evalConst_eq_of_isAssoc`, `PaperLib.Hyperop.ParityShift6.hop_nontrivial`,
  `PaperLib.Hyperop.ParityShift6.elem_cube_ne`,
  `PaperLib.Hyperop.ParityShift6.nonemptySubset_evalConst_ne`: singleton equivalence, tree
  evaluation invariance under associativity, and power non-associativity in `ParityShift6`.

## References

- M. A. Kazim and M. Naseeruddin, *On almost semigroups*, Aligarh Bull. Math. **2** (1972),
  1--7.
- Q. Mushtaq and Q. Iqbal, *Decomposition of a locally associative LA-semigroup*, Semigroup Forum
  **41** (1990), no. 1, 155--164, doi:10.1007/bf02573386.
- P. V. Protić and N. Stevanović, *AG-test and some general properties of Abel-Grassmann's
  groupoids*, Pure Math. Appl. **6** (1995), no. 4, 371--383.
- P. Corsini and V. Leoreanu, *Applications of Hyperstructure Theory*, Advances in Mathematics,
  vol. 5, Kluwer Academic Publishers, 2003, doi:10.1007/978-1-4757-3714-1.
- K. Hila and J. Dine, *On hyperideals in left almost semihypergroups*, ISRN Algebra **2011**
  (2011), 1--8, doi:10.5402/2011/953124.
* Niovi Kehayopulu, *Comment to: "Generalized hyperideals in locally associative left almost
  semihypergroups"*, arXiv:2103.03107 (2021) (source licensed under CC BY 4.0).

## Tags

left almost groupoid, Abel-Grassmann groupoid, left almost hypergroupoid, medial law,
nonempty subset algebra
-/

public section

namespace PaperLib

open _root_.Hyperop (hopSet hopLeft hopRight mem_hopSet_iff hopSet_singleton_singleton
  hopSet_singleton_left hopSet_singleton_right hopLeft_singleton)

/-! ### Section 1: Left Almost Groupoids -/

namespace Hyperop

/-- A binary operation `mul : S → S → S` satisfies the left inversive law if
`(a * b) * c = (c * b) * a` for all `a, b, c : S`. -/
@[expose] def IsLeftInversiveMul {S : Type*} (mul : S → S → S) : Prop :=
  ∀ a b c : S, mul (mul a b) c = mul (mul c b) a

/-- Definitional unfolding of `PaperLib.Hyperop.IsLeftInversiveMul`. -/
lemma isLeftInversiveMul_def {S : Type*} (mul : S → S → S) :
    IsLeftInversiveMul mul = ∀ a b c : S, mul (mul a b) c = mul (mul c b) a := rfl

/-- Characterization of `PaperLib.Hyperop.IsLeftInversiveMul` by the elementwise left inversive
identity. -/
@[grind =] theorem isLeftInversiveMul_iff {S : Type*} {mul : S → S → S} :
    IsLeftInversiveMul mul ↔ ∀ a b c : S, mul (mul a b) c = mul (mul c b) a := Iff.rfl

end Hyperop

/-- A left almost groupoid ($\mathcal{LA}$-groupoid, or Abel--Grassmann's groupoid) is a
carrier type `S` equipped with a binary multiplication `*` satisfying the left inversive law
`(a * b) * c = (c * b) * a` for all `a, b, c : S`. -/
class LeftAlmostGroupoid (S : Type*) extends Mul S where
  /-- Left inversive law `(a * b) * c = (c * b) * a` for all `a, b, c : S`. -/
  mul_left_inversive (a b c : S) : (a * b) * c = (c * b) * a

namespace LeftAlmostGroupoid

/-- The binary multiplication of any `LeftAlmostGroupoid S` satisfies
`PaperLib.Hyperop.IsLeftInversiveMul`. -/
theorem isLeftInversiveMul (S : Type*) [LeftAlmostGroupoid S] :
    Hyperop.IsLeftInversiveMul (fun a b : S ↦ a * b) :=
  mul_left_inversive

/-- Every left almost groupoid satisfies the medial identity
`(a * b) * (c * d) = (a * c) * (b * d)`. -/
theorem mul_medial {S : Type*} [LeftAlmostGroupoid S] (a b c d : S) :
    (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [mul_left_inversive a b (c * d), mul_left_inversive c d b, mul_left_inversive (b * d) c a]

/-- In a left almost groupoid admitting a left identity `e`, multiplication is left-commutative:
`a * (b * c) = b * (a * c)` for all `a, b, c : S`. -/
theorem mul_left_comm_of_left_id {S : Type*} [LeftAlmostGroupoid S]
    {e : S} (he : ∀ x : S, e * x = x) (a b c : S) :
    a * (b * c) = b * (a * c) := by
  calc
    a * (b * c) = (e * a) * (b * c) := by rw [he a]
    _ = (e * b) * (a * c) := mul_medial e a b c
    _ = b * (a * c) := by rw [he b]

/-- In a left almost groupoid admitting a two-sided identity `e`, multiplication is commutative:
`a * b = b * a` for all `a, b : S`. -/
theorem mul_comm_of_id {S : Type*} [LeftAlmostGroupoid S]
    {e : S} (hel : ∀ x : S, e * x = x) (her : ∀ x : S, x * e = x) (a b : S) :
    a * b = b * a := by
  calc
    a * b = (e * a) * b := by rw [hel a]
    _ = (b * a) * e := mul_left_inversive e a b
    _ = b * a := her (b * a)

/-- In a left almost groupoid admitting a two-sided identity `e`, multiplication is associative:
`(a * b) * c = a * (b * c)` for all `a, b, c : S`. -/
theorem mul_assoc_of_id {S : Type*} [LeftAlmostGroupoid S]
    {e : S} (hel : ∀ x : S, e * x = x) (her : ∀ x : S, x * e = x) (a b c : S) :
    (a * b) * c = a * (b * c) := by
  calc
    (a * b) * c = (c * b) * a := mul_left_inversive a b c
    _ = a * (c * b) := mul_comm_of_id hel her (c * b) a
    _ = a * (b * c) := by rw [mul_comm_of_id hel her c b]

/-- A left almost groupoid equipped with a two-sided identity `e` forms a `CommMonoid`. -/
@[expose, instance_reducible]
def toCommMonoid (S : Type*) [LeftAlmostGroupoid S]
    (e : S) (hel : ∀ x : S, e * x = x) (her : ∀ x : S, x * e = x) : CommMonoid S where
  one := e
  one_mul := hel
  mul_one := her
  mul_assoc := mul_assoc_of_id hel her
  mul_comm := mul_comm_of_id hel her

end LeftAlmostGroupoid

/-- Every commutative semigroup is canonically a left almost groupoid. -/
@[expose, instance_reducible]
def CommSemigroup.toLeftAlmostGroupoid (S : Type*) [CommSemigroup S] :
    LeftAlmostGroupoid S where
  mul_left_inversive a b c := by
    rw [mul_comm (a * b) c, mul_comm a b, ← mul_assoc c b a]

/-! ### Section 2: Concrete Separating Models -/

namespace Hyperop

/-- Type wrapper equipping an additive abelian group `G` with the reversed subtraction operation
`x * y = y - x`, forming a left almost groupoid that is non-associative whenever `G` has an
element of order not dividing `2`. -/
@[ext]
structure DiffMagma (G : Type*) where
  /-- Wrap an element of `G` into `DiffMagma G`. -/
  ofVal ::
  /-- Underlying element of `G`. -/
  val : G

namespace DiffMagma

variable {G : Type*}

/-- Unwrapping `PaperLib.Hyperop.DiffMagma.ofVal x` recovers `x`. -/
@[simp] theorem val_ofVal (x : G) : (ofVal x).val = x := rfl

/-- Re-wrapping the underlying element of `DiffMagma G` yields the same element. -/
@[simp] theorem ofVal_val (x : DiffMagma G) : ofVal x.val = x := rfl

/-- Canonical equivalence between `DiffMagma G` and `G`. -/
@[expose] def equiv : DiffMagma G ≃ G where
  toFun := val
  invFun := ofVal
  left_inv _ := rfl
  right_inv _ := rfl

/-- Applying `PaperLib.Hyperop.DiffMagma.equiv` extracts the underlying element of `G`. -/
@[simp, grind =] theorem equiv_apply (x : DiffMagma G) : equiv x = x.val := rfl

/-- Applying the inverse of `PaperLib.Hyperop.DiffMagma.equiv` wraps an element via
`PaperLib.Hyperop.DiffMagma.ofVal`. -/
@[simp, grind =] theorem equiv_symm_apply (x : G) : equiv.symm x = ofVal x := rfl

/-- `DiffMagma G` is nontrivial whenever `G` is nontrivial. -/
instance instNontrivial [Nontrivial G] : Nontrivial (DiffMagma G) :=
  equiv.symm.injective.nontrivial

/-- Any additive abelian group `G` becomes a `LeftAlmostGroupoid` under `x * y = y - x`. -/
instance instLeftAlmostGroupoid [AddCommGroup G] : LeftAlmostGroupoid (DiffMagma G) where
  mul x y := ⟨y.val - x.val⟩
  mul_left_inversive a b c := by
    ext
    change c.val - (b.val - a.val) = a.val - (b.val - c.val)
    rw [sub_sub_eq_add_sub, sub_sub_eq_add_sub, add_comm c.val a.val]

/-- Underlying group element of a product in `DiffMagma G`: `(x * y).val = y.val - x.val`. -/
@[simp, grind =] theorem val_mul [AddCommGroup G] (x y : DiffMagma G) :
    (x * y).val = y.val - x.val := rfl

/-- Multiplication in `DiffMagma G` fails associativity whenever there exists `a : G` with
`a + a ≠ 0`. -/
theorem not_mul_assoc [AddCommGroup G] (ha : ∃ a : G, a + a ≠ 0) :
    ¬ ∀ a b c : DiffMagma G, (a * b) * c = a * (b * c) := by
  rcases ha with ⟨a, ha⟩
  intro hass
  have h := congrArg val (hass (ofVal a) (ofVal 0) (ofVal 0))
  simp only [val_mul, sub_zero, zero_sub, neg_neg] at h
  exact ha (add_eq_zero_iff_eq_neg.mpr h)

/-- There exists a nontrivial left almost groupoid (`DiffMagma (Fin 3)`) whose multiplication is
not associative. -/
theorem exists_nontrivial_not_semigroup :
    ∃ (S : Type) (_ : Nontrivial S) (_ : LeftAlmostGroupoid S),
      ¬ ∀ a b c : S, (a * b) * c = a * (b * c) :=
  ⟨DiffMagma (Fin 3), inferInstance, inferInstance, not_mul_assoc ⟨1, by decide⟩⟩

end DiffMagma

/-- Type wrapper equipping a carrier `S` with the left-zero multiplication `x * y = x`, forming a
semigroup that fails the left inversive law whenever `S` has at least two elements. -/
@[ext]
structure LeftZeroMagma (S : Type*) where
  /-- Wrap an element of `S` into `LeftZeroMagma S`. -/
  ofVal ::
  /-- Underlying element of `S`. -/
  val : S

namespace LeftZeroMagma

variable {S : Type*}

/-- Unwrapping `PaperLib.Hyperop.LeftZeroMagma.ofVal x` recovers `x`. -/
@[simp] theorem val_ofVal (x : S) : (ofVal x).val = x := rfl

/-- Re-wrapping the underlying element of `LeftZeroMagma S` yields the same element. -/
@[simp] theorem ofVal_val (x : LeftZeroMagma S) : ofVal x.val = x := rfl

/-- Canonical equivalence between `LeftZeroMagma S` and `S`. -/
@[expose] def equiv : LeftZeroMagma S ≃ S where
  toFun := val
  invFun := ofVal
  left_inv _ := rfl
  right_inv _ := rfl

/-- Applying `PaperLib.Hyperop.LeftZeroMagma.equiv` extracts the underlying element of `S`. -/
@[simp, grind =] theorem equiv_apply (x : LeftZeroMagma S) : equiv x = x.val := rfl

/-- Applying the inverse of `PaperLib.Hyperop.LeftZeroMagma.equiv` wraps an element via
`PaperLib.Hyperop.LeftZeroMagma.ofVal`. -/
@[simp, grind =] theorem equiv_symm_apply (x : S) : equiv.symm x = ofVal x := rfl

/-- `LeftZeroMagma S` is nontrivial whenever `S` is nontrivial. -/
instance instNontrivial [Nontrivial S] : Nontrivial (LeftZeroMagma S) :=
  equiv.symm.injective.nontrivial

/-- Every carrier `S` forms a semigroup under the left-zero multiplication `x * y = x`. -/
instance instSemigroup : Semigroup (LeftZeroMagma S) where
  mul x _ := x
  mul_assoc _ _ _ := rfl

/-- Underlying element of a product in `LeftZeroMagma S`: `(x * y).val = x.val`. -/
@[simp, grind =] theorem val_mul (x y : LeftZeroMagma S) : (x * y).val = x.val := rfl

/-- On any nontrivial carrier `S`, the left-zero multiplication on `LeftZeroMagma S` fails
`PaperLib.Hyperop.IsLeftInversiveMul`. -/
theorem not_isLeftInversiveMul [Nontrivial S] :
    ¬ IsLeftInversiveMul (fun a b : LeftZeroMagma S ↦ a * b) := by
  intro h
  obtain ⟨a, c, hac⟩ := exists_pair_ne (LeftZeroMagma S)
  have heq := congrArg val (h a a c)
  simp only [val_mul] at heq
  exact hac (LeftZeroMagma.ext heq)

/-- There exists a nontrivial semigroup (`LeftZeroMagma Bool`) whose multiplication is not a left
almost groupoid operation. -/
theorem exists_nontrivial_semigroup_not_leftAlmostGroupoid :
    ∃ (S : Type) (_ : Nontrivial S) (_ : Semigroup S),
      ¬ IsLeftInversiveMul (fun a b : S ↦ a * b) :=
  ⟨LeftZeroMagma Bool, inferInstance, inferInstance, not_isLeftInversiveMul⟩

end LeftZeroMagma

/-! ### Section 3: Nonempty Subset Algebra -/

/-- The family $\mathcal{P}^*(H) = \{A \subseteq H \mid A \ne \emptyset\}$ of nonempty subsets of
a carrier `H`. -/
abbrev NonemptySubset (H : Type*) := {A : Set H // A.Nonempty}

namespace NonemptySubset

variable {H : Type*}

/-- Two nonempty subsets of `H` are equal if and only if their underlying sets coincide. -/
@[ext] lemma ext {A B : NonemptySubset H} (h : (A : Set H) = B) : A = B :=
  Subtype.ext h

/-- The singleton embedding `x ↦ {x}` from `H` into `NonemptySubset H`. -/
@[expose] def singleton (x : H) : NonemptySubset H := ⟨{x}, Set.singleton_nonempty x⟩

/-- The underlying set of `PaperLib.Hyperop.NonemptySubset.singleton x` is `{x}`. -/
@[simp, grind =] lemma coe_singleton (x : H) :
    ((singleton x : NonemptySubset H) : Set H) = {x} := rfl

/-- Membership in `PaperLib.Hyperop.NonemptySubset.singleton x` characterizes equality with
`x`. -/
@[grind =] lemma mem_singleton_iff {x y : H} :
    y ∈ (singleton x : NonemptySubset H).val ↔ y = x := Iff.rfl

/-- The singleton embedding `PaperLib.Hyperop.NonemptySubset.singleton : H → NonemptySubset H` is
injective. -/
theorem singleton_injective : Function.Injective (singleton (H := H)) :=
  fun _ _ h ↦ Set.singleton_injective (congrArg Subtype.val h)

/-- Induced binary multiplication $A * B = \bigcup_{a \in A} \bigcup_{b \in B} (a \circ b)$ on
`NonemptySubset H` for a `Hypergroupoid H`. -/
instance instMul [Hypergroupoid H] : Mul (NonemptySubset H) where
  mul A B := ⟨hopSet Hypergroupoid.hop A.val B.val,
    (Hypergroupoid.isTotal H).hopSet_nonempty A.property B.property⟩

/-- The underlying set of `A * B` in `NonemptySubset H` is
`Hyperop.hopSet Hypergroupoid.hop A.1 B.1`. -/
@[simp, grind =] lemma coe_mul [Hypergroupoid H] (A B : NonemptySubset H) :
    ((A * B : NonemptySubset H) : Set H) = hopSet Hypergroupoid.hop A.val B.val := rfl

/-- Membership in `A * B` in `NonemptySubset H`: $z \in A * B$ if and only if there exist
$a \in A$ and $b \in B$ with $z \in a \circ b$. -/
@[grind =] lemma mem_mul_iff [Hypergroupoid H] {A B : NonemptySubset H} {z : H} :
    z ∈ (A * B : NonemptySubset H).val ↔ ∃ a ∈ A.val, ∃ b ∈ B.val, z ∈ Hypergroupoid.hop a b :=
  mem_hopSet_iff

/-- Multiplication of singletons in `NonemptySubset H` recovers the elementwise hyperproduct
`Hypergroupoid.hop a b`. -/
@[grind =] lemma singleton_mul_singleton [Hypergroupoid H] (a b : H) :
    ((singleton a * singleton b : NonemptySubset H) : Set H) = Hypergroupoid.hop a b := by
  rw [coe_mul, coe_singleton, coe_singleton, hopSet_singleton_singleton]

/-- Left multiplication by a singleton `{a}` in `NonemptySubset H` equals `hopLeft`:
`{a} * B = a ∘ B`. -/
@[grind =] lemma singleton_mul [Hypergroupoid H] (a : H) (B : NonemptySubset H) :
    ((singleton a * B : NonemptySubset H) : Set H) = hopLeft Hypergroupoid.hop a B.val := by
  rw [coe_mul, coe_singleton, hopSet_singleton_left]

/-- Right multiplication by a singleton `{b}` in `NonemptySubset H` equals `hopRight`:
`A * {b} = A ∘ b`. -/
@[grind =] lemma mul_singleton [Hypergroupoid H] (A : NonemptySubset H) (b : H) :
    ((A * singleton b : NonemptySubset H) : Set H) = hopRight Hypergroupoid.hop A.val b := by
  rw [coe_mul, coe_singleton, hopSet_singleton_right]

end NonemptySubset

/-! ### Section 4: Left Almost Hypergroupoids -/

/-- A binary hyperoperation `hop : H → H → Set H` satisfies the left inversive law if
`(a ∘ b) * {c} = (c ∘ b) * {a}` for all `a, b, c : H`. -/
@[expose] def IsLeftInversive {H : Type*} (hop : H → H → Set H) : Prop :=
  ∀ a b c : H, hopSet hop (hop a b) {c} = hopSet hop (hop c b) {a}

/-- Definitional unfolding of `PaperLib.Hyperop.IsLeftInversive`. -/
lemma isLeftInversive_def {H : Type*} (hop : H → H → Set H) :
    IsLeftInversive hop =
      ∀ a b c : H, hopSet hop (hop a b) {c} = hopSet hop (hop c b) {a} := rfl

/-- Characterization of `PaperLib.Hyperop.IsLeftInversive` by singleton-right setwise
products. -/
@[grind =] theorem isLeftInversive_iff {H : Type*} {hop : H → H → Set H} :
    IsLeftInversive hop ↔
      ∀ a b c : H, hopSet hop (hop a b) {c} = hopSet hop (hop c b) {a} := Iff.rfl

/-- Characterization of `PaperLib.Hyperop.IsLeftInversive` in terms of `hopRight`:
`hopRight hop (hop a b) c = hopRight hop (hop c b) a` for all `a, b, c : H`. -/
theorem isLeftInversive_iff_hopRight {H : Type*} {hop : H → H → Set H} :
    IsLeftInversive hop ↔
      ∀ a b c : H, hopRight hop (hop a b) c = hopRight hop (hop c b) a := by
  simp only [isLeftInversive_iff, hopSet_singleton_right]

private lemma mem_hopSet_hopSet_swap {H : Type*} {hop : H → H → Set H}
    (h : IsLeftInversive hop) {A B C : Set H} {z : H}
    (hz : z ∈ hopSet hop (hopSet hop A B) C) :
    z ∈ hopSet hop (hopSet hop C B) A := by
  rw [mem_hopSet_iff] at hz ⊢
  rcases hz with ⟨u, hu, c, hc, hzu⟩
  rw [mem_hopSet_iff] at hu
  rcases hu with ⟨a, ha, b, hb, huab⟩
  have hzc : z ∈ hopSet hop (hop a b) {c} :=
    mem_hopSet_iff.mpr ⟨u, huab, c, Set.mem_singleton c, hzu⟩
  rw [h a b c, mem_hopSet_iff] at hzc
  rcases hzc with ⟨v, hv, c', hc', hzv⟩
  rw [Set.mem_singleton_iff] at hc'
  subst c'
  exact ⟨v, mem_hopSet_iff.mpr ⟨c, hc, b, hb, hv⟩, a, ha, hzv⟩

/-- A binary hyperoperation `hop` satisfies the left inversive law if and only if its setwise
lifting `hopSet hop` satisfies `(A * B) * C = (C * B) * A` for all subsets `A, B, C : Set H`. -/
theorem isLeftInversive_iff_hopSet {H : Type*} {hop : H → H → Set H} :
    IsLeftInversive hop ↔
      ∀ A B C : Set H, hopSet hop (hopSet hop A B) C = hopSet hop (hopSet hop C B) A := by
  constructor
  · intro h A B C
    exact Set.Subset.antisymm (fun _ ↦ mem_hopSet_hopSet_swap h) (fun _ ↦ mem_hopSet_hopSet_swap h)
  · intro h a b c
    simpa only [hopSet_singleton_singleton] using h {a} {b} {c}

/-- Setwise medial identity: if `hop` satisfies `PaperLib.Hyperop.IsLeftInversive`, then
`(A * B) * (C * D) = (A * C) * (B * D)` for all subsets `A, B, C, D : Set H`. -/
theorem IsLeftInversive.hopSet_medial {H : Type*} {hop : H → H → Set H}
    (h : IsLeftInversive hop) (A B C D : Set H) :
    hopSet hop (hopSet hop A B) (hopSet hop C D) =
      hopSet hop (hopSet hop A C) (hopSet hop B D) := by
  have hs := isLeftInversive_iff_hopSet.mp h
  rw [hs A B (hopSet hop C D), hs C D B, hs (hopSet hop B D) C A]

end Hyperop

/-- A left almost hypergroupoid ($\mathcal{LA}$-hypergroupoid) is a hypergroupoid `(H, hop)`
whose binary hyperoperation satisfies the left inversive law
`(a ∘ b) * {c} = (c ∘ b) * {a}` for all `a, b, c : H`. -/
class LeftAlmostHypergroupoid (H : Type*) extends Hypergroupoid H where
  /-- Left inversive law `(a ∘ b) * {c} = (c ∘ b) * {a}` for all `a, b, c : H`. -/
  hop_left_inversive (a b c : H) :
    hopSet hop (hop a b) {c} = hopSet hop (hop c b) {a}

namespace LeftAlmostHypergroupoid

/-- The binary hyperoperation of any `LeftAlmostHypergroupoid H` satisfies
`PaperLib.Hyperop.IsLeftInversive`. -/
theorem isLeftInversive (H : Type*) [LeftAlmostHypergroupoid H] :
    Hyperop.IsLeftInversive (Hypergroupoid.hop (H := H)) :=
  hop_left_inversive

/-- The nonempty subsets `PaperLib.Hyperop.NonemptySubset H` of a `LeftAlmostHypergroupoid H`
form a `LeftAlmostGroupoid` under setwise multiplication. -/
instance instLeftAlmostGroupoidNonemptySubset (H : Type*) [LeftAlmostHypergroupoid H] :
    LeftAlmostGroupoid (Hyperop.NonemptySubset H) where
  mul_left_inversive A B C := by
    ext z
    simp only [Hyperop.NonemptySubset.coe_mul]
    rw [Hyperop.isLeftInversive_iff_hopSet.mp (isLeftInversive H) A.val B.val C.val]

/-- Lifted subset left inversive law `(A * B) * C = (C * B) * A` in a
`LeftAlmostHypergroupoid H`. -/
theorem hopSet_left_inversive {H : Type*} [LeftAlmostHypergroupoid H] (A B C : Set H) :
    hopSet Hypergroupoid.hop (hopSet Hypergroupoid.hop A B) C =
      hopSet Hypergroupoid.hop (hopSet Hypergroupoid.hop C B) A :=
  Hyperop.isLeftInversive_iff_hopSet.mp (isLeftInversive H) A B C

/-- Lifted subset medial law `(A * B) * (C * D) = (A * C) * (B * D)` in a
`LeftAlmostHypergroupoid H`. -/
theorem hopSet_medial {H : Type*} [LeftAlmostHypergroupoid H] (A B C D : Set H) :
    hopSet Hypergroupoid.hop
        (hopSet Hypergroupoid.hop A B) (hopSet Hypergroupoid.hop C D) =
      hopSet Hypergroupoid.hop
        (hopSet Hypergroupoid.hop A C) (hopSet Hypergroupoid.hop B D) :=
  (isLeftInversive H).hopSet_medial A B C D

end LeftAlmostHypergroupoid

/-- A hypergroupoid `(H, hop)` satisfies `PaperLib.Hyperop.IsLeftInversive` if and only if its
nonempty subset algebra `(PaperLib.Hyperop.NonemptySubset H, *)` satisfies
`PaperLib.Hyperop.IsLeftInversiveMul`. -/
theorem Hypergroupoid.isLeftInversive_iff_nonemptySubset (H : Type*) [Hypergroupoid H] :
    Hyperop.IsLeftInversive (Hypergroupoid.hop (H := H)) ↔
      Hyperop.IsLeftInversiveMul (fun A B : Hyperop.NonemptySubset H ↦ A * B) := by
  constructor
  · intro h
    rw [Hyperop.isLeftInversiveMul_iff]
    intro A B C
    apply Hyperop.NonemptySubset.ext
    simpa only [Hyperop.NonemptySubset.coe_mul] using
      Hyperop.isLeftInversive_iff_hopSet.mp h A.val B.val C.val
  · intro h
    rw [Hyperop.isLeftInversive_iff]
    intro a b c
    have hs := congrArg Subtype.val
      (h (Hyperop.NonemptySubset.singleton a) (Hyperop.NonemptySubset.singleton b)
        (Hyperop.NonemptySubset.singleton c))
    simpa only [Hyperop.NonemptySubset.coe_mul, Hyperop.NonemptySubset.coe_singleton,
      hopSet_singleton_left, hopLeft_singleton] using hs

/-! ### Section 5: Singleton Embedding, Parenthesized Powers, and Multivalued Witness -/

namespace Hyperop

/-- Singleton hyperoperation `x ∘ y = {mul x y}` induced by a binary operation
`mul : S → S → S`. -/
@[expose] def singletonHop {S : Type*} (mul : S → S → S) (x y : S) : Set S := {mul x y}

/-- Definitional unfolding of `PaperLib.Hyperop.singletonHop`. -/
lemma singletonHop_def {S : Type*} (mul : S → S → S) (x y : S) :
    singletonHop mul x y = {mul x y} := rfl

/-- Membership characterization for `PaperLib.Hyperop.singletonHop`: `z ∈ singletonHop mul x y`
if and only if `z = mul x y`. -/
@[simp, grind =] theorem mem_singletonHop_iff {S : Type*} {mul : S → S → S} {x y z : S} :
    z ∈ singletonHop mul x y ↔ z = mul x y := Set.mem_singleton_iff

/-- The singleton hyperoperation `PaperLib.Hyperop.singletonHop mul` is left inversive if and only
if `mul` satisfies `PaperLib.Hyperop.IsLeftInversiveMul`. -/
theorem isLeftInversive_singletonHop_iff {S : Type*} (mul : S → S → S) :
    IsLeftInversive (singletonHop mul) ↔ IsLeftInversiveMul mul := by
  simp only [isLeftInversive_iff, isLeftInversiveMul_iff, singletonHop_def,
    hopSet_singleton_singleton, Set.singleton_eq_singleton_iff]

/-- The singleton `Hypergroupoid` on a carrier `S` equipped with `mul : S → S → S`, defined by
`hop x y = {mul x y}`. -/
@[expose, instance_reducible]
def singletonHypergroupoid {S : Type*} (mul : S → S → S) : Hypergroupoid S where
  hop := singletonHop mul
  hop_nonempty x y := Set.singleton_nonempty (mul x y)

end Hyperop

/-- Every `LeftAlmostGroupoid S` canonically induces a `LeftAlmostHypergroupoid S` via the
singleton hyperoperation `x ∘ y = {x * y}`. -/
@[expose, instance_reducible]
def LeftAlmostGroupoid.toLeftAlmostHypergroupoid (S : Type*) [LeftAlmostGroupoid S] :
    LeftAlmostHypergroupoid S where
  toHypergroupoid := Hyperop.singletonHypergroupoid (· * ·)
  hop_left_inversive a b c :=
    (Hyperop.isLeftInversive_singletonHop_iff (· * ·)).mpr
      (LeftAlmostGroupoid.isLeftInversiveMul S) a b c

namespace FreeMagma

open _root_.FreeMagma (of recOnMul length length_pos)

/-- Evaluates a parenthesized binary tree `t : FreeMagma Unit` at a constant element `x : α`
using the binary operation `mul : α → α → α`. -/
@[expose] def evalConst {α : Type*} (mul : α → α → α) (x : α) : FreeMagma Unit → α
  | of _ => x
  | t₁ * t₂ => mul (evalConst mul x t₁) (evalConst mul x t₂)

/-- Evaluating `PaperLib.FreeMagma.evalConst` on a single leaf `FreeMagma.of u` returns `x`. -/
@[simp, grind =] theorem evalConst_of {α : Type*} (mul : α → α → α) (x : α) (u : Unit) :
    evalConst mul x (of u) = x := rfl

/-- Evaluating `PaperLib.FreeMagma.evalConst` on a product tree `t₁ * t₂` applies `mul` to the
evaluations of `t₁` and `t₂`. -/
@[simp, grind =] theorem evalConst_mul {α : Type*} (mul : α → α → α) (x : α)
    (t₁ t₂ : FreeMagma Unit) :
    evalConst mul x (t₁ * t₂) = mul (evalConst mul x t₁) (evalConst mul x t₂) := rfl

private def rightIter {α : Type*} (mul : α → α → α) (x : α) : ℕ → α
  | 0 => x
  | n + 1 => mul x (rightIter mul x n)

private lemma mul_rightIter {α : Type*} (mul : α → α → α)
    (hmul : ∀ a b c : α, mul (mul a b) c = mul a (mul b c)) (x : α) (a b : ℕ) :
    mul (rightIter mul x a) (rightIter mul x b) = rightIter mul x (a + b + 1) := by
  induction a with
  | zero =>
    rw [rightIter, Nat.zero_add]
    rfl
  | succ a ih =>
    rw [rightIter, hmul, ih]
    have hidx : a + b + 1 + 1 = a + 1 + b + 1 := by omega
    change mul x (rightIter mul x (a + b + 1)) = rightIter mul x (a + 1 + b + 1)
    rw [← hidx]
    rfl

private lemma evalConst_eq_rightIter {α : Type*} (mul : α → α → α)
    (hmul : ∀ a b c : α, mul (mul a b) c = mul a (mul b c)) (x : α) (t : FreeMagma Unit) :
    evalConst mul x t = rightIter mul x (t.length - 1) := by
  induction t using recOnMul with
  | ih1 _ => rfl
  | ih2 t₁ t₂ ih₁ ih₂ =>
    rw [evalConst_mul, ih₁, ih₂, mul_rightIter mul hmul]
    have hpos₁ : 0 < length t₁ := length_pos t₁
    have hpos₂ : 0 < length t₂ := length_pos t₂
    have hlen : (t₁ * t₂).length - 1 = (t₁.length - 1) + (t₂.length - 1) + 1 := by
      simp only [length]
      omega
    rw [hlen]

/-- In an associative magma `(α, mul)`, evaluating any two parenthesized binary trees
`t₁, t₂ : FreeMagma Unit` of the same leaf count `t₁.length = t₂.length` at `x : α` produces
the same element. -/
theorem evalConst_eq_of_isAssoc {α : Type*} (mul : α → α → α)
    (hmul : ∀ a b c : α, mul (mul a b) c = mul a (mul b c)) (x : α)
    {t₁ t₂ : FreeMagma Unit} (hlen : t₁.length = t₂.length) :
    evalConst mul x t₁ = evalConst mul x t₂ := by
  rw [evalConst_eq_rightIter mul hmul x t₁, evalConst_eq_rightIter mul hmul x t₂, hlen]

end FreeMagma

namespace Hyperop

/-- Six-element carrier $\mathbb{Z}/6\mathbb{Z}$ carrying the genuinely multivalued left
almost hypergroupoid operation $x \circ y = \{y - x, y - x + 3\}$. -/
@[ext]
structure ParityShift6 where
  /-- Wrap a residue in `Fin 6` into `ParityShift6`. -/
  ofVal ::
  /-- Underlying residue in `Fin 6`. -/
  val : Fin 6

namespace ParityShift6

/-- Unwrapping `PaperLib.Hyperop.ParityShift6.ofVal x` recovers `x`. -/
@[simp] theorem val_ofVal (x : Fin 6) : (ofVal x).val = x := rfl

/-- Re-wrapping the underlying residue of `ParityShift6` yields the same element. -/
@[simp] theorem ofVal_val (x : ParityShift6) : ofVal x.val = x := rfl

/-- Canonical equivalence between `ParityShift6` and `Fin 6`. -/
@[expose] def equiv : ParityShift6 ≃ Fin 6 where
  toFun := val
  invFun := ofVal
  left_inv _ := rfl
  right_inv _ := rfl

/-- Applying `PaperLib.Hyperop.ParityShift6.equiv` extracts the underlying element of `Fin 6`. -/
@[simp, grind =] theorem equiv_apply (x : ParityShift6) : equiv x = x.val := rfl

/-- Applying the inverse of `PaperLib.Hyperop.ParityShift6.equiv` wraps an element via
`PaperLib.Hyperop.ParityShift6.ofVal`. -/
@[simp, grind =] theorem equiv_symm_apply (x : Fin 6) : equiv.symm x = ofVal x := rfl

/-- Decidable equality on `ParityShift6`, inherited from `Fin 6`. -/
instance instDecidableEq : DecidableEq ParityShift6 :=
  fun a b ↦ decidable_of_iff (a.val = b.val) ParityShift6.ext_iff.symm

/-- `ParityShift6` is finite of cardinality `6`, via `PaperLib.Hyperop.ParityShift6.equiv`. -/
instance instFintype : Fintype ParityShift6 :=
  Fintype.ofEquiv (Fin 6) equiv.symm

/-- `ParityShift6` is nontrivial ($0 \ne 1$). -/
instance instNontrivial : Nontrivial ParityShift6 :=
  ⟨⟨ofVal 0, ofVal 1, by decide⟩⟩

private lemma fin6_sub_sub_add3 (a b c : Fin 6) :
    c - (b - a + 3) = c - (b - a) + 3 := by
  have h3 : -(3 : Fin 6) = 3 := by decide
  rw [sub_eq_add_neg, neg_add, h3, ← add_assoc, ← sub_eq_add_neg]

private lemma fin6_sub_sub_add3_add3 (a b c : Fin 6) :
    c - (b - a + 3) + 3 = c - (b - a) := by
  rw [fin6_sub_sub_add3, add_assoc, (by decide : (3 : Fin 6) + 3 = 0), add_zero]

private lemma fin6_sub_sub_symm (a b c : Fin 6) :
    c - (b - a) = a - (b - c) := by
  rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add,
    neg_neg, add_left_comm c (-b) a, add_comm c a, add_left_comm (-b) a c]

private lemma mem_parityHop_pair_iff (x y z : ParityShift6) :
    z ∈ ({ofVal (y.val - x.val), ofVal (y.val - x.val + 3)} : Set ParityShift6) ↔
      z.val = y.val - x.val ∨ z.val = y.val - x.val + 3 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ParityShift6.ext_iff]

private lemma mem_parityHopSet_singleton_iff (a b c z : ParityShift6) :
    z ∈ hopSet (fun x y : ParityShift6 ↦ {ofVal (y.val - x.val), ofVal (y.val - x.val + 3)})
        ({ofVal (b.val - a.val), ofVal (b.val - a.val + 3)} : Set ParityShift6) {c} ↔
      z.val = c.val - (b.val - a.val) ∨ z.val = c.val - (b.val - a.val) + 3 := by
  simp only [mem_hopSet_iff, Set.mem_singleton_iff, exists_eq_left, mem_parityHop_pair_iff]
  constructor
  · rintro ⟨u, hu | hu, hz | hz⟩
    · exact Or.inl (hz.trans (congrArg (c.val - ·) hu))
    · exact Or.inr (hz.trans (congrArg (fun v ↦ c.val - v + 3) hu))
    · rw [hu, fin6_sub_sub_add3] at hz
      exact Or.inr hz
    · rw [hu, fin6_sub_sub_add3_add3] at hz
      exact Or.inl hz
  · rintro (hz | hz)
    · exact ⟨ofVal (b.val - a.val), Or.inl rfl, Or.inl hz⟩
    · exact ⟨ofVal (b.val - a.val), Or.inl rfl, Or.inr hz⟩

/-- Left almost hypergroupoid structure on `ParityShift6` with two-element hyperproducts
`x ∘ y = {y - x, y - x + 3}`. -/
instance instLeftAlmostHypergroupoid : LeftAlmostHypergroupoid ParityShift6 where
  hop x y := {ofVal (y.val - x.val), ofVal (y.val - x.val + 3)}
  hop_nonempty x y := ⟨ofVal (y.val - x.val), Or.inl rfl⟩
  hop_left_inversive a b c := by
    ext z
    rw [mem_parityHopSet_singleton_iff a b c z, mem_parityHopSet_singleton_iff c b a z,
      fin6_sub_sub_symm a.val b.val c.val]

/-- Explicit set formula for the binary hyperoperation in `ParityShift6`. -/
theorem hop_eq (x y : ParityShift6) :
    Hypergroupoid.hop x y = {ofVal (y.val - x.val), ofVal (y.val - x.val + 3)} := rfl

/-- Every hyperproduct in `ParityShift6` contains two distinct elements and is therefore
nontrivial. -/
theorem hop_nontrivial (x y : ParityShift6) : (Hypergroupoid.hop x y).Nontrivial := by
  refine ⟨ofVal (y.val - x.val), Or.inl rfl, ofVal (y.val - x.val + 3), Or.inr rfl, ?_⟩
  intro h
  have hv : y.val - x.val = y.val - x.val + 3 := congrArg val h
  have h03 : (0 : Fin 6) = 3 := by
    simpa using congrArg (fun t ↦ t - (y.val - x.val)) hv
  exact absurd h03 (by decide)

/-- The elementwise hyperoperation in `ParityShift6` fails associativity at `1`:
`(1 ∘ 1) * {1} ≠ {1} * (1 ∘ 1)`. -/
theorem elem_cube_ne :
    hopSet Hypergroupoid.hop (Hypergroupoid.hop (ofVal 1) (ofVal 1)) {ofVal 1} ≠
      hopSet Hypergroupoid.hop {ofVal 1} (Hypergroupoid.hop (ofVal 1) (ofVal 1)) := by
  intro heq
  have hL : ofVal 1 ∈
      hopSet Hypergroupoid.hop (Hypergroupoid.hop (ofVal 1) (ofVal 1)) {ofVal 1} := by
    refine mem_hopSet_iff.mpr ⟨ofVal 0, ?_, ofVal 1, Set.mem_singleton _, ?_⟩
    · rw [hop_eq]
      exact Or.inl (by decide)
    · rw [hop_eq]
      exact Or.inl (by decide)
  have hR := heq ▸ hL
  rcases mem_hopSet_iff.mp hR with ⟨a, ha, b, hb, h1⟩
  rcases Set.mem_singleton_iff.mp ha with rfl
  rw [hop_eq] at hb
  rcases hb with rfl | rfl <;> rw [hop_eq] at h1 <;> rcases h1 with h1 | h1 <;>
    exact absurd (congrArg val h1) (by decide)

/-- In the nonempty subset algebra `NonemptySubset ParityShift6`, the two length-$3$
parenthesized powers of `{1}` are distinct. -/
theorem nonemptySubset_evalConst_ne :
    FreeMagma.evalConst (· * ·) (NonemptySubset.singleton (ofVal 1))
        ((_root_.FreeMagma.of () * _root_.FreeMagma.of ()) * _root_.FreeMagma.of ()) ≠
      FreeMagma.evalConst (· * ·) (NonemptySubset.singleton (ofVal 1))
        (_root_.FreeMagma.of () * (_root_.FreeMagma.of () * _root_.FreeMagma.of ())) := by
  intro h
  have hs := congrArg Subtype.val h
  simp only [FreeMagma.evalConst_mul, FreeMagma.evalConst_of,
    NonemptySubset.coe_mul, NonemptySubset.coe_singleton,
    hopSet_singleton_singleton] at hs
  exact elem_cube_ne hs

end ParityShift6

end Hyperop

end PaperLib
