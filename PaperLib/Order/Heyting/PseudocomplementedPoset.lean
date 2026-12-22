module

public import Mathlib.Order.BooleanAlgebra.Defs
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Hom.Basic

/-!
# Distributive Posets, Pseudocomplemented Posets, and Stone Posets

Order-theoretic theory of Larmerová–Rachůnek distributive posets and unary pseudocomplemented
and Stone posets (Frink, 1962; Venkatanarasimhan, 1971; Niederle, 2001) without assuming binary
joins or meets.

## Main declarations

- `Order.IsDistribPoset`, `Order.isDistribPoset_def`, `Order.isDistribPoset_iff`,
  `Order.isDistribPoset_iff_lowerBounds`, `Order.IsDistribPoset.orderDual`,
  `Order.isDistribPoset_orderDual_iff`, `Order.isDistribPoset_of_distribLattice`:
  Larmerová–Rachůnek distributivity, dual lower-cone characterization, self-duality, and the
  `DistribLattice` bridge.
- `Order.ModularDiamondPoset`, `Order.not_isDistribPoset_modularDiamondPoset`:
  five-element modular diamond witness failing `Order.IsDistribPoset`.
- `Order.IsPseudocomplementedQuadruple`, `Order.IsStoneQuadruple`,
  `Order.IsPseudocomplementedPoset`, `Order.IsStonePoset`,
  `Order.isPseudocomplementedQuadruple_iff_three`, `Order.isPseudocomplementedPoset_iff_two`,
  `Order.lowerBounds_pair_eq_singleton_bot_iff_isGLB`,
  `Order.lowerBounds_pair_eq_singleton_bot_iff_disjoint`,
  `Order.isPseudocomplementedPoset_iff_disjoint`, `Order.isPseudocomplementedPoset_unique_at`,
  `Order.IsPseudocomplementedPoset.unique`, `Order.IsPseudocomplementedPoset.orderIso`,
  `Order.isPseudocomplementedPoset_exists_iff_of_orderIso`,
  `Order.IsPseudocomplementedPoset.map_star_of_orderIso`,
  `Order.isPseudocomplementedPoset_iff_of_isDistribPoset`,
  `Order.isPseudocomplementedPoset_compl`, `Order.isStonePoset_compl`:
  unary pseudocomplemented and Stone posets, characterizations (including disjointness and
  uniqueness), directedness/antitonicity, boundary values, triple-star laws, order-isomorphism
  invariance, distributive cone characterization, and Heyting/Boolean algebra bridges.

## References

* Ivan Chajda, Helmut Länger, *Algebras describing pseudocomplemented, relatively
  pseudocomplemented and sectionally pseudocomplemented posets*, arXiv:2103.12582 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open OrderDual Set

namespace Order

private lemma mem_upperBounds_singleton {Q : Type*} [Preorder Q] {a u : Q} :
    u ∈ upperBounds ({a} : Set Q) ↔ a ≤ u := by simp

private lemma mem_lowerBounds_singleton {Q : Type*} [Preorder Q] {a l : Q} :
    l ∈ lowerBounds ({a} : Set Q) ↔ l ≤ a := by simp

private lemma mem_upperBounds_pair {Q : Type*} [Preorder Q] {a b u : Q} :
    u ∈ upperBounds ({a, b} : Set Q) ↔ a ≤ u ∧ b ≤ u := by
  simp [upperBounds_insert, upperBounds_singleton]

private lemma mem_lowerBounds_pair {Q : Type*} [Preorder Q] {a b l : Q} :
    l ∈ lowerBounds ({a, b} : Set Q) ↔ l ≤ a ∧ l ≤ b := by
  simp [lowerBounds_insert, lowerBounds_singleton]

private lemma upperBounds_lowerBounds_upperBounds {Q : Type*} [Preorder Q] (s : Set Q) :
    upperBounds (lowerBounds (upperBounds s)) = upperBounds s :=
  Subset.antisymm (upperBounds_mono_set (subset_lowerBounds_upperBounds s))
    (subset_upperBounds_lowerBounds (upperBounds s))

/-! ### 1. Larmerová–Rachůnek Distributive Posets -/

/-- A partially ordered set `P` is distributive in the sense of Larmerová and Rachůnek (1988) if
for all `x y z : P`, the upper bounds of `insert z (lowerBounds {x, y})` coincide with the upper
bounds of `lowerBounds (upperBounds {x, z} ∪ upperBounds {y, z})`. -/
def IsDistribPoset (P : Type*) [PartialOrder P] : Prop :=
  ∀ x y z : P,
    upperBounds (insert z (lowerBounds {x, y})) =
      upperBounds (lowerBounds (upperBounds {x, z} ∪ upperBounds {y, z}))

/-- Unfolding equivalence for `Order.IsDistribPoset`. -/
@[grind =] theorem isDistribPoset_iff {P : Type*} [PartialOrder P] :
    IsDistribPoset P ↔
      ∀ x y z : P,
        upperBounds (insert z (lowerBounds {x, y})) =
          upperBounds (lowerBounds (upperBounds {x, z} ∪ upperBounds {y, z})) := Iff.rfl

/-- Unfolding equation for `Order.IsDistribPoset`. -/
theorem isDistribPoset_def (P : Type*) [PartialOrder P] :
    IsDistribPoset P =
      (∀ x y z : P,
        upperBounds (insert z (lowerBounds {x, y})) =
          upperBounds (lowerBounds (upperBounds {x, z} ∪ upperBounds {y, z}))) :=
  propext isDistribPoset_iff

section DistribPoset
variable {P : Type*} [PartialOrder P]
private lemma upperBounds_lowerBounds_subset_insert (x y z : P) :
    upperBounds (lowerBounds (upperBounds {x, z} ∪ upperBounds {y, z})) ⊆
      upperBounds (insert z (lowerBounds {x, y})) := by
  apply upperBounds_mono_set
  rintro t (htz | htxy) u (hxz | hyz)
  · exact htz.symm ▸ (mem_upperBounds_pair.mp hxz).2
  · exact htz.symm ▸ (mem_upperBounds_pair.mp hyz).2
  · exact (mem_lowerBounds_pair.mp htxy).1.trans (mem_upperBounds_pair.mp hxz).1
  · exact (mem_lowerBounds_pair.mp htxy).2.trans (mem_upperBounds_pair.mp hyz).1

private lemma lowerBounds_upperBounds_subset_insert (x y z : P) :
    lowerBounds (upperBounds (lowerBounds {x, z} ∪ lowerBounds {y, z})) ⊆
      lowerBounds (insert z (upperBounds {x, y})) := by
  apply lowerBounds_mono_set
  rintro t (htz | htxy) l (hlxz | hlyz)
  · exact htz.symm ▸ (mem_lowerBounds_pair.mp hlxz).2
  · exact htz.symm ▸ (mem_lowerBounds_pair.mp hlyz).2
  · exact (mem_lowerBounds_pair.mp hlxz).1.trans (mem_upperBounds_pair.mp htxy).1
  · exact (mem_lowerBounds_pair.mp hlyz).1.trans (mem_upperBounds_pair.mp htxy).2

private lemma lowerBounds_distrib_of_isDistribPoset (h : IsDistribPoset P) (x y z : P) :
    lowerBounds (insert z (upperBounds {x, y})) =
      lowerBounds (upperBounds (lowerBounds {x, z} ∪ lowerBounds {y, z})) := by
  refine Subset.antisymm (fun w hw u hu ↦ ?_) (lowerBounds_upperBounds_subset_insert x y z)
  have hwz : w ≤ z := hw (mem_insert z _)
  have hw_xu_zu : w ∈ lowerBounds (upperBounds {x, u} ∪ upperBounds {z, u}) := by
    rintro v (hxu | hzu)
    · obtain ⟨hxv, huv⟩ := mem_upperBounds_pair.mp hxu
      have hv_ins : v ∈ upperBounds (insert x (lowerBounds {y, z})) := by
        rintro t (htx | htyz)
        · exact htx.symm ▸ hxv
        · exact (hu (Or.inr htyz)).trans huv
      rw [h y z x] at hv_ins
      apply hv_ins
      rintro s (hyx | hzx)
      · exact hw (mem_insert_of_mem z
          (mem_upperBounds_pair.mpr (mem_upperBounds_pair.mp hyx).symm))
      · exact hwz.trans (mem_upperBounds_pair.mp hzx).1
    · exact hwz.trans (mem_upperBounds_pair.mp hzu).1
  have hu_ins : u ∈ upperBounds (insert u (lowerBounds {x, z})) := by
    rintro t (htu | htxz)
    · exact htu.le
    · exact hu (Or.inl htxz)
  rw [h x z u] at hu_ins
  exact hu_ins hw_xu_zu

private lemma isDistribPoset_orderDual_iff_lowerBounds :
    IsDistribPoset Pᵒᵈ ↔
      ∀ x y z : P,
        lowerBounds (insert z (upperBounds {x, y})) =
          lowerBounds (upperBounds (lowerBounds {x, z} ∪ lowerBounds {y, z})) :=
  ⟨fun h x y z ↦ Set.ext fun w ↦ Set.ext_iff.mp (h (toDual x) (toDual y) (toDual z)) (toDual w),
    fun h x y z ↦ Set.ext fun w ↦ Set.ext_iff.mp (h (ofDual x) (ofDual y) (ofDual z)) (ofDual w)⟩

/-- Dual characterization of Larmerová–Rachůnek distributivity: `P` is a distributive poset if and
only if `lowerBounds (insert z (upperBounds {x, y}))` equals
`lowerBounds (upperBounds (lowerBounds {x, z} ∪ lowerBounds {y, z}))` for all `x y z : P`. -/
theorem isDistribPoset_iff_lowerBounds :
    IsDistribPoset P ↔
      ∀ x y z : P,
        lowerBounds (insert z (upperBounds {x, y})) =
          lowerBounds (upperBounds (lowerBounds {x, z} ∪ lowerBounds {y, z})) := by
  refine ⟨lowerBounds_distrib_of_isDistribPoset, fun h x y z ↦ ?_⟩
  have hd : IsDistribPoset Pᵒᵈ := isDistribPoset_orderDual_iff_lowerBounds.mpr h
  ext w
  exact Set.ext_iff.mp (lowerBounds_distrib_of_isDistribPoset hd (toDual x) (toDual y) (toDual z))
    (toDual w)

/-- Self-duality of Larmerová–Rachůnek distributive posets: if `P` is a distributive poset, then
its order dual `Pᵒᵈ` is also a distributive poset. -/
theorem IsDistribPoset.orderDual (h : IsDistribPoset P) : IsDistribPoset Pᵒᵈ :=
  isDistribPoset_orderDual_iff_lowerBounds.mpr (isDistribPoset_iff_lowerBounds.mp h)

/-- The order dual `Pᵒᵈ` is a distributive poset if and only if `P` is a distributive poset. -/
@[simp] theorem isDistribPoset_orderDual_iff : IsDistribPoset Pᵒᵈ ↔ IsDistribPoset P :=
  ⟨fun h ↦ h.orderDual, fun h ↦ h.orderDual⟩
end DistribPoset

/-- Every distributive lattice is a Larmerová–Rachůnek distributive poset. -/
theorem isDistribPoset_of_distribLattice (P : Type*) [DistribLattice P] : IsDistribPoset P := by
  intro x y z
  refine Subset.antisymm (fun w hw t ht ↦ ?_) (upperBounds_lowerBounds_subset_insert x y z)
  have hxy : x ⊓ y ∈ lowerBounds {x, y} := mem_lowerBounds_pair.mpr ⟨inf_le_left, inf_le_right⟩
  have hzw : z ⊔ x ⊓ y ≤ w := sup_le (hw (mem_insert z _)) (hw (mem_insert_of_mem z hxy))
  have hzx : t ≤ z ⊔ x := ht (Or.inl (mem_upperBounds_pair.mpr ⟨le_sup_right, le_sup_left⟩))
  have hzy : t ≤ z ⊔ y := ht (Or.inr (mem_upperBounds_pair.mpr ⟨le_sup_right, le_sup_left⟩))
  exact (le_inf hzx hzy).trans ((sup_inf_left z x y).symm.trans_le hzw)

/-- Five-element modular diamond poset `{bot, a, b, c, top}` with pairwise incomparable atoms
`a`, `b`, `c`, witnessing a bounded modular poset that fails `Order.IsDistribPoset`. -/
inductive ModularDiamondPoset : Type
  /-- Bottom element. -/ | bot
  /-- Atom `a`. -/ | a
  /-- Atom `b`. -/ | b
  /-- Atom `c`. -/ | c
  /-- Top element. -/ | top
  deriving DecidableEq

namespace ModularDiamondPoset
/-- Order relation on `Order.ModularDiamondPoset` placing `bot` below all elements, `top` above all
elements, and making `a`, `b`, `c` pairwise incomparable. -/
@[expose] def leRel : ModularDiamondPoset → ModularDiamondPoset → Prop
  | .bot, _ => True
  | _, .top => True
  | x, y => x = y

/-- Partial order structure on the five-element diamond poset `Order.ModularDiamondPoset`. -/
instance instPartialOrder : PartialOrder ModularDiamondPoset where
  le := leRel
  le_refl x := by cases x <;> trivial
  le_trans x y z hxy hyz := by cases x <;> cases y <;> cases z <;> simp_all [leRel]
  le_antisymm x y hxy hyx := by cases x <;> cases y <;> simp_all [leRel]

/-- Bounded order structure on `Order.ModularDiamondPoset` with bottom `.bot` and top `.top`. -/
instance instBoundedOrder : BoundedOrder ModularDiamondPoset where
  bot := .bot
  bot_le x := by cases x <;> trivial
  top := .top
  le_top x := by cases x <;> trivial

/-- `Order.ModularDiamondPoset` is nontrivial, witnessed by `.bot ≠ .top`. -/
instance instNontrivial : Nontrivial ModularDiamondPoset := ⟨⟨.bot, .top, by decide⟩⟩
end ModularDiamondPoset

/-- The five-element diamond poset `Order.ModularDiamondPoset` is not a Larmerová–Rachůnek
distributive poset. -/
theorem not_isDistribPoset_modularDiamondPoset : ¬ IsDistribPoset ModularDiamondPoset := by
  intro h
  have hc_mem : ModularDiamondPoset.c ∈
      upperBounds (insert ModularDiamondPoset.c
        (lowerBounds {ModularDiamondPoset.a, .b})) := by
    rintro t (htc | htab)
    · exact htc.le
    · obtain ⟨hta, htb⟩ := mem_lowerBounds_pair.mp htab
      cases t <;> simp_all [LE.le, ModularDiamondPoset.leRel]
  rw [h .a .b .c] at hc_mem
  have ha_mem : ModularDiamondPoset.a ∈
      lowerBounds (upperBounds {ModularDiamondPoset.a, .c} ∪
        upperBounds {ModularDiamondPoset.b, .c}) := by
    rintro u (hauc | hbuc)
    · obtain ⟨hau, hcu⟩ := mem_upperBounds_pair.mp hauc
      cases u <;> simp_all [LE.le, ModularDiamondPoset.leRel]
    · obtain ⟨hbu, hcu⟩ := mem_upperBounds_pair.mp hbuc
      cases u <;> simp_all [LE.le, ModularDiamondPoset.leRel]
  exact nomatch (hc_mem ha_mem : ModularDiamondPoset.a ≤ .c)

/-! ### 2. Pseudocomplemented and Stone Posets -/

section PseudocomplementedQuadruple
variable {P : Type*} [PartialOrder P] {star : P → P} {zero : P}

/-- A unary operation `star : P → P` and distinguished element `zero : P` on a poset `P` form a
pseudocomplemented quadruple if `zero` is the least element of `P` and for every `x : P`, `star x`
is the greatest element `y : P` satisfying `lowerBounds {x, y} = {zero}`. -/
def IsPseudocomplementedQuadruple (star : P → P) (zero : P) : Prop :=
  (∀ x : P, zero ≤ x) ∧ ∀ x : P, IsGreatest {y : P | lowerBounds {x, y} = {zero}} (star x)

/-- Unfolding equivalence for `Order.IsPseudocomplementedQuadruple`. -/
@[grind =] theorem isPseudocomplementedQuadruple_iff :
    IsPseudocomplementedQuadruple star zero ↔
      (∀ x : P, zero ≤ x) ∧
        ∀ x : P, IsGreatest {y : P | lowerBounds {x, y} = {zero}} (star x) := Iff.rfl

/-- Unfolding equation for `Order.IsPseudocomplementedQuadruple`. -/
theorem isPseudocomplementedQuadruple_def (star : P → P) (zero : P) :
    IsPseudocomplementedQuadruple star zero =
      ((∀ x : P, zero ≤ x) ∧
        ∀ x : P, IsGreatest {y : P | lowerBounds {x, y} = {zero}} (star x)) :=
  propext isPseudocomplementedQuadruple_iff

/-- A unary operation `star : P → P` and distinguished element `zero : P` on a poset `P` form a
Stone quadruple if `(star, zero)` is a pseudocomplemented quadruple and
`upperBounds {star x, star (star x)} = {star zero}` holds for every `x : P`. -/
def IsStoneQuadruple (star : P → P) (zero : P) : Prop :=
  IsPseudocomplementedQuadruple star zero ∧
    ∀ x : P, upperBounds {star x, star (star x)} = {star zero}

/-- Unfolding equivalence for `Order.IsStoneQuadruple`. -/
@[grind =] theorem isStoneQuadruple_iff :
    IsStoneQuadruple star zero ↔
      IsPseudocomplementedQuadruple star zero ∧
        ∀ x : P, upperBounds {star x, star (star x)} = {star zero} := Iff.rfl

/-- Unfolding equation for `Order.IsStoneQuadruple`. -/
theorem isStoneQuadruple_def (star : P → P) (zero : P) :
    IsStoneQuadruple star zero =
      (IsPseudocomplementedQuadruple star zero ∧
        ∀ x : P, upperBounds {star x, star (star x)} = {star zero}) :=
  propext isStoneQuadruple_iff

/-- Three-condition characterization of a pseudocomplemented quadruple `(star, zero)` on a poset:
`zero` is least, `lowerBounds {x, star x} = {zero}` for every `x`, and `lowerBounds {x, y} = {zero}`
implies `y ≤ star x`. -/
theorem isPseudocomplementedQuadruple_iff_three :
    IsPseudocomplementedQuadruple star zero ↔
      (∀ x : P, zero ≤ x) ∧
        (∀ x : P, lowerBounds {x, star x} = {zero}) ∧
        (∀ x y : P, lowerBounds {x, y} = {zero} → y ≤ star x) := by
  rw [isPseudocomplementedQuadruple_iff]
  exact and_congr_right' ⟨fun h ↦ ⟨fun x ↦ (h x).1, fun x y hy ↦ (h x).2 hy⟩,
    fun ⟨h1, h2⟩ x ↦ ⟨h1 x, fun y hy ↦ h2 x y hy⟩⟩

/-- In a pseudocomplemented quadruple `(star, zero)`, `star zero` is the greatest element of `P`. -/
theorem IsPseudocomplementedQuadruple.le_star_zero (h : IsPseudocomplementedQuadruple star zero)
    (x : P) : x ≤ star zero := by
  apply (h.2 zero).2
  ext z
  simp only [mem_lowerBounds_pair, mem_singleton_iff]
  exact ⟨fun hz ↦ le_antisymm hz.1 (h.1 z), by rintro rfl; exact ⟨le_rfl, h.1 x⟩⟩

/-- Every poset admitting a pseudocomplemented quadruple `(star, zero)` is directed above, with
global top `star zero`. -/
theorem IsPseudocomplementedQuadruple.isDirectedOrder
    (h : IsPseudocomplementedQuadruple star zero) : IsDirectedOrder P :=
  ⟨fun a b ↦ ⟨star zero, h.le_star_zero a, h.le_star_zero b⟩⟩

/-- Every poset admitting a pseudocomplemented quadruple `(star, zero)` is directed below, with
global bottom `zero`. -/
theorem IsPseudocomplementedQuadruple.isCodirectedOrder
    (h : IsPseudocomplementedQuadruple star zero) : IsCodirectedOrder P :=
  ⟨fun a b ↦ ⟨zero, h.1 a, h.1 b⟩⟩

/-- In a pseudocomplemented quadruple `(star, zero)`, `star` is antitone. -/
theorem IsPseudocomplementedQuadruple.antitone (h : IsPseudocomplementedQuadruple star zero) :
    Antitone star := by
  intro x y hxy
  apply (h.2 x).2
  ext z
  simp only [mem_lowerBounds_pair, mem_singleton_iff]
  refine ⟨fun ⟨hzx, hzsy⟩ ↦ ?_, by rintro rfl; exact ⟨h.1 x, h.1 (star y)⟩⟩
  have hzy : z ∈ lowerBounds {y, star y} := mem_lowerBounds_pair.mpr ⟨hzx.trans hxy, hzsy⟩
  rwa [(h.2 y).1, mem_singleton_iff] at hzy

/-- In a pseudocomplemented quadruple `(star, zero)`, `x ≤ star (star x)` holds for every `x`. -/
theorem IsPseudocomplementedQuadruple.le_star_star (h : IsPseudocomplementedQuadruple star zero)
    (x : P) : x ≤ star (star x) := by
  apply (h.2 (star x)).2
  change lowerBounds {star x, x} = {zero}
  rw [pair_comm]
  exact (h.2 x).1

/-- In a pseudocomplemented quadruple `(star, zero)`, `star (star (star x)) = star x` holds for
every `x`. -/
theorem IsPseudocomplementedQuadruple.star_star_star (h : IsPseudocomplementedQuadruple star zero)
    (x : P) : star (star (star x)) = star x :=
  le_antisymm (h.antitone (h.le_star_star x)) (h.le_star_star (star x))
end PseudocomplementedQuadruple

/-- A poset `P` with bottom `⊥` is pseudocomplemented by `star : P → P` if for every `x : P`,
`star x` is the greatest element `y : P` satisfying `lowerBounds {x, y} = {⊥}`. -/
def IsPseudocomplementedPoset (P : Type*) [PartialOrder P] [OrderBot P] (star : P → P) : Prop :=
  ∀ x : P, IsGreatest {y : P | lowerBounds {x, y} = {⊥}} (star x)

/-- Unfolding equivalence for `Order.IsPseudocomplementedPoset`. -/
@[grind =] theorem isPseudocomplementedPoset_iff {P : Type*} [PartialOrder P] [OrderBot P]
    {star : P → P} :
    IsPseudocomplementedPoset P star ↔
      ∀ x : P, IsGreatest {y : P | lowerBounds {x, y} = {⊥}} (star x) := Iff.rfl

/-- Unfolding equation for `Order.IsPseudocomplementedPoset`. -/
theorem isPseudocomplementedPoset_def (P : Type*) [PartialOrder P] [OrderBot P] (star : P → P) :
    IsPseudocomplementedPoset P star =
      (∀ x : P, IsGreatest {y : P | lowerBounds {x, y} = {⊥}} (star x)) :=
  propext isPseudocomplementedPoset_iff

/-- A poset `P` with bottom `⊥` is a Stone poset under `star : P → P` if it is pseudocomplemented
by `star` and `upperBounds {star x, star (star x)} = {star ⊥}` holds for every `x : P`. -/
def IsStonePoset (P : Type*) [PartialOrder P] [OrderBot P] (star : P → P) : Prop :=
  IsPseudocomplementedPoset P star ∧ ∀ x : P, upperBounds {star x, star (star x)} = {star ⊥}

/-- Unfolding equivalence for `Order.IsStonePoset`. -/
@[grind =] theorem isStonePoset_iff {P : Type*} [PartialOrder P] [OrderBot P] {star : P → P} :
    IsStonePoset P star ↔
      IsPseudocomplementedPoset P star ∧
        ∀ x : P, upperBounds {star x, star (star x)} = {star ⊥} := Iff.rfl

/-- Unfolding equation for `Order.IsStonePoset`. -/
theorem isStonePoset_def (P : Type*) [PartialOrder P] [OrderBot P] (star : P → P) :
    IsStonePoset P star =
      (IsPseudocomplementedPoset P star ∧
        ∀ x : P, upperBounds {star x, star (star x)} = {star ⊥}) :=
  propext isStonePoset_iff

section PseudocomplementedPoset
variable {P : Type*} [PartialOrder P] [OrderBot P] {star : P → P}
/-- Specialization of `Order.IsPseudocomplementedQuadruple` at `zero = ⊥`. -/
@[simp] theorem isPseudocomplementedQuadruple_bot_iff :
    IsPseudocomplementedQuadruple star (⊥ : P) ↔ IsPseudocomplementedPoset P star :=
  and_iff_right (fun _ ↦ bot_le)

/-- Specialization of `Order.IsStoneQuadruple` at `zero = ⊥`. -/
@[simp] theorem isStoneQuadruple_bot_iff :
    IsStoneQuadruple star (⊥ : P) ↔ IsStonePoset P star :=
  and_congr_left' isPseudocomplementedQuadruple_bot_iff

/-- Two-condition characterization of a pseudocomplemented poset with bottom `⊥`:
`lowerBounds {x, star x} = {⊥}` for every `x`, and `lowerBounds {x, y} = {⊥}` implies
`y ≤ star x`. -/
theorem isPseudocomplementedPoset_iff_two :
    IsPseudocomplementedPoset P star ↔
      (∀ x : P, lowerBounds {x, star x} = {⊥}) ∧
        (∀ x y : P, lowerBounds {x, y} = {⊥} → y ≤ star x) := by
  rw [← isPseudocomplementedQuadruple_bot_iff, isPseudocomplementedQuadruple_iff_three]
  exact and_iff_right (fun _ ↦ bot_le)

/-- In a poset with bottom `⊥`, `lowerBounds {x, y} = {⊥}` holds if and only if `⊥` is the greatest
lower bound of `{x, y}`. -/
theorem lowerBounds_pair_eq_singleton_bot_iff_isGLB {x y : P} :
    lowerBounds ({x, y} : Set P) = {⊥} ↔ IsGLB {x, y} ⊥ := by
  refine ⟨fun h ↦ ⟨bot_mem_lowerBounds _, fun z hz ↦ (mem_singleton_iff.mp (h ▸ hz)).le⟩,
    fun h ↦ ?_⟩
  ext z
  simp only [mem_singleton_iff]
  exact ⟨fun hz ↦ le_bot_iff.mp (h.2 hz), fun hz ↦ hz.symm ▸ bot_mem_lowerBounds _⟩

/-- In a pseudocomplemented poset, `⊥` is the greatest lower bound of `{x, star x}` for every
`x : P`. -/
theorem IsPseudocomplementedPoset.isGLB_star (h : IsPseudocomplementedPoset P star) (x : P) :
    IsGLB {x, star x} ⊥ :=
  lowerBounds_pair_eq_singleton_bot_iff_isGLB.mp (h x).1

/-- In a pseudocomplemented poset with bottom `⊥`, `star ⊥` is the top element of `P`. -/
theorem IsPseudocomplementedPoset.isTop_star_bot (h : IsPseudocomplementedPoset P star) :
    IsTop (star (⊥ : P)) :=
  (isPseudocomplementedQuadruple_bot_iff.mpr h).le_star_zero

/-- Every pseudocomplemented poset is directed above, with top element `star ⊥`. -/
theorem IsPseudocomplementedPoset.isDirectedOrder (h : IsPseudocomplementedPoset P star) :
    IsDirectedOrder P :=
  (isPseudocomplementedQuadruple_bot_iff.mpr h).isDirectedOrder

/-- Pseudocomplementation on a poset with bottom `⊥` is antitone. -/
theorem IsPseudocomplementedPoset.antitone (h : IsPseudocomplementedPoset P star) :
    Antitone star :=
  (isPseudocomplementedQuadruple_bot_iff.mpr h).antitone

/-- Double-pseudocomplement inflation: `x ≤ star (star x)` holds for every `x` in a
pseudocomplemented poset. -/
theorem IsPseudocomplementedPoset.le_star_star (h : IsPseudocomplementedPoset P star) (x : P) :
    x ≤ star (star x) :=
  (isPseudocomplementedQuadruple_bot_iff.mpr h).le_star_star x

/-- Triple-pseudocomplement reduction: `star (star (star x)) = star x` holds for every `x` in a
pseudocomplemented poset. -/
theorem IsPseudocomplementedPoset.star_star_star (h : IsPseudocomplementedPoset P star) (x : P) :
    star (star (star x)) = star x :=
  (isPseudocomplementedQuadruple_bot_iff.mpr h).star_star_star x

/-- In a poset with bottom `⊥`, `lowerBounds {x, y} = {⊥}` holds if and only if `Disjoint x y`. -/
theorem lowerBounds_pair_eq_singleton_bot_iff_disjoint {x y : P} :
    lowerBounds ({x, y} : Set P) = {⊥} ↔ Disjoint x y := by
  constructor
  · intro h z hzx hzy
    exact (mem_singleton_iff.mp (h ▸ mem_lowerBounds_pair.mpr ⟨hzx, hzy⟩)).le
  · intro h
    ext z
    simp only [mem_lowerBounds_pair, mem_singleton_iff]
    exact ⟨fun ⟨hzx, hzy⟩ ↦ le_bot_iff.mp (h hzx hzy), fun hz ↦ hz.symm ▸ ⟨bot_le, bot_le⟩⟩

/-- Disjointness characterization of `Order.IsPseudocomplementedPoset`: `P` is pseudocomplemented
by `star` if and only if `y ≤ star x ↔ Disjoint y x` for all `x y : P`. -/
theorem isPseudocomplementedPoset_iff_disjoint :
    IsPseudocomplementedPoset P star ↔ ∀ x y : P, y ≤ star x ↔ Disjoint y x := by
  rw [isPseudocomplementedPoset_iff_two]
  constructor
  · rintro ⟨h1, h2⟩ x y
    refine ⟨fun hy ↦ ?_, fun hy ↦ h2 x y ?_⟩
    · have hxs := lowerBounds_pair_eq_singleton_bot_iff_disjoint.mp (h1 x)
      exact (hxs.symm).mono_left hy
    · exact lowerBounds_pair_eq_singleton_bot_iff_disjoint.mpr hy.symm
  · intro h
    refine ⟨fun x ↦ lowerBounds_pair_eq_singleton_bot_iff_disjoint.mpr
        ((h x (star x)).mp le_rfl).symm,
      fun x y hxy ↦ (h x y).mpr (lowerBounds_pair_eq_singleton_bot_iff_disjoint.mp hxy).symm⟩

/-- Uniqueness of pseudocomplements at a given element in any poset with bottom `⊥`. -/
theorem isPseudocomplementedPoset_unique_at {x c₁ c₂ : P}
    (h₁ : ∀ y : P, y ≤ c₁ ↔ Disjoint y x) (h₂ : ∀ y : P, y ≤ c₂ ↔ Disjoint y x) : c₁ = c₂ :=
  eq_of_forall_le_iff fun y ↦ (h₁ y).trans (h₂ y).symm

/-- Fundamental adjunction of `Order.IsPseudocomplementedPoset`:
`y ≤ star x ↔ Disjoint y x`. -/
theorem IsPseudocomplementedPoset.le_star_iff_disjoint (h : IsPseudocomplementedPoset P star)
    {y x : P} : y ≤ star x ↔ Disjoint y x :=
  isPseudocomplementedPoset_iff_disjoint.mp h x y

/-- Equality characterization for `star x` in a pseudocomplemented poset. -/
theorem IsPseudocomplementedPoset.eq_star_iff_disjoint (h : IsPseudocomplementedPoset P star)
    {x c : P} : c = star x ↔ ∀ y : P, y ≤ c ↔ Disjoint y x :=
  ⟨fun hc _ ↦ hc ▸ h.le_star_iff_disjoint,
    fun hc ↦ isPseudocomplementedPoset_unique_at hc fun _ ↦ h.le_star_iff_disjoint⟩

/-- In a pseudocomplemented poset, `star x` is the greatest element of `{y : P | Disjoint y x}`. -/
theorem IsPseudocomplementedPoset.isGreatest_disjoint (h : IsPseudocomplementedPoset P star)
    (x : P) : IsGreatest {y : P | Disjoint y x} (star x) :=
  ⟨h.le_star_iff_disjoint.mp le_rfl, fun _ hy ↦ h.le_star_iff_disjoint.mpr hy⟩

/-- Uniqueness of the pseudocomplementation operation in `Order.IsPseudocomplementedPoset`. -/
theorem IsPseudocomplementedPoset.unique {star₁ star₂ : P → P}
    (h₁ : IsPseudocomplementedPoset P star₁) (h₂ : IsPseudocomplementedPoset P star₂) :
    star₁ = star₂ :=
  funext fun _ ↦ isPseudocomplementedPoset_unique_at
    (fun _ ↦ h₁.le_star_iff_disjoint) (fun _ ↦ h₂.le_star_iff_disjoint)

/-- Every element is disjoint from its pseudocomplement on the right. -/
theorem IsPseudocomplementedPoset.disjoint_self_star (h : IsPseudocomplementedPoset P star)
    (x : P) : Disjoint x (star x) :=
  (h.le_star_iff_disjoint.mp le_rfl).symm

/-- Every element is disjoint from its pseudocomplement on the left. -/
theorem IsPseudocomplementedPoset.disjoint_star_self (h : IsPseudocomplementedPoset P star)
    (x : P) : Disjoint (star x) x :=
  h.le_star_iff_disjoint.mp le_rfl

/-- Contraposition symmetry in a pseudocomplemented poset: `x ≤ star y ↔ y ≤ star x`. -/
theorem IsPseudocomplementedPoset.le_star_comm (h : IsPseudocomplementedPoset P star) {x y : P} :
    x ≤ star y ↔ y ≤ star x := by
  simp only [h.le_star_iff_disjoint, disjoint_comm]

/-- In a bounded pseudocomplemented poset, `star ⊥ = ⊤`. -/
theorem IsPseudocomplementedPoset.star_bot [OrderTop P] (h : IsPseudocomplementedPoset P star) :
    star (⊥ : P) = ⊤ :=
  h.isTop_star_bot.eq_top

/-- In a bounded pseudocomplemented poset, `star ⊤ = ⊥`. -/
theorem IsPseudocomplementedPoset.star_top [OrderTop P] (h : IsPseudocomplementedPoset P star) :
    star (⊤ : P) = ⊥ :=
  le_bot_iff.mp (h.disjoint_star_self ⊤ le_rfl le_top)

end PseudocomplementedPoset

section PseudocomplementedPosetOrderIso
variable {P Q : Type*} [PartialOrder P] [OrderBot P] [PartialOrder Q] [OrderBot Q]

private lemma disjoint_map_iff_of_orderIso (e : P ≃o Q) {x y : P} :
    Disjoint (e x) (e y) ↔ Disjoint x y := by
  constructor
  · intro h z hzx hzy
    have hle : e z ≤ ⊥ := h (e.monotone hzx) (e.monotone hzy)
    rw [← e.map_bot, e.le_iff_le] at hle
    exact hle
  · intro h w hwx hwy
    have hle : e.symm w ≤ ⊥ := h (e.symm_apply_le.mpr hwx) (e.symm_apply_le.mpr hwy)
    rw [← e.apply_symm_apply w, ← e.map_bot, e.le_iff_le]
    exact hle

/-- Transfer `Order.IsPseudocomplementedPoset` forward along an order isomorphism `P ≃o Q`. -/
theorem IsPseudocomplementedPoset.orderIso {star : P → P} (h : IsPseudocomplementedPoset P star)
    (e : P ≃o Q) : IsPseudocomplementedPoset Q (fun y ↦ e (star (e.symm y))) := by
  rw [isPseudocomplementedPoset_iff_disjoint]
  intro a x
  rw [← e.symm_apply_le, h.le_star_iff_disjoint, ← disjoint_map_iff_of_orderIso e,
    e.apply_symm_apply, e.apply_symm_apply]

/-- Existence of a pseudocomplementation operation is invariant under order isomorphism. -/
theorem isPseudocomplementedPoset_exists_iff_of_orderIso (e : P ≃o Q) :
    (∃ star : P → P, IsPseudocomplementedPoset P star) ↔
      (∃ star : Q → Q, IsPseudocomplementedPoset Q star) :=
  ⟨fun ⟨_, h⟩ ↦ ⟨_, h.orderIso e⟩, fun ⟨_, h⟩ ↦ ⟨_, h.orderIso e.symm⟩⟩

/-- Every order isomorphism between pseudocomplemented posets intertwines their pseudocomplement
operations. -/
theorem IsPseudocomplementedPoset.map_star_of_orderIso {starP : P → P} {starQ : Q → Q}
    (hP : IsPseudocomplementedPoset P starP) (hQ : IsPseudocomplementedPoset Q starQ)
    (e : P ≃o Q) (a : P) : e (starP a) = starQ (e a) := by
  refine hQ.eq_star_iff_disjoint.mpr fun y ↦ ?_
  rw [← e.symm_apply_le, hP.le_star_iff_disjoint, ← disjoint_map_iff_of_orderIso e,
    e.apply_symm_apply]

end PseudocomplementedPosetOrderIso

/-- Every Heyting algebra is a pseudocomplemented poset under Heyting complementation `(·ᶜ)`. -/
theorem isPseudocomplementedPoset_compl {P : Type*} [HeytingAlgebra P] :
    IsPseudocomplementedPoset P (·ᶜ) := by
  rw [isPseudocomplementedPoset_iff_two]
  refine ⟨fun x ↦ ?_, fun x y hxy ↦ ?_⟩
  · rw [lowerBounds_pair_eq_singleton_bot_iff_isGLB]
    simpa [inf_compl_eq_bot] using isGLB_pair (a := x) (b := xᶜ)
  · have hinf : x ⊓ y ∈ lowerBounds {x, y} := mem_lowerBounds_pair.mpr ⟨inf_le_left, inf_le_right⟩
    rw [hxy, mem_singleton_iff] at hinf
    exact le_compl_iff_disjoint_left.mpr (disjoint_iff.mpr hinf)

/-- Every Boolean algebra is a Stone poset under Boolean complementation `(·ᶜ)`. -/
theorem isStonePoset_compl {P : Type*} [BooleanAlgebra P] : IsStonePoset P (·ᶜ) := by
  refine ⟨isPseudocomplementedPoset_compl, fun x ↦ ?_⟩
  ext u
  simp only [compl_bot, mem_upperBounds_pair, mem_singleton_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ top_unique (sup_compl_eq_top (x := xᶜ) ▸ sup_le h1 h2),
    fun hu ↦ hu.symm ▸ ⟨le_top, le_top⟩⟩

/-- Equality characterization of pseudocomplementation on a bounded distributive poset `P` for an
operation `star : P → P` satisfying `upperBounds {x, star x} = {⊤}`: `P` is pseudocomplemented by
`star` if and only if `lowerBounds {x, star x} = {⊥}` for all `x` and
`upperBounds (insert (star x) (lowerBounds {x, y})) = upperBounds {star x, y}` for all `x y : P`. -/
theorem isPseudocomplementedPoset_iff_of_isDistribPoset
    {P : Type*} [PartialOrder P] [BoundedOrder P] (hdist : IsDistribPoset P) (star : P → P)
    (hU : ∀ x : P, upperBounds {x, star x} = {⊤}) :
    IsPseudocomplementedPoset P star ↔
      (∀ x : P, lowerBounds {x, star x} = {⊥}) ∧
        (∀ x y : P,
          upperBounds (insert (star x) (lowerBounds {x, y})) = upperBounds {star x, y}) := by
  rw [isPseudocomplementedPoset_iff_two]
  refine and_congr_right fun _ ↦ ⟨fun _ x y ↦ ?_, fun heq x y hxy ↦ ?_⟩
  · rw [hdist x y (star x), hU x,
      union_eq_self_of_subset_left (singleton_subset_iff.mpr (top_mem_upperBounds _)),
      upperBounds_lowerBounds_upperBounds, pair_comm]
  · have hmem : star x ∈ upperBounds (insert (star x) (lowerBounds {x, y})) := by
      rw [hxy]
      exact mem_upperBounds_pair.mpr ⟨le_rfl, bot_le⟩
    rw [heq x y] at hmem
    exact (mem_upperBounds_pair.mp hmem).2

end Order
