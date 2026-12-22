module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.BooleanSubalgebra
public import Mathlib.Order.PrimeIdeal
public import Mathlib.Order.SupIndep

import Mathlib.Order.Heyting.Hom
import TauCeti.Order.Atoms
import TauCeti.Order.Disjoint
import TauCeti.Order.SupIndep

/-!
# Atomic and Finite Boolean Algebras, Minterms, and Local Finiteness

This module develops the atomic structure, finite Lindenbaum–Tarski power-set representation,
elementary minterm disjunctive normal form, Boolean-independent generator families, and local
finiteness of Boolean algebras:

1. **Boolean atom characterizations and coatom duality**: equivalence between `IsAtom a`, the
   dichotomy `∀ x, a ≤ x ∨ Disjoint a x` (or `a ≤ x ∨ a ≤ xᶜ`), and primality of the principal
   filter `Order.PFilter.principal a`, together with join-primality over finite suprema, the
   complement bijection `BooleanAlgebra.atomEquivCoatom`, and atom transport across order
   isomorphisms `BooleanAlgebra.orderIsoAtomEquiv`.
2. **Descending chain condition and finite Lindenbaum–Tarski representation**: under
   `[WellFoundedLT B]`, finiteness and join recovery of `BooleanAlgebra.atomsBelow x`, explicit
   order isomorphisms `BooleanAlgebra.finsetAtomOrderIso : B ≃o Finset {a : B // IsAtom a}` and
   `BooleanAlgebra.setAtomOrderIso : B ≃o Set {a : B // IsAtom a}`, the power-of-two cardinality
   formulas `BooleanAlgebra.card_eq_two_pow_card_atoms` and
   `BooleanAlgebra.natCard_eq_two_pow_natCard_atoms`, and impossibility of three-element Boolean
   algebras (`BooleanAlgebra.isEmpty_of_card_eq_three`).
3. **Polarized literals, minterms, DNF, and Boolean independence**: polarized literals
   `BooleanAlgebra.polarize`, elementary minterms `BooleanAlgebra.minterm` forming a pairwise
   disjoint partition of `⊤`, the disjunctive normal form bounded lattice homomorphism
   `BooleanAlgebra.mintermDNF` onto `BooleanSubalgebra.closure (Set.range x)`, and the equivalence
   between `BooleanAlgebra.IsIndepFamily x`, nonvanishing of all minterms, injectivity of
   `mintermDNF x`, and the order isomorphism `BooleanAlgebra.IsIndepFamily.mintermOrderIso`.
4. **Local finiteness and doubly-exponential bound**: every finitely generated Boolean subalgebra is
   finite (`BooleanSubalgebra.finite_closure`, `BooleanSubalgebra.finite_coe_closure`) of
   cardinality at most `2 ^ (2 ^ s.ncard)` (`BooleanSubalgebra.ncard_closure_le`,
   `BooleanSubalgebra.natCard_closure_le`), witnessed sharply at `16 = 2 ^ (2 ^ 2)` by coordinate
   half-cubes in `Set (Fin 2 → Bool)` (`BooleanAlgebra.ncard_closure_coordHalfCube_two`).

## Main declarations

- `BooleanAlgebra.isAtom_iff_le_or_disjoint`, `BooleanAlgebra.isAtom_iff_le_or_le_compl`,
  `BooleanAlgebra.isAtom_iff_isPrime_principal`: characterizations of atoms in Boolean algebras.
- `BooleanAlgebra.atomEquivCoatom`, `BooleanAlgebra.orderIsoAtomEquiv`: atom–coatom complement
  bijection and atom transport across order isomorphisms.
- `BooleanAlgebra.atomsBelow`, `BooleanAlgebra.finsetAtomOrderIso`,
  `BooleanAlgebra.setAtomOrderIso`: finite atom decomposition and Lindenbaum–Tarski power-set
  order isomorphisms.
- `BooleanAlgebra.card_eq_two_pow_card_atoms`, `BooleanAlgebra.natCard_eq_two_pow_natCard_atoms`,
  `BooleanAlgebra.isEmpty_of_card_eq_three`: power-of-two cardinality law and `Fin 3` obstruction.
- `BooleanAlgebra.polarize`, `BooleanAlgebra.minterm`, `BooleanAlgebra.mintermDNF`,
  `BooleanAlgebra.mintermDNFToClosure`: polarized literals, minterms, and DNF homomorphisms.
- `BooleanAlgebra.IsIndepFamily`, `BooleanAlgebra.isIndepFamily_fin_iff`,
  `BooleanAlgebra.mintermDNF_injective_iff`, `BooleanAlgebra.IsIndepFamily.mintermOrderIso`:
  Boolean-independent families and free-subalgebra DNF order isomorphisms.
- `BooleanSubalgebra.finite_closure`, `BooleanSubalgebra.finite_coe_closure`,
  `BooleanSubalgebra.ncard_closure_le`, `BooleanSubalgebra.natCard_closure_le`: local finiteness
  and sharp `2 ^ (2 ^ |G|)` cardinality bound for generated Boolean subalgebras.

## References

* Tommaso Flaminio, Angelo Gilio, Lluis Godo, Giuseppe Sanfilippo, *Compound conditionals as
  random quantities and Boolean algebras*, arXiv:2204.14131 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace BooleanAlgebra

/-! ### Boolean atom characterizations, coatom duality, and order-isomorphism transport -/

section AtomCharacterizations

variable {B : Type*} [BooleanAlgebra B]

/-- In a Boolean algebra `B`, an element `a` is an atom if and only if `a ≠ ⊥` and every element
`x : B` either lies above `a` or is disjoint from `a`. -/
theorem isAtom_iff_le_or_disjoint {a : B} :
    IsAtom a ↔ a ≠ ⊥ ∧ ∀ x : B, a ≤ x ∨ Disjoint a x := by
  refine ⟨fun ha ↦ ⟨ha.ne_bot, fun x ↦ ?_⟩, fun ⟨ha, h⟩ ↦ ⟨ha, fun b hba ↦ ?_⟩⟩
  · classical exact (em (a ≤ x)).imp_right ha.not_le_iff_disjoint.mp
  · exact ((h b).resolve_left hba.not_ge).symm.eq_bot_of_le hba.le

/-- In a Boolean algebra `B`, an element `a` is an atom if and only if `a ≠ ⊥` and for every
`x : B`, either `a ≤ x` or `a ≤ xᶜ`. -/
theorem isAtom_iff_le_or_le_compl {a : B} :
    IsAtom a ↔ a ≠ ⊥ ∧ ∀ x : B, a ≤ x ∨ a ≤ xᶜ := by
  simp_rw [isAtom_iff_le_or_disjoint, le_compl_iff_disjoint_right]

/-- In a Boolean algebra `B`, an element `a` is an atom if and only if the principal order filter
`Order.PFilter.principal a` is a prime filter (ultrafilter) on `B`. -/
theorem isAtom_iff_isPrime_principal {a : B} :
    IsAtom a ↔ (Order.PFilter.principal a).IsPrime := by
  refine ⟨fun ha ↦ ⟨?_⟩, fun hP ↦ ?_⟩
  · have hcompl : (Order.PFilter.principal a : Set B)ᶜ = (Order.Ideal.principal aᶜ : Set B) := by
      ext x; simp [ha.not_le_iff_disjoint, le_compl_iff_disjoint_left]
    rw [hcompl]
    exact (Order.Ideal.principal aᶜ).isIdeal
  · refine isAtom_iff_le_or_le_compl.mpr ⟨fun h ↦ ?_, fun x ↦ ?_⟩
    · exact hP.compl_ideal.toIdeal.bot_mem (by simp [h])
    · classical
      by_cases hax : a ≤ x
      · exact Or.inl hax
      · refine Or.inr ?_
        by_contra haxc
        have hxI : x ∈ hP.compl_ideal.toIdeal := hax
        have hxcI : xᶜ ∈ hP.compl_ideal.toIdeal := haxc
        have htopI : (⊤ : B) ∈ hP.compl_ideal.toIdeal :=
          sup_compl_eq_top (x := x) ▸ hP.compl_ideal.toIdeal.sup_mem hxI hxcI
        exact htopI Order.PFilter.top_mem

/-- The subtype `{a : B // IsAtom a}` of atoms of a Boolean algebra is pairwise disjoint. -/
theorem pairwise_disjoint_atom :
    Pairwise (Function.onFun Disjoint (Subtype.val : {a : B // IsAtom a} → B)) :=
  fun a b hab ↦ a.property.disjoint_of_ne b.property (Subtype.coe_ne_coe.mpr hab)

/-- Two atoms in `{a : B // IsAtom a}` have disjoint underlying elements iff they are distinct. -/
@[simp, grind =]
theorem disjoint_coe_atom_iff_ne {a b : {a : B // IsAtom a}} :
    Disjoint a.val b.val ↔ a ≠ b := pairwise_disjoint_atom.disjoint_iff_ne a.property.ne_bot

/-- An atom in a Boolean algebra is join-prime: `a ≤ x ⊔ y ↔ a ≤ x ∨ a ≤ y`. -/
theorem isAtom_le_sup_iff {a x y : B} (ha : IsAtom a) : a ≤ x ⊔ y ↔ a ≤ x ∨ a ≤ y := by
  refine ⟨fun h ↦ ?_, fun h ↦
    h.elim (fun hx ↦ hx.trans le_sup_left) (fun hy ↦ hy.trans le_sup_right)⟩
  rcases (isAtom_iff_le_or_disjoint.mp ha).2 x with hax | hdisj
  · exact Or.inl hax
  · refine Or.inr ?_
    rw [← inf_eq_left.mpr h, inf_sup_left, hdisj.eq_bot, bot_sup_eq]
    exact inf_le_right

/-- An atom in a Boolean algebra lies below a finite supremum `s.sup f` if and only if it lies
below `f i` for some `i ∈ s`. -/
theorem isAtom_le_finset_sup_iff {ι : Type*} {s : Finset ι} {f : ι → B} {a : B}
    (ha : IsAtom a) : a ≤ s.sup f ↔ ∃ i ∈ s, a ≤ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ha.ne_bot]
  | insert i s _ ih => simp [isAtom_le_sup_iff ha, ih]

/-- Any finite set of atoms in a Boolean algebra is supremum-independent (`Finset.SupIndep`). -/
theorem supIndep_subtype_val_atom (s : Finset {a : B // IsAtom a}) : s.SupIndep Subtype.val := by
  classical
  rw [Finset.supIndep_iff_disjoint_erase]
  intro a _
  exact Finset.disjoint_sup_right.mpr fun b hb ↦
    a.property.disjoint_of_ne b.property (Subtype.coe_ne_coe.mpr (Finset.ne_of_mem_erase hb).symm)

/-- If a finite indexed family of atoms in a Boolean algebra has supremum `⊤`, then the complement
of every element is realized as the supremum of a subfamily. -/
theorem exists_finset_isAtom_sup_eq_compl {ι : Type*} [Fintype ι] {N : ι → B}
    (hN : ∀ i, IsAtom (N i)) (htop : Finset.univ.sup N = ⊤) (x : B) :
    ∃ s : Finset ι, s.sup N = xᶜ := by
  obtain ⟨s, hs⟩ := TauCeti.exists_isCompl_finset_sup_of_isAtom hN htop x
  exact ⟨s, hs.compl_eq.symm⟩

variable (B) in
/-- Involutive complementation equivalence `{a : B // IsAtom a} ≃ {c : B // IsCoatom c}` between
atoms and coatoms of a Boolean algebra `B`. -/
def atomEquivCoatom : {a : B // IsAtom a} ≃ {c : B // IsCoatom c} where
  toFun a := ⟨a.valᶜ, a.property.compl⟩
  invFun c := ⟨c.valᶜ, c.property.compl⟩
  left_inv a := Subtype.ext (compl_compl a.val)
  right_inv c := Subtype.ext (compl_compl c.val)

lemma atomEquivCoatom_def : atomEquivCoatom B =
    ⟨fun a ↦ ⟨a.valᶜ, a.property.compl⟩, fun c ↦ ⟨c.valᶜ, c.property.compl⟩,
      fun a ↦ Subtype.ext (compl_compl a.val), fun c ↦ Subtype.ext (compl_compl c.val)⟩ := rfl

@[simp, grind =] theorem atomEquivCoatom_apply (a : {a : B // IsAtom a}) :
    atomEquivCoatom B a = ⟨a.valᶜ, a.property.compl⟩ := rfl

@[simp, grind =] theorem atomEquivCoatom_symm_apply (c : {c : B // IsCoatom c}) :
    (atomEquivCoatom B).symm c = ⟨c.valᶜ, c.property.compl⟩ := rfl

end AtomCharacterizations

section OrderIsoTransfer

/-- An order isomorphism `e : A ≃o B` between partially ordered sets with bottom restricts to an
equivalence `{a : A // IsAtom a} ≃ {b : B // IsAtom b}` between their subtypes of atoms. -/
def orderIsoAtomEquiv {A B : Type*} [PartialOrder A] [OrderBot A] [PartialOrder B] [OrderBot B]
    (e : A ≃o B) : {a : A // IsAtom a} ≃ {b : B // IsAtom b} where
  toFun a := ⟨e a.val, (e.isAtom_iff a.val).mpr a.property⟩
  invFun b := ⟨e.symm b.val, (e.symm.isAtom_iff b.val).mpr b.property⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.val)
  right_inv b := Subtype.ext (e.apply_symm_apply b.val)

lemma orderIsoAtomEquiv_def {A B : Type*} [PartialOrder A] [OrderBot A]
    [PartialOrder B] [OrderBot B] (e : A ≃o B) :
    orderIsoAtomEquiv e =
      ⟨fun a ↦ ⟨e a.val, (e.isAtom_iff a.val).mpr a.property⟩,
        fun b ↦ ⟨e.symm b.val, (e.symm.isAtom_iff b.val).mpr b.property⟩,
        fun a ↦ Subtype.ext (e.symm_apply_apply a.val),
        fun b ↦ Subtype.ext (e.apply_symm_apply b.val)⟩ := rfl

@[simp, grind =] theorem orderIsoAtomEquiv_apply {A B : Type*} [PartialOrder A] [OrderBot A]
    [PartialOrder B] [OrderBot B] (e : A ≃o B) (a : {a : A // IsAtom a}) :
    orderIsoAtomEquiv e a = ⟨e a.val, (e.isAtom_iff a.val).mpr a.property⟩ := rfl

@[simp, grind =] theorem orderIsoAtomEquiv_symm_apply {A B : Type*} [PartialOrder A] [OrderBot A]
    [PartialOrder B] [OrderBot B] (e : A ≃o B) (b : {b : B // IsAtom b}) :
    (orderIsoAtomEquiv e).symm b = ⟨e.symm b.val, (e.symm.isAtom_iff b.val).mpr b.property⟩ := rfl

@[simp, grind =] theorem orderIsoAtomEquiv_refl (A : Type*) [PartialOrder A] [OrderBot A] :
    orderIsoAtomEquiv (OrderIso.refl A) = Equiv.refl {a : A // IsAtom a} := by ext a; rfl

@[simp, grind =] theorem orderIsoAtomEquiv_trans {A B C : Type*} [PartialOrder A] [OrderBot A]
    [PartialOrder B] [OrderBot B] [PartialOrder C] [OrderBot C] (e₁ : A ≃o B) (e₂ : B ≃o C) :
    orderIsoAtomEquiv (e₁.trans e₂) = (orderIsoAtomEquiv e₁).trans (orderIsoAtomEquiv e₂) := by
  ext a; rfl

end OrderIsoTransfer

/-! ### Descending chain condition and finite Lindenbaum–Tarski representation -/

section WellFoundedAtoms

variable {B : Type*} [BooleanAlgebra B] [WellFoundedLT B]

/-- In a Boolean algebra `B` satisfying the descending chain condition (`WellFoundedLT B`), the set
of atoms below any element `x : B` is finite. -/
theorem finite_atomsBelow (x : B) : {a : {a : B // IsAtom a} | a.val ≤ x}.Finite := by
  obtain ⟨s, hatom, -, hsup⟩ := TauCeti.exists_finset_isAtom_sup_eq x
  refine (s.finite_toSet.preimage Subtype.val_injective.injOn).subset fun a ha ↦ ?_
  change a.val ≤ x at ha
  rw [← hsup] at ha
  obtain ⟨b, hbs, hab⟩ := (isAtom_le_finset_sup_iff a.property).mp ha
  change a.val ≤ b at hab
  have heq : a.val = b := ((hatom b hbs).le_iff_eq a.property.ne_bot).mp hab
  simpa [heq] using hbs

/-- The finite set `At(x)` of atoms below `x` in a Boolean algebra satisfying `WellFoundedLT`. -/
noncomputable def atomsBelow (x : B) : Finset {a : B // IsAtom a} :=
  (finite_atomsBelow x).toFinset

lemma atomsBelow_def (x : B) : atomsBelow x = (finite_atomsBelow x).toFinset := rfl

@[simp, grind =] theorem mem_atomsBelow {x : B} {a : {a : B // IsAtom a}} :
    a ∈ atomsBelow x ↔ a.val ≤ x := by simp [atomsBelow_def]

@[simp, grind =] theorem coe_atomsBelow (x : B) :
    (atomsBelow x : Set {a : B // IsAtom a}) = {a | a.val ≤ x} := by ext a; simp

/-- Every element `x` of a Boolean algebra satisfying `WellFoundedLT` equals the supremum of the
finite set of atoms below `x`. -/
@[simp, grind =] theorem sup_atomsBelow (x : B) : (atomsBelow x).sup Subtype.val = x := by
  refine le_antisymm (Finset.sup_le fun a ha ↦ mem_atomsBelow.mp ha) ?_
  obtain ⟨s, hatom, -, hsup⟩ := TauCeti.exists_finset_isAtom_sup_eq x
  conv_lhs => rw [← hsup]
  refine Finset.sup_le fun b hbs ↦ ?_
  let b' : {a : B // IsAtom a} := ⟨b, hatom b hbs⟩
  have hb' : b' ∈ atomsBelow x := mem_atomsBelow.mpr (hsup ▸ Finset.le_sup (f := id) hbs)
  exact Finset.le_sup (f := Subtype.val) hb'

@[simp, grind =] theorem atomsBelow_sup_coe (s : Finset {a : B // IsAtom a}) :
    atomsBelow (s.sup Subtype.val) = s := by
  ext a
  rw [mem_atomsBelow, isAtom_le_finset_sup_iff a.property]
  refine ⟨fun ⟨b, hbs, hab⟩ ↦ ?_, fun ha ↦ ⟨a, ha, le_rfl⟩⟩
  exact Subtype.ext ((b.property.le_iff_eq a.property.ne_bot).mp hab) ▸ hbs

@[simp, grind =] theorem atomsBelow_bot : atomsBelow (⊥ : B) = ∅ := by
    ext a; simp [a.property.ne_bot]

@[simp, grind =] theorem atomsBelow_sup [DecidableEq B] (x y : B) :
    atomsBelow (x ⊔ y) = atomsBelow x ∪ atomsBelow y := by
        ext a; simp [isAtom_le_sup_iff a.property]

@[simp, grind =] theorem atomsBelow_inf [DecidableEq B] (x y : B) :
    atomsBelow (x ⊓ y) = atomsBelow x ∩ atomsBelow y := by ext a; simp

@[simp, grind =] theorem atomsBelow_sdiff [DecidableEq B] (x y : B) :
    atomsBelow (x \ y) = atomsBelow x \ atomsBelow y := by
  ext a; simp [le_sdiff, ← a.property.not_le_iff_disjoint]

/-- The atoms below `xᶜ` are the atoms of `B` not lying below `x`. -/
theorem atomsBelow_compl [DecidableEq B] (x : B) :
    atomsBelow xᶜ = atomsBelow (⊤ : B) \ atomsBelow x := by rw [← top_sdiff, atomsBelow_sdiff]

@[simp, grind =] theorem atomsBelow_le_atomsBelow_iff {x y : B} :
    atomsBelow x ≤ atomsBelow y ↔ x ≤ y := by
  refine ⟨fun h ↦ ?_, fun hxy a ha ↦ mem_atomsBelow.mpr ((mem_atomsBelow.mp ha).trans hxy)⟩
  rw [← sup_atomsBelow x, ← sup_atomsBelow y]
  exact Finset.sup_mono h

@[simp, grind =] theorem atomsBelow_inj {x y : B} : atomsBelow x = atomsBelow y ↔ x = y :=
  ⟨fun h ↦ by rw [← sup_atomsBelow x, h, sup_atomsBelow], fun h ↦ h ▸ rfl⟩

/-- In a Boolean algebra satisfying `WellFoundedLT`, the subtype `{a : B // IsAtom a}` of all atoms
is finite. -/
instance instFiniteSubtypeIsAtom : Finite {a : B // IsAtom a} := by
  rw [← Set.finite_univ_iff]
  simpa using finite_atomsBelow (⊤ : B)

variable (B) in
/-- **Lindenbaum–Tarski finite-set representation**: any Boolean algebra `B` satisfying
`WellFoundedLT B` (in particular any finite Boolean algebra) is order-isomorphic to
`Finset {a : B // IsAtom a}` via `x ↦ atomsBelow x` with inverse `s ↦ s.sup Subtype.val`. -/
noncomputable def finsetAtomOrderIso : B ≃o Finset {a : B // IsAtom a} where
  toFun := atomsBelow
  invFun s := s.sup Subtype.val
  left_inv := sup_atomsBelow
  right_inv := atomsBelow_sup_coe
  map_rel_iff' := atomsBelow_le_atomsBelow_iff

lemma finsetAtomOrderIso_def : finsetAtomOrderIso B =
    ⟨⟨atomsBelow, fun s ↦ s.sup Subtype.val, sup_atomsBelow, atomsBelow_sup_coe⟩,
      atomsBelow_le_atomsBelow_iff⟩ := rfl

@[simp, grind =] theorem finsetAtomOrderIso_apply (x : B) :
    finsetAtomOrderIso B x = atomsBelow x := rfl

@[simp, grind =] theorem finsetAtomOrderIso_symm_apply (s : Finset {a : B // IsAtom a}) :
    (finsetAtomOrderIso B).symm s = s.sup Subtype.val := rfl

variable (B) in
/-- **Lindenbaum–Tarski power-set representation**: any Boolean algebra `B` satisfying
`WellFoundedLT B` (in particular any `[Finite B]` Boolean algebra) is order-isomorphic to the power
set `Set {a : B // IsAtom a}` via `x ↦ {a | a.1 ≤ x}`. -/
noncomputable def setAtomOrderIso : B ≃o Set {a : B // IsAtom a} where
  toFun x := {a | a.val ≤ x}
  invFun S := S.toFinite.toFinset.sup Subtype.val
  left_inv x := by
    have h : ({a : {a : B // IsAtom a} | a.val ≤ x}).toFinite.toFinset = atomsBelow x := by
      ext a; simp
    change ({a : {a : B // IsAtom a} | a.val ≤ x}).toFinite.toFinset.sup Subtype.val = x
    rw [h, sup_atomsBelow]
  right_inv S := by
    ext a
    change a.val ≤ S.toFinite.toFinset.sup Subtype.val ↔ a ∈ S
    rw [← mem_atomsBelow, atomsBelow_sup_coe, Set.Finite.mem_toFinset]
  map_rel_iff' {x y} := by
    change ({a : {a : B // IsAtom a} | a.val ≤ x} : Set _) ⊆ {a | a.val ≤ y} ↔ x ≤ y
    simp_rw [Set.subset_def, Set.mem_ofPred_eq, ← mem_atomsBelow, ← Finset.subset_iff]
    exact atomsBelow_le_atomsBelow_iff

lemma setAtomOrderIso_apply (x : B) :
    setAtomOrderIso B x = {a : {a : B // IsAtom a} | a.val ≤ x} := rfl

@[simp, grind =] theorem mem_setAtomOrderIso_iff {x : B} {a : {a : B // IsAtom a}} :
    a ∈ setAtomOrderIso B x ↔ a.val ≤ x := Iff.rfl

@[simp, grind =] theorem setAtomOrderIso_symm_apply (S : Set {a : B // IsAtom a}) :
    (setAtomOrderIso B).symm S = S.toFinite.toFinset.sup Subtype.val := rfl

end WellFoundedAtoms

section FiniteCardinality

/-- Every finite Boolean algebra `B` satisfies `Nat.card B = 2 ^ Nat.card {a : B // IsAtom a}`. -/
theorem natCard_eq_two_pow_natCard_atoms (B : Type*) [BooleanAlgebra B] [Finite B] :
    Nat.card B = 2 ^ Nat.card {a : B // IsAtom a} := by
  classical
  let _ : Fintype {a : B // IsAtom a} := Fintype.ofFinite {a : B // IsAtom a}
  rw [Nat.card_congr (finsetAtomOrderIso B).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_finset, Nat.card_eq_fintype_card]

/-- Every finite Boolean algebra `B` has `Fintype.card B = 2 ^ Fintype.card {a : B // IsAtom a}`. -/
theorem card_eq_two_pow_card_atoms (B : Type*) [BooleanAlgebra B] [Fintype B]
    [Fintype {a : B // IsAtom a}] :
    Fintype.card B = 2 ^ Fintype.card {a : B // IsAtom a} := by
  rw [← Nat.card_eq_fintype_card, natCard_eq_two_pow_natCard_atoms B, Nat.card_eq_fintype_card]

/-- No carrier of cardinality `3` admits a `BooleanAlgebra` structure. -/
theorem isEmpty_of_card_eq_three {α : Type*} [Fintype α] (h : Fintype.card α = 3) :
    IsEmpty (BooleanAlgebra α) := by
  refine ⟨fun inst ↦ ?_⟩
  let _ : BooleanAlgebra α := inst
  classical
  have hpow := card_eq_two_pow_card_atoms α
  rw [h] at hpow
  rcases k_eq : Fintype.card {a : α // IsAtom a} with _ | _ | k
  · rw [k_eq] at hpow; omega
  · rw [k_eq] at hpow; omega
  · rw [k_eq, pow_add] at hpow
    have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

/-- Concrete nonexistence witness: `Fin 3` carries no `BooleanAlgebra` structure. -/
theorem isEmpty_booleanAlgebra_fin_three : IsEmpty (BooleanAlgebra (Fin 3)) :=
  isEmpty_of_card_eq_three (Fintype.card_fin 3)

end FiniteCardinality

/-! ### Polarized literals, elementary minterms, and disjunctive normal form -/

section PolarizeAndMinterms

variable {B : Type*} [BooleanAlgebra B]

/-- Polarized Boolean literal `a^b`: returns `a` when `b = true` and `aᶜ` when `b = false`. -/
def polarize (a : B) (b : Bool) : B := cond b a aᶜ

lemma polarize_def (a : B) (b : Bool) : polarize a b = cond b a aᶜ := rfl

@[simp, grind =] theorem polarize_true (a : B) : polarize a true = a := rfl

@[simp, grind =] theorem polarize_false (a : B) : polarize a false = aᶜ := rfl

@[simp, grind =] theorem compl_polarize (a : B) (b : Bool) :
    (polarize a b)ᶜ = polarize a (!b) := by cases b <;> simp

@[simp, grind =] theorem polarize_compl (a : B) (b : Bool) :
    polarize aᶜ b = polarize a (!b) := by cases b <;> simp

/-- Distinct polarizations of the same Boolean element are disjoint. -/
theorem disjoint_polarize_of_ne (a : B) {b₁ b₂ : Bool} (h : b₁ ≠ b₂) :
    Disjoint (polarize a b₁) (polarize a b₂) := by
  cases b₁ <;> cases b₂ <;> simp_all [disjoint_compl_right, disjoint_compl_left]

@[simp, grind =] theorem map_polarize {A F : Type*} [BooleanAlgebra A] [FunLike F A B]
    [BoundedLatticeHomClass F A B] (f : F) (a : A) (b : Bool) :
    f (polarize a b) = polarize (f a) b := by cases b <;> simp

/-- Boolean subalgebras are closed under polarized literals. -/
theorem polarize_mem {S : BooleanSubalgebra B} {a : B} (ha : a ∈ S) (b : Bool) :
    polarize a b ∈ S := by cases b; exacts [S.compl_mem ha, ha]

/-- Elementary minterm (constituent) `m_x(σ) = ⨅ i : Fin n, polarize (x i) (σ i)` associated with a
tuple `x : Fin n → B` and a truth assignment `σ : Fin n → Bool`. -/
def minterm {n : ℕ} (x : Fin n → B) (σ : Fin n → Bool) : B :=
  Finset.univ.inf fun i ↦ polarize (x i) (σ i)

lemma minterm_def {n : ℕ} (x : Fin n → B) (σ : Fin n → Bool) :
    minterm x σ = Finset.univ.inf fun i ↦ polarize (x i) (σ i) := rfl

@[simp, grind =] theorem minterm_zero (x : Fin 0 → B) (σ : Fin 0 → Bool) : minterm x σ = ⊤ := by
  simp [minterm_def]

/-- Recursive decomposition of `minterm` along `Fin.cons`. -/
theorem minterm_cons {n : ℕ} (x : Fin (n + 1) → B) (b : Bool) (τ : Fin n → Bool) :
    minterm x (Fin.cons b τ) = polarize (x 0) b ⊓ minterm (Fin.tail x) τ := by
  rw [minterm_def, Fin.univ_succ, Finset.inf_cons, Finset.inf_map]; rfl

/-- Every minterm `minterm x σ` lies below each constituent literal `polarize (x i) (σ i)`. -/
theorem minterm_le_polarize {n : ℕ} (x : Fin n → B) (σ : Fin n → Bool) (i : Fin n) :
    minterm x σ ≤ polarize (x i) (σ i) := Finset.inf_le (Finset.mem_univ i)

/-- When `σ i = true`, the minterm `minterm x σ` lies below the generator `x i`. -/
theorem minterm_le_of_eq_true {n : ℕ} (x : Fin n → B) {σ : Fin n → Bool} {i : Fin n}
    (h : σ i = true) : minterm x σ ≤ x i := by simpa [h] using minterm_le_polarize x σ i

/-- When `σ i = false`, the minterm `minterm x σ` lies below the complement `(x i)ᶜ`. -/
theorem minterm_le_compl_of_eq_false {n : ℕ} (x : Fin n → B) {σ : Fin n → Bool} {i : Fin n}
    (h : σ i = false) : minterm x σ ≤ (x i)ᶜ := by simpa [h] using minterm_le_polarize x σ i

/-- Minterms attached to distinct truth assignments `σ ≠ τ` are disjoint. -/
theorem disjoint_minterm_of_ne {n : ℕ} (x : Fin n → B) {σ τ : Fin n → Bool} (h : σ ≠ τ) :
    Disjoint (minterm x σ) (minterm x τ) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact (disjoint_polarize_of_ne (x i) hi).mono
    (minterm_le_polarize x σ i) (minterm_le_polarize x τ i)

/-- The family `σ ↦ minterm x σ` is pairwise disjoint across `Fin n → Bool`. -/
theorem pairwise_disjoint_minterm {n : ℕ} (x : Fin n → B) :
    Pairwise (Function.onFun Disjoint (minterm x)) := fun _ _ h ↦ disjoint_minterm_of_ne x h

/-- A nonvanishing minterm `minterm x σ ≠ ⊥` is disjoint from `minterm x τ` iff `σ ≠ τ`. -/
theorem disjoint_minterm_iff_ne {n : ℕ} {x : Fin n → B} {σ τ : Fin n → Bool}
    (hσ : minterm x σ ≠ ⊥) : Disjoint (minterm x σ) (minterm x τ) ↔ σ ≠ τ :=
  (pairwise_disjoint_minterm x).disjoint_iff_ne hσ

/-- Every subset of minterms is supremum-independent (`Finset.SupIndep`). -/
theorem supIndep_minterm {n : ℕ} (x : Fin n → B) (S : Finset (Fin n → Bool)) :
    S.SupIndep (minterm x) :=
  Finset.supIndep_iff_disjoint_erase.mpr fun _ _ ↦
    Finset.disjoint_sup_right.mpr fun _ hτ ↦
      disjoint_minterm_of_ne x (Finset.ne_of_mem_erase hτ).symm

/-- **Minterm partition of unity**: the supremum of all `2 ^ n` minterms equals `⊤`. -/
@[simp, grind =] theorem sup_univ_minterm {n : ℕ} (x : Fin n → B) :
    Finset.univ.sup (minterm x) = ⊤ := by
  induction n with
  | zero =>
    exact eq_top_iff.mpr ((minterm_zero x Fin.elim0).symm.trans_le
      (Finset.le_sup (Finset.mem_univ Fin.elim0)))
  | succ k ih =>
    let e : Bool × (Fin k → Bool) ≃ (Fin (k + 1) → Bool) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun σ ↦ (σ 0, Fin.tail σ)
        left_inv := fun ⟨_, _⟩ ↦ by simp
        right_inv := fun σ ↦ Fin.cons_self_tail σ }
    rw [(Finset.map_univ_equiv e).symm, Finset.sup_map]
    change (Finset.univ ×ˢ Finset.univ).sup (fun p : Bool × (Fin k → Bool) ↦
      minterm x (Fin.cons p.1 p.2)) = ⊤
    rw [Finset.sup_product_left]
    simp_rw [minterm_cons, ← Finset.sup_inf_distrib_left, ih, inf_top_eq]
    have hbool : (Finset.univ : Finset Bool) = {true, false} := rfl
    simp [hbool]

/-- The complement of any single minterm `minterm x σ` is the supremum of all remaining minterms. -/
theorem sup_erase_univ_minterm {n : ℕ} (x : Fin n → B) (σ : Fin n → Bool) :
    (Finset.univ.erase σ).sup (minterm x) = (minterm x σ)ᶜ :=
  ((supIndep_minterm x Finset.univ).isCompl_sup_erase
    (sup_univ_minterm x) (Finset.mem_univ σ)).compl_eq.symm

/-- Each generator `x i` equals the supremum of the minterms `minterm x σ` with `σ i = true`. -/
theorem eq_sup_filter_minterm {n : ℕ} (x : Fin n → B) (i : Fin n) :
    x i = (Finset.univ.filter fun σ : Fin n → Bool ↦ σ i = true).sup (minterm x) := by
  calc
    x i = x i ⊓ ⊤ := (inf_top_eq _).symm
    _ = x i ⊓ Finset.univ.sup (minterm x) := by rw [sup_univ_minterm]
    _ = Finset.univ.sup (fun σ ↦ x i ⊓ minterm x σ) := Finset.sup_inf_distrib_left ..
    _ = Finset.univ.sup (fun σ ↦ if σ i = true then minterm x σ else ⊥) := by
      refine Finset.sup_congr rfl fun σ _ ↦ ?_
      cases hσ : σ i
      · simp [(disjoint_compl_right.mono_right (minterm_le_compl_of_eq_false x hσ)).eq_bot]
      · simp [inf_eq_right.mpr (minterm_le_of_eq_true x hσ)]
    _ = (Finset.univ.filter fun σ : Fin n → Bool ↦ σ i = true).sup (minterm x) := by
      rw [Finset.sup_ite, Finset.sup_bot, sup_bot_eq]

@[simp, grind =] theorem map_minterm {A F : Type*} [BooleanAlgebra A] [FunLike F A B]
    [BoundedLatticeHomClass F A B] {n : ℕ} (f : F) (x : Fin n → A) (σ : Fin n → Bool) :
    f (minterm x σ) = minterm (f ∘ x) σ := by
  rw [minterm_def, minterm_def, map_finset_inf]
  simp [Function.comp_def]

/-- Every minterm `minterm x σ` belongs to `BooleanSubalgebra.closure (Set.range x)`. -/
theorem minterm_mem_closure {n : ℕ} (x : Fin n → B) (σ : Fin n → Bool) :
    minterm x σ ∈ BooleanSubalgebra.closure (Set.range x) :=
  Finset.inf_mem (BooleanSubalgebra.closure (Set.range x) : Set B)
    BooleanSubalgebra.top_mem (fun _ ha _ hb ↦ BooleanSubalgebra.inf_mem ha hb) Finset.univ _
    fun i _ ↦ polarize_mem (BooleanSubalgebra.subset_closure (Set.mem_range_self i)) (σ i)

/-- **Disjunctive normal form homomorphism**: sends each set of truth assignments
`S : Finset (Fin n → Bool)` to `S.sup (minterm x) : B`. -/
def mintermDNF {n : ℕ} (x : Fin n → B) :
    BoundedLatticeHom (Finset (Fin n → Bool)) B where
  toFun S := S.sup (minterm x)
  map_sup' _ _ := Finset.sup_union
  map_inf' S T := by
    refine le_antisymm
      (le_inf (Finset.sup_mono (f := minterm x) Finset.inter_subset_left)
        (Finset.sup_mono (f := minterm x) Finset.inter_subset_right)) ?_
    rw [Finset.sup_inf_sup]
    refine Finset.sup_le fun p hp ↦ ?_
    rcases p with ⟨σ, τ⟩
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    by_cases h : σ = τ
    · subst h
      exact inf_le_left.trans (Finset.le_sup (f := minterm x) (Finset.mem_inter.mpr ⟨hp1, hp2⟩))
    · exact (disjoint_minterm_of_ne x h).eq_bot.trans_le _root_.bot_le
  map_top' := sup_univ_minterm x
  map_bot' := Finset.sup_empty

@[simp, grind =] theorem mintermDNF_apply {n : ℕ} (x : Fin n → B) (S : Finset (Fin n → Bool)) :
    mintermDNF x S = S.sup (minterm x) := rfl

/-- The range of `mintermDNF x` is precisely the Boolean subalgebra generated by `Set.range x`. -/
theorem range_mintermDNF_eq_closure {n : ℕ} (x : Fin n → B) :
    Set.range (mintermDNF x) = (BooleanSubalgebra.closure (Set.range x) : Set B) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨S, rfl⟩
    exact Finset.sup_mem (BooleanSubalgebra.closure (Set.range x) : Set B)
      BooleanSubalgebra.bot_mem (fun _ ha _ hb ↦ BooleanSubalgebra.sup_mem ha hb)
      S (minterm x) fun σ _ ↦ minterm_mem_closure x σ
  · have hsub : BooleanSubalgebra.closure (Set.range x) ≤
        (⊤ : BooleanSubalgebra (Finset (Fin n → Bool))).map (mintermDNF x) := by
      refine BooleanSubalgebra.closure_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨Finset.univ.filter fun σ ↦ σ i = true, trivial, (eq_sup_filter_minterm x i).symm⟩
    intro y hy
    rcases hsub hy with ⟨S, -, rfl⟩
    exact ⟨S, rfl⟩

/-- Pushing the top Boolean subalgebra forward along `mintermDNF x` yields
`BooleanSubalgebra.closure (Set.range x)`. -/
theorem map_top_mintermDNF {n : ℕ} (x : Fin n → B) :
    (⊤ : BooleanSubalgebra (Finset (Fin n → Bool))).map (mintermDNF x) =
      BooleanSubalgebra.closure (Set.range x) := by
  rw [← BooleanSubalgebra.coe_inj, BooleanSubalgebra.coe_map, BooleanSubalgebra.coe_top,
    Set.image_univ, range_mintermDNF_eq_closure]

/-- Codomain restriction of `mintermDNF x` onto the generated Boolean subalgebra
`BooleanSubalgebra.closure (Set.range x)`. -/
def mintermDNFToClosure {n : ℕ} (x : Fin n → B) :
    BoundedLatticeHom (Finset (Fin n → Bool)) (BooleanSubalgebra.closure (Set.range x)) where
  toFun S := ⟨mintermDNF x S, by
    rw [← SetLike.mem_coe, ← range_mintermDNF_eq_closure]
    exact ⟨S, rfl⟩⟩
  map_sup' S T := Subtype.ext (map_sup (mintermDNF x) S T)
  map_inf' S T := Subtype.ext (map_inf (mintermDNF x) S T)
  map_top' := Subtype.ext (map_top (mintermDNF x))
  map_bot' := Subtype.ext (map_bot (mintermDNF x))

@[simp, grind =] theorem coe_mintermDNFToClosure_apply {n : ℕ} (x : Fin n → B)
    (S : Finset (Fin n → Bool)) :
    (mintermDNFToClosure x S : B) = S.sup (minterm x) := rfl

@[simp, grind =] theorem subtype_comp_mintermDNFToClosure {n : ℕ} (x : Fin n → B) :
    (BooleanSubalgebra.closure (Set.range x)).subtype.comp (mintermDNFToClosure x) =
      mintermDNF x := rfl

/-- `mintermDNFToClosure x` is surjective onto `BooleanSubalgebra.closure (Set.range x)`. -/
theorem mintermDNFToClosure_surjective {n : ℕ} (x : Fin n → B) :
    Function.Surjective (mintermDNFToClosure x) := by
  rintro ⟨y, hy⟩
  rw [← SetLike.mem_coe, ← range_mintermDNF_eq_closure] at hy
  obtain ⟨S, rfl⟩ := hy
  exact ⟨S, rfl⟩

end PolarizeAndMinterms

/-! ### Boolean-independent families and free-subalgebra DNF isomorphism -/

section Independence

variable {B : Type*} [BooleanAlgebra B]

/-- An indexed family `x : ι → B` in a Boolean algebra is **Boolean-independent** if for every
finite index subset `F : Finset ι` and polarity assignment `σ : F → Bool`, the finite meet
`⨅ i ∈ F, polarize (x i) (σ i)` is nonzero (`≠ ⊥`). -/
def IsIndepFamily {ι : Type*} (x : ι → B) : Prop :=
  ∀ (F : Finset ι) (σ : F → Bool), (F.attach.inf fun i ↦ polarize (x i.val) (σ i)) ≠ ⊥

@[grind =] theorem isIndepFamily_iff {ι : Type*} {x : ι → B} :
    IsIndepFamily x ↔
      ∀ (F : Finset ι) (σ : F → Bool), (F.attach.inf fun i ↦ polarize (x i.val) (σ i)) ≠ ⊥ :=
          Iff.rfl

/-- Any Boolean algebra admitting a Boolean-independent family (even over an empty index type) is
nontrivial (`⊥ ≠ ⊤`). -/
theorem IsIndepFamily.nontrivial {ι : Type*} {x : ι → B} (hx : IsIndepFamily x) : Nontrivial B :=
  nontrivial_of_ne ⊤ ⊥ (by simpa using hx ∅ (fun i ↦ False.elim (Finset.notMem_empty _ i.property)))

/-- No element of a Boolean-independent family equals `⊥`. -/
theorem IsIndepFamily.ne_bot {ι : Type*} {x : ι → B} (hx : IsIndepFamily x) (i : ι) : x i ≠ ⊥ :=
  fun hbot ↦ hx {i} (fun _ ↦ true) <| by
    rw [Finset.inf_attach {i} (fun j ↦ polarize (x j) true)]; simp [hbot]

/-- No element of a Boolean-independent family equals `⊤`. -/
theorem IsIndepFamily.ne_top {ι : Type*} {x : ι → B} (hx : IsIndepFamily x) (i : ι) : x i ≠ ⊤ :=
  fun htop ↦ hx {i} (fun _ ↦ false) <| by
    rw [Finset.inf_attach {i} (fun j ↦ polarize (x j) false)]; simp [htop]

/-- Every Boolean-independent family `x : ι → B` is injective. -/
theorem IsIndepFamily.injective {ι : Type*} {x : ι → B} (hx : IsIndepFamily x) :
    Function.Injective x := by
  classical
  intro i j hij
  by_contra hne
  let F : Finset ι := {i, j}
  let σ : F → Bool := fun k ↦ decide (k.val = i)
  refine hx F σ (eq_bot_iff.mpr ?_)
  have hle_i := Finset.inf_le (f := fun k : F ↦ polarize (x k.val) (σ k))
    (Finset.mem_attach F ⟨i, Finset.mem_insert_self i {j}⟩)
  have hle_j := Finset.inf_le (f := fun k : F ↦ polarize (x k.val) (σ k))
    (Finset.mem_attach F ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩)
  simp only [σ, decide_true, polarize_true] at hle_i
  simp only [σ, Ne.symm hne, decide_false, polarize_false, ← hij] at hle_j
  exact (le_inf hle_i hle_j).trans inf_compl_eq_bot.le

/-- Boolean independence is preserved under precomposition with any injective index map. -/
theorem IsIndepFamily.comp_injective {ι κ : Type*} {x : ι → B} (hx : IsIndepFamily x)
    {u : κ → ι} (hu : Function.Injective u) : IsIndepFamily (x ∘ u) := by
  classical
  intro F σ
  let F' : Finset ι := F.map ⟨u, hu⟩
  let e : F' ≃ F :=
    { toFun := fun j ↦ ⟨(Finset.mem_map.mp j.property).choose,
        (Finset.mem_map.mp j.property).choose_spec.1⟩
      invFun := fun i ↦ ⟨u i.val, Finset.mem_map_of_mem ⟨u, hu⟩ i.property⟩
      left_inv := fun j ↦ Subtype.ext (Finset.mem_map.mp j.property).choose_spec.2
      right_inv := fun i ↦ Subtype.ext (hu (Finset.mem_map.mp
        (Finset.mem_map_of_mem ⟨u, hu⟩ i.property)).choose_spec.2) }
  have heq : (F.attach.inf fun i ↦ polarize (x (u i.val)) (σ i)) =
      (F'.attach.inf fun j ↦ polarize (x j.val) (σ (e j))) := by
    refine le_antisymm (Finset.le_inf fun j _ ↦ ?_) (Finset.le_inf fun i _ ↦ ?_)
    · have hj : u (e j).val = j.val := (Finset.mem_map.mp j.property).choose_spec.2
      simpa [hj] using Finset.inf_le (f := fun i : F ↦ polarize (x (u i.val)) (σ i))
        (Finset.mem_attach F (e j))
    · have hi : e ⟨u i.val, Finset.mem_map_of_mem ⟨u, hu⟩ i.property⟩ = i := e.right_inv i
      simpa [hi] using Finset.inf_le (f := fun j : F' ↦ polarize (x j.val) (σ (e j)))
        (Finset.mem_attach F' ⟨u i.val, Finset.mem_map_of_mem ⟨u, hu⟩ i.property⟩)
  change (F.attach.inf fun i ↦ polarize (x (u i.val)) (σ i)) ≠ ⊥
  rw [heq]
  exact hx F' (σ ∘ e)

@[simp, grind =] theorem isIndepFamily_comp_equiv {ι κ : Type*} {x : ι → B} (e : κ ≃ ι) :
    IsIndepFamily (x ∘ e) ↔ IsIndepFamily x :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp_injective e.symm.injective,
    fun h ↦ h.comp_injective e.injective⟩

/-- Boolean independence is preserved along any injective bounded lattice homomorphism. -/
theorem IsIndepFamily.map_of_injective {A F : Type*} [BooleanAlgebra A] [FunLike F A B]
    [BoundedLatticeHomClass F A B] {ι : Type*} {x : ι → A} (hx : IsIndepFamily x)
    (f : F) (hf : Function.Injective f) : IsIndepFamily (f ∘ x) := by
  intro S σ hbot
  apply hx S σ
  apply hf
  rw [map_finset_inf, map_bot]
  simp only [Function.comp_def, map_polarize]
  exact hbot

@[simp, grind =] theorem _root_.OrderIso.isIndepFamily_comp_iff {A : Type*} [BooleanAlgebra A]
    {ι : Type*} (e : A ≃o B) {x : ι → A} : IsIndepFamily (e ∘ x) ↔ IsIndepFamily x :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.map_of_injective e.symm e.symm.injective,
    fun h ↦ h.map_of_injective e e.injective⟩

/-- A finite tuple `x : Fin n → B` is Boolean-independent if and only if all `2 ^ n` elementary
minterms `minterm x σ` are nonzero (`≠ ⊥`). -/
theorem isIndepFamily_fin_iff {n : ℕ} {x : Fin n → B} :
    IsIndepFamily x ↔ ∀ σ : Fin n → Bool, minterm x σ ≠ ⊥ := by
  refine ⟨fun hx σ ↦ ?_, fun h F τ hbot ↦ ?_⟩
  · have h' := hx Finset.univ (fun i ↦ σ i.val)
    rwa [Finset.inf_attach Finset.univ (fun i ↦ polarize (x i) (σ i))] at h'
  · classical
    let σ : Fin n → Bool := fun i ↦ if hi : i ∈ F then τ ⟨i, hi⟩ else true
    have hle : minterm x σ ≤ F.attach.inf fun j ↦ polarize (x j.val) (τ j) :=
      Finset.le_inf fun j _ ↦ by simpa [σ, j.property] using minterm_le_polarize x σ j.val
    exact h σ (le_bot_iff.mp (hbot ▸ hle))

/-- The disjunctive normal form homomorphism `mintermDNF x` is injective if and only if the tuple
`x : Fin n → B` is Boolean-independent. -/
theorem mintermDNF_injective_iff {n : ℕ} {x : Fin n → B} :
    Function.Injective (mintermDNF x) ↔ IsIndepFamily x := by
  rw [isIndepFamily_fin_iff]
  refine ⟨fun hinj σ hbot ↦ ?_, fun h S T hST ↦ ?_⟩
  · exact (Finset.singleton_nonempty σ).ne_empty (hinj (by simp [hbot]))
  · ext σ
    have hmem : ∀ {U V : Finset (Fin n → Bool)},
        U.sup (minterm x) = V.sup (minterm x) → σ ∈ U → σ ∈ V := by
      intro U V hUV hσU
      by_contra hσV
      have hdisj : Disjoint (minterm x σ) (V.sup (minterm x)) :=
        Finset.disjoint_sup_right.mpr fun τ hτV ↦
          disjoint_minterm_of_ne x (fun hστ ↦ hσV (hστ ▸ hτV))
      exact h σ (hdisj.eq_bot_of_le (hUV ▸ Finset.le_sup hσU))
    exact ⟨hmem hST, hmem hST.symm⟩

/-- For a Boolean-independent tuple `x : Fin n → B`, `minterm x σ` lies below `S.sup (minterm x)`
if and only if `σ ∈ S`. -/
theorem IsIndepFamily.minterm_le_sup_iff {n : ℕ} {x : Fin n → B} (hx : IsIndepFamily x)
    {S : Finset (Fin n → Bool)} {σ : Fin n → Bool} :
    minterm x σ ≤ S.sup (minterm x) ↔ σ ∈ S := by
  refine ⟨fun hle ↦ ?_, fun hσ ↦ Finset.le_sup hσ⟩
  by_contra hσS
  have hdisj : Disjoint (minterm x σ) (S.sup (minterm x)) :=
    Finset.disjoint_sup_right.mpr fun τ hτS ↦
      disjoint_minterm_of_ne x (fun hστ ↦ hσS (hστ ▸ hτS))
  exact isIndepFamily_fin_iff.mp hx σ (hdisj.eq_bot_of_le hle)

/-- For a Boolean-independent tuple `x : Fin n → B`, `mintermDNF x` reflects and preserves order:
`mintermDNF x S ≤ mintermDNF x T ↔ S ≤ T`. -/
theorem IsIndepFamily.mintermDNF_le_iff {n : ℕ} {x : Fin n → B} (hx : IsIndepFamily x)
    {S T : Finset (Fin n → Bool)} :
    mintermDNF x S ≤ mintermDNF x T ↔ S ≤ T := by
  rw [← inf_eq_left, ← map_inf, (mintermDNF_injective_iff.mpr hx).eq_iff, inf_eq_left]

/-- When `x : Fin n → B` is Boolean-independent, `mintermDNFToClosure x` upgrades to an explicit
order isomorphism `Finset (Fin n → Bool) ≃o BooleanSubalgebra.closure (Set.range x)` whose inverse
selects the minterms lying below a given element. -/
noncomputable def IsIndepFamily.mintermOrderIso {n : ℕ} {x : Fin n → B} (hx : IsIndepFamily x) :
    Finset (Fin n → Bool) ≃o BooleanSubalgebra.closure (Set.range x) where
  toFun := mintermDNFToClosure x
  invFun y := by classical exact Finset.univ.filter fun σ ↦ minterm x σ ≤ y.val
  left_inv S := by classical ext σ; simp [hx.minterm_le_sup_iff]
  right_inv y := by
    classical
    obtain ⟨S, rfl⟩ := mintermDNFToClosure_surjective x y
    have hS : (Finset.univ.filter fun σ ↦ minterm x σ ≤ (mintermDNFToClosure x S).val) = S := by
      ext σ; simp [hx.minterm_le_sup_iff]
    exact congrArg (mintermDNFToClosure x) hS
  map_rel_iff' {S T} := hx.mintermDNF_le_iff

@[simp, grind =] theorem IsIndepFamily.mintermOrderIso_apply {n : ℕ} {x : Fin n → B}
    (hx : IsIndepFamily x) (S : Finset (Fin n → Bool)) :
    hx.mintermOrderIso S = mintermDNFToClosure x S := rfl

@[simp, grind =] theorem IsIndepFamily.mem_mintermOrderIso_symm_iff {n : ℕ} {x : Fin n → B}
    (hx : IsIndepFamily x) (y : BooleanSubalgebra.closure (Set.range x)) (σ : Fin n → Bool) :
    σ ∈ hx.mintermOrderIso.symm y ↔ minterm x σ ≤ y.val := by
  classical
  change σ ∈ Finset.univ.filter (fun τ ↦ minterm x τ ≤ y.val) ↔ minterm x σ ≤ y.val
  simp

/-- The Boolean subalgebra generated by a Boolean-independent tuple `x : Fin n → B` has exact
cardinality `2 ^ (2 ^ n)`. -/
theorem IsIndepFamily.natCard_closure_range {n : ℕ} {x : Fin n → B} (hx : IsIndepFamily x) :
    Nat.card ↥(BooleanSubalgebra.closure (Set.range x)) = 2 ^ (2 ^ n) := by
  rw [Nat.card_congr hx.mintermOrderIso.symm.toEquiv]
  simp [Nat.card_eq_fintype_card, Fintype.card_finset]

/-- `Set.ncard` form of `IsIndepFamily.natCard_closure_range`. -/
theorem IsIndepFamily.ncard_closure_range {n : ℕ} {x : Fin n → B} (hx : IsIndepFamily x) :
    (BooleanSubalgebra.closure (Set.range x) : Set B).ncard = 2 ^ (2 ^ n) :=
  (Nat.card_coe_set_eq _).symm.trans hx.natCard_closure_range

end Independence

end BooleanAlgebra

/-! ### Local finiteness of Boolean algebras and doubly-exponential bound -/

namespace BooleanSubalgebra

section LocalFiniteness

variable {B : Type*} [BooleanAlgebra B]

/-- **Local finiteness of Boolean algebras**: the Boolean subalgebra `BooleanSubalgebra.closure s`
generated by any finite set `s : Set B` is finite as a subset of `B`. -/
theorem finite_closure {s : Set B} (hs : s.Finite) :
    (BooleanSubalgebra.closure s : Set B).Finite := by
  let _ : Fintype s := hs.fintype
  let e : Fin s.ncard ≃ s := (Fintype.equivFinOfCardEq (Set.fintypeCard_eq_ncard s)).symm
  let x : Fin s.ncard → B := fun i ↦ (e i).val
  have hrange : Set.range x = s := by
    ext a
    simp only [Set.mem_range, x]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).property, fun ha ↦ ⟨e.symm ⟨a, ha⟩, by simp⟩⟩
  rw [← hrange, ← BooleanAlgebra.range_mintermDNF_eq_closure]
  exact Set.finite_range _

/-- Typeclass finiteness of the subtype `↥(BooleanSubalgebra.closure s)` for a finite set `s`. -/
theorem finite_coe_closure {s : Set B} (hs : s.Finite) :
    Finite ↥(BooleanSubalgebra.closure s) := (finite_closure hs).to_subtype

/-- Adjoining one element `x : B` to a finite Boolean subalgebra `L : BooleanSubalgebra B` produces
a finite Boolean subalgebra. -/
theorem finite_closure_insert (L : BooleanSubalgebra B) [Finite L] (x : B) :
    Finite ↥(BooleanSubalgebra.closure (insert x (L : Set B))) :=
  finite_coe_closure ((Set.toFinite (L : Set B)).insert x)

/-- **Doubly-exponential bound (`Nat.card`)**: for any finite set `s : Set B`, the generated
Boolean subalgebra `BooleanSubalgebra.closure s` has at most `2 ^ (2 ^ s.ncard)` elements. -/
theorem natCard_closure_le {s : Set B} (hs : s.Finite) :
    Nat.card ↥(BooleanSubalgebra.closure s) ≤ 2 ^ (2 ^ s.ncard) := by
  let n := s.ncard
  let _ : Fintype s := hs.fintype
  let e : Fin n ≃ s := (Fintype.equivFinOfCardEq (Set.fintypeCard_eq_ncard s)).symm
  let x : Fin n → B := fun i ↦ (e i).val
  have hrange : Set.range x = s := by
    ext a
    simp only [Set.mem_range, x]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).property, fun ha ↦ ⟨e.symm ⟨a, ha⟩, by simp⟩⟩
  have hsurj : Function.Surjective (fun S : Finset (Fin n → Bool) ↦
      (⟨BooleanAlgebra.mintermDNF x S, by
        have hmem : BooleanAlgebra.mintermDNF x S ∈ Set.range (BooleanAlgebra.mintermDNF x) :=
          ⟨S, rfl⟩
        rwa [BooleanAlgebra.range_mintermDNF_eq_closure, hrange, SetLike.mem_coe] at hmem⟩ :
        BooleanSubalgebra.closure s)) := by
    rintro ⟨y, hy⟩
    rw [← SetLike.mem_coe, ← hrange, ← BooleanAlgebra.range_mintermDNF_eq_closure] at hy
    obtain ⟨S, rfl⟩ := hy
    exact ⟨S, rfl⟩
  calc
    Nat.card ↥(BooleanSubalgebra.closure s)
      ≤ Nat.card (Finset (Fin n → Bool)) := Nat.card_le_card_of_surjective _ hsurj
    _ = 2 ^ (2 ^ n) := by simp [Nat.card_eq_fintype_card, Fintype.card_finset]

/-- **Doubly-exponential bound (`Set.ncard`)**: for any finite subset `s : Set B`,
`(BooleanSubalgebra.closure s : Set B).ncard ≤ 2 ^ (2 ^ s.ncard)`. -/
theorem ncard_closure_le {s : Set B} (hs : s.Finite) :
    (BooleanSubalgebra.closure s : Set B).ncard ≤ 2 ^ (2 ^ s.ncard) :=
  (Nat.card_coe_set_eq _).symm ▸ natCard_closure_le hs

end LocalFiniteness

end BooleanSubalgebra

/-! ### Domain-authentic nontrivial witnesses and sharpness -/

namespace BooleanAlgebra

section Witnesses

/-- Coordinate half-cube `{σ : Fin n → Bool | σ i = true}` in the power-set Boolean algebra
`Set (Fin n → Bool)`. -/
def coordHalfCube {n : ℕ} (i : Fin n) : Set (Fin n → Bool) := {σ | σ i = true}

lemma coordHalfCube_def {n : ℕ} (i : Fin n) :
    coordHalfCube i = {σ : Fin n → Bool | σ i = true} := rfl

@[simp, grind =] theorem mem_coordHalfCube_iff {n : ℕ} {i : Fin n} {σ : Fin n → Bool} :
    σ ∈ coordHalfCube i ↔ σ i = true := Iff.rfl

@[simp, grind =] theorem polarize_coordHalfCube {n : ℕ} (i : Fin n) (b : Bool) :
    polarize (coordHalfCube i) b = {σ : Fin n → Bool | σ i = b} := by
  ext σ; cases b <;> simp

@[simp, grind =] theorem minterm_coordHalfCube {n : ℕ} (τ : Fin n → Bool) :
    minterm (coordHalfCube (n := n)) τ = {τ} := by
  ext σ; simp [minterm_def, funext_iff]

/-- The `n` coordinate half-cubes in `Set (Fin n → Bool)` form a Boolean-independent family. -/
theorem isIndepFamily_coordHalfCube (n : ℕ) : IsIndepFamily (coordHalfCube (n := n)) := by
  rw [isIndepFamily_fin_iff]; intro τ; simp

/-- The coordinate half-cubes generate the entire power-set Boolean algebra `Set (Fin n → Bool)`. -/
@[simp, grind =] theorem closure_range_coordHalfCube (n : ℕ) :
    BooleanSubalgebra.closure (Set.range (coordHalfCube (n := n))) = ⊤ := by
  rw [← BooleanSubalgebra.coe_inj, BooleanSubalgebra.coe_top, ← range_mintermDNF_eq_closure]
  ext S
  simp only [Set.mem_univ, iff_true, Set.mem_range]
  refine ⟨S.toFinite.toFinset, ?_⟩
  ext σ; simp

/-- Sharpness witness for `BooleanSubalgebra.ncard_closure_le` on the nontrivial Boolean algebra
`Set (Fin 2 → Bool)`: two independent coordinate half-cubes generate all `2 ^ (2 ^ 2) = 16`
subsets. -/
theorem ncard_closure_coordHalfCube_two :
    (Set.range (coordHalfCube (n := 2))).ncard = 2 ∧
      (BooleanSubalgebra.closure (Set.range (coordHalfCube (n := 2))) :
        Set (Set (Fin 2 → Bool))).ncard = 16 := by
  refine ⟨?_, ?_⟩
  · rw [Set.ncard_range_of_injective (isIndepFamily_coordHalfCube 2).injective, Nat.card_fin]
  · rw [(isIndepFamily_coordHalfCube 2).ncard_closure_range]; rfl

/-- Positive nontrivial witness for `BooleanAlgebra.IsIndepFamily` achieving the doubly-exponential
bound `16 = 2 ^ (2 ^ 2)`. -/
theorem exists_nontrivial_isIndepFamily_fin_two :
    ∃ x : Fin 2 → Set (Fin 2 → Bool),
      IsIndepFamily x ∧ (Set.range x).ncard = 2 ∧
        (BooleanSubalgebra.closure (Set.range x) : Set (Set (Fin 2 → Bool))).ncard = 16 :=
  ⟨coordHalfCube, isIndepFamily_coordHalfCube 2, ncard_closure_coordHalfCube_two.1,
    ncard_closure_coordHalfCube_two.2⟩

/-- No complementary pair `(a, aᶜ)` in any Boolean algebra `B` is Boolean-independent. -/
theorem not_isIndepFamily_pair_compl {B : Type*} [BooleanAlgebra B] (a : B) :
    ¬ IsIndepFamily (fun i : Fin 2 ↦ if i = 0 then a else aᶜ) := by
  rw [isIndepFamily_fin_iff, not_forall]
  refine ⟨fun _ ↦ true, ?_⟩
  have hle0 : minterm (fun i : Fin 2 ↦ if i = 0 then a else aᶜ) (fun _ ↦ true) ≤ a := by
    simpa using minterm_le_polarize (fun i : Fin 2 ↦ if i = 0 then a else aᶜ) (fun _ ↦ true) 0
  have hle1 : minterm (fun i : Fin 2 ↦ if i = 0 then a else aᶜ) (fun _ ↦ true) ≤ aᶜ := by
    simpa using minterm_le_polarize (fun i : Fin 2 ↦ if i = 0 then a else aᶜ) (fun _ ↦ true) 1
  simp [le_bot_iff.mp ((le_inf hle0 hle1).trans inf_compl_eq_bot.le)]

/-- Negative nontrivial witness for `BooleanAlgebra.IsIndepFamily` on `Bool`: the two-element
complementary tuple `(true, false)` is not Boolean-independent and generates a subalgebra of size
`2 < 16`. -/
theorem exists_nontrivial_not_isIndepFamily_bool :
    ∃ x : Fin 2 → Bool,
      ¬ IsIndepFamily x ∧ (Set.range x).ncard = 2 ∧
        (BooleanSubalgebra.closure (Set.range x) : Set Bool).ncard = 2 := by
  refine ⟨fun i ↦ if i = 0 then true else false, not_isIndepFamily_pair_compl true, ?_, ?_⟩
  · have hrange : Set.range (fun i : Fin 2 ↦ if i = 0 then true else false) = {true, false} := by
      ext b
      cases b
      · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨1, rfl⟩⟩
      · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨0, rfl⟩⟩
    rw [hrange]
    exact Set.ncard_pair (by decide)
  · have hcl : (BooleanSubalgebra.closure
        (Set.range (fun i : Fin 2 ↦ if i = 0 then true else false)) : Set Bool) = Set.univ := by
      ext b
      simp only [Set.mem_univ, iff_true, SetLike.mem_coe]
      cases b
      · exact BooleanSubalgebra.bot_mem
      · exact BooleanSubalgebra.top_mem
    rw [hcl, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Positive and negative atom witnesses on the nontrivial four-element Boolean algebra
`Set (Fin 2)`: `{0}` is an atom whereas `Set.univ` is not an atom. -/
theorem exists_atom_and_nonAtom_set_fin_two :
    IsAtom ({0} : Set (Fin 2)) ∧ ¬ IsAtom (Set.univ : Set (Fin 2)) := by
  refine ⟨Set.isAtom_singleton 0, fun h ↦ ?_⟩
  obtain ⟨i, hi⟩ := Set.isAtom_iff.mp h
  have h0 : (0 : Fin 2) ∈ ({i} : Set (Fin 2)) := hi ▸ trivial
  have h1 : (1 : Fin 2) ∈ ({i} : Set (Fin 2)) := hi ▸ trivial
  exact Fin.zero_ne_one (h0.trans h1.symm)

end Witnesses

end BooleanAlgebra
