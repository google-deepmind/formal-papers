module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.CoprodI
public import Mathlib.GroupTheory.QuotientGroup.Basic

import Mathlib.Algebra.Group.ULift

/-!
# Cartesian Subgroups of Free Products

This module develops the theory of Cartesian subgroups of arbitrary indexed free products
`Monoid.CoprodI G` and binary free products `A ∗ B`, together with their canonical quotient
isomorphisms, commutator generation, normal-closure inclusions, unique coset normal forms,
subsingleton-index collapse, and concrete nontrivial witnesses.

## Main declarations

### Indexed free products (`Monoid.CoprodI`)

- `Monoid.CoprodI.toPi`, `Monoid.CoprodI.toPi_def`, `Monoid.CoprodI.toPi_of_apply_same`,
  `Monoid.CoprodI.toPi_of_apply_of_ne`, `Monoid.CoprodI.toPi_of_apply_of_ne'`,
  `Monoid.CoprodI.toPi_comp_of`, `Monoid.CoprodI.toPi_surjective`: canonical homomorphism
  `CoprodI G →* ∀ i, G i` defined without requiring `[DecidableEq I]` in its signature, with
  coordinate evaluation and finite-index surjectivity.
- `Monoid.CoprodI.cartesianSubgroup`, `Monoid.CoprodI.cartesianSubgroup_def`,
  `Monoid.CoprodI.mem_cartesianSubgroup_iff`, `Monoid.CoprodI.instNormalCartesianSubgroup`,
  `Monoid.CoprodI.commutator_of_mem_cartesianSubgroup`,
  `Monoid.CoprodI.commutator_of_ne_one`,
  `Monoid.CoprodI.instNontrivialCartesianSubgroup`,
  `Monoid.CoprodI.quotientCartesianMulEquivPi`,
  `Monoid.CoprodI.quotientCartesianMulEquivPi_def`,
  `Monoid.CoprodI.quotientCartesianMulEquivPi_mk`,
  `Monoid.CoprodI.quotientCartesianMulEquivPi_comp_mk'`: the Cartesian subgroup `(toPi G).ker`,
  membership and normality, mixed commutators of distinct factors, nontriviality, and the
  finite-index quotient isomorphism `(CoprodI G ⧸ cartesianSubgroup G) ≃* ∀ i, G i`.
- `Monoid.CoprodI.ofEquivOfSubsingleton`, `Monoid.CoprodI.ofEquivOfSubsingleton_def`,
  `Monoid.CoprodI.ofEquivOfSubsingleton_apply`, `Monoid.CoprodI.ofEquivOfSubsingleton_symm_of`,
  `Monoid.CoprodI.toPi_injective_of_subsingleton`,
  `Monoid.CoprodI.cartesianSubgroup_eq_bot_of_subsingleton`,
  `Monoid.CoprodI.cartesianSubgroup_unit_zmod_eq_bot`: canonical isomorphism
  `G i₀ ≃* CoprodI G`, triviality of the Cartesian subgroup over `Subsingleton` index types, and
  concrete `Unit`-indexed witness.

### Binary free products (`Monoid.Coprod`)

- `Monoid.Coprod.instMonoidCond`, `Monoid.Coprod.instGroupCond`,
  `Monoid.Coprod.equivCoprodIBool`, `Monoid.Coprod.equivCoprodIBool_def`,
  `Monoid.Coprod.equivCoprodIBool_inl`, `Monoid.Coprod.equivCoprodIBool_inr`,
  `Monoid.Coprod.equivCoprodIBool_symm_of_true`,
  `Monoid.Coprod.equivCoprodIBool_symm_of_false`: canonical isomorphism
  `A ∗ B ≃* CoprodI (fun b : Bool ↦ cond b A B)`.
- `Monoid.Coprod.cartesianSubgroup`, `Monoid.Coprod.cartesianSubgroup_def`,
  `Monoid.Coprod.mem_cartesianSubgroup_iff`, `Monoid.Coprod.instNormalCartesianSubgroup`,
  `Monoid.Coprod.comap_equivCoprodIBool_cartesianSubgroup`,
  `Monoid.Coprod.quotientCartesianMulEquivProd`,
  `Monoid.Coprod.quotientCartesianMulEquivProd_def`,
  `Monoid.Coprod.quotientCartesianMulEquivProd_mk`,
  `Monoid.Coprod.quotientCartesianMulEquivProd_symm_apply`,
  `Monoid.Coprod.quotientCartesianMulEquivProd_comp_mk'`: the Cartesian subgroup
  `(toProd : A ∗ B →* A × B).ker`, compatibility with `equivCoprodIBool`, and
  `((A ∗ B) ⧸ cartesianSubgroup A B) ≃* A × B`.
- `Monoid.Coprod.commutator_inl_inr_mem_cartesianSubgroup`,
  `Monoid.Coprod.cartesianSubgroup_eq_closure_commutators`,
  `Monoid.Coprod.cartesianSubgroup_eq_commutator_ranges`,
  `Monoid.Coprod.cartesianSubgroup_le_normalClosure_inr`,
  `Monoid.Coprod.cartesianSubgroup_le_normalClosure_inl`: generation of `cartesianSubgroup A B` by
  commutators `⁅inl a, inr b⁆` and containment in the normal closures of the factor embeddings.
- `Monoid.Coprod.existsUnique_inl_mul_inr_mul_cartesian`: unique normal form
  `x = inl a * inr b * c` with `(a, b, c) : A × B × cartesianSubgroup A B`.
- `Monoid.Coprod.commutator_inl_inr_ne_one`, `Monoid.Coprod.instNontrivialCartesianSubgroup`,
  `Monoid.Coprod.commutator_ofAdd_one_mem_cartesianSubgroup_zmod`,
  `Monoid.Coprod.commutator_ofAdd_one_ne_one_zmod`: general commutator non-triviality and
  concrete witnesses on `Multiplicative (ZMod 3) ∗ Multiplicative (ZMod 5)`.

## References

* V. S. Atabekyan, *Regular automorphisms of periodic $p'$-groups need not be splitting*,
  arXiv:2610.15360 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped commutatorElement

namespace Monoid.CoprodI

section ToPi

/-- Canonical projection from an indexed free product `CoprodI G` to the direct product
`∀ i, G i`, sending each factor element `of g` (for `g : G i`) to `Pi.mulSingle i g`. -/
noncomputable def toPi {I : Type*} (G : I → Type*) [∀ i, Monoid (G i)] :
    CoprodI G →* ∀ i, G i := by
  classical
  exact lift fun i ↦ MonoidHom.mulSingle G i

/-- Definitional characterization of `Monoid.CoprodI.toPi` via `Monoid.CoprodI.lift` and
`MonoidHom.mulSingle` when `[DecidableEq I]` is available. -/
theorem toPi_def {I : Type*} (G : I → Type*) [∀ i, Monoid (G i)] [DecidableEq I] :
    toPi G = lift fun i ↦ MonoidHom.mulSingle G i := by
  ext i g j
  by_cases h : j = i
  · subst h
    simp [toPi]
  · simp [toPi, h]

/-- Evaluating `Monoid.CoprodI.toPi G (of g)` at its own factor index `i` returns `g`. -/
@[simp, grind =]
theorem toPi_of_apply_same {I : Type*} {G : I → Type*} [∀ i, Monoid (G i)]
    {i : I} (g : G i) : toPi G (of g) i = g := by
  classical
  rw [toPi_def, lift_of, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]

/-- Evaluating `Monoid.CoprodI.toPi G (of g)` at any index `j ≠ i` returns `1`. -/
@[simp, grind =]
theorem toPi_of_apply_of_ne {I : Type*} {G : I → Type*} [∀ i, Monoid (G i)]
    {i j : I} (g : G i) (h : j ≠ i) : toPi G (of g) j = 1 := by
  classical
  rw [toPi_def, lift_of, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne h]

/-- Evaluating `Monoid.CoprodI.toPi G (of g)` at any index `j` with `i ≠ j` returns `1`. -/
@[simp, grind =]
theorem toPi_of_apply_of_ne' {I : Type*} {G : I → Type*} [∀ i, Monoid (G i)]
    {i j : I} (g : G i) (h : i ≠ j) : toPi G (of g) j = 1 :=
  toPi_of_apply_of_ne g h.symm

/-- Composing `Monoid.CoprodI.toPi G` with the `i`-th factor inclusion `of` yields
`MonoidHom.mulSingle G i`. -/
theorem toPi_comp_of {I : Type*} (G : I → Type*) [∀ i, Monoid (G i)] [DecidableEq I] (i : I) :
    (toPi G).comp (of : G i →* CoprodI G) = MonoidHom.mulSingle G i := by
  rw [toPi_def, lift_comp_of]

/-- For a finite index type `I`, `Monoid.CoprodI.toPi G : CoprodI G →* ∀ i, G i` is
surjective. -/
theorem toPi_surjective {I : Type*} (G : I → Type*) [Finite I] [∀ i, Monoid (G i)] :
    Function.Surjective (toPi G) := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  intro f
  have hs : ∀ s : Finset I,
      ∃ x : CoprodI G, (∀ i ∈ s, toPi G x i = f i) ∧ (∀ i ∉ s, toPi G x i = 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨1, by simp, by simp⟩
    | @insert j s hj ih =>
      obtain ⟨x, hxs, hxns⟩ := ih
      refine ⟨of (f j) * x, ?_, ?_⟩
      · intro i hi
        rw [Finset.mem_insert] at hi
        rcases hi with rfl | his
        · rw [map_mul, Pi.mul_apply, toPi_of_apply_same, hxns i hj, mul_one]
        · have hij : i ≠ j := fun h ↦ hj (h ▸ his)
          rw [map_mul, Pi.mul_apply, toPi_of_apply_of_ne _ hij, one_mul, hxs i his]
      · intro i hi
        rw [Finset.mem_insert, not_or] at hi
        rw [map_mul, Pi.mul_apply, toPi_of_apply_of_ne _ hi.1, hxns i hi.2, one_mul]
  obtain ⟨x, hx, _⟩ := hs Finset.univ
  exact ⟨x, funext fun i ↦ hx i (Finset.mem_univ i)⟩

end ToPi

section CartesianSubgroup

/-- The Cartesian subgroup of an indexed free product `CoprodI G`, defined as the kernel of the
canonical projection `toPi G : CoprodI G →* ∀ i, G i`. -/
noncomputable def cartesianSubgroup {I : Type*} (G : I → Type*) [∀ i, Group (G i)] :
    Subgroup (CoprodI G) :=
  (toPi G).ker

/-- Definitional characterization of `Monoid.CoprodI.cartesianSubgroup`. -/
theorem cartesianSubgroup_def {I : Type*} (G : I → Type*) [∀ i, Group (G i)] :
    cartesianSubgroup G = (toPi G).ker :=
  rfl

/-- An element `x : CoprodI G` lies in `cartesianSubgroup G` if and only if `toPi G x = 1`. -/
@[simp, grind =]
theorem mem_cartesianSubgroup_iff {I : Type*} {G : I → Type*} [∀ i, Group (G i)]
    {x : CoprodI G} : x ∈ cartesianSubgroup G ↔ toPi G x = 1 :=
  Iff.rfl

/-- The Cartesian subgroup of `CoprodI G` is normal. -/
instance instNormalCartesianSubgroup {I : Type*} (G : I → Type*) [∀ i, Group (G i)] :
    (cartesianSubgroup G).Normal :=
  (toPi G).normal_ker

/-- Every commutator `⁅of g, of h⁆` of elements from distinct factors `i ≠ j` lies in
`Monoid.CoprodI.cartesianSubgroup G`. -/
theorem commutator_of_mem_cartesianSubgroup {I : Type*} {G : I → Type*} [∀ i, Group (G i)]
    {i j : I} (hij : i ≠ j) (g : G i) (h : G j) :
    ⁅(of g : CoprodI G), of h⁆ ∈ cartesianSubgroup G := by
  rw [mem_cartesianSubgroup_iff, map_commutatorElement]
  ext k
  simp only [commutatorElement_def, Pi.mul_apply, Pi.inv_apply, Pi.one_apply]
  by_cases hki : k = i
  · subst hki
    rw [toPi_of_apply_same, toPi_of_apply_of_ne h hij, mul_one, inv_one, mul_one, mul_inv_cancel]
  · rw [toPi_of_apply_of_ne g hki, one_mul, inv_one, mul_one, mul_inv_cancel]

/-- Every commutator `⁅of g, of h⁆` of nontrivial elements `g : G i` and `h : G j` from distinct
factors `i ≠ j` is nontrivial in `CoprodI G`. -/
theorem commutator_of_ne_one {I : Type*} {G : I → Type*} [∀ i, Group (G i)]
    {i j : I} (hij : i ≠ j) {g : G i} {h : G j} (hg : g ≠ 1) (hh : h ≠ 1) :
    ⁅(of g : CoprodI G), of h⁆ ≠ 1 := by
  classical
  have hgi : g⁻¹ ≠ 1 := inv_ne_one.mpr hg
  have hhi : h⁻¹ ≠ 1 := inv_ne_one.mpr hh
  let w : Word G :=
    Word.cons g
      (Word.cons h
        (Word.cons g⁻¹
          (Word.cons h⁻¹ Word.empty (by simp [Word.fstIdx, Word.empty]) hhi)
          (by simp [Word.fstIdx, Word.cons, hij.symm]) hgi)
        (by simp [hij]) hh)
      (by simp [hij.symm]) hg
  have hw : Word.prod w = ⁅(of g : CoprodI G), of h⁆ := by
    simp only [w, Word.prod, Word.cons, Word.empty, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, map_inv, commutatorElement_def, mul_assoc]
  intro heq
  have hw_empty : w = Word.empty :=
    (Word.equiv (M := G)).symm.injective (by simpa [Word.equiv, hw] using heq)
  have hnil := congrArg Word.toList hw_empty
  simp [w, Word.cons, Word.empty] at hnil

/-- For a finite index type `I`, the quotient `CoprodI G ⧸ cartesianSubgroup G` is canonically
isomorphic to `∀ i, G i`. -/
noncomputable def quotientCartesianMulEquivPi {I : Type*} (G : I → Type*) [Finite I]
    [∀ i, Group (G i)] : (CoprodI G ⧸ cartesianSubgroup G) ≃* ∀ i, G i :=
  QuotientGroup.quotientKerEquivOfSurjective (toPi G) (toPi_surjective G)

/-- Underlying homomorphism characterization of `Monoid.CoprodI.quotientCartesianMulEquivPi`. -/
theorem quotientCartesianMulEquivPi_def {I : Type*} (G : I → Type*) [Finite I]
    [∀ i, Group (G i)] :
    (quotientCartesianMulEquivPi G).toMonoidHom =
      QuotientGroup.lift (cartesianSubgroup G) (toPi G) fun _ h ↦ h :=
  rfl

/-- Evaluating `Monoid.CoprodI.quotientCartesianMulEquivPi G` on a coset `QuotientGroup.mk x`
yields `toPi G x`. -/
@[simp, grind =]
theorem quotientCartesianMulEquivPi_mk {I : Type*} {G : I → Type*} [Finite I]
    [∀ i, Group (G i)] (x : CoprodI G) :
    quotientCartesianMulEquivPi G (QuotientGroup.mk x) = toPi G x :=
  rfl

/-- Composing `Monoid.CoprodI.quotientCartesianMulEquivPi G` with the canonical quotient map
`QuotientGroup.mk'` recovers `toPi G`. -/
theorem quotientCartesianMulEquivPi_comp_mk' {I : Type*} (G : I → Type*) [Finite I]
    [∀ i, Group (G i)] :
    (quotientCartesianMulEquivPi G).toMonoidHom.comp
        (QuotientGroup.mk' (cartesianSubgroup G)) = toPi G :=
  rfl

/-- When `I` has at least two elements and every factor `G i` is nontrivial, the Cartesian
subgroup `cartesianSubgroup G` is nontrivial. -/
instance instNontrivialCartesianSubgroup {I : Type*} {G : I → Type*} [∀ i, Group (G i)]
    [Nontrivial I] [∀ i, Nontrivial (G i)] : Nontrivial (cartesianSubgroup G) := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne I
  obtain ⟨g, hg⟩ := exists_ne (1 : G i)
  obtain ⟨h, hh⟩ := exists_ne (1 : G j)
  refine ⟨⟨⟨⁅of g, of h⁆, commutator_of_mem_cartesianSubgroup hij g h⟩, 1, ?_⟩⟩
  intro heq
  exact commutator_of_ne_one hij hg hh (congrArg Subtype.val heq)

end CartesianSubgroup

section Subsingleton

/-- When the index type `I` is a `Subsingleton` with element `i₀ : I`, the canonical inclusion
`of : G i₀ →* CoprodI G` promotes to a multiplicative isomorphism `G i₀ ≃* CoprodI G`. -/
def ofEquivOfSubsingleton {I : Type*} (G : I → Type*) [∀ i, Monoid (G i)] [Subsingleton I]
    (i₀ : I) : G i₀ ≃* CoprodI G :=
  MonoidHom.toMulEquiv (of : G i₀ →* CoprodI G)
    (lift fun i ↦ (Subsingleton.elim i i₀).symm ▸ MonoidHom.id (G i₀))
    (by
      ext x
      simp)
    (by
      ext i x
      obtain rfl : i = i₀ := Subsingleton.elim i i₀
      simp)

/-- The underlying monoid homomorphism of `Monoid.CoprodI.ofEquivOfSubsingleton G i₀` is
`CoprodI.of`. -/
theorem ofEquivOfSubsingleton_def {I : Type*} (G : I → Type*) [∀ i, Monoid (G i)]
    [Subsingleton I] (i₀ : I) :
    (ofEquivOfSubsingleton G i₀).toMonoidHom = (of : G i₀ →* CoprodI G) :=
  rfl

/-- Evaluating `Monoid.CoprodI.ofEquivOfSubsingleton G i₀` at `g : G i₀` gives `of g`. -/
@[simp, grind =]
theorem ofEquivOfSubsingleton_apply {I : Type*} {G : I → Type*} [∀ i, Monoid (G i)]
    [Subsingleton I] (i₀ : I) (g : G i₀) :
    ofEquivOfSubsingleton G i₀ g = of g :=
  rfl

/-- Evaluating `(Monoid.CoprodI.ofEquivOfSubsingleton G i₀).symm` at `of g` returns `g`. -/
@[simp, grind =]
theorem ofEquivOfSubsingleton_symm_of {I : Type*} {G : I → Type*} [∀ i, Monoid (G i)]
    [Subsingleton I] (i₀ : I) (g : G i₀) :
    (ofEquivOfSubsingleton G i₀).symm (of g) = g :=
  (ofEquivOfSubsingleton G i₀).symm_apply_apply g

/-- When `I` is a `Subsingleton`, `Monoid.CoprodI.toPi G` is injective. -/
theorem toPi_injective_of_subsingleton {I : Type*} (G : I → Type*) [∀ i, Monoid (G i)]
    [Subsingleton I] : Function.Injective (toPi G) := by
  rcases isEmpty_or_nonempty I with hEmpty | ⟨⟨i₀⟩⟩
  · have hz : ∀ z : CoprodI G, z = 1 := fun z ↦ by
      induction z using CoprodI.induction_on with
      | one => rfl
      | of i _ => exact False.elim (hEmpty.false i)
      | mul _ _ ihx ihy => rw [ihx, ihy, mul_one]
    intro x y _
    rw [hz x, hz y]
  · intro x y hxy
    have hx : of ((ofEquivOfSubsingleton G i₀).symm x) = x :=
      (ofEquivOfSubsingleton G i₀).apply_symm_apply x
    have hy : of ((ofEquivOfSubsingleton G i₀).symm y) = y :=
      (ofEquivOfSubsingleton G i₀).apply_symm_apply y
    have hcoord := congrFun hxy i₀
    rw [← hx, ← hy, toPi_of_apply_same, toPi_of_apply_same] at hcoord
    rw [← hx, ← hy, hcoord]

/-- When `I` is a `Subsingleton`, the Cartesian subgroup of `CoprodI G` is trivial. -/
theorem cartesianSubgroup_eq_bot_of_subsingleton {I : Type*} (G : I → Type*)
    [∀ i, Group (G i)] [Subsingleton I] :
    cartesianSubgroup G = ⊥ := by
  rw [cartesianSubgroup_def, MonoidHom.ker_eq_bot_iff]
  exact toPi_injective_of_subsingleton G

/-- Concrete `Subsingleton`-index witness: over `Unit` with factor `Multiplicative (ZMod 3)`, the
Cartesian subgroup is `⊥`. -/
theorem cartesianSubgroup_unit_zmod_eq_bot :
    cartesianSubgroup (fun _ : Unit ↦ Multiplicative (ZMod 3)) = ⊥ :=
  cartesianSubgroup_eq_bot_of_subsingleton _

end Subsingleton

end Monoid.CoprodI

namespace Monoid.Coprod

universe u

section EquivCoprodIBool

/-- Canonical `Monoid` instance on each branch of `fun b : Bool ↦ cond b A B`. -/
scoped instance instMonoidCond (A B : Type u) [Monoid A] [Monoid B] :
    ∀ b : Bool, Monoid (cond b A B)
  | true => inferInstanceAs (Monoid A)
  | false => inferInstanceAs (Monoid B)

/-- Canonical `Group` instance on each branch of `fun b : Bool ↦ cond b A B`, definitionally
extending `Monoid.Coprod.instMonoidCond`. -/
scoped instance instGroupCond (A B : Type u) [Group A] [Group B] (b : Bool) :
    Group (cond b A B) where
  toDivInvMonoid :=
    { toMonoid := instMonoidCond A B b
      inv := match b with
        | true => (Inv.inv : A → A)
        | false => (Inv.inv : B → B)
      div := match b with
        | true => (Div.div : A → A → A)
        | false => (Div.div : B → B → B)
      div_eq_mul_inv := by
        cases b
        · exact div_eq_mul_inv (G := B)
        · exact div_eq_mul_inv (G := A)
      zpow := match b with
        | true => fun z (a : A) ↦ a ^ z
        | false => fun z (x : B) ↦ x ^ z
      zpow_zero' := by
        cases b
        · exact DivInvMonoid.zpow_zero' (G := B)
        · exact DivInvMonoid.zpow_zero' (G := A)
      zpow_succ' := by
        cases b
        · exact DivInvMonoid.zpow_succ' (G := B)
        · exact DivInvMonoid.zpow_succ' (G := A)
      zpow_neg' := by
        cases b
        · exact DivInvMonoid.zpow_neg' (G := B)
        · exact DivInvMonoid.zpow_neg' (G := A) }
  inv_mul_cancel := by
    cases b
    · exact inv_mul_cancel (G := B)
    · exact inv_mul_cancel (G := A)

/-- Canonical multiplicative isomorphism `A ∗ B ≃* CoprodI (fun b : Bool ↦ cond b A B)` sending
`inl a` to `CoprodI.of (i := true) a` and `inr b` to `CoprodI.of (i := false) b`. -/
def equivCoprodIBool (A B : Type u) [Monoid A] [Monoid B] :
    A ∗ B ≃* CoprodI (fun b : Bool ↦ cond b A B) :=
  MonoidHom.toMulEquiv
    (lift
      (CoprodI.of (M := fun b : Bool ↦ cond b A B) (i := true))
      (CoprodI.of (M := fun b : Bool ↦ cond b A B) (i := false)))
    (CoprodI.lift (M := fun b : Bool ↦ cond b A B) fun b ↦ match b with
      | true => inl
      | false => inr)
    (by ext <;> rfl)
    (by ext b x; cases b <;> rfl)

/-- Underlying homomorphism characterization of `Monoid.Coprod.equivCoprodIBool`. -/
theorem equivCoprodIBool_def (A B : Type u) [Monoid A] [Monoid B] :
    (equivCoprodIBool A B).toMonoidHom =
      lift
        (CoprodI.of (M := fun b : Bool ↦ cond b A B) (i := true))
        (CoprodI.of (M := fun b : Bool ↦ cond b A B) (i := false)) :=
  rfl

/-- Evaluating `Monoid.Coprod.equivCoprodIBool A B` on `inl a` yields
`CoprodI.of (i := true) a`. -/
@[simp, grind =]
theorem equivCoprodIBool_inl {A B : Type u} [Monoid A] [Monoid B] (a : A) :
    equivCoprodIBool A B (inl a) = CoprodI.of (i := true) a :=
  rfl

/-- Evaluating `Monoid.Coprod.equivCoprodIBool A B` on `inr b` yields
`CoprodI.of (i := false) b`. -/
@[simp, grind =]
theorem equivCoprodIBool_inr {A B : Type u} [Monoid A] [Monoid B] (b : B) :
    equivCoprodIBool A B (inr b) = CoprodI.of (i := false) b :=
  rfl

/-- Evaluating `(Monoid.Coprod.equivCoprodIBool A B).symm` on `CoprodI.of (i := true) a` yields
`inl a`. -/
@[simp, grind =]
theorem equivCoprodIBool_symm_of_true {A B : Type u} [Monoid A] [Monoid B] (a : A) :
    (equivCoprodIBool A B).symm (CoprodI.of (i := true) a) = inl a :=
  rfl

/-- Evaluating `(Monoid.Coprod.equivCoprodIBool A B).symm` on `CoprodI.of (i := false) b` yields
`inr b`. -/
@[simp, grind =]
theorem equivCoprodIBool_symm_of_false {A B : Type u} [Monoid A] [Monoid B] (b : B) :
    (equivCoprodIBool A B).symm (CoprodI.of (i := false) b) = inr b :=
  rfl

end EquivCoprodIBool

section CartesianSubgroup

/-- The Cartesian subgroup of a binary free product `A ∗ B`, defined as the kernel of the
canonical projection `toProd : A ∗ B →* A × B`. -/
def cartesianSubgroup (A B : Type*) [Group A] [Group B] : Subgroup (A ∗ B) :=
  (toProd : A ∗ B →* A × B).ker

/-- Definitional characterization of `Monoid.Coprod.cartesianSubgroup`. -/
theorem cartesianSubgroup_def (A B : Type*) [Group A] [Group B] :
    cartesianSubgroup A B = (toProd : A ∗ B →* A × B).ker :=
  rfl

/-- An element `x : A ∗ B` lies in `cartesianSubgroup A B` if and only if `toProd x = 1`. -/
@[simp, grind =]
theorem mem_cartesianSubgroup_iff {A B : Type*} [Group A] [Group B] {x : A ∗ B} :
    x ∈ cartesianSubgroup A B ↔ toProd x = 1 :=
  Iff.rfl

/-- The Cartesian subgroup of `A ∗ B` is normal. -/
instance instNormalCartesianSubgroup (A B : Type*) [Group A] [Group B] :
    (cartesianSubgroup A B).Normal :=
  (toProd : A ∗ B →* A × B).normal_ker

private theorem toPi_equivCoprodIBool {A B : Type u} [Monoid A] [Monoid B] (x : A ∗ B) :
    CoprodI.toPi (fun b : Bool ↦ cond b A B) (equivCoprodIBool A B x) true = (toProd x).1 ∧
      CoprodI.toPi (fun b : Bool ↦ cond b A B) (equivCoprodIBool A B x) false = (toProd x).2 := by
  induction x using Coprod.induction_on with
  | inl a =>
    simp [CoprodI.toPi_of_apply_same, CoprodI.toPi_of_apply_of_ne]
  | inr b =>
    simp [CoprodI.toPi_of_apply_same, CoprodI.toPi_of_apply_of_ne]
  | mul x y ihx ihy =>
    simp only [map_mul, Pi.mul_apply, Prod.fst_mul, Prod.snd_mul, ihx, ihy, and_self]

/-- Pulling back `Monoid.CoprodI.cartesianSubgroup (fun b : Bool ↦ cond b A B)` along
`Monoid.Coprod.equivCoprodIBool A B` recovers `Monoid.Coprod.cartesianSubgroup A B`. -/
theorem comap_equivCoprodIBool_cartesianSubgroup (A B : Type u) [Group A] [Group B] :
    (CoprodI.cartesianSubgroup (fun b : Bool ↦ cond b A B)).comap
        (equivCoprodIBool A B).toMonoidHom =
      cartesianSubgroup A B := by
  ext x
  rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, CoprodI.mem_cartesianSubgroup_iff,
    mem_cartesianSubgroup_iff, funext_iff, Bool.forall_bool, Prod.ext_iff, Prod.fst_one,
    Prod.snd_one, Pi.one_apply, Pi.one_apply, (toPi_equivCoprodIBool x).1,
    (toPi_equivCoprodIBool x).2, and_comm]

/-- Canonical multiplicative isomorphism `((A ∗ B) ⧸ cartesianSubgroup A B) ≃* A × B`. -/
def quotientCartesianMulEquivProd (A B : Type*) [Group A] [Group B] :
    ((A ∗ B) ⧸ cartesianSubgroup A B) ≃* A × B :=
  QuotientGroup.quotientKerEquivOfRightInverse (toProd : A ∗ B →* A × B)
    (fun p ↦ inl p.1 * inr p.2)
    (fun p ↦ by simp)

/-- Underlying homomorphism characterization of `Monoid.Coprod.quotientCartesianMulEquivProd`. -/
theorem quotientCartesianMulEquivProd_def (A B : Type*) [Group A] [Group B] :
    (quotientCartesianMulEquivProd A B).toMonoidHom =
      QuotientGroup.lift (cartesianSubgroup A B) (toProd : A ∗ B →* A × B) fun _ h ↦ h :=
  rfl

/-- Evaluating `Monoid.Coprod.quotientCartesianMulEquivProd A B` on a coset
`QuotientGroup.mk x` gives `toProd x`. -/
@[simp, grind =]
theorem quotientCartesianMulEquivProd_mk {A B : Type*} [Group A] [Group B] (x : A ∗ B) :
    quotientCartesianMulEquivProd A B
        (QuotientGroup.mk (s := cartesianSubgroup A B) x) = toProd x :=
  rfl

/-- Evaluating `(Monoid.Coprod.quotientCartesianMulEquivProd A B).symm` on `p : A × B` gives
`QuotientGroup.mk (inl p.1 * inr p.2)`. -/
@[simp, grind =]
theorem quotientCartesianMulEquivProd_symm_apply {A B : Type*} [Group A] [Group B] (p : A × B) :
    (quotientCartesianMulEquivProd A B).symm p =
      QuotientGroup.mk (s := cartesianSubgroup A B) (inl p.1 * inr p.2) :=
  rfl

/-- Composing `Monoid.Coprod.quotientCartesianMulEquivProd A B` with the canonical quotient map
`QuotientGroup.mk'` recovers `toProd`. -/
theorem quotientCartesianMulEquivProd_comp_mk' (A B : Type*) [Group A] [Group B] :
    (quotientCartesianMulEquivProd A B).toMonoidHom.comp
        (QuotientGroup.mk' (cartesianSubgroup A B)) =
      (toProd : A ∗ B →* A × B) :=
  rfl

end CartesianSubgroup

section CommutatorClosure

private lemma conj_inl_mem_closure_commutators {A B : Type*} [Group A] [Group B] (a₀ : A)
    {k : A ∗ B}
    (hk : k ∈ Subgroup.closure
      {g : A ∗ B | ∃ (a : A) (b : B), g = ⁅(inl a : A ∗ B), (inr b : A ∗ B)⁆}) :
    inl a₀ * k * (inl a₀)⁻¹ ∈
      Subgroup.closure
        {g : A ∗ B | ∃ (a : A) (b : B), g = ⁅(inl a : A ∗ B), (inr b : A ∗ B)⁆} := by
  let K := Subgroup.closure
    {g : A ∗ B | ∃ (a : A) (b : B), g = ⁅(inl a : A ∗ B), (inr b : A ∗ B)⁆}
  change inl a₀ * k * (inl a₀)⁻¹ ∈ K
  induction hk using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨a, b, rfl⟩ := hx
    have hid : inl a₀ * ⁅(inl a : A ∗ B), (inr b : A ∗ B)⁆ * (inl a₀)⁻¹ =
        ⁅(inl (a₀ * a) : A ∗ B), (inr b : A ∗ B)⁆ *
          ⁅(inl a₀ : A ∗ B), (inr b : A ∗ B)⁆⁻¹ := by
      rw [map_mul, commutatorElement_mul_left_eq_conj_mul, mul_inv_cancel_right]
    rw [hid]
    exact K.mul_mem (Subgroup.subset_closure ⟨a₀ * a, b, rfl⟩)
      (K.inv_mem (Subgroup.subset_closure ⟨a₀, b, rfl⟩))
  | one =>
    simp
  | mul x y _ _ ihx ihy =>
    have hid : inl a₀ * (x * y) * (inl a₀)⁻¹ =
        (inl a₀ * x * (inl a₀)⁻¹) * (inl a₀ * y * (inl a₀)⁻¹) := by
      simp only [mul_assoc, inv_mul_cancel_left]
    rw [hid]
    exact K.mul_mem ihx ihy
  | inv x _ ihx =>
    have hid : inl a₀ * x⁻¹ * (inl a₀)⁻¹ = (inl a₀ * x * (inl a₀)⁻¹)⁻¹ := by
      simp only [mul_inv_rev, inv_inv, mul_assoc]
    rw [hid]
    exact K.inv_mem ihx

private lemma conj_inr_mem_closure_commutators {A B : Type*} [Group A] [Group B] (b₀ : B)
    {k : A ∗ B}
    (hk : k ∈ Subgroup.closure
      {g : A ∗ B | ∃ (a : A) (b : B), g = ⁅(inl a : A ∗ B), (inr b : A ∗ B)⁆}) :
    inr b₀ * k * (inr b₀)⁻¹ ∈
      Subgroup.closure
        {g : A ∗ B | ∃ (a : A) (b : B), g = ⁅(inl a : A ∗ B), (inr b : A ∗ B)⁆} := by
  let K := Subgroup.closure
    {g : A ∗ B | ∃ (a : A) (b : B), g = ⁅(inl a : A ∗ B), (inr b : A ∗ B)⁆}
  change inr b₀ * k * (inr b₀)⁻¹ ∈ K
  induction hk using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨a, b, rfl⟩ := hx
    have hid : inr b₀ * ⁅(inl a : A ∗ B), (inr b : A ∗ B)⁆ * (inr b₀)⁻¹ =
        ⁅(inl a : A ∗ B), (inr b₀ : A ∗ B)⁆⁻¹ *
          ⁅(inl a : A ∗ B), (inr (b₀ * b) : A ∗ B)⁆ := by
      rw [map_mul, commutatorElement_mul_right_eq_mul_conj]
      simp only [mul_assoc, inv_mul_cancel_left]
    rw [hid]
    exact K.mul_mem (K.inv_mem (Subgroup.subset_closure ⟨a, b₀, rfl⟩))
      (Subgroup.subset_closure ⟨a, b₀ * b, rfl⟩)
  | one =>
    simp
  | mul x y _ _ ihx ihy =>
    have hid : inr b₀ * (x * y) * (inr b₀)⁻¹ =
        (inr b₀ * x * (inr b₀)⁻¹) * (inr b₀ * y * (inr b₀)⁻¹) := by
      simp only [mul_assoc, inv_mul_cancel_left]
    rw [hid]
    exact K.mul_mem ihx ihy
  | inv x _ ihx =>
    have hid : inr b₀ * x⁻¹ * (inr b₀)⁻¹ = (inr b₀ * x * (inr b₀)⁻¹)⁻¹ := by
      simp only [mul_inv_rev, inv_inv, mul_assoc]
    rw [hid]
    exact K.inv_mem ihx

private lemma normal_closure_commutators (A B : Type*) [Group A] [Group B] :
    (Subgroup.closure
      {g : A ∗ B | ∃ (a : A) (b : B), g = ⁅(inl a : A ∗ B), (inr b : A ∗ B)⁆}).Normal := by
  refine ⟨fun k hk g ↦ ?_⟩
  induction g using Coprod.induction_on generalizing k with
  | inl a₀ => exact conj_inl_mem_closure_commutators a₀ hk
  | inr b₀ => exact conj_inr_mem_closure_commutators b₀ hk
  | mul x y ihx ihy =>
    have hid : x * y * k * (x * y)⁻¹ = x * (y * k * y⁻¹) * x⁻¹ := by
      simp only [mul_inv_rev, mul_assoc]
    rw [hid]
    exact ihx _ (ihy _ hk)

/-- Every mixed commutator `⁅inl a, inr b⁆` belongs to `Monoid.Coprod.cartesianSubgroup A B`. -/
theorem commutator_inl_inr_mem_cartesianSubgroup {A B : Type*} [Group A] [Group B]
    (a : A) (b : B) : ⁅(inl a : A ∗ B), (inr b : A ∗ B)⁆ ∈ cartesianSubgroup A B := by
  rw [mem_cartesianSubgroup_iff, map_commutatorElement]
  ext <;> simp [commutatorElement_def]

/-- The Cartesian subgroup `Monoid.Coprod.cartesianSubgroup A B` equals the subgroup generated by
all mixed commutators `⁅inl a, inr b⁆` with `a : A` and `b : B`. -/
theorem cartesianSubgroup_eq_closure_commutators (A B : Type*) [Group A] [Group B] :
    cartesianSubgroup A B =
      Subgroup.closure {g : A ∗ B | ∃ (a : A) (b : B), g = ⁅(inl a : A ∗ B), (inr b : A ∗ B)⁆} := by
  let K : Subgroup (A ∗ B) :=
    Subgroup.closure {g : A ∗ B | ∃ (a : A) (b : B), g = ⁅(inl a : A ∗ B), (inr b : A ∗ B)⁆}
  have hKnorm : K.Normal := normal_closure_commutators A B
  have hKle : K ≤ cartesianSubgroup A B := by
    rw [Subgroup.closure_le]
    rintro _ ⟨a, b, rfl⟩
    exact commutator_inl_inr_mem_cartesianSubgroup a b
  have hdecomp : ∀ x : A ∗ B, ∃ (a : A) (b : B) (c : A ∗ B), c ∈ K ∧ x = inl a * inr b * c := by
    intro x
    induction x using Coprod.induction_on' with
    | one =>
      exact ⟨1, 1, 1, K.one_mem, by simp⟩
    | inl_mul a₀ y ihy =>
      obtain ⟨a, b, c, hc, rfl⟩ := ihy
      exact ⟨a₀ * a, b, c, hc, by simp only [map_mul, mul_assoc]⟩
    | inr_mul b₀ y ihy =>
      obtain ⟨a, b, c, hc, rfl⟩ := ihy
      let comm : A ∗ B := ⁅(inl a⁻¹ : A ∗ B), inr b₀⁻¹⁆⁻¹
      have hcomm : comm ∈ K := K.inv_mem (Subgroup.subset_closure ⟨a⁻¹, b₀⁻¹, rfl⟩)
      let d : A ∗ B := inr b⁻¹ * comm * (inr b⁻¹)⁻¹
      have hd : d ∈ K := hKnorm.conj_mem comm hcomm (inr b⁻¹)
      refine ⟨a, b₀ * b, d * c, K.mul_mem hd hc, ?_⟩
      have hswap : inr b₀ * inl a = inl a * inr b₀ * comm := by
        simp only [comm, commutatorElement_def, map_inv, mul_inv_rev, inv_inv, mul_assoc,
          mul_inv_cancel_left]
      calc
        inr b₀ * (inl a * inr b * c)
            = (inr b₀ * inl a) * inr b * c := by simp only [mul_assoc]
        _ = (inl a * inr b₀ * comm) * inr b * c := by rw [hswap]
        _ = inl a * (inr b₀ * inr b) * (d * c) := by
          simp only [d, map_inv, inv_inv, mul_assoc, mul_inv_cancel_left]
        _ = inl a * inr (b₀ * b) * (d * c) := by rw [map_mul]
  refine le_antisymm ?_ hKle
  intro x hx
  obtain ⟨a, b, c, hcK, rfl⟩ := hdecomp x
  have hcCart : c ∈ cartesianSubgroup A B := hKle hcK
  rw [mem_cartesianSubgroup_iff] at hx hcCart
  have hprod : toProd (inl a * inr b * c) = (a, b) := by
    simp [map_mul, hcCart]
  rw [hx] at hprod
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hprod.symm
  simpa using hcK

/-- The Cartesian subgroup `Monoid.Coprod.cartesianSubgroup A B` equals the subgroup commutator
`⁅inl.range, inr.range⁆` of the two factor ranges in `A ∗ B`. -/
theorem cartesianSubgroup_eq_commutator_ranges (A B : Type*) [Group A] [Group B] :
    cartesianSubgroup A B = ⁅(inl : A →* A ∗ B).range, (inr : B →* A ∗ B).range⁆ := by
  rw [cartesianSubgroup_eq_closure_commutators, Subgroup.commutator_def]
  congr 1
  ext g
  simp [eq_comm]

/-- The Cartesian subgroup `cartesianSubgroup A B` is contained in the normal closure of the right
factor embedding `inr : B →* A ∗ B`. -/
theorem cartesianSubgroup_le_normalClosure_inr (A B : Type*) [Group A] [Group B] :
    cartesianSubgroup A B ≤ Subgroup.normalClosure (Set.range (inr : B →* A ∗ B)) := by
  rw [cartesianSubgroup_eq_closure_commutators, Subgroup.closure_le]
  rintro _ ⟨a, b, rfl⟩
  have hb : (inr b : A ∗ B) ∈ Subgroup.normalClosure (Set.range (inr : B →* A ∗ B)) :=
    Subgroup.subset_normalClosure ⟨b, rfl⟩
  rw [commutatorElement_def]
  exact Subgroup.mul_mem _ (Subgroup.normalClosure_normal.conj_mem _ hb (inl a))
    (Subgroup.inv_mem _ hb)

/-- The Cartesian subgroup `cartesianSubgroup A B` is contained in the normal closure of the left
factor embedding `inl : A →* A ∗ B`. -/
theorem cartesianSubgroup_le_normalClosure_inl (A B : Type*) [Group A] [Group B] :
    cartesianSubgroup A B ≤ Subgroup.normalClosure (Set.range (inl : A →* A ∗ B)) := by
  rw [cartesianSubgroup_eq_closure_commutators, Subgroup.closure_le]
  rintro _ ⟨a, b, rfl⟩
  have ha : (inl a : A ∗ B) ∈ Subgroup.normalClosure (Set.range (inl : A →* A ∗ B)) :=
    Subgroup.subset_normalClosure ⟨a, rfl⟩
  have hainv : (inl a : A ∗ B)⁻¹ ∈ Subgroup.normalClosure (Set.range (inl : A →* A ∗ B)) :=
    Subgroup.inv_mem _ ha
  rw [commutatorElement_def, mul_assoc, mul_assoc]
  exact Subgroup.mul_mem _ ha (Subgroup.normalClosure_normal.conj_mem _ hainv (inr b))

end CommutatorClosure

section NormalForm

/-- Every element `x : A ∗ B` admits a unique decomposition `x = inl a * inr b * c` with `a : A`,
`b : B`, and `c ∈ cartesianSubgroup A B`. -/
theorem existsUnique_inl_mul_inr_mul_cartesian {A B : Type*} [Group A] [Group B] (x : A ∗ B) :
    ∃! p : A × B × cartesianSubgroup A B, x = inl p.1 * inr p.2.1 * (p.2.2 : A ∗ B) := by
  have hc : (inl (fst x) * inr (snd x))⁻¹ * x ∈ cartesianSubgroup A B := by
    rw [mem_cartesianSubgroup_iff, map_mul, map_inv, map_mul, toProd_apply_inl, toProd_apply_inr]
    ext <;> simp
  refine ⟨(fst x, snd x, ⟨(inl (fst x) * inr (snd x))⁻¹ * x, hc⟩), ?_, ?_⟩
  · exact (mul_inv_cancel_left _ x).symm
  · rintro ⟨a, b, c⟩ hx
    dsimp only at hx
    have htoProd : toProd x = (a, b) := by
      have hc1 : toProd (c : A ∗ B) = 1 := mem_cartesianSubgroup_iff.mp c.property
      rw [hx, map_mul, map_mul, toProd_apply_inl, toProd_apply_inr, hc1, mul_one]
      ext <;> simp
    obtain ⟨rfl, rfl⟩ : fst x = a ∧ snd x = b := by
      rw [← fst_toProd x, ← snd_toProd x, htoProd]
      exact ⟨rfl, rfl⟩
    have hc_eq : (c : A ∗ B) = (inl (fst x) * inr (snd x))⁻¹ * x :=
      eq_inv_mul_of_mul_eq hx.symm
    ext
    · rfl
    · rfl
    · exact congrArg Subtype.val (Subtype.ext hc_eq)

end NormalForm

section Witnesses

universe v

/-- Any two nontrivial elements `a : A` and `b : B` have nontrivial commutator `⁅inl a, inr b⁆` in
the free product `A ∗ B`. -/
theorem commutator_inl_inr_ne_one {A : Type u} {B : Type v} [Group A] [Group B] {a : A} {b : B}
    (ha : a ≠ 1) (hb : b ≠ 1) : ⁅(inl a : A ∗ B), (inr b : A ∗ B)⁆ ≠ 1 := by
  let e : (A ∗ B) ≃* (ULift.{v, u} A ∗ ULift.{u, v} B) :=
    MulEquiv.coprodCongr MulEquiv.ulift.symm MulEquiv.ulift.symm
  let φ : (A ∗ B) ≃* CoprodI (fun t : Bool ↦ cond t (ULift.{v, u} A) (ULift.{u, v} B)) :=
    e.trans (equivCoprodIBool (ULift.{v, u} A) (ULift.{u, v} B))
  have ha' : (ULift.up a : ULift.{v, u} A) ≠ 1 := fun h ↦ ha (congrArg ULift.down h)
  have hb' : (ULift.up b : ULift.{u, v} B) ≠ 1 := fun h ↦ hb (congrArg ULift.down h)
  have hne : ⁅(CoprodI.of (i := true) (ULift.up a) :
        CoprodI (fun t : Bool ↦ cond t (ULift.{v, u} A) (ULift.{u, v} B))),
      CoprodI.of (i := false) (ULift.up b)⁆ ≠ 1 :=
    CoprodI.commutator_of_ne_one (by decide : true ≠ false) ha' hb'
  intro heq
  apply hne
  have hφ : φ ⁅(inl a : A ∗ B), (inr b : A ∗ B)⁆ =
      ⁅(CoprodI.of (i := true) (ULift.up a) :
          CoprodI (fun t : Bool ↦ cond t (ULift.{v, u} A) (ULift.{u, v} B))),
        CoprodI.of (i := false) (ULift.up b)⁆ := by
    simp only [φ, e, map_commutatorElement, MulEquiv.trans_apply, MulEquiv.coprodCongr_apply,
      Coprod.map_apply_inl, Coprod.map_apply_inr, equivCoprodIBool_inl, equivCoprodIBool_inr]
    rfl
  rw [← hφ, heq, map_one]

/-- When both factors `A` and `B` are nontrivial, the Cartesian subgroup `cartesianSubgroup A B` is
nontrivial. -/
instance instNontrivialCartesianSubgroup {A B : Type*} [Group A] [Group B]
    [Nontrivial A] [Nontrivial B] : Nontrivial (cartesianSubgroup A B) := by
  obtain ⟨a, ha⟩ := exists_ne (1 : A)
  obtain ⟨b, hb⟩ := exists_ne (1 : B)
  refine ⟨⟨⟨⁅inl a, inr b⁆, commutator_inl_inr_mem_cartesianSubgroup a b⟩, 1, ?_⟩⟩
  intro h
  exact commutator_inl_inr_ne_one ha hb (congrArg Subtype.val h)

/-- Concrete membership witness: the commutator `⁅inl (ofAdd 1), inr (ofAdd 1)⁆` lies in
`cartesianSubgroup (Multiplicative (ZMod 3)) (Multiplicative (ZMod 5))`. -/
theorem commutator_ofAdd_one_mem_cartesianSubgroup_zmod :
    ⁅(inl (Multiplicative.ofAdd (1 : ZMod 3)) :
        Multiplicative (ZMod 3) ∗ Multiplicative (ZMod 5)),
      (inr (Multiplicative.ofAdd (1 : ZMod 5)) :
        Multiplicative (ZMod 3) ∗ Multiplicative (ZMod 5))⁆ ∈
      cartesianSubgroup (Multiplicative (ZMod 3)) (Multiplicative (ZMod 5)) :=
  commutator_inl_inr_mem_cartesianSubgroup _ _

/-- Concrete nontriviality witness: `⁅inl (ofAdd 1), inr (ofAdd 1)⁆ ≠ 1` in
`Multiplicative (ZMod 3) ∗ Multiplicative (ZMod 5)`. -/
theorem commutator_ofAdd_one_ne_one_zmod :
    ⁅(inl (Multiplicative.ofAdd (1 : ZMod 3)) :
        Multiplicative (ZMod 3) ∗ Multiplicative (ZMod 5)),
      (inr (Multiplicative.ofAdd (1 : ZMod 5)) :
        Multiplicative (ZMod 3) ∗ Multiplicative (ZMod 5))⁆ ≠ 1 :=
  commutator_inl_inr_ne_one (by decide) (by decide)

end Witnesses

end Monoid.Coprod
