/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.Congruence.Basic
public import PaperLib.Algebra.Group.Pointwise.PowerMonoid.Automorphism

import PaperLib.Algebra.Group.Pointwise.PowerMonoid.Subgroup

/-!
# Idempotent Equalizing Principle, Singleton Rigidity, and $T$-Conjugacy Congruences

This module establishes the algebraic membership characterization for idempotents in
$\mathcal{P}_1(H)$, the equalizing principle for idempotents in submonoids of $\mathcal{P}(H)$,
the characterization of regular elements of $\mathcal{P}(H)$ as singletons when $H$ is a
cancellative commutative semigroup together with singleton automorphism rigidity, and the
$T$-conjugacy congruence on a commutative semigroup associated to a subsemigroup $T$, all
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PowerSemigroup.cancellativeSubsemigroup`, `AddPowerSemigroup.cancellativeSubsemigroup`: the
  subsemigroup of two-sided regular elements in a power semigroup.
- `Con.tConjugacy`, `AddCon.tConjugacy`: the $T$-conjugacy congruence on a commutative semigroup
  associated to a subsemigroup $T$.

## Main results

- `ReducedPowerMonoid.mem_iff_pair_mul_eq`, `ReducedPowerMonoid.mem_iff_mul_pair_eq`,
  `PowerSemigroup.eq_of_isIdempotentElem_of_mulAut_pair_eq` (and `@[to_additive]` counterparts):
  idempotent membership characterization and equalizing principle.
- `PowerSemigroup.isRightRegular_iff_exists_singleton`,
  `PowerSemigroup.isLeftRegular_iff_exists_singleton`,
  `PowerSemigroup.mem_cancellativeSubsemigroup_iff`,
  `PaperLib.PowerSemigroup.mem_cancellativeSubsemigroup_iff_exists_singleton`,
  `PaperLib.PowerSemigroup.coe_cancellativeSubsemigroup`,
  `PowerSemigroup.exists_mulEquiv_singleton_apply_eq` (and `@[to_additive]` counterparts):
  singleton characterization of regular elements and singleton automorphism rigidity.
- `Con.tConjugacy_def`, `Con.tConjugacy_apply`, `Con.tConjugacy_refl`,
  `Con.tConjugacy_mk_eq_iff`, `Con.tConjugacy_bot` (and `@[to_additive]` counterparts): unfolding,
  reflexivity, quotient characterization, and discrete-bottom specialization of $T$-conjugacy.

## References

- S. Tringali and K. Wen, *On the automorphisms of the power semigroups of a numerical
  semigroup*, Transactions of the London Mathematical Society **13** (2026), no. 1,
  Art. ID e70030, `doi:10.1112/tlm3.70030`.
- Y. Fan and S. Tringali, *Power monoids: A bridge between factorization theory and arithmetic
  combinatorics*, Journal of Algebra (2018), `doi:10.1016/j.jalgebra.2018.07.010`.
- A. A. Antoniou and S. Tringali, *On the arithmetic of power monoids and sumsets in cyclic
  groups*, Pacific Journal of Mathematics (2021), `doi:10.2140/pjm.2021.312.279`.

## Tags

power semigroup, reduced power monoid, singleton rigidity, T-conjugacy congruence
-/

public section

section IdempotentEqualizingPrinciple

open scoped Pointwise

namespace ReducedPowerMonoid

/-- In a monoid $H$, an element $y \in H$ belongs to an idempotent $E \in \mathcal{P}_1(H)$ if and
only if $\{1, y\} \cdot E = E$. -/
@[to_additive
/-- In an additive monoid $H$, an element $y \in H$ belongs to an additively idempotent element
$E \in \mathcal{P}_0(H)$ if and only if $\{0, y\} + E = E$. -/]
theorem mem_iff_pair_mul_eq {H : Type*} [Monoid H] {E : ReducedPowerMonoid H}
    (hE : IsIdempotentElem E) (y : H) :
    y ∈ E ↔ pair y * E = E := by
  obtain ⟨S, rfl⟩ := isIdempotentElem_iff_exists_submonoid.mp hE
  refine ⟨fun hy ↦ le_antisymm ?_ (right_subset_mul (pair y) (ofSubmonoid S)), fun h ↦ ?_⟩
  · rintro z ⟨a, ha, s, hs, rfl⟩
    rcases mem_pair_iff.mp ha with rfl | rfl
    · simp only [one_mul]; exact hs
    · exact S.mul_mem hy hs
  · have hy_mem : y ∈ pair y * ofSubmonoid S :=
      mem_mul.mpr ⟨y, mem_pair_iff.mpr (Or.inr rfl), 1, (ofSubmonoid S).one_mem, mul_one y⟩
    rwa [h] at hy_mem

/-- In a monoid $H$, an element $y \in H$ belongs to an idempotent $E \in \mathcal{P}_1(H)$ if and
only if $E \cdot \{1, y\} = E$. -/
@[to_additive
/-- In an additive monoid $H$, an element $y \in H$ belongs to an additively idempotent element
$E \in \mathcal{P}_0(H)$ if and only if $E + \{0, y\} = E$. -/]
theorem mem_iff_mul_pair_eq {H : Type*} [Monoid H] {E : ReducedPowerMonoid H}
    (hE : IsIdempotentElem E) (y : H) :
    y ∈ E ↔ E * pair y = E := by
  obtain ⟨S, rfl⟩ := isIdempotentElem_iff_exists_submonoid.mp hE
  refine ⟨fun hy ↦ le_antisymm ?_ (left_subset_mul (ofSubmonoid S) (pair y)), fun h ↦ ?_⟩
  · rintro z ⟨s, hs, a, ha, rfl⟩
    rcases mem_pair_iff.mp ha with rfl | rfl
    · simp only [mul_one]; exact hs
    · exact S.mul_mem hs hy
  · have hy_mem : y ∈ ofSubmonoid S * pair y :=
      mem_mul.mpr ⟨1, (ofSubmonoid S).one_mem, y, mem_pair_iff.mpr (Or.inr rfl), one_mul y⟩
    rwa [h] at hy_mem

end ReducedPowerMonoid

namespace PowerSemigroup

/-- Equalizing principle for idempotents in submonoids of $\mathcal{P}(H)$: if
$\mathcal{D} \le \mathcal{P}(H)$ contains $\{1, x\}$ for all $x \in H$ and $1 \in E$ for every
idempotent $E \in \mathcal{D}$, then any automorphism of $\mathcal{D}$ fixing every $\{1, x\}$
fixes every idempotent $E \in \mathcal{D}$. -/
@[to_additive
/-- Equalizing principle for additively idempotent elements in additive submonoids of
$\mathcal{P}(H)$: if $\mathcal{D} \le \mathcal{P}(H)$ contains $\{0, x\}$ for all $x \in H$ and
$0 \in E$ for every additively idempotent $E \in \mathcal{D}$, then any additive automorphism of
$\mathcal{D}$ fixing every $\{0, x\}$ fixes every additively idempotent $E \in \mathcal{D}$. -/]
theorem eq_of_isIdempotentElem_of_mulAut_pair_eq {H : Type*} [Monoid H]
    (𝒟 : Submonoid (PowerSemigroup H))
    (hpair : ∀ x : H, (⟨{1, x}, Set.insert_nonempty 1 {x}⟩ : PowerSemigroup H) ∈ 𝒟)
    (hone : ∀ E : 𝒟, IsIdempotentElem E → (1 : H) ∈ (E.val : Set H))
    (f : MulAut 𝒟)
    (hf : ∀ x : H,
      f ⟨⟨{1, x}, Set.insert_nonempty 1 {x}⟩, hpair x⟩ =
        ⟨⟨{1, x}, Set.insert_nonempty 1 {x}⟩, hpair x⟩)
    {E : 𝒟} (hE : IsIdempotentElem E) :
    f E = E := by
  have hfE : IsIdempotentElem (f E) := hE.map f
  let E₁ : ReducedPowerMonoid H := ⟨(E.val : Set H), hone E hE⟩
  let fE₁ : ReducedPowerMonoid H := ⟨((f E).val : Set H), hone (f E) hfE⟩
  have hE₁ : IsIdempotentElem E₁ :=
    SetLike.coe_injective (congrArg (fun X : 𝒟 ↦ (X.val : Set H)) hE)
  have hfE₁ : IsIdempotentElem fE₁ :=
    SetLike.coe_injective (congrArg (fun X : 𝒟 ↦ (X.val : Set H)) hfE)
  apply Subtype.ext; ext y
  let Py : 𝒟 := ⟨⟨{1, y}, Set.insert_nonempty 1 {y}⟩, hpair y⟩
  have hpair_eq (A : 𝒟) (A₁ : ReducedPowerMonoid H) (hA : (A₁ : Set H) = (A.val : Set H)) :
      Py * A = A ↔ ReducedPowerMonoid.pair y * A₁ = A₁ := by
    constructor
    · intro h
      apply SetLike.coe_injective
      change {1, y} * (A₁ : Set H) = (A₁ : Set H)
      rw [hA]
      exact congrArg (fun X : 𝒟 ↦ (X.val : Set H)) h
    · intro h
      apply Subtype.ext; apply SetLike.coe_injective
      change {1, y} * (A.val : Set H) = (A.val : Set H)
      rw [← hA]
      exact congrArg (SetLike.coe : ReducedPowerMonoid H → Set H) h
  calc
    y ∈ (f E).val ↔ ReducedPowerMonoid.pair y * fE₁ = fE₁ :=
      ReducedPowerMonoid.mem_iff_pair_mul_eq hfE₁ y
    _ ↔ Py * f E = f E := (hpair_eq (f E) fE₁ rfl).symm
    _ ↔ f (Py * E) = f E := by rw [map_mul, hf y]
    _ ↔ Py * E = E := f.injective.eq_iff
    _ ↔ ReducedPowerMonoid.pair y * E₁ = E₁ := hpair_eq E E₁ rfl
    _ ↔ y ∈ E.val := (ReducedPowerMonoid.mem_iff_pair_mul_eq hE₁ y).symm

end PowerSemigroup

end IdempotentEqualizingPrinciple

section CancellativeSingletonRigidity

open scoped Pointwise

namespace PowerSemigroup

@[to_additive]
private lemma isRightRegular_singleton {H : Type*} [CommSemigroup H] [IsCancelMul H] (a : H) :
    IsRightRegular (singleton a) := by
  intro U V hUV
  dsimp only at hUV
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨v, hv, w, hw, hvw⟩ := mem_mul.mp
      (hUV ▸ mem_mul.mpr ⟨x, hx, a, mem_singleton_iff.mpr rfl, rfl⟩)
    rw [mem_singleton_iff] at hw; subst hw; rwa [mul_right_cancel hvw] at hv
  · obtain ⟨u, hu, w, hw, huw⟩ := mem_mul.mp
      (hUV.symm ▸ mem_mul.mpr ⟨x, hx, a, mem_singleton_iff.mpr rfl, rfl⟩)
    rw [mem_singleton_iff] at hw; subst hw; rwa [mul_right_cancel huw] at hu

/-- In a cancellative commutative semigroup $H$, an element $X \in \mathcal{P}(H)$ is
right-regular if and only if $X = \{a\}$ is a singleton. -/
@[to_additive
/-- In a cancellative commutative additive semigroup $H$, an element $X \in \mathcal{P}(H)$ is
add-right-regular if and only if $X = \{a\}$ is a singleton. -/]
theorem isRightRegular_iff_exists_singleton {H : Type*} [CommSemigroup H] [IsCancelMul H]
    (X : PowerSemigroup H) :
    IsRightRegular X ↔ ∃ a : H, X = singleton a := by
  refine ⟨fun hX ↦ ?_, by rintro ⟨a, rfl⟩; exact isRightRegular_singleton a⟩
  by_contra! hnot
  obtain ⟨a, haX⟩ := X.coe_nonempty
  have hex_b : ∃ b ∈ X, b ≠ a := by
    by_contra! hall
    exact hnot a (ext fun x ↦
      ⟨fun hx ↦ mem_singleton_iff.mpr (hall x hx), fun hx ↦ mem_singleton_iff.mp hx ▸ haX⟩)
  obtain ⟨b, hbX, hba⟩ := hex_b
  let U : PowerSemigroup H := ⟨(((X : Set H) \ {b}) * ({a} : Set H)) ∪ {b * b},
    ⟨b * b, Or.inr (Set.mem_singleton _)⟩⟩
  let V : PowerSemigroup H := ⟨(U : Set H) ∪ {a * b},
    ⟨b * b, Or.inl (Or.inr (Set.mem_singleton _))⟩⟩
  have hUX_VX : U * X = V * X := by
    apply le_antisymm
      (SetLike.coe_subset_coe.mp (Set.mul_subset_mul Set.subset_union_left (Set.Subset.refl _)))
    rintro z ⟨v, hv, x, hxX, rfl⟩
    dsimp only
    rcases hv with hvU | hvab
    · exact mem_mul.mpr ⟨v, hvU, x, hxX, rfl⟩
    · rw [Set.mem_singleton_iff] at hvab; subst hvab
      rcases eq_or_ne x b with rfl | hxb
      · have heq : (a * x) * x = (x * x) * a := by ac_rfl
        rw [heq]; exact mem_mul.mpr ⟨x * x, Or.inr (Set.mem_singleton _), a, haX, rfl⟩
      · have hxa : x * a ∈ U :=
          Or.inl ⟨x, ⟨hxX, Set.mem_singleton_iff.not.mpr hxb⟩, a, Set.mem_singleton a, rfl⟩
        have heq : (a * b) * x = (x * a) * b := by ac_rfl
        rw [heq]; exact mem_mul.mpr ⟨x * a, hxa, b, hbX, rfl⟩
  have hab_mem : a * b ∈ U := by rw [hX hUX_VX]; exact Or.inr (Set.mem_singleton _)
  rcases hab_mem with ⟨x, hx, y, hy, hxy⟩ | hab_bb
  · rw [Set.mem_singleton_iff] at hy
    rw [hy] at hxy
    exact hx.2 (Set.mem_singleton_iff.mpr (mul_right_cancel (hxy.trans (mul_comm a b))))
  · rw [Set.mem_singleton_iff] at hab_bb
    exact hba (mul_right_cancel hab_bb).symm

/-- In a cancellative commutative semigroup $H$, an element $X \in \mathcal{P}(H)$ is
left-regular if and only if $X = \{a\}$ is a singleton. -/
@[to_additive
/-- In a cancellative commutative additive semigroup $H$, an element $X \in \mathcal{P}(H)$ is
add-left-regular if and only if $X = \{a\}$ is a singleton. -/]
theorem isLeftRegular_iff_exists_singleton {H : Type*} [CommSemigroup H] [IsCancelMul H]
    (X : PowerSemigroup H) :
    IsLeftRegular X ↔ ∃ a : H, X = singleton a :=
  (Commute.isRightRegular_iff (fun _ ↦ mul_comm _ _)).symm.trans
    (isRightRegular_iff_exists_singleton X)

/-- The subsemigroup of two-sided cancellative (left- and right-regular) elements in
`PowerSemigroup H`. -/
@[expose, to_additive
/-- The additive subsemigroup of two-sided cancellative (add-left- and add-right-regular) elements
in `AddPowerSemigroup H`. -/]
def cancellativeSubsemigroup (H : Type*) [Semigroup H] : Subsemigroup (PowerSemigroup H) where
  carrier := {X : PowerSemigroup H | IsLeftRegular X ∧ IsRightRegular X}
  mul_mem' hX hY := ⟨hX.1.mul hY.1, hX.2.mul hY.2⟩

/-- Membership in `PowerSemigroup.cancellativeSubsemigroup H`. -/
@[to_additive (attr := simp, grind =)
/-- Membership in `AddPowerSemigroup.cancellativeSubsemigroup H`. -/]
lemma mem_cancellativeSubsemigroup_iff {H : Type*} [Semigroup H] {X : PowerSemigroup H} :
    X ∈ cancellativeSubsemigroup H ↔ IsLeftRegular X ∧ IsRightRegular X := Iff.rfl

end PowerSemigroup

section
open PowerSemigroup

namespace PaperLib.PowerSemigroup

/-- In a cancellative commutative semigroup $H$, an element of `PowerSemigroup H` lies in
`PowerSemigroup.cancellativeSubsemigroup H` if and only if it is a singleton. -/
@[to_additive PaperLib.AddPowerSemigroup.mem_cancellativeSubsemigroup_iff_exists_singleton
/-- In a cancellative commutative additive semigroup $H$, an element of `AddPowerSemigroup H` lies
in `AddPowerSemigroup.cancellativeSubsemigroup H` if and only if it is a singleton. -/]
theorem mem_cancellativeSubsemigroup_iff_exists_singleton {H : Type*} [CommSemigroup H]
    [IsCancelMul H] {X : PowerSemigroup H} :
    X ∈ cancellativeSubsemigroup H ↔ ∃ a : H, X = singleton a := by
  rw [mem_cancellativeSubsemigroup_iff, isLeftRegular_iff_exists_singleton,
    isRightRegular_iff_exists_singleton, and_self]

/-- In a cancellative commutative semigroup $H$, the underlying set of
`PowerSemigroup.cancellativeSubsemigroup H` is the set of singletons `{ {a} | a ∈ H }`. -/
@[to_additive PaperLib.AddPowerSemigroup.coe_cancellativeSubsemigroup
/-- In a cancellative commutative additive semigroup $H$, the underlying set of
`AddPowerSemigroup.cancellativeSubsemigroup H` is the set of singletons
`{ {a} | a ∈ H }`. -/]
theorem coe_cancellativeSubsemigroup (H : Type*) [CommSemigroup H] [IsCancelMul H] :
    (cancellativeSubsemigroup H : Set (PowerSemigroup H)) = Set.range singleton := by
  ext X
  simp only [SetLike.mem_coe, mem_cancellativeSubsemigroup_iff_exists_singleton, Set.mem_range]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩, fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩⟩

end PaperLib.PowerSemigroup

end

namespace PowerSemigroup

@[to_additive]
private lemma isRightRegular_map_equiv_iff {M N : Type*} [Mul M] [Mul N] (f : M ≃* N) (X : M) :
    IsRightRegular (f X) ↔ IsRightRegular X := by
  refine ⟨fun hf U V hUV ↦ f.injective (hf ?_), fun hX U V hUV ↦ ?_⟩
  · dsimp only [IsRightRegular] at hUV
    dsimp only
    rw [← map_mul, ← map_mul, hUV]
  · dsimp only at hUV
    exact f.symm.injective (hX (f.injective (by
      simpa only [map_mul, MulEquiv.apply_symm_apply] using hUV)))

/-- Every multiplicative isomorphism $f : \mathcal{P}(H) \simeq^* \mathcal{P}(K)$ between large
power semigroups of cancellative commutative semigroups restricts on singletons to a
multiplicative isomorphism $g : H \simeq^* K$ satisfying $f(\{x\}) = \{g(x)\}$. -/
@[to_additive
/-- Every additive isomorphism $f : \mathcal{P}(H) \simeq^+ \mathcal{P}(K)$ between large additive
power semigroups of cancellative commutative additive semigroups restricts on singletons to an
additive isomorphism $g : H \simeq^+ K$ satisfying $f(\{x\}) = \{g(x)\}$. -/]
theorem exists_mulEquiv_singleton_apply_eq {H K : Type*} [CommSemigroup H] [IsCancelMul H]
    [CommSemigroup K] [IsCancelMul K] (f : PowerSemigroup H ≃* PowerSemigroup K) :
    ∃ g : H ≃* K, ∀ x : H, f (singleton x) = singleton (g x) := by
  classical
  have hfwd (x : H) : ∃ y : K, f (singleton x) = singleton y :=
    (isRightRegular_iff_exists_singleton _).mp
      ((isRightRegular_map_equiv_iff f _).mpr
        ((isRightRegular_iff_exists_singleton _).mpr ⟨x, rfl⟩))
  have hbwd (y : K) : ∃ x : H, f.symm (singleton y) = singleton x :=
    (isRightRegular_iff_exists_singleton _).mp
      ((isRightRegular_map_equiv_iff f.symm _).mpr
        ((isRightRegular_iff_exists_singleton _).mpr ⟨y, rfl⟩))
  let toFun : H → K := fun x ↦ Classical.choose (hfwd x)
  let invFun : K → H := fun y ↦ Classical.choose (hbwd y)
  have hto (x : H) : f (singleton x) = singleton (toFun x) := Classical.choose_spec (hfwd x)
  have hinv (y : K) : f.symm (singleton y) = singleton (invFun y) := Classical.choose_spec (hbwd y)
  refine ⟨{
    toFun := toFun
    invFun := invFun
    left_inv := fun x ↦ singleton_inj.mp (by rw [← hinv, ← hto, MulEquiv.symm_apply_apply])
    right_inv := fun y ↦ singleton_inj.mp (by rw [← hto, ← hinv, MulEquiv.apply_symm_apply])
    map_mul' := fun x₁ x₂ ↦ singleton_inj.mp (by
      rw [← singleton_mul_singleton, ← hto, ← hto, ← hto, ← map_mul, singleton_mul_singleton]) },
    hto⟩

end PowerSemigroup

end CancellativeSingletonRigidity

section TConjugacyCongruence

namespace Con

/-- The $T$-conjugacy congruence on a commutative semigroup $Q$ associated to a subsemigroup
$T \le Q$, relating $a, b \in Q$ when $a = b$ or $a \cdot x = b \cdot y$ for some $x, y \in T$. -/
@[expose, to_additive
/-- The $T$-conjugacy additive congruence on a commutative additive semigroup $Q$ associated to an
additive subsemigroup $T \le Q$, relating $a, b \in Q$ when $a = b$ or $a + x = b + y$ for some
$x, y \in T$. -/]
def tConjugacy {Q : Type*} [CommSemigroup Q] (T : Subsemigroup Q) : Con Q where
  r a b := a = b ∨ ∃ x ∈ T, ∃ y ∈ T, a * x = b * y
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := fun h ↦ by
        rcases h with rfl | ⟨x, hx, y, hy, hxy⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨y, hy, x, hx, hxy.symm⟩
      trans := fun hab hbc ↦ by
        rcases hab with rfl | ⟨x₁, hx₁, y₁, hy₁, h₁⟩
        · exact hbc
        · rcases hbc with rfl | ⟨x₂, hx₂, y₂, hy₂, h₂⟩
          · exact Or.inr ⟨x₁, hx₁, y₁, hy₁, h₁⟩
          · refine Or.inr ⟨x₁ * x₂, T.mul_mem hx₁ hx₂, y₁ * y₂, T.mul_mem hy₁ hy₂, ?_⟩
            calc
              _ * (x₁ * x₂) = (_ * x₁) * x₂ := (mul_assoc _ _ _).symm
              _ = (_ * y₁) * x₂ := by rw [h₁]
              _ = (_ * x₂) * y₁ := mul_right_comm _ _ _
              _ = (_ * y₂) * y₁ := by rw [h₂]
              _ = _ * (y₁ * y₂) := by rw [mul_assoc, mul_comm y₂ y₁] }
  mul' := by
    rintro a₁ a₂ b₁ b₂ (rfl | ⟨x₁, hx₁, y₁, hy₁, h₁⟩) (rfl | ⟨x₂, hx₂, y₂, hy₂, h₂⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨x₂, hx₂, y₂, hy₂, by rw [mul_assoc, h₂, ← mul_assoc]⟩
    · exact Or.inr ⟨x₁, hx₁, y₁, hy₁, by
        calc
          (a₁ * b₁) * x₁ = (a₁ * x₁) * b₁ := mul_right_comm a₁ b₁ x₁
          _ = (a₂ * y₁) * b₁ := by rw [h₁]
          _ = (a₂ * b₁) * y₁ := mul_right_comm a₂ y₁ b₁⟩
    · exact Or.inr ⟨x₁ * x₂, T.mul_mem hx₁ hx₂, y₁ * y₂, T.mul_mem hy₁ hy₂, by
        calc
          (a₁ * b₁) * (x₁ * x₂) = (a₁ * x₁) * (b₁ * x₂) := mul_mul_mul_comm a₁ b₁ x₁ x₂
          _ = (a₂ * y₁) * (b₂ * y₂) := by rw [h₁, h₂]
          _ = (a₂ * b₂) * (y₁ * y₂) := (mul_mul_mul_comm a₂ b₂ y₁ y₂).symm⟩

/-- Definitional unfolding of `Con.tConjugacy`. -/
@[to_additive /-- Definitional unfolding of `AddCon.tConjugacy`. -/]
lemma tConjugacy_def {Q : Type*} [CommSemigroup Q] (T : Subsemigroup Q) (a b : Q) :
    tConjugacy T a b ↔ a = b ∨ ∃ x ∈ T, ∃ y ∈ T, a * x = b * y := Iff.rfl

/-- Evaluation of `Con.tConjugacy`. -/
@[to_additive (attr := simp) /-- Evaluation of `AddCon.tConjugacy`. -/]
lemma tConjugacy_apply {Q : Type*} [CommSemigroup Q] (T : Subsemigroup Q) (a b : Q) :
    tConjugacy T a b ↔ a = b ∨ ∃ x ∈ T, ∃ y ∈ T, a * x = b * y := Iff.rfl

/-- Reflexivity of `Con.tConjugacy`. -/
@[to_additive /-- Reflexivity of `AddCon.tConjugacy`. -/]
lemma tConjugacy_refl {Q : Type*} [CommSemigroup Q] (T : Subsemigroup Q) (a : Q) :
    tConjugacy T a a := Or.inl rfl

/-- Equality in the quotient by `Con.tConjugacy T`. -/
@[to_additive /-- Equality in the quotient by `AddCon.tConjugacy T`. -/]
lemma tConjugacy_mk_eq_iff {Q : Type*} [CommSemigroup Q] (T : Subsemigroup Q) (a b : Q) :
    (a : (tConjugacy T).Quotient) = (b : (tConjugacy T).Quotient) ↔
      a = b ∨ ∃ x ∈ T, ∃ y ∈ T, a * x = b * y :=
  (Con.eq (tConjugacy T)).trans (tConjugacy_apply T a b)

/-- For the empty subsemigroup $\bot$, `Con.tConjugacy ⊥` is the discrete congruence $\bot$. -/
@[to_additive (attr := simp)
/-- For the empty additive subsemigroup $\bot$, `AddCon.tConjugacy ⊥` is the discrete additive
congruence $\bot$. -/]
lemma tConjugacy_bot {Q : Type*} [CommSemigroup Q] :
    tConjugacy (⊥ : Subsemigroup Q) = ⊥ := by
  ext a b
  refine ⟨fun h ↦ ?_, Or.inl⟩
  rcases h with rfl | ⟨_, hx, _⟩
  · rfl
  · exact False.elim hx

end Con

end TConjugacyCongruence

section BenchmarkWitnesses

open scoped Pointwise

namespace AddPowerSemigroup

/-- Benchmark witness on $\mathbb{Z}$: the singleton $\{1\} \in \mathcal{P}(\mathbb{Z})$ is
add-right-regular. -/
theorem isAddRightRegular_singleton_int : IsAddRightRegular (singleton (1 : ℤ)) :=
  (isAddRightRegular_iff_exists_singleton _).mpr ⟨1, rfl⟩

/-- Benchmark sharpness witness on $\mathbb{Z}$: the two-element set
$\{0, 1\} \in \mathcal{P}(\mathbb{Z})$ is not add-right-regular. -/
theorem not_isAddRightRegular_pair_int :
    ¬ IsAddRightRegular (R := AddPowerSemigroup ℤ) ⟨{0, 1}, Set.insert_nonempty 0 {1}⟩ := by
  intro hreg
  obtain ⟨a, ha⟩ := (isAddRightRegular_iff_exists_singleton _).mp hreg
  have h0 : (0 : ℤ) ∈ (singleton a : AddPowerSemigroup ℤ) := ha ▸ Set.mem_insert 0 {1}
  have h1 : (1 : ℤ) ∈ (singleton a : AddPowerSemigroup ℤ) :=
    ha ▸ Set.mem_insert_of_mem 0 (Set.mem_singleton 1)
  rw [mem_singleton_iff] at h0 h1
  omega

end AddPowerSemigroup

namespace AddCon

/-- Benchmark positive witness on $\mathbb{N}$: with $T = \langle 2 \rangle \le (\mathbb{N}, +)$,
$1$ and $3$ are $T$-conjugate since $1 + 4 = 3 + 2$. -/
theorem tConjugacy_closure_two_nat_one_three :
    tConjugacy (AddSubsemigroup.closure {(2 : ℕ)}) 1 3 := by
  refine Or.inr ⟨4, ?_, 2, AddSubsemigroup.subset_closure (Set.mem_singleton 2), rfl⟩
  have h2 : (2 : ℕ) ∈ AddSubsemigroup.closure {(2 : ℕ)} :=
    AddSubsemigroup.subset_closure (Set.mem_singleton 2)
  exact (AddSubsemigroup.closure {(2 : ℕ)}).add_mem h2 h2

/-- Benchmark negative witness on $\mathbb{N}$: with $T = \langle 2 \rangle \le (\mathbb{N}, +)$,
$1$ and $2$ are not $T$-conjugate because $T \subseteq 2\mathbb{N}$ preserves parity. -/
theorem not_tConjugacy_closure_two_nat_one_two :
    ¬ tConjugacy (AddSubsemigroup.closure {(2 : ℕ)}) 1 2 := by
  rw [tConjugacy_apply]
  rintro (h12 | ⟨x, hx, y, hy, hxy⟩)
  · omega
  · have heven : ∀ z ∈ AddSubsemigroup.closure {(2 : ℕ)}, Even z := by
      intro z hz
      induction hz using AddSubsemigroup.closure_induction with
      | mem u hu => rw [Set.mem_singleton_iff] at hu; subst hu; exact ⟨1, rfl⟩
      | add u v _ _ ihu ihv => exact ihu.add ihv
    obtain ⟨kx, rfl⟩ := heven x hx
    obtain ⟨ky, rfl⟩ := heven y hy
    omega

end AddCon

end BenchmarkWitnesses
