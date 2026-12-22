/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Hyperstructure.Basic
public import Mathlib.Basic.SetLike.Basic

/-!
# Weak Associativity, Vougiouklis $H_v$-Groups, and Subhypergroups

Building on the set-valued hyperoperations, liftings, and Marty hypergroups in
`PaperLib.Algebra.Hyperstructure.Defs` and the morphism and transport infrastructure in
`PaperLib.Algebra.Hyperstructure.Basic`, this module develops Vougiouklis's weak associativity
and $H_v$-groups together with unpointed hypergroupoid morphisms, bijection transport, and the
canonical theory of subhypergroups ($H_v$-subgroups) and restricted hyperoperations. All results
are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Weak associativity, raw $H_v$-group predicates, and restricted hyperoperations (`Hyperop`)**:
   `Hyperop.IsWeakAssoc`, `Hyperop.IsHvGroup`, `Hyperop.IsSubhypergroup`, and `Hyperop.restrictHop`,
   together with implications from associativity and Marty hypergroups, closure, setwise
   idempotence, good-homomorphism direct-image preservation, universal reproductivity, and inherited
   $H_v$-group structure on restricted subtypes.
2. **Additive $H_v$-groups (`AddHvGroup`) and separation**: the `AddHvGroup` typeclass, setwise
   universe absorption (`AddHvGroup.haddSet_univ_right`, `AddHvGroup.haddSet_univ_left`), the
   automatic instance `AddMartyHypergroup.instAddHvGroup`, and the strict commutative two-element
   witness `exists_addHvGroup_not_assoc` separating $H_v$-groups from associative Marty hypergroups.
3. **Unpointed hypergroupoid morphisms and bijection transport**: `AddHypergroupoidHom`,
   `AddHypergroupoidEquiv`, and pushforward instances `Equiv.addMartyHypergroup`,
   `Equiv.addHvGroup`, and `Equiv.addHypergroupoidEquiv` along arbitrary bijections `H ≃ H'`.
4. **Subhypergroups and $H_v$-subgroups (`IsAddSubhypergroup`, `AddHvSubgroup`)**: the raw
   predicate `IsAddSubhypergroup`, the `SetLike` bundled structure `AddHvSubgroup` with
   restricted hyperaddition `AddHvSubgroup.instHyperAdd` via `Hyperop.restrictHop`, structure
   inheritance (`AddHvSubgroup.instAddHvGroup`, `AddHvSubgroup.instAddMartyHypergroup`), the
   improper top subhypergroup `AddHvSubgroup.instTop`, and equivalence transport
   `AddHypergroupoidEquiv.mapHvSubgroup`.

## Main definitions
- `Hyperop.IsWeakAssoc`, `Hyperop.IsHvGroup`, `Hyperop.IsSubhypergroup`, `Hyperop.restrictHop`:
  raw predicates for weak associativity, Vougiouklis $H_v$-groups, subhypergroups, and subtype
  restriction of binary hyperoperations.
- `AddHvGroup`: additive Vougiouklis $H_v$-group typeclass.
- `AddHypergroupoidHom`, `AddHypergroupoidEquiv`, `Equiv.addMartyHypergroup`,
  `Equiv.addHvGroup`, `Equiv.addHypergroupoidEquiv`: unpointed good morphisms, isomorphisms, and
  bijection transport.
- `IsAddSubhypergroup`, `AddHvSubgroup`, `AddHypergroupoidEquiv.mapHvSubgroup`: unbundled and
  bundled additive subhypergroups ($H_v$-subgroups) and isomorphism transport.

## Main results
- `Hyperop.IsTotal.isWeakAssoc_of_isAssoc`, `Hyperop.IsMartyHypergroup.isHvGroup`,
  `AddMartyHypergroup.instAddHvGroup`, `exists_addHvGroup_not_assoc`: inclusion of Marty
  hypergroups into $H_v$-groups and strict non-associative witness on `Bool`.
- `Hyperop.IsSubhypergroup.hop_subset`, `Hyperop.IsSubhypergroup.hopSet_self`,
  `Hyperop.IsSubhypergroup.hopSet_subset`, `Hyperop.IsSubhypergroup.image_of_isGoodHom`,
  `Hyperop.IsSubhypergroup.isHvGroup_restrict`: closure, idempotence, good-homomorphism image
  preservation, and restricted $H_v$-group inheritance for subhypergroups.
- `AddHvSubgroup.instAddHvGroup`, `AddHvSubgroup.instAddMartyHypergroup`,
  `AddHypergroupoidEquiv.isAddSubhypergroup_image_iff`: inherited hypergroup structures and
  equivalence transport on bundled subhypergroups.

## References
- Thomas Vougiouklis, *$H_v$-groups defined on the same set*, Discrete Mathematics 155 (1996),
  no. 1–3, 259–265, doi:10.1016/0012-365x(94)00390-5.
- Piergiulio Corsini and Violeta Leoreanu, *Applications of Hyperstructure Theory*, Advances in
  Mathematics, vol. 5, Springer, 2003, doi:10.1007/978-1-4757-3714-1.
- Bijan Davvaz, *Polygroup Theory and Related Systems*, World Scientific, 2012,
  doi:10.1142/8593.
* Bijan Davvaz, Akbar Dehghan-Nezhad, *Chemical Examples in Hypergroups*, arXiv:1008.2438 (2010)
  (source licensed under CC BY 3.0).
## Tags
hyperstructure, Hv-group, subhypergroup, Hv-subgroup, weak associativity
-/

public section

/-! ### Section 1: Weak Associativity, $H_v$-Groups, and Subhypergroups on Raw Operations -/

namespace Hyperop
section WeakAndSub
variable {H H' : Type*}

/-- A binary hyperoperation is weakly associative (WASS) if `(a ∘ (b ∘ c)) ∩ ((a ∘ b) ∘ c)` is
nonempty for all `a, b, c : H`. -/
@[expose] def IsWeakAssoc (hop : H → H → Set H) : Prop :=
  ∀ a b c : H, (hopLeft hop a (hop b c) ∩ hopRight hop (hop a b) c).Nonempty

/-- Definitional unfolding of `Hyperop.IsWeakAssoc`. -/
lemma isWeakAssoc_def (hop : H → H → Set H) :
    IsWeakAssoc hop =
      ∀ a b c : H, (hopLeft hop a (hop b c) ∩ hopRight hop (hop a b) c).Nonempty := rfl

/-- Characterization of `Hyperop.IsWeakAssoc` by nonemptiness of ternary overlaps. -/
@[grind =] lemma isWeakAssoc_iff {hop : H → H → Set H} :
    IsWeakAssoc hop ↔
      ∀ a b c : H, (hopLeft hop a (hop b c) ∩ hopRight hop (hop a b) c).Nonempty := Iff.rfl

/-- Every total associative binary hyperoperation is weakly associative. -/
theorem IsTotal.isWeakAssoc_of_isAssoc {hop : H → H → Set H} (ht : IsTotal hop)
    (ha : IsAssoc hop) : IsWeakAssoc hop := fun a b c ↦ by
  obtain ⟨v, hv⟩ := ht b c
  obtain ⟨z, hz⟩ := ht a v
  have hzL : z ∈ hopLeft hop a (hop b c) := mem_hopLeft_iff.mpr ⟨v, hv, hz⟩
  have hzR : z ∈ hopRight hop (hop a b) c := by rwa [ha a b c]
  exact ⟨z, hzL, hzR⟩

/-- A Vougiouklis $H_v$-group hyperoperation is a total, weakly associative, reproductive binary
hyperoperation. -/
@[expose] def IsHvGroup (hop : H → H → Set H) : Prop :=
  IsTotal hop ∧ IsWeakAssoc hop ∧ IsReproductive hop

/-- Definitional unfolding of `Hyperop.IsHvGroup`. -/
lemma isHvGroup_def (hop : H → H → Set H) :
    IsHvGroup hop = (IsTotal hop ∧ IsWeakAssoc hop ∧ IsReproductive hop) := rfl

/-- Characterization of `Hyperop.IsHvGroup` by totality, weak associativity, and reproductivity. -/
@[grind =] lemma isHvGroup_iff {hop : H → H → Set H} :
    IsHvGroup hop ↔ IsTotal hop ∧ IsWeakAssoc hop ∧ IsReproductive hop := Iff.rfl

/-- Every Marty hypergroup hyperoperation is an $H_v$-group hyperoperation. -/
theorem IsMartyHypergroup.isHvGroup {hop : H → H → Set H} (hm : IsMartyHypergroup hop) :
    IsHvGroup hop := by
  rcases isMartyHypergroup_iff.mp hm with ⟨ht, ha, hr⟩
  exact isHvGroup_iff.mpr ⟨ht, ht.isWeakAssoc_of_isAssoc ha, hr⟩

/-- A subset `K : Set H` is a subhypergroup (respectively $H_v$-subgroup) for `hop` if `K` is
nonempty and satisfies two-sided reproduction `a ∘ K = K` and `K ∘ a = K` for all `a ∈ K`. -/
@[expose] def IsSubhypergroup (hop : H → H → Set H) (K : Set H) : Prop :=
  K.Nonempty ∧ ∀ a ∈ K, hopLeft hop a K = K ∧ hopRight hop K a = K

/-- Definitional unfolding of `Hyperop.IsSubhypergroup`. -/
lemma isSubhypergroup_def (hop : H → H → Set H) (K : Set H) :
    IsSubhypergroup hop K =
      (K.Nonempty ∧ ∀ a ∈ K, hopLeft hop a K = K ∧ hopRight hop K a = K) := rfl

/-- Characterization of `Hyperop.IsSubhypergroup` by nonemptiness and internal two-sided
reproduction. -/
@[grind =] lemma isSubhypergroup_iff {hop : H → H → Set H} {K : Set H} :
    IsSubhypergroup hop K ↔
      K.Nonempty ∧ ∀ a ∈ K, hopLeft hop a K = K ∧ hopRight hop K a = K := Iff.rfl

/-- A subhypergroup is nonempty. -/
theorem IsSubhypergroup.nonempty {hop : H → H → Set H} {K : Set H}
    (hK : IsSubhypergroup hop K) : K.Nonempty := hK.1

/-- Left reproduction `a ∘ K = K` inside a subhypergroup `K`. -/
theorem IsSubhypergroup.hopLeft_eq {hop : H → H → Set H} {K : Set H}
    (hK : IsSubhypergroup hop K) {a : H} (ha : a ∈ K) : hopLeft hop a K = K := (hK.2 a ha).1

/-- Right reproduction `K ∘ a = K` inside a subhypergroup `K`. -/
theorem IsSubhypergroup.hopRight_eq {hop : H → H → Set H} {K : Set H}
    (hK : IsSubhypergroup hop K) {a : H} (ha : a ∈ K) : hopRight hop K a = K := (hK.2 a ha).2

/-- A subhypergroup `K` is closed under `hop`: `hop a b ⊆ K` for all `a, b ∈ K`. -/
theorem IsSubhypergroup.hop_subset {hop : H → H → Set H} {K : Set H}
    (hK : IsSubhypergroup hop K) {a b : H} (ha : a ∈ K) (hb : b ∈ K) : hop a b ⊆ K :=
  calc hop a b = hopLeft hop a {b} := (hopLeft_singleton hop a b).symm
    _ ⊆ hopLeft hop a K := hopLeft_mono (Set.singleton_subset_iff.mpr hb)
    _ = K := hK.hopLeft_eq ha

/-- Every subhypergroup `K` is setwise idempotent: `hopSet hop K K = K`. -/
theorem IsSubhypergroup.hopSet_self {hop : H → H → Set H} {K : Set H}
    (hK : IsSubhypergroup hop K) : hopSet hop K K = K := by
  refine Set.Subset.antisymm (fun z hz ↦ ?_) ?_
  · rcases mem_hopSet_iff.mp hz with ⟨a, ha, b, hb, hzab⟩
    exact hK.hop_subset ha hb hzab
  · rcases hK.nonempty with ⟨a, ha⟩
    calc K = hopLeft hop a K := (hK.hopLeft_eq ha).symm
      _ = hopSet hop {a} K := (hopSet_singleton_left hop a K).symm
      _ ⊆ hopSet hop K K := hopSet_mono (Set.singleton_subset_iff.mpr ha) Set.Subset.rfl

/-- Setwise closure of a subhypergroup: `hopSet hop A B ⊆ K` whenever `A ⊆ K` and `B ⊆ K`. -/
theorem IsSubhypergroup.hopSet_subset {hop : H → H → Set H} {K : Set H}
    (hK : IsSubhypergroup hop K) {A B : Set H} (hA : A ⊆ K) (hB : B ⊆ K) :
    hopSet hop A B ⊆ K := fun _ hz ↦ by
  rcases mem_hopSet_iff.mp hz with ⟨a, ha, b, hb, hzab⟩
  exact hK.hop_subset (hA ha) (hB hb) hzab

/-- For any reproductive operation on a nonempty type `H`, `Set.univ` is a subhypergroup. -/
theorem IsReproductive.isSubhypergroup_univ {hop : H → H → Set H} [Nonempty H]
    (hr : IsReproductive hop) : IsSubhypergroup hop Set.univ :=
  ⟨Set.univ_nonempty, fun a _ ↦ isReproductive_iff.mp hr a⟩

/-- Direct image of a subhypergroup under a good homomorphism is a subhypergroup. -/
theorem IsSubhypergroup.image_of_isGoodHom {hop : H → H → Set H} {hop' : H' → H' → Set H'}
    {f : H → H'} (hf : IsGoodHom hop hop' f) {K : Set H} (hK : IsSubhypergroup hop K) :
    IsSubhypergroup hop' (f '' K) := by
  refine ⟨hK.1.image f, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  refine ⟨?_, ?_⟩
  · ext y
    simp only [mem_hopLeft_iff, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, hy⟩
      rw [← hf a b] at hy
      rcases hy with ⟨z, hz, rfl⟩
      exact ⟨z, hK.hop_subset ha hb hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      have hz' : z ∈ hopLeft hop a K := (hK.hopLeft_eq ha).symm ▸ hz
      rcases mem_hopLeft_iff.mp hz' with ⟨b, hb, hzab⟩
      exact ⟨f b, ⟨b, hb, rfl⟩, hf a b ▸ ⟨z, hzab, rfl⟩⟩
  · ext y
    simp only [mem_hopRight_iff, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, hy⟩
      rw [← hf b a] at hy
      rcases hy with ⟨z, hz, rfl⟩
      exact ⟨z, hK.hop_subset hb ha hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      have hz' : z ∈ hopRight hop K a := (hK.hopRight_eq ha).symm ▸ hz
      rcases mem_hopRight_iff.mp hz' with ⟨b, hb, hzab⟩
      exact ⟨f b, ⟨b, hb, rfl⟩, hf b a ▸ ⟨z, hzab, rfl⟩⟩

/-- Restricted binary hyperoperation on a subtype `↥K`. -/
@[expose] def restrictHop (hop : H → H → Set H) (K : Set H) (x y : K) : Set K :=
  {z : K | (z : H) ∈ hop x.val y.val}

/-- Definitional unfolding of `Hyperop.restrictHop`. -/
lemma restrictHop_def (hop : H → H → Set H) (K : Set H) (x y : K) :
    restrictHop hop K x y = {z : K | (z : H) ∈ hop x.val y.val} := rfl

/-- Membership characterization for `Hyperop.restrictHop`. -/
@[simp, grind =] lemma mem_restrictHop_iff {hop : H → H → Set H} {K : Set H} {x y z : K} :
    z ∈ restrictHop hop K x y ↔ (z : H) ∈ hop x.val y.val := Iff.rfl

/-- If `hop` is total and `K` is a subhypergroup, then `restrictHop hop K` is total. -/
theorem IsSubhypergroup.isTotal_restrict {hop : H → H → Set H} (htot : IsTotal hop)
    {K : Set H} (hK : IsSubhypergroup hop K) : IsTotal (restrictHop hop K) := fun x y ↦ by
  obtain ⟨z, hz⟩ := htot x.val y.val
  exact ⟨⟨z, hK.hop_subset x.property y.property hz⟩, hz⟩

/-- If `hop` is weakly associative and `K` is a subhypergroup, then `restrictHop hop K`
is weakly associative on `↥K`. -/
theorem IsSubhypergroup.isWeakAssoc_restrict {hop : H → H → Set H} (hw : IsWeakAssoc hop)
    {K : Set H} (hK : IsSubhypergroup hop K) : IsWeakAssoc (restrictHop hop K) := fun a b c ↦ by
  obtain ⟨z, hzL, hzR⟩ := hw a.val b.val c.val
  rcases mem_hopLeft_iff.mp hzL with ⟨v, hv, hzv⟩
  rcases mem_hopRight_iff.mp hzR with ⟨u, hu, hzu⟩
  have hvK : v ∈ K := hK.hop_subset b.property c.property hv
  have hzK : z ∈ K := hK.hop_subset a.property hvK hzv
  have huK : u ∈ K := hK.hop_subset a.property b.property hu
  exact ⟨⟨z, hzK⟩, mem_hopLeft_iff.mpr ⟨⟨v, hvK⟩, hv, hzv⟩,
    mem_hopRight_iff.mpr ⟨⟨u, huK⟩, hu, hzu⟩⟩

/-- Internal reproduction of a subhypergroup `K` yields two-sided reproduction of
`restrictHop hop K` on `↥K`. -/
theorem IsSubhypergroup.isReproductive_restrict {hop : H → H → Set H} {K : Set H}
    (hK : IsSubhypergroup hop K) : IsReproductive (restrictHop hop K) := fun a ↦ ⟨by
  ext b
  simp only [mem_hopLeft_iff, Set.mem_univ, iff_true, mem_restrictHop_iff]
  have hb : b.val ∈ hopLeft hop a.val K := (hK.hopLeft_eq a.property).symm ▸ b.property
  rcases mem_hopLeft_iff.mp hb with ⟨u, hu, hbu⟩
  exact ⟨⟨u, hu⟩, trivial, hbu⟩, by
  ext b
  simp only [mem_hopRight_iff, Set.mem_univ, iff_true, mem_restrictHop_iff]
  have hb : b.val ∈ hopRight hop K a.val := (hK.hopRight_eq a.property).symm ▸ b.property
  rcases mem_hopRight_iff.mp hb with ⟨v, hv, hbv⟩
  exact ⟨⟨v, hv⟩, trivial, hbv⟩⟩

/-- If `hop` is commutative and `K` is a subset, then `restrictHop hop K` is commutative. -/
theorem IsComm.restrictHop {hop : H → H → Set H} (hc : IsComm hop) (K : Set H) :
    IsComm (restrictHop hop K) := fun x y ↦ by
  ext z
  simp only [mem_restrictHop_iff]
  rw [hc x.val y.val]

/-- Every subhypergroup `K` of an $H_v$-group forms an $H_v$-group on `↥K` under the restricted
hyperoperation `restrictHop hop K`. -/
theorem IsSubhypergroup.isHvGroup_restrict {hop : H → H → Set H}
    (htot : IsTotal hop) (hw : IsWeakAssoc hop) {K : Set H}
    (hK : IsSubhypergroup hop K) : IsHvGroup (restrictHop hop K) :=
  ⟨hK.isTotal_restrict htot, hK.isWeakAssoc_restrict hw, hK.isReproductive_restrict⟩

end WeakAndSub
end Hyperop

/-! ### Section 2: `AddHvGroup` Typeclass and Strict Separation from `AddMartyHypergroup` -/

/-- An additive Vougiouklis $H_v$-group: a carrier `H` with a nonempty, weakly associative,
two-sided reproductive binary hyperaddition. -/
class AddHvGroup (H : Type*) extends HyperAdd H where
  /-- Every binary hyperaddition `hadd x y` is nonempty. -/
  hadd_nonempty : ∀ x y : H, (hadd x y).Nonempty
  /-- Weak associativity `(a + (b + c)) ∩ ((a + b) + c) ≠ ∅` of hyperaddition. -/
  hadd_weakAssoc : ∀ a b c : H, (haddLeft a (hadd b c) ∩ haddRight (hadd a b) c).Nonempty
  /-- Left reproductivity `a + H = H`. -/
  reprod_left : ∀ a : H, haddLeft a Set.univ = Set.univ
  /-- Right reproductivity `H + a = H`. -/
  reprod_right : ∀ a : H, haddRight Set.univ a = Set.univ

namespace AddHvGroup
variable {H : Type*} [AddHvGroup H]

/-- Every `AddHvGroup` instance satisfies `Hyperop.IsHvGroup` on `HyperAdd.hadd`. -/
theorem isHvGroup : Hyperop.IsHvGroup (HyperAdd.hadd (H := H)) :=
  ⟨AddHvGroup.hadd_nonempty, AddHvGroup.hadd_weakAssoc, fun a ↦
    ⟨AddHvGroup.reprod_left a, AddHvGroup.reprod_right a⟩⟩

/-- Right absorption of `Set.univ` by any nonempty set `A` in an $H_v$-group. -/
theorem haddSet_univ_right {A : Set H} (hA : A.Nonempty) : haddSet A Set.univ = Set.univ := by
  rcases hA with ⟨a, ha⟩
  refine Set.Subset.antisymm (Set.subset_univ _) ?_
  calc Set.univ = haddLeft a Set.univ := (AddHvGroup.reprod_left a).symm
    _ = haddSet {a} Set.univ := (haddSet_singleton_left a Set.univ).symm
    _ ⊆ haddSet A Set.univ := haddSet_mono (Set.singleton_subset_iff.mpr ha) Set.Subset.rfl

/-- Left absorption of `Set.univ` by any nonempty set `B` in an $H_v$-group. -/
theorem haddSet_univ_left {B : Set H} (hB : B.Nonempty) : haddSet Set.univ B = Set.univ := by
  rcases hB with ⟨b, hb⟩
  refine Set.Subset.antisymm (Set.subset_univ _) ?_
  calc Set.univ = haddRight Set.univ b := (AddHvGroup.reprod_right b).symm
    _ = haddSet Set.univ {b} := (haddSet_singleton_right Set.univ b).symm
    _ ⊆ haddSet Set.univ B := haddSet_mono Set.Subset.rfl (Set.singleton_subset_iff.mpr hb)

end AddHvGroup

/-- Every additive Marty hypergroup is an additive Vougiouklis $H_v$-group. -/
instance AddMartyHypergroup.instAddHvGroup {H : Type*} [AddMartyHypergroup H] : AddHvGroup H where
  hadd_nonempty := AddMartyHypergroup.hadd_nonempty
  hadd_weakAssoc a b c := by
    have ht : Hyperop.IsTotal (HyperAdd.hadd (H := H)) := AddMartyHypergroup.hadd_nonempty
    have ha : Hyperop.IsAssoc (HyperAdd.hadd (H := H)) := AddMartyHypergroup.hadd_assoc
    exact ht.isWeakAssoc_of_isAssoc ha a b c
  reprod_left := AddMartyHypergroup.reprod_left
  reprod_right := AddMartyHypergroup.reprod_right

private def boolHvHadd : Bool → Bool → Set Bool
  | false, false => {true}
  | true, true => {false, true}
  | false, true => {false}
  | true, false => {false}

/-- Strict separation between `AddHvGroup` and `AddMartyHypergroup`: there exists a commutative
$H_v$-group structure on `Bool` whose hyperaddition fails associativity, namely
`false ⊕ false = {true}`, `true ⊕ true = {false, true}`, and
`false ⊕ true = true ⊕ false = {false}`, for which
`(false ⊕ false) ⊕ true = {false, true} ≠ {true} = false ⊕ (false ⊕ true)`. -/
theorem exists_addHvGroup_not_assoc :
    ∃ hHv : AddHvGroup Bool,
      Hyperop.IsComm (@HyperAdd.hadd Bool hHv.toHyperAdd) ∧
        ¬Hyperop.IsAssoc (@HyperAdd.hadd Bool hHv.toHyperAdd) := by
  let hA : HyperAdd Bool := ⟨boolHvHadd⟩
  have hadd_eq : ∀ x y : Bool, @HyperAdd.hadd Bool hA x y = boolHvHadd x y := fun _ _ ↦ rfl
  let hHv : AddHvGroup Bool :=
    { toHyperAdd := hA
      hadd_nonempty := fun x y ↦ by
        cases x <;> cases y <;> simp [hadd_eq, boolHvHadd]
      hadd_weakAssoc := fun a b c ↦ by
        cases a <;> cases b <;> cases c <;>
          simp [Set.Nonempty, haddLeft_def, haddRight_def, hadd_eq, boolHvHadd]
      reprod_left := fun a ↦ by
        ext z
        cases a <;> cases z <;> simp [haddLeft_def, hadd_eq, boolHvHadd]
      reprod_right := fun a ↦ by
        ext z
        cases a <;> cases z <;> simp [haddRight_def, hadd_eq, boolHvHadd] }
  refine ⟨hHv, fun x y ↦ ?_, fun ha ↦ ?_⟩
  · cases x <;> cases y <;> rfl
  · have hmem : false ∈ Hyperop.hopRight (@HyperAdd.hadd Bool hHv.toHyperAdd)
        (@HyperAdd.hadd Bool hHv.toHyperAdd false false) true := by
      rw [Hyperop.mem_hopRight_iff]
      exact ⟨true, by simp [hHv, hadd_eq, boolHvHadd], by simp [hHv, hadd_eq, boolHvHadd]⟩
    rw [ha false false true, Hyperop.mem_hopLeft_iff] at hmem
    rcases hmem with ⟨v, hv, hfv⟩
    simp only [hHv, hadd_eq, boolHvHadd, Set.mem_singleton_iff] at hv
    subst hv
    simp only [hHv, hadd_eq, boolHvHadd, Set.mem_singleton_iff, Bool.false_eq_true] at hfv

/-! ### Section 3: Unpointed Hypergroupoid Morphisms, Equivalences, and Bijection Transport -/

/-- Bundled good homomorphism between unpointed additive hyperstructures, satisfying exact setwise
preservation `f '' (x + y) = f x + f y`. -/
@[ext] structure AddHypergroupoidHom (H H' : Type*) [HyperAdd H] [HyperAdd H'] where
  /-- Underlying function of an additive hypergroupoid homomorphism. -/
  toFun : H → H'
  /-- Exact setwise compatibility `f '' (x + y) = f x + f y`. -/
  image_hadd' : ∀ x y : H, toFun '' HyperAdd.hadd x y = HyperAdd.hadd (toFun x) (toFun y)

namespace AddHypergroupoidHom

/-- Identity hypergroupoid homomorphism on `H`. -/
@[expose] protected def id (H : Type*) [HyperAdd H] : AddHypergroupoidHom H H :=
  ⟨fun x ↦ x, fun _ _ ↦ by simp⟩

section Basic
variable {H H' H'' : Type*} [HyperAdd H] [HyperAdd H'] [HyperAdd H'']

/-- `FunLike` coercion for `AddHypergroupoidHom`. -/
instance instFunLike : FunLike (AddHypergroupoidHom H H') H H' where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Evaluation of the identity hypergroupoid homomorphism. -/
@[simp, grind =] theorem id_apply (x : H) : AddHypergroupoidHom.id H x = x := rfl

/-- Exact setwise preservation `f '' (x + y) = f x + f y` for `AddHypergroupoidHom`. -/
@[simp, grind =] theorem image_hadd (f : AddHypergroupoidHom H H') (x y : H) :
    f '' HyperAdd.hadd x y = HyperAdd.hadd (f x) (f y) := f.image_hadd' x y

/-- A hypergroupoid homomorphism commutes with setwise hyperaddition `haddSet`. -/
theorem image_haddSet (f : AddHypergroupoidHom H H') (A B : Set H) :
    f '' haddSet A B = haddSet (f '' A) (f '' B) := by
  rw [haddSet_def, haddSet_def]
  exact Hyperop.IsGoodHom.image_hopSet f.image_hadd A B

/-- A hypergroupoid homomorphism commutes with left element-set hyperaddition `haddLeft`. -/
theorem image_haddLeft (f : AddHypergroupoidHom H H') (x : H) (B : Set H) :
    f '' haddLeft x B = haddLeft (f x) (f '' B) := by
  simpa only [← haddSet_singleton_left, Set.image_singleton] using f.image_haddSet {x} B

/-- A hypergroupoid homomorphism commutes with right set-element hyperaddition `haddRight`. -/
theorem image_haddRight (f : AddHypergroupoidHom H H') (A : Set H) (y : H) :
    f '' haddRight A y = haddRight (f '' A) (f y) := by
  simpa only [← haddSet_singleton_right, Set.image_singleton] using f.image_haddSet A {y}

/-- Composition of hypergroupoid homomorphisms. -/
@[expose] protected def comp (g : AddHypergroupoidHom H' H'') (f : AddHypergroupoidHom H H') :
    AddHypergroupoidHom H H'' where
  toFun := g ∘ f
  image_hadd' x y := by rw [Set.image_comp, f.image_hadd, g.image_hadd]; rfl

/-- Evaluation of a composite hypergroupoid homomorphism. -/
@[simp, grind =] theorem comp_apply (g : AddHypergroupoidHom H' H'')
    (f : AddHypergroupoidHom H H') (x : H) : g.comp f x = g (f x) := rfl

end Basic
end AddHypergroupoidHom

/-- Bundled isomorphism between unpointed additive hyperstructures: a bijection `H ≃ H'` satisfying
`e '' (x + y) = e x + e y`. -/
@[ext] structure AddHypergroupoidEquiv (H H' : Type*) [HyperAdd H] [HyperAdd H']
    extends H ≃ H' where
  /-- Exact setwise preservation `e '' (x + y) = e x + e y`. -/
  image_hadd' : ∀ x y : H, toFun '' HyperAdd.hadd x y = HyperAdd.hadd (toFun x) (toFun y)

namespace AddHypergroupoidEquiv

/-- Reflexive hypergroupoid equivalence on `H`. -/
@[expose] protected def refl (H : Type*) [HyperAdd H] : AddHypergroupoidEquiv H H :=
  ⟨Equiv.refl H, fun _ _ ↦ by simp⟩

section Basic
variable {H H' H'' : Type*} [HyperAdd H] [HyperAdd H'] [HyperAdd H'']

/-- `EquivLike` instance on `AddHypergroupoidEquiv`. -/
instance instEquivLike : EquivLike (AddHypergroupoidEquiv H H') H H' where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁ with | mk e₁ _ => cases e₂ with | mk e₂ _ => congr; exact Equiv.ext (congrFun h₁)

/-- Underlying hypergroupoid homomorphism of an `AddHypergroupoidEquiv`. -/
@[expose] def toAddHypergroupoidHom (e : AddHypergroupoidEquiv H H') : AddHypergroupoidHom H H' :=
  ⟨e, e.image_hadd'⟩

/-- Coercion of `toEquiv` agrees with the underlying function. -/
@[simp] theorem coe_toEquiv (e : AddHypergroupoidEquiv H H') : ⇑e.toEquiv = e := rfl

/-- Coercion of `toAddHypergroupoidHom` agrees with the underlying function. -/
@[simp] theorem coe_toAddHypergroupoidHom (e : AddHypergroupoidEquiv H H') :
    ⇑e.toAddHypergroupoidHom = e := rfl

/-- Evaluation of the reflexive hypergroupoid equivalence. -/
@[simp, grind =] theorem refl_apply (x : H) : AddHypergroupoidEquiv.refl H x = x := rfl

/-- Exact setwise preservation `e '' (x + y) = e x + e y` for `AddHypergroupoidEquiv`. -/
@[simp, grind =] theorem image_hadd (e : AddHypergroupoidEquiv H H') (x y : H) :
    e '' HyperAdd.hadd x y = HyperAdd.hadd (e x) (e y) := e.image_hadd' x y

/-- A hypergroupoid equivalence commutes with setwise hyperaddition `haddSet`. -/
theorem image_haddSet (e : AddHypergroupoidEquiv H H') (A B : Set H) :
    e '' haddSet A B = haddSet (e '' A) (e '' B) := e.toAddHypergroupoidHom.image_haddSet A B

/-- A hypergroupoid equivalence commutes with left element-set hyperaddition `haddLeft`. -/
theorem image_haddLeft (e : AddHypergroupoidEquiv H H') (x : H) (B : Set H) :
    e '' haddLeft x B = haddLeft (e x) (e '' B) := e.toAddHypergroupoidHom.image_haddLeft x B

/-- A hypergroupoid equivalence commutes with right set-element hyperaddition `haddRight`. -/
theorem image_haddRight (e : AddHypergroupoidEquiv H H') (A : Set H) (y : H) :
    e '' haddRight A y = haddRight (e '' A) (e y) := e.toAddHypergroupoidHom.image_haddRight A y

/-- Inverse hypergroupoid equivalence `H' ≃ H`. -/
@[expose] protected def symm (e : AddHypergroupoidEquiv H H') : AddHypergroupoidEquiv H' H where
  toEquiv := e.toEquiv.symm
  image_hadd' x' y' := by
    have hxy : HyperAdd.hadd x' y' =
        ⇑e '' HyperAdd.hadd (e.toEquiv.symm x') (e.toEquiv.symm y') := by
      have h1 := (e.image_hadd (e.toEquiv.symm x') (e.toEquiv.symm y')).symm
      rwa [show e (e.toEquiv.symm x') = x' from e.toEquiv.apply_symm_apply x',
        show e (e.toEquiv.symm y') = y' from e.toEquiv.apply_symm_apply y'] at h1
    change ⇑e.toEquiv.symm '' HyperAdd.hadd x' y' =
      HyperAdd.hadd (e.toEquiv.symm x') (e.toEquiv.symm y')
    rw [hxy, ← coe_toEquiv]
    exact e.toEquiv.symm_image_image _

/-- Left-inverse cancellation `e.symm (e x) = x` for `AddHypergroupoidEquiv`. -/
@[simp, grind =] theorem symm_apply_apply (e : AddHypergroupoidEquiv H H') (x : H) :
    e.symm (e x) = x := e.toEquiv.symm_apply_apply x

/-- Right-inverse cancellation `e (e.symm y) = y` for `AddHypergroupoidEquiv`. -/
@[simp, grind =] theorem apply_symm_apply (e : AddHypergroupoidEquiv H H') (y : H') :
    e (e.symm y) = y := e.toEquiv.apply_symm_apply y

/-- Transitive composition of hypergroupoid equivalences. -/
@[expose] protected def trans (e₁ : AddHypergroupoidEquiv H H')
    (e₂ : AddHypergroupoidEquiv H' H'') : AddHypergroupoidEquiv H H'' where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  image_hadd' x y := by
    change (e₂ ∘ e₁) '' HyperAdd.hadd x y = HyperAdd.hadd (e₂ (e₁ x)) (e₂ (e₁ y))
    rw [Set.image_comp, e₁.image_hadd, e₂.image_hadd]

/-- Evaluation of a transitive composition of hypergroupoid equivalences. -/
@[simp, grind =] theorem trans_apply (e₁ : AddHypergroupoidEquiv H H')
    (e₂ : AddHypergroupoidEquiv H' H'') (x : H) : e₁.trans e₂ x = e₂ (e₁ x) := rfl

end Basic

/-- The inverse of the reflexive hypergroupoid equivalence is itself. -/
@[simp, grind =] theorem refl_symm (H : Type*) [HyperAdd H] :
    (AddHypergroupoidEquiv.refl H).symm = AddHypergroupoidEquiv.refl H := rfl

/-- Direct image followed by inverse image under an `AddHypergroupoidEquiv` is the identity. -/
@[simp] theorem symm_image_image {H H' : Type*} [HyperAdd H] [HyperAdd H']
    (e : AddHypergroupoidEquiv H H') (s : Set H) : e.symm '' (e '' s) = s := by
  rw [← Set.image_comp]
  simp

/-- Inverse image followed by direct image under an `AddHypergroupoidEquiv` is the identity. -/
@[simp] theorem image_symm_image {H H' : Type*} [HyperAdd H] [HyperAdd H']
    (e : AddHypergroupoidEquiv H H') (s : Set H') : e '' (e.symm '' s) = s := by
  rw [← Set.image_comp]
  simp

end AddHypergroupoidEquiv

section EquivTransport

/-- A bijection `e : H ≃ H'` forms an `AddHypergroupoidEquiv` against `e.hyperAdd` on `H'`. -/
@[expose] def Equiv.addHypergroupoidEquiv {H H' : Type*} [HyperAdd H] (e : H ≃ H') :
    @AddHypergroupoidEquiv H H' _ e.hyperAdd :=
  @AddHypergroupoidEquiv.mk H H' _ e.hyperAdd e fun x y ↦ by
    change e '' HyperAdd.hadd x y = e '' HyperAdd.hadd (e.symm (e x)) (e.symm (e y))
    simp only [Equiv.symm_apply_apply]

/-- Evaluation of the transported equivalence `e.addHypergroupoidEquiv`. -/
@[simp, grind =] theorem Equiv.addHypergroupoidEquiv_apply {H H' : Type*} [HyperAdd H]
    (e : H ≃ H') (x : H) : e.addHypergroupoidEquiv x = e x := rfl

/-- Evaluation of the inverse of the transported equivalence `e.addHypergroupoidEquiv`. -/
@[simp, grind =] theorem Equiv.addHypergroupoidEquiv_symm_apply {H H' : Type*} [HyperAdd H]
    (e : H ≃ H') (x' : H') :
    @AddHypergroupoidEquiv.symm H H' _ e.hyperAdd e.addHypergroupoidEquiv x' = e.symm x' := rfl

/-- Pushforward of an `AddMartyHypergroup` structure along a bijection `e : H ≃ H'`. -/
@[expose, reducible] def Equiv.addMartyHypergroup {H H' : Type*} [AddMartyHypergroup H]
    (e : H ≃ H') : AddMartyHypergroup H' :=
  let _ : HyperAdd H' := e.hyperAdd
  let f := e.addHypergroupoidEquiv
  { toHyperAdd := e.hyperAdd
    hadd_nonempty := fun x' y' ↦ (AddMartyHypergroup.hadd_nonempty (e.symm x') (e.symm y')).image e
    hadd_assoc := fun a' b' c' ↦ by
      have ha : f '' HyperAdd.hadd (e.symm a') (e.symm b') = HyperAdd.hadd a' b' := by simp [f]
      have hbc : f '' HyperAdd.hadd (e.symm b') (e.symm c') = HyperAdd.hadd b' c' := by simp [f]
      calc haddRight (HyperAdd.hadd a' b') c'
          = haddRight (f '' HyperAdd.hadd (e.symm a') (e.symm b')) (f (e.symm c')) := by
            simp [ha, f]
        _ = f '' haddRight (HyperAdd.hadd (e.symm a') (e.symm b')) (e.symm c') :=
          (f.image_haddRight _ _).symm
        _ = f '' haddLeft (e.symm a') (HyperAdd.hadd (e.symm b') (e.symm c')) := by
          rw [AddMartyHypergroup.hadd_assoc]
        _ = haddLeft (f (e.symm a')) (f '' HyperAdd.hadd (e.symm b') (e.symm c')) :=
          f.image_haddLeft _ _
        _ = haddLeft a' (HyperAdd.hadd b' c') := by simp [hbc, f]
    reprod_left := fun a' ↦ by
      have huniv : f '' (_root_.Set.univ : Set H) = _root_.Set.univ := by simp [f]
      calc haddLeft a' _root_.Set.univ
          = haddLeft (f (e.symm a')) (f '' _root_.Set.univ) := by simp [huniv, f]
        _ = f '' haddLeft (e.symm a') _root_.Set.univ := (f.image_haddLeft _ _).symm
        _ = _root_.Set.univ := by rw [AddMartyHypergroup.reprod_left, huniv]
    reprod_right := fun a' ↦ by
      have huniv : f '' (_root_.Set.univ : Set H) = _root_.Set.univ := by simp [f]
      calc haddRight _root_.Set.univ a'
          = haddRight (f '' _root_.Set.univ) (f (e.symm a')) := by simp [huniv, f]
        _ = f '' haddRight _root_.Set.univ (e.symm a') := (f.image_haddRight _ _).symm
        _ = _root_.Set.univ := by rw [AddMartyHypergroup.reprod_right, huniv] }

/-- Pushforward of an `AddHvGroup` structure along a bijection `e : H ≃ H'`. -/
@[expose, reducible] def Equiv.addHvGroup {H H' : Type*} [AddHvGroup H] (e : H ≃ H') :
    AddHvGroup H' :=
  let _ : HyperAdd H' := e.hyperAdd
  let f := e.addHypergroupoidEquiv
  { toHyperAdd := e.hyperAdd
    hadd_nonempty := fun x' y' ↦ (AddHvGroup.hadd_nonempty (e.symm x') (e.symm y')).image e
    hadd_weakAssoc := fun a' b' c' ↦ by
      obtain ⟨z, hzL, hzR⟩ := AddHvGroup.hadd_weakAssoc (e.symm a') (e.symm b') (e.symm c')
      have ha : f '' HyperAdd.hadd (e.symm a') (e.symm b') = HyperAdd.hadd a' b' := by simp [f]
      have hbc : f '' HyperAdd.hadd (e.symm b') (e.symm c') = HyperAdd.hadd b' c' := by simp [f]
      refine ⟨f z, ?_, ?_⟩
      · have hz' : f z ∈ f '' haddLeft (e.symm a') (HyperAdd.hadd (e.symm b') (e.symm c')) :=
          ⟨z, hzL, rfl⟩
        rw [f.image_haddLeft, hbc] at hz'
        simpa [f] using hz'
      · have hz' : f z ∈ f '' haddRight (HyperAdd.hadd (e.symm a') (e.symm b')) (e.symm c') :=
          ⟨z, hzR, rfl⟩
        rw [f.image_haddRight, ha] at hz'
        simpa [f] using hz'
    reprod_left := fun a' ↦ by
      have huniv : f '' (_root_.Set.univ : Set H) = _root_.Set.univ := by simp [f]
      calc haddLeft a' _root_.Set.univ
          = haddLeft (f (e.symm a')) (f '' _root_.Set.univ) := by simp [huniv, f]
        _ = f '' haddLeft (e.symm a') _root_.Set.univ := (f.image_haddLeft _ _).symm
        _ = _root_.Set.univ := by rw [AddHvGroup.reprod_left, huniv]
    reprod_right := fun a' ↦ by
      have huniv : f '' (_root_.Set.univ : Set H) = _root_.Set.univ := by simp [f]
      calc haddRight _root_.Set.univ a'
          = haddRight (f '' _root_.Set.univ) (f (e.symm a')) := by simp [huniv, f]
        _ = f '' haddRight _root_.Set.univ (e.symm a') := (f.image_haddRight _ _).symm
        _ = _root_.Set.univ := by rw [AddHvGroup.reprod_right, huniv] }

end EquivTransport

/-! ### Section 4: Subhypergroups and $H_v$-Subgroups -/

section IsAddSubhypergroup
variable {H H' : Type*} [HyperAdd H] [HyperAdd H']

/-- A subset `K : Set H` is an additive subhypergroup (respectively $H_v$-subgroup) if it is
nonempty and satisfies `haddLeft a K = K` and `haddRight K a = K` for all `a ∈ K`. -/
@[expose] def IsAddSubhypergroup (K : Set H) : Prop :=
  Hyperop.IsSubhypergroup HyperAdd.hadd K

/-- Definitional unfolding of `IsAddSubhypergroup`. -/
lemma isAddSubhypergroup_def (K : Set H) :
    IsAddSubhypergroup K = Hyperop.IsSubhypergroup HyperAdd.hadd K := rfl

/-- Characterization of `IsAddSubhypergroup` by nonemptiness and internal two-sided
reproduction. -/
@[grind =] lemma isAddSubhypergroup_iff {K : Set H} :
    IsAddSubhypergroup K ↔ K.Nonempty ∧ ∀ a ∈ K, haddLeft a K = K ∧ haddRight K a = K := by
  rw [isAddSubhypergroup_def, Hyperop.isSubhypergroup_iff]
  simp_rw [← haddLeft_def, ← haddRight_def]

/-- An additive subhypergroup is nonempty. -/
theorem IsAddSubhypergroup.nonempty {K : Set H} (hK : IsAddSubhypergroup K) : K.Nonempty :=
  (isAddSubhypergroup_iff.mp hK).1

/-- Left reproduction `a + K = K` inside an additive subhypergroup `K`. -/
theorem IsAddSubhypergroup.haddLeft_eq {K : Set H} (hK : IsAddSubhypergroup K) {a : H}
    (ha : a ∈ K) : haddLeft a K = K := ((isAddSubhypergroup_iff.mp hK).2 a ha).1

/-- Right reproduction `K + a = K` inside an additive subhypergroup `K`. -/
theorem IsAddSubhypergroup.haddRight_eq {K : Set H} (hK : IsAddSubhypergroup K) {a : H}
    (ha : a ∈ K) : haddRight K a = K := ((isAddSubhypergroup_iff.mp hK).2 a ha).2

/-- An additive subhypergroup `K` is closed under hyperaddition: `hadd a b ⊆ K` for `a, b ∈ K`. -/
theorem IsAddSubhypergroup.hadd_subset {K : Set H} (hK : IsAddSubhypergroup K) {a b : H}
    (ha : a ∈ K) (hb : b ∈ K) : HyperAdd.hadd a b ⊆ K :=
  Hyperop.IsSubhypergroup.hop_subset (isAddSubhypergroup_def K ▸ hK) ha hb

/-- Every additive subhypergroup `K` is setwise idempotent: `haddSet K K = K`. -/
theorem IsAddSubhypergroup.haddSet_self {K : Set H} (hK : IsAddSubhypergroup K) :
    haddSet K K = K := by
  rw [haddSet_def]
  exact Hyperop.IsSubhypergroup.hopSet_self (isAddSubhypergroup_def K ▸ hK)

/-- In a nonempty additive $H_v$-group, `Set.univ` is an additive subhypergroup. -/
theorem AddHvGroup.isAddSubhypergroup_univ {H : Type*} [AddHvGroup H] [Nonempty H] :
    IsAddSubhypergroup (Set.univ : Set H) := by
  rw [isAddSubhypergroup_def]
  exact (Hyperop.isHvGroup_iff.mp AddHvGroup.isHvGroup).2.2.isSubhypergroup_univ

/-- Direct images under hypergroupoid equivalences preserve `IsAddSubhypergroup`. -/
theorem AddHypergroupoidEquiv.isAddSubhypergroup_image {e : AddHypergroupoidEquiv H H'} {K : Set H}
    (hK : IsAddSubhypergroup K) : IsAddSubhypergroup (e '' K) :=
  Hyperop.IsSubhypergroup.image_of_isGoodHom e.image_hadd hK

/-- Direct images under hypergroupoid equivalences reflect and preserve `IsAddSubhypergroup`. -/
theorem AddHypergroupoidEquiv.isAddSubhypergroup_image_iff (e : AddHypergroupoidEquiv H H')
    (K : Set H) : IsAddSubhypergroup (e '' K) ↔ IsAddSubhypergroup K :=
  ⟨fun h ↦ by
    have h' := AddHypergroupoidEquiv.isAddSubhypergroup_image (e := e.symm) h
    rwa [e.symm_image_image K] at h',
    AddHypergroupoidEquiv.isAddSubhypergroup_image (e := e)⟩

end IsAddSubhypergroup

/-- A bundled additive subhypergroup (respectively $H_v$-subgroup) of `H`: a nonempty subset
satisfying `haddLeft a carrier = carrier` and `haddRight carrier a = carrier` for all `a ∈
carrier`. -/
structure AddHvSubgroup (H : Type*) [HyperAdd H] where
  /-- Underlying carrier subset of `H`. -/
  carrier : Set H
  /-- Nonemptiness of the carrier. -/
  nonempty' : carrier.Nonempty
  /-- Internal left reproduction `a + K = K` for all `a ∈ K`. -/
  haddLeft_eq' : ∀ a ∈ carrier, haddLeft a carrier = carrier
  /-- Internal right reproduction `K + a = K` for all `a ∈ K`. -/
  haddRight_eq' : ∀ a ∈ carrier, haddRight carrier a = carrier

namespace AddHvSubgroup

section Basic
variable {H : Type*} [HyperAdd H]

/-- `SetLike` instance viewing an `AddHvSubgroup H` as a subset of `H`. -/
instance instSetLike : SetLike (AddHvSubgroup H) H where
  coe K := K.carrier
  coe_injective K₁ K₂ h := by cases K₁; cases K₂; congr

/-- Membership in the underlying `carrier` agrees with `SetLike` membership in `K`. -/
@[simp, grind =] theorem mem_carrier {K : AddHvSubgroup H} {x : H} :
    x ∈ K.carrier ↔ x ∈ K := Iff.rfl

/-- Extensionality for `AddHvSubgroup`: two subhypergroups with the same elements are equal. -/
@[ext] theorem ext {K₁ K₂ : AddHvSubgroup H} (h : ∀ x : H, x ∈ K₁ ↔ x ∈ K₂) : K₁ = K₂ :=
  SetLike.ext h

/-- Coercion to `Set H` is injective on `AddHvSubgroup H`. -/
theorem coe_eq_coe {K₁ K₂ : AddHvSubgroup H} : (K₁ : Set H) = K₂ ↔ K₁ = K₂ :=
  SetLike.coe_set_eq

/-- The underlying set of a bundled `AddHvSubgroup` satisfies `IsAddSubhypergroup`. -/
theorem isAddSubhypergroup (K : AddHvSubgroup H) : IsAddSubhypergroup (K : Set H) :=
  isAddSubhypergroup_iff.mpr
    ⟨K.nonempty', fun a ha ↦ ⟨K.haddLeft_eq' a ha, K.haddRight_eq' a ha⟩⟩

/-- The underlying set of an `AddHvSubgroup` is nonempty. -/
theorem nonempty (K : AddHvSubgroup H) : (K : Set H).Nonempty := K.nonempty'

/-- Every `AddHvSubgroup` is nonempty as a subtype. -/
instance instNonempty (K : AddHvSubgroup H) : Nonempty K := K.nonempty.to_subtype

/-- Left reproduction `a + K = K` for any element `a ∈ K`. -/
theorem haddLeft_eq (K : AddHvSubgroup H) {a : H} (ha : a ∈ K) : haddLeft a (K : Set H) = K :=
  K.haddLeft_eq' a ha

/-- Right reproduction `K + a = K` for any element `a ∈ K`. -/
theorem haddRight_eq (K : AddHvSubgroup H) {a : H} (ha : a ∈ K) :
    haddRight (K : Set H) a = K := K.haddRight_eq' a ha

/-- Closure of `K : AddHvSubgroup H` under hyperaddition: `hadd a b ⊆ K` for `a, b ∈ K`. -/
theorem hadd_subset (K : AddHvSubgroup H) {a b : H} (ha : a ∈ K) (hb : b ∈ K) :
    HyperAdd.hadd a b ⊆ K := K.isAddSubhypergroup.hadd_subset ha hb

/-- Setwise idempotence `haddSet K K = K` of a bundled subhypergroup. -/
theorem haddSet_self (K : AddHvSubgroup H) : haddSet (K : Set H) K = K :=
  K.isAddSubhypergroup.haddSet_self

/-- Construct an `AddHvSubgroup H` from a subset `K` satisfying `IsAddSubhypergroup K`. -/
@[expose] def ofIsAddSubhypergroup (K : Set H) (hK : IsAddSubhypergroup K) : AddHvSubgroup H where
  carrier := K
  nonempty' := hK.nonempty
  haddLeft_eq' _ ha := hK.haddLeft_eq ha
  haddRight_eq' _ ha := hK.haddRight_eq ha

/-- Coercion of `AddHvSubgroup.ofIsAddSubhypergroup K hK` recovers `K`. -/
@[simp] theorem coe_ofIsAddSubhypergroup (K : Set H) (hK : IsAddSubhypergroup K) :
    (ofIsAddSubhypergroup K hK : Set H) = K := rfl

/-- Membership in `AddHvSubgroup.ofIsAddSubhypergroup K hK` agrees with membership in `K`. -/
@[simp, grind =] theorem mem_ofIsAddSubhypergroup {K : Set H} {hK : IsAddSubhypergroup K}
    {x : H} : x ∈ ofIsAddSubhypergroup K hK ↔ x ∈ K := Iff.rfl

/-- Restricted hyperaddition on `K : AddHvSubgroup H` via `Hyperop.restrictHop`. -/
instance instHyperAdd (K : AddHvSubgroup H) : HyperAdd K where
  hadd := Hyperop.restrictHop HyperAdd.hadd (K : Set H)

/-- Definitional formula for restricted hyperaddition on `K : AddHvSubgroup H`. -/
lemma hadd_def (K : AddHvSubgroup H) (x y : K) :
    HyperAdd.hadd x y = Subtype.val ⁻¹' HyperAdd.hadd (x : H) (y : H) := rfl

/-- Membership characterization for restricted hyperaddition on `K : AddHvSubgroup H`. -/
@[simp, grind =] theorem mem_hadd_iff {K : AddHvSubgroup H} {x y z : K} :
    z ∈ HyperAdd.hadd x y ↔ (z : H) ∈ HyperAdd.hadd (x : H) (y : H) := Iff.rfl

/-- Subtype inclusion maps restricted hyperaddition on `K` onto ambient hyperaddition in `H`. -/
theorem image_coe_hadd (K : AddHvSubgroup H) (x y : K) :
    Subtype.val '' HyperAdd.hadd x y = HyperAdd.hadd (x : H) (y : H) := by
  rw [hadd_def, Set.image_preimage_eq_iff, Subtype.range_coe_subtype]
  exact K.hadd_subset x.property y.property

/-- Canonical inclusion of `K : AddHvSubgroup H` into `H` as an `AddHypergroupoidHom`. -/
@[expose] def subtype (K : AddHvSubgroup H) : AddHypergroupoidHom K H where
  toFun := Subtype.val
  image_hadd' := K.image_coe_hadd

/-- Left reproductivity on a subhypergroup `K` under its restricted hyperaddition. -/
theorem reprod_left (K : AddHvSubgroup H) (a : K) :
    haddLeft a Set.univ = Set.univ :=
  (Hyperop.IsSubhypergroup.isReproductive_restrict K.isAddSubhypergroup a).1

/-- Right reproductivity on a subhypergroup `K` under its restricted hyperaddition. -/
theorem reprod_right (K : AddHvSubgroup H) (a : K) :
    haddRight Set.univ a = Set.univ :=
  (Hyperop.IsSubhypergroup.isReproductive_restrict K.isAddSubhypergroup a).2

end Basic

/-- Every subhypergroup ($H_v$-subgroup) of an additive $H_v$-group inherits an `AddHvGroup`
structure under restricted hyperaddition. -/
instance instAddHvGroup {H : Type*} [AddHvGroup H] (K : AddHvSubgroup H) : AddHvGroup K where
  hadd_nonempty :=
    Hyperop.IsSubhypergroup.isTotal_restrict AddHvGroup.hadd_nonempty K.isAddSubhypergroup
  hadd_weakAssoc :=
    Hyperop.IsSubhypergroup.isWeakAssoc_restrict AddHvGroup.hadd_weakAssoc K.isAddSubhypergroup
  reprod_left := K.reprod_left
  reprod_right := K.reprod_right

/-- Every subhypergroup of an additive Marty hypergroup inherits an `AddMartyHypergroup` structure
under restricted hyperaddition. -/
instance instAddMartyHypergroup {H : Type*} [AddMartyHypergroup H] (K : AddHvSubgroup H) :
    AddMartyHypergroup K where
  hadd_nonempty :=
    Hyperop.IsSubhypergroup.isTotal_restrict AddMartyHypergroup.hadd_nonempty K.isAddSubhypergroup
  hadd_assoc a b c := by
    apply Set.image_injective.mpr Subtype.val_injective
    calc Subtype.val '' haddRight (HyperAdd.hadd a b) c
        = haddRight (Subtype.val '' HyperAdd.hadd a b) (c : H) :=
          K.subtype.image_haddRight _ c
      _ = haddRight (HyperAdd.hadd (a : H) (b : H)) (c : H) := by rw [K.image_coe_hadd]
      _ = haddLeft (a : H) (HyperAdd.hadd (b : H) (c : H)) :=
        AddMartyHypergroup.hadd_assoc (a : H) (b : H) (c : H)
      _ = haddLeft (a : H) (Subtype.val '' HyperAdd.hadd b c) := by rw [K.image_coe_hadd]
      _ = Subtype.val '' haddLeft a (HyperAdd.hadd b c) :=
        (K.subtype.image_haddLeft a _).symm
  reprod_left := K.reprod_left
  reprod_right := K.reprod_right

/-- The improper top subhypergroup `⊤ = Set.univ` of a nonempty additive $H_v$-group. -/
instance instTop {H : Type*} [AddHvGroup H] [Nonempty H] : Top (AddHvSubgroup H) where
  top := ofIsAddSubhypergroup Set.univ AddHvGroup.isAddSubhypergroup_univ

/-- The underlying set of the improper top subhypergroup `⊤` is `Set.univ`. -/
@[simp] theorem coe_top {H : Type*} [AddHvGroup H] [Nonempty H] :
    ((⊤ : AddHvSubgroup H) : Set H) = Set.univ := rfl

/-- Every element of a nonempty additive $H_v$-group belongs to `⊤`. -/
@[simp] theorem mem_top {H : Type*} [AddHvGroup H] [Nonempty H] (x : H) :
    x ∈ (⊤ : AddHvSubgroup H) := trivial

end AddHvSubgroup

section MapSubhypergroup
variable {H H' : Type*} [HyperAdd H] [HyperAdd H']

/-- Transport of bundled subhypergroups along an `AddHypergroupoidEquiv`. -/
@[expose] def AddHypergroupoidEquiv.mapHvSubgroup (e : AddHypergroupoidEquiv H H') :
    AddHvSubgroup H ≃ AddHvSubgroup H' where
  toFun K := AddHvSubgroup.ofIsAddSubhypergroup (e '' K)
    (AddHypergroupoidEquiv.isAddSubhypergroup_image (e := e) K.isAddSubhypergroup)
  invFun K' := AddHvSubgroup.ofIsAddSubhypergroup (e.symm '' K')
    (AddHypergroupoidEquiv.isAddSubhypergroup_image (e := e.symm) K'.isAddSubhypergroup)
  left_inv K := SetLike.coe_injective (e.symm_image_image K)
  right_inv K' := SetLike.coe_injective (e.image_symm_image K')

/-- Coercion of `e.mapHvSubgroup K` to `Set H'` equals `e '' (K : Set H)`. -/
@[simp] theorem AddHypergroupoidEquiv.coe_mapHvSubgroup (e : AddHypergroupoidEquiv H H')
    (K : AddHvSubgroup H) : (e.mapHvSubgroup K : Set H') = e '' (K : Set H) := rfl

/-- Coercion of `e.mapHvSubgroup.symm K'` to `Set H` equals `e.symm '' (K' : Set H')`. -/
@[simp] theorem AddHypergroupoidEquiv.coe_mapHvSubgroup_symm (e : AddHypergroupoidEquiv H H')
    (K' : AddHvSubgroup H') :
    (e.mapHvSubgroup.symm K' : Set H) = e.symm '' (K' : Set H') := rfl

/-- Membership characterization for `e.mapHvSubgroup K`. -/
@[simp] theorem AddHypergroupoidEquiv.mem_mapHvSubgroup_iff (e : AddHypergroupoidEquiv H H')
    {K : AddHvSubgroup H} {y : H'} : y ∈ e.mapHvSubgroup K ↔ e.symm y ∈ K := by
  change y ∈ e '' (K : Set H) ↔ e.symm y ∈ K
  refine ⟨?_, fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
  rintro ⟨x, hx, rfl⟩
  simpa using hx

/-- Membership characterization for `e.mapHvSubgroup.symm K'`. -/
@[simp] theorem AddHypergroupoidEquiv.mem_mapHvSubgroup_symm_iff
    (e : AddHypergroupoidEquiv H H') {K' : AddHvSubgroup H'} {x : H} :
    x ∈ e.mapHvSubgroup.symm K' ↔ e x ∈ K' := by
  change x ∈ e.symm '' (K' : Set H') ↔ e x ∈ K'
  refine ⟨?_, fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩⟩
  rintro ⟨y, hy, rfl⟩
  simpa using hy

/-- Forward membership preservation under `e.mapHvSubgroup`. -/
theorem AddHypergroupoidEquiv.mem_mapHvSubgroup_apply (e : AddHypergroupoidEquiv H H')
    {K : AddHvSubgroup H} {x : H} : e x ∈ e.mapHvSubgroup K ↔ x ∈ K := by
  simp

/-- Equivalence transport along `AddHypergroupoidEquiv.trans` factors as composition. -/
theorem AddHypergroupoidEquiv.mapHvSubgroup_trans {H'' : Type*} [HyperAdd H'']
    (e₁ : AddHypergroupoidEquiv H H') (e₂ : AddHypergroupoidEquiv H' H'') :
    (e₁.trans e₂).mapHvSubgroup = e₁.mapHvSubgroup.trans e₂.mapHvSubgroup := by
  ext K z
  change z ∈ (e₁.trans e₂) '' (K : Set H) ↔ z ∈ e₂ '' (e₁ '' (K : Set H))
  simp [Set.mem_image]

/-- The inverse of `e.mapHvSubgroup` equals `e.symm.mapHvSubgroup`. -/
theorem AddHypergroupoidEquiv.mapHvSubgroup_symm (e : AddHypergroupoidEquiv H H') :
    e.mapHvSubgroup.symm = e.symm.mapHvSubgroup := by
  ext K' x
  change x ∈ e.symm '' (K' : Set H') ↔ x ∈ e.symm '' (K' : Set H')
  rfl

end MapSubhypergroup

/-- Equivalence transport along the identity `AddHypergroupoidEquiv.refl` is the identity. -/
theorem AddHypergroupoidEquiv.mapHvSubgroup_refl (H : Type*) [HyperAdd H] :
    (AddHypergroupoidEquiv.refl H).mapHvSubgroup = Equiv.refl (AddHvSubgroup H) := by
  ext K x
  simp

end
