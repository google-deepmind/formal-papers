/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.FiniteModelTheory.TwoSortedDefinable
public import Mathlib.Algebra.Group.Action.Pretransitive
public import Mathlib.GroupTheory.Coset.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.Linarith

/-!
# Structures and Graphs with Abelian Colors

This module formalizes finite relational structures and graphs equipped with **Abelian colors**
(Pakusa 2015, Lichter 2023, Dahan 2025): a total preorder `⪯` partitioning the domain into color
classes `A_0, …, A_{m-1}` together with a relation `Φ` explicitly enumerating an abelian,
transitive permutation group `Γ_i ≤ Sym(A_i)` on each color class.

## Main definitions

* `PaperLib.FiniteModelTheory.AbelianColorRel`, `PaperLib.FiniteModelTheory.abelianColoredSig`:
  signature extension adjoining the total preorder `⪯` and the group-enumeration relation `Φ`.
* `PaperLib.FiniteModelTheory.graphSig`, `PaperLib.FiniteModelTheory.abelianColoredGraphSig`:
  binary graph signature and its abelian-colored extension.
* `PaperLib.FiniteModelTheory.HasAbelianColors`: the abelian coloring axiom bundle on a
  two-sorted structure.
* `PaperLib.FiniteModelTheory.colorClass`,
  `PaperLib.FiniteModelTheory.HasAbelianColors.colorGroup`,
  `PaperLib.FiniteModelTheory.HasAbelianColors.localMap`: color classes, abelian color groups
  `Γ_i`, and local canonical orderings `map^i_a`.
* `PaperLib.FiniteModelTheory.relEncoding`, `PaperLib.FiniteModelTheory.LabelingCoset`:
  relative encodings `R^σ` of relations and labeling cosets `σ Λ`.

## Main results

* `PaperLib.FiniteModelTheory.regular_of_commGroup_faithful_transitive`: every faithful
  transitive action of an abelian group is regular (`g • x = x ↔ g = 1`), yielding a bijection
  `G ≃ X` (`PaperLib.FiniteModelTheory.orbitEquivOfCommGroup`).
* `PaperLib.FiniteModelTheory.HasAbelianColors.localMap_comp_colorGroup`: precomposing
  `localMap a` by `γ ∈ Γ_i` yields `localMap (γ⁻¹ a)`.
* `PaperLib.FiniteModelTheory.HasAbelianColors.localMap_canonizes_phi`: `localMap a` and
  `localMap b` induce the same conjugation action on `Γ_i`.
* `PaperLib.FiniteModelTheory.labelingCoset_inter`: any nonempty intersection of two labeling
  cosets `σ Λ` and `τ Λ'` equals `ρ (Λ ⊓ Λ')` for any `ρ ∈ σ Λ ∩ τ Λ'`.

## References

* W. Pakusa, *Linear Equation Systems and the Search for a Logical Characterisation of
  Polynomial Time*, Ph.D. dissertation, RWTH Aachen University, 2015.
* M. Lichter, *Separating Rank Logic from Polynomial Time*, Journal of the ACM **70**(2),
  2023, pp. 14:1–14:53, DOI `10.1145/3572916`.
* A. Dahan, *Group Order Logic*, Proc. 40th Annual ACM/IEEE Symposium on Logic in Computer
  Science (LICS), 2025, DOI `10.1109/LICS65433.2025.00025`.
* Anatole Dahan, *Group Order Logic*, arXiv:2505.15359 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.FiniteModelTheory

universe u

/-! ### 1. Regularity of Faithful Transitive Abelian Actions -/

/-- An abelian group acting faithfully and transitively on a set `X` acts regularly:
`g • x = x ↔ g = 1`. -/
theorem regular_of_commGroup_faithful_transitive {G X : Type*} [CommGroup G]
    [MulAction G X] [FaithfulSMul G X] [MulAction.IsPretransitive G X]
    (x : X) (g : G) : g • x = x ↔ g = 1 := by
  constructor
  · intro hg
    apply eq_of_smul_eq_smul (α := X)
    intro y
    obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq G x y
    calc g • (h • x) = (g * h) • x := (mul_smul g h x).symm
      _ = (h * g) • x := by rw [mul_comm]
      _ = h • (g • x) := mul_smul h g x
      _ = h • x := by rw [hg]
      _ = (1 : G) • (h • x) := (one_smul G _).symm
  · rintro rfl
    exact one_smul G x

/-- For a faithful transitive action of an abelian group `G` on `X` and any basepoint `y : X`,
the orbit map `g ↦ g • y` is a bijection `G ≃ X`. -/
noncomputable def orbitEquivOfCommGroup {G X : Type*} [CommGroup G]
    [MulAction G X] [FaithfulSMul G X] [MulAction.IsPretransitive G X] (y : X) :
    G ≃ X :=
  Equiv.ofBijective (fun g => g • y)
    ⟨fun g₁ g₂ h => by
      have h1 : (g₂⁻¹ * g₁) • y = y := by
        calc (g₂⁻¹ * g₁) • y = g₂⁻¹ • (g₁ • y) := mul_smul g₂⁻¹ g₁ y
          _ = g₂⁻¹ • (g₂ • y) := by rw [show g₁ • y = g₂ • y from h]
          _ = y := inv_smul_smul g₂ y
      have h2 : g₂⁻¹ * g₁ = 1 := (regular_of_commGroup_faithful_transitive y _).mp h1
      exact (inv_mul_eq_one.mp h2).symm,
     fun x => MulAction.exists_smul_eq G y x⟩

/-- Consequently, `Fintype.card G = Fintype.card X` for a finite abelian group acting faithfully
and transitively on `X`. -/
theorem card_eq_of_commGroup_faithful_transitive {G X : Type*} [CommGroup G] [Fintype G]
    [Fintype X] [MulAction G X] [FaithfulSMul G X] [MulAction.IsPretransitive G X]
    (hX : Nonempty X) : Fintype.card G = Fintype.card X :=
  Fintype.card_congr (orbitEquivOfCommGroup hX.some)

/-! ### 2. Abelian-Colored Signatures and Structures -/

/-- Relation symbols extending a base signature `sig` to structures with abelian colors:
the base relations, the total preorder `preord` of arity `(2, 0)`, and the group enumeration
relation `phi` of arity `(2, 2)` (`(s, t)` element coords, `(i, j)` numerical coords). -/
inductive AbelianColorRel (sig : TypedSignature) : Type
  | base (r : sig.Rel)
  | preord
  | phi
  deriving DecidableEq

instance {sig : TypedSignature} : Fintype (AbelianColorRel sig) := by
  let e : AbelianColorRel sig ≃ sig.Rel ⊕ Bool :=
    { toFun := fun | .base r => .inl r | .preord => .inr false | .phi => .inr true
      invFun := fun | .inl r => .base r | .inr false => .preord | .inr true => .phi
      left_inv := fun r => by cases r <;> rfl
      right_inv := fun s => by rcases s with _ | (_ | _) <;> rfl }
  exact Fintype.ofEquiv _ e.symm

/-- The signature of `sig`-structures with abelian colors. -/
@[expose] def abelianColoredSig (sig : TypedSignature) : TypedSignature where
  Rel := AbelianColorRel sig
  arity
    | .base r => sig.arity r
    | .preord => (2, 0)
    | .phi => (2, 2)

/-- The binary graph signature (one binary edge relation of arity `(2, 0)`). -/
@[expose] def graphSig : TypedSignature where
  Rel := Unit
  arity _ := (2, 0)

/-- The signature of graphs with abelian colors. -/
abbrev abelianColoredGraphSig : TypedSignature := abelianColoredSig graphSig

/-- The preorder relation `a ⪯ b` on `S.A` in an abelian-colored structure. -/
@[expose] def preordRel {sig : TypedSignature} (S : TwoSortedStructure.{u} (abelianColoredSig sig))
    (a b : S.A) : Prop :=
  (![a, b], Fin.elim0) ∈ S.relMap .preord

/-- The `phi` slice `Φ(S, i, j) = {(s, t) | (i, j, s, t) ∈ Φ^S}`. -/
@[expose] def phiSlice {sig : TypedSignature} (S : TwoSortedStructure.{u} (abelianColoredSig sig))
    (i j : NumSort S.A) : Set (S.A × S.A) :=
  {p | (![p.1, p.2], ![i, j]) ∈ S.relMap .phi}

/-- Strict preorder `a ≺ b` associated to `preordRel S`. -/
@[expose] def strictPreordRel {sig : TypedSignature}
    (S : TwoSortedStructure.{u} (abelianColoredSig sig)) (a b : S.A) : Prop :=
  preordRel S a b ∧ ¬ preordRel S b a

/-- Characterization of `strictPreordRel`. -/
theorem strictPreordRel_iff {sig : TypedSignature}
    (S : TwoSortedStructure.{u} (abelianColoredSig sig)) (a b : S.A) :
    strictPreordRel S a b ↔ preordRel S a b ∧ ¬ preordRel S b a := Iff.rfl

/-- Equivalence relation `a ~ b` (same color class) associated to `preordRel S`. -/
@[expose] def sameColorRel {sig : TypedSignature}
    (S : TwoSortedStructure.{u} (abelianColoredSig sig)) (a b : S.A) : Prop :=
  preordRel S a b ∧ preordRel S b a

/-- Characterization of `sameColorRel`. -/
theorem sameColorRel_iff {sig : TypedSignature}
    (S : TwoSortedStructure.{u} (abelianColoredSig sig)) (a b : S.A) :
    sameColorRel S a b ↔ preordRel S a b ∧ preordRel S b a := Iff.rfl

/-- The number of distinct equivalence classes of `preordRel S` strictly below `a`, giving the
`0`-indexed color of `a`. -/
noncomputable def rawColorIdx {sig : TypedSignature}
    (S : TwoSortedStructure.{u} (abelianColoredSig sig)) (a : S.A) : ℕ := by
  classical
  let s : Finset S.A := Finset.univ.filter (fun b => strictPreordRel S b a)
  exact (s.image (fun b => Finset.univ.filter (fun c => sameColorRel S b c))).card

/-- Definitional equation for `rawColorIdx`. -/
theorem rawColorIdx_eq {sig : TypedSignature}
    (S : TwoSortedStructure.{u} (abelianColoredSig sig)) (a : S.A) :
    rawColorIdx S a =
      (@Finset.image _ _ (Classical.decEq _)
        (fun b => @Finset.filter _ (fun c => sameColorRel S b c) (Classical.decPred _) Finset.univ)
        (@Finset.filter _ (fun b => strictPreordRel S b a) (Classical.decPred _)
          Finset.univ)).card := by
  classical
  simp only [rawColorIdx]
  congr 1
  ext s; simp

/-- The total number of color classes of `S`. -/
noncomputable def colorCount {sig : TypedSignature}
    (S : TwoSortedStructure.{u} (abelianColoredSig sig)) : ℕ := by
  classical
  exact (Finset.univ.image (fun b : S.A =>
    Finset.univ.filter (fun c => sameColorRel S b c))).card

/-- Definitional equation for `colorCount`. -/
theorem colorCount_eq {sig : TypedSignature}
    (S : TwoSortedStructure.{u} (abelianColoredSig sig)) :
    colorCount S =
      (@Finset.image _ _ (Classical.decEq _)
        (fun b : S.A =>
          @Finset.filter _ (fun c => sameColorRel S b c) (Classical.decPred _) Finset.univ)
        Finset.univ).card := by
  classical
  simp only [colorCount]
  congr 1
  ext s; simp

/-- The `i`-th color class `A_i = {a ∈ A | rawColorIdx S a = i}`. -/
@[expose] def colorClass {sig : TypedSignature}
    (S : TwoSortedStructure.{u} (abelianColoredSig sig)) (i : ℕ) : Set S.A :=
  {a | rawColorIdx S a = i}

/-- Membership in `colorClass S i`. -/
@[simp] theorem mem_colorClass {sig : TypedSignature}
    (S : TwoSortedStructure.{u} (abelianColoredSig sig)) (i : ℕ) (a : S.A) :
    a ∈ colorClass S i ↔ rawColorIdx S a = i := Iff.rfl

noncomputable instance instFintypeColorClass {sig : TypedSignature}
    (S : TwoSortedStructure.{u} (abelianColoredSig sig)) (i : ℕ) :
    Fintype (colorClass S i) :=
  Fintype.ofFinite _

/-- Lift a permutation `σ` on a subset `X ⊆ A` by acting as the identity outside `X`. -/
noncomputable def extendPerm {A : Type u} {X : Set A}
    (σ : Equiv.Perm X) : Equiv.Perm A := by
  classical
  exact Equiv.Perm.ofSubtype σ

/-- A two-sorted structure `S` over `abelianColoredSig sig` has **Abelian colors** if `preord` is a
total preorder and for every color class `A_i`, `phi(S, i, j)` (`j < |A_i|`) enumerates the graphs
of permutations forming an abelian, transitive subgroup `Γ_i ≤ Sym(A_i)`. -/
structure HasAbelianColors {sig : TypedSignature}
    (S : TwoSortedStructure.{u} (abelianColoredSig sig)) : Prop where
  /-- `⪯` is reflexive. -/
  preord_refl : ∀ a : S.A, preordRel S a a
  /-- `⪯` is transitive. -/
  preord_trans : ∀ a b c : S.A, preordRel S a b → preordRel S b c → preordRel S a c
  /-- `⪯` is total. -/
  preord_total : ∀ a b : S.A, preordRel S a b ∨ preordRel S b a
  /-- For each `i < colorCount S` and `j < |A_i|`, `Φ(S, i, j)` is the graph of a permutation
  supported on `A_i` (fixing elements outside `A_i` or empty outside `A_i × A_i`). -/
  phi_perm : ∀ (i : ℕ) (hi : i < colorCount S) (j : ℕ)
      (hj : j < Fintype.card (colorClass S i)),
    ∃ σ : Equiv.Perm (colorClass S i),
      phiSlice S ⟨i, by
        have hle : colorCount S ≤ Fintype.card S.A := by
          classical
          simpa [colorCount] using Finset.card_image_le
            (s := (Finset.univ : Finset S.A))
            (f := fun b => Finset.univ.filter (fun c => sameColorRel S b c))
        omega⟩
        ⟨j, by
          have hle : Fintype.card (colorClass S i) ≤ Fintype.card S.A :=
            Fintype.card_subtype_le _
          omega⟩ = {p | ∃ (ha : p.1 ∈ colorClass S i) (hb : p.2 ∈ colorClass S i),
            σ ⟨p.1, ha⟩ = ⟨p.2, hb⟩}
  /-- For each `i < colorCount S`, the enumerated permutations form a subgroup of `Sym(A_i)`. -/
  phi_group : ∀ (i : ℕ) (hi : i < colorCount S),
    ∃ G : Subgroup (Equiv.Perm (colorClass S i)),
      (∀ σ : Equiv.Perm (colorClass S i), σ ∈ G ↔
        ∃ (j : ℕ) (hj : j < Fintype.card (colorClass S i)),
          phiSlice S ⟨i, by
            have hle : colorCount S ≤ Fintype.card S.A := by
              classical
              simpa [colorCount] using Finset.card_image_le
                (s := (Finset.univ : Finset S.A))
                (f := fun b => Finset.univ.filter (fun c => sameColorRel S b c))
            omega⟩
            ⟨j, by
              have hle : Fintype.card (colorClass S i) ≤ Fintype.card S.A :=
                Fintype.card_subtype_le _
              omega⟩ = {p | ∃ (ha : p.1 ∈ colorClass S i) (hb : p.2 ∈ colorClass S i),
                σ ⟨p.1, ha⟩ = ⟨p.2, hb⟩}) ∧
      (∀ σ τ, σ ∈ G → τ ∈ G → σ * τ = τ * σ) ∧
      (∀ x y : colorClass S i, ∃ σ ∈ G, σ x = y)
  /-- Outside valid color/group indices (`i ≥ colorCount S` or `j ≥ |A_i|`), `Φ(S, i, j)` is
  empty. -/
  phi_outside : ∀ (i j : NumSort S.A),
    (colorCount S ≤ i.val ∨ Fintype.card (colorClass S i.val) ≤ j.val) →
    phiSlice S i j = ∅

/-! ### 3. Properties of Color Classes and Abelian Color Groups -/

namespace HasAbelianColors

variable {sig : TypedSignature} {S : TwoSortedStructure.{u} (abelianColoredSig sig)}
  (hS : HasAbelianColors S)

include hS

omit hS in
/-- `colorCount S ≤ |S.A|`. -/
theorem colorCount_le_card : colorCount S ≤ Fintype.card S.A := by
  classical
  simpa [colorCount] using Finset.card_image_le (s := (Finset.univ : Finset S.A))
    (f := fun b => Finset.univ.filter (fun c => sameColorRel S b c))

/-- Every element `a` satisfies `rawColorIdx S a < colorCount S`. -/
theorem rawColorIdx_lt (a : S.A) : rawColorIdx S a < colorCount S := by
  classical
  let f : S.A → Finset S.A := fun b => Finset.univ.filter (fun c => sameColorRel S b c)
  have hsub : (Finset.univ.filter (fun b => strictPreordRel S b a)).image f ⊂
      Finset.univ.image f := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.image_subset_image (Finset.filter_subset _ _), fun heq => ?_⟩
    have hmem : f a ∈ (Finset.univ.filter (fun b => strictPreordRel S b a)).image f := by
      rw [heq]
      exact Finset.mem_image_of_mem f (Finset.mem_univ a)
    obtain ⟨b, hb, hfb⟩ := Finset.mem_image.mp hmem
    have hba : strictPreordRel S b a := (Finset.mem_filter.mp hb).2
    have ha_in : a ∈ f a := Finset.mem_filter.mpr ⟨Finset.mem_univ a,
      ⟨hS.preord_refl a, hS.preord_refl a⟩⟩
    rw [← hfb] at ha_in
    have hsame : sameColorRel S b a := (Finset.mem_filter.mp ha_in).2
    exact hba.2 hsame.2
  exact Finset.card_lt_card hsub

/-- `a ~ b` iff `a` and `b` have the same `rawColorIdx`. -/
theorem sameColorRel_iff_rawColorIdx_eq (a b : S.A) :
    sameColorRel S a b ↔ rawColorIdx S a = rawColorIdx S b := by
  classical
  let f : S.A → Finset S.A := fun x => Finset.univ.filter (fun c => sameColorRel S x c)
  constructor
  · intro hab
    have hlt : ∀ x, strictPreordRel S x a ↔ strictPreordRel S x b := fun x =>
      ⟨fun ⟨h1, h2⟩ => ⟨hS.preord_trans x a b h1 hab.1,
          fun hbx => h2 (hS.preord_trans a b x hab.1 hbx)⟩,
       fun ⟨h1, h2⟩ => ⟨hS.preord_trans x b a h1 hab.2,
          fun hax => h2 (hS.preord_trans b a x hab.2 hax)⟩⟩
    simp only [rawColorIdx, hlt]
  · intro heq
    by_contra hnot
    rcases hS.preord_total a b with hab | hba
    · have hstrict : strictPreordRel S a b := ⟨hab, fun h => hnot ⟨hab, h⟩⟩
      have hsub : (Finset.univ.filter (fun x => strictPreordRel S x a)).image f ⊂
          (Finset.univ.filter (fun x => strictPreordRel S x b)).image f := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.image_subset_image fun x hx => ?_, fun hEq => ?_⟩
        · have hx' := (Finset.mem_filter.mp hx).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ x,
            ⟨hS.preord_trans x a b hx'.1 hab,
              fun hbx => hx'.2 (hS.preord_trans a b x hab hbx)⟩⟩
        · have hmem : f a ∈ (Finset.univ.filter (fun x => strictPreordRel S x a)).image f := by
            rw [hEq]
            exact Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hstrict⟩)
          obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp hmem
          have hxa : strictPreordRel S x a := (Finset.mem_filter.mp hx).2
          have ha_in : a ∈ f a :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ a, ⟨hS.preord_refl a, hS.preord_refl a⟩⟩
          rw [← hfx] at ha_in
          exact hxa.2 (Finset.mem_filter.mp ha_in).2.2
      exact Nat.ne_of_lt (Finset.card_lt_card hsub) heq
    · have hstrict : strictPreordRel S b a := ⟨hba, fun h => hnot ⟨h, hba⟩⟩
      have hsub : (Finset.univ.filter (fun x => strictPreordRel S x b)).image f ⊂
          (Finset.univ.filter (fun x => strictPreordRel S x a)).image f := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.image_subset_image fun x hx => ?_, fun hEq => ?_⟩
        · have hx' := (Finset.mem_filter.mp hx).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ x,
            ⟨hS.preord_trans x b a hx'.1 hba,
              fun hax => hx'.2 (hS.preord_trans b a x hba hax)⟩⟩
        · have hmem : f b ∈ (Finset.univ.filter (fun x => strictPreordRel S x b)).image f := by
            rw [hEq]
            exact Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hstrict⟩)
          obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp hmem
          have hxb : strictPreordRel S x b := (Finset.mem_filter.mp hx).2
          have hb_in : b ∈ f b :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ b, ⟨hS.preord_refl b, hS.preord_refl b⟩⟩
          rw [← hfx] at hb_in
          exact hxb.2 (Finset.mem_filter.mp hb_in).2.2
      exact Nat.ne_of_gt (Finset.card_lt_card hsub) heq

/-- `a ≺ b` iff `rawColorIdx S a < rawColorIdx S b`. -/
theorem strictPreordRel_iff_rawColorIdx_lt (a b : S.A) :
    strictPreordRel S a b ↔ rawColorIdx S a < rawColorIdx S b := by
  classical
  let f : S.A → Finset S.A := fun x => Finset.univ.filter (fun c => sameColorRel S x c)
  constructor
  · intro hstrict
    have hsub : (Finset.univ.filter (fun x => strictPreordRel S x a)).image f ⊂
        (Finset.univ.filter (fun x => strictPreordRel S x b)).image f := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.image_subset_image fun x hx => ?_, fun hEq => ?_⟩
      · have hx' := (Finset.mem_filter.mp hx).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ x,
          ⟨hS.preord_trans x a b hx'.1 hstrict.1,
            fun hbx => hx'.2 (hS.preord_trans a b x hstrict.1 hbx)⟩⟩
      · have hmem : f a ∈ (Finset.univ.filter (fun x => strictPreordRel S x a)).image f := by
          rw [hEq]
          exact Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hstrict⟩)
        obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp hmem
        have hxa : strictPreordRel S x a := (Finset.mem_filter.mp hx).2
        have ha_in : a ∈ f a :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ a, ⟨hS.preord_refl a, hS.preord_refl a⟩⟩
        rw [← hfx] at ha_in
        exact hxa.2 (Finset.mem_filter.mp ha_in).2.2
    exact Finset.card_lt_card hsub
  · intro hlt
    rcases hS.preord_total a b with hab | hba
    · refine ⟨hab, fun hba => ?_⟩
      have heq := (hS.sameColorRel_iff_rawColorIdx_eq a b).mp ⟨hab, hba⟩
      omega
    · exfalso
      by_cases hab : preordRel S a b
      · have heq := (hS.sameColorRel_iff_rawColorIdx_eq a b).mp ⟨hab, hba⟩
        omega
      · have hstrict_ba : strictPreordRel S b a := ⟨hba, hab⟩
        have hlt_ba : rawColorIdx S b < rawColorIdx S a := by
          have hsub : (Finset.univ.filter (fun x => strictPreordRel S x b)).image f ⊂
              (Finset.univ.filter (fun x => strictPreordRel S x a)).image f := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.image_subset_image fun x hx => ?_, fun hEq => ?_⟩
            · have hx' := (Finset.mem_filter.mp hx).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ x,
                ⟨hS.preord_trans x b a hx'.1 hba,
                  fun hax => hx'.2 (hS.preord_trans b a x hba hax)⟩⟩
            · have hmem : f b ∈ (Finset.univ.filter (fun x => strictPreordRel S x b)).image f := by
                rw [hEq]
                exact Finset.mem_image_of_mem f
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hstrict_ba⟩)
              obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp hmem
              have hxb : strictPreordRel S x b := (Finset.mem_filter.mp hx).2
              have hb_in : b ∈ f b :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ b, ⟨hS.preord_refl b, hS.preord_refl b⟩⟩
              rw [← hfx] at hb_in
              exact hxb.2 (Finset.mem_filter.mp hb_in).2.2
          exact Finset.card_lt_card hsub
        omega

/-- Every color class `A_i` for `i < colorCount S` is nonempty. -/
theorem colorClass_nonempty {i : ℕ} (hi : i < colorCount S) :
    (colorClass S i).Nonempty := by
  classical
  let f : S.A → Finset S.A := fun x => Finset.univ.filter (fun c => sameColorRel S x c)
  -- Since `rawColorIdx` takes values in `0 .. colorCount S - 1` and its fibers are the
  -- `colorCount S` distinct equivalence classes, every `i < colorCount S` is hit.
  let img := (Finset.univ : Finset S.A).image (rawColorIdx S)
  have hinj : (Finset.univ.image f).card ≤ img.card := by
    have hcard : img.card = (Finset.univ.image f).card := by
      refine Finset.card_bij (fun k _ =>
        let a := Classical.choose (Finset.mem_image.mp (by assumption : k ∈ img))
        f a) ?_ ?_ ?_
      · intro k hk
        exact Finset.mem_image_of_mem f (Finset.mem_univ _)
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1 := Classical.choose_spec (Finset.mem_image.mp hk₁)
        have h2 := Classical.choose_spec (Finset.mem_image.mp hk₂)
        set a₁ := Classical.choose (Finset.mem_image.mp hk₁)
        set a₂ := Classical.choose (Finset.mem_image.mp hk₂)
        have ha₁_in : a₁ ∈ f a₁ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ a₁, ⟨hS.preord_refl a₁, hS.preord_refl a₁⟩⟩
        rw [heq] at ha₁_in
        have hsame : sameColorRel S a₂ a₁ := (Finset.mem_filter.mp ha₁_in).2
        rw [← h1.2, ← h2.2]
        exact ((hS.sameColorRel_iff_rawColorIdx_eq a₂ a₁).mp hsame).symm
      · intro c hc
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hc
        refine ⟨rawColorIdx S a, Finset.mem_image_of_mem _ (Finset.mem_univ a), ?_⟩
        set b := Classical.choose (Finset.mem_image.mp
          (Finset.mem_image_of_mem (rawColorIdx S) (Finset.mem_univ a)))
        have hb := (Classical.choose_spec (Finset.mem_image.mp
          (Finset.mem_image_of_mem (rawColorIdx S) (Finset.mem_univ a)))).2
        have hsame : sameColorRel S b a := (hS.sameColorRel_iff_rawColorIdx_eq b a).mpr hb
        ext x
        simp only [f, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨hS.preord_trans a b x hsame.2 h.1, hS.preord_trans x b a h.2 hsame.1⟩,
               fun h => ⟨hS.preord_trans b a x hsame.1 h.1, hS.preord_trans x a b h.2 hsame.2⟩⟩
    omega
  have hsub : img ⊆ Finset.range (colorCount S) := fun k hk => by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (hS.rawColorIdx_lt a)
  have heq : img = Finset.range (colorCount S) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_range]; exact hinj)
  have hmem : i ∈ img := by rw [heq]; exact Finset.mem_range.mpr hi
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hmem
  exact ⟨a, ha⟩

/-- The abelian color group `Γ_i ≤ Sym(A_i)` for `i < colorCount S`. -/
noncomputable def colorGroup {i : ℕ} (hi : i < colorCount S) :
    Subgroup (Equiv.Perm (colorClass S i)) :=
  (hS.phi_group i hi).choose

noncomputable instance instFintypeColorGroup {i : ℕ} (hi : i < colorCount S) :
    Fintype (hS.colorGroup hi) :=
  Fintype.ofFinite _

/-- The `j`-th permutation `γ^i_j ∈ Γ_i` enumerated by `Φ(S, i, j)`. -/
noncomputable def colorPerm {i : ℕ} (hi : i < colorCount S)
    {j : ℕ} (hj : j < Fintype.card (colorClass S i)) :
    Equiv.Perm (colorClass S i) :=
  (hS.phi_perm i hi j hj).choose

/-- `phiSlice S ci kj` is the permutation graph of `colorPerm` whenever `ci.val = i` and
`kj.val = j`. -/
theorem phiSlice_colorPerm {i : ℕ} (hi : i < colorCount S)
    {j : ℕ} (hj : j < Fintype.card (colorClass S i))
    (ci kj : NumSort S.A) (hci : ci.val = i) (hkj : kj.val = j) :
    phiSlice S ci kj =
      {p | ∃ (ha : p.1 ∈ colorClass S i) (hb : p.2 ∈ colorClass S i),
        hS.colorPerm hi hj ⟨p.1, ha⟩ = ⟨p.2, hb⟩} := by
  have h1 : ci = ⟨i, by have := colorCount_le_card (S := S); omega⟩ := Fin.ext hci
  have h2 : kj = ⟨j, by
      have := Fintype.card_subtype_le (fun a : S.A => a ∈ colorClass S i); omega⟩ :=
    Fin.ext hkj
  rw [h1, h2]
  exact (hS.phi_perm i hi j hj).choose_spec

/-- Every `γ^i_j` belongs to `Γ_i`. -/
theorem colorPerm_mem {i : ℕ} (hi : i < colorCount S)
    {j : ℕ} (hj : j < Fintype.card (colorClass S i)) :
    hS.colorPerm hi hj ∈ hS.colorGroup hi :=
  ((hS.phi_group i hi).choose_spec.1 (hS.colorPerm hi hj)).mpr
    ⟨j, hj, (hS.phi_perm i hi j hj).choose_spec⟩

/-- `Γ_i` is commutative (abelian). -/
theorem colorGroup_comm {i : ℕ} (hi : i < colorCount S)
    {σ τ : Equiv.Perm (colorClass S i)}
    (hσ : σ ∈ hS.colorGroup hi) (hτ : τ ∈ hS.colorGroup hi) : σ * τ = τ * σ :=
  (hS.phi_group i hi).choose_spec.2.1 σ τ hσ hτ

/-- `Γ_i` acts transitively on `A_i`. -/
theorem colorGroup_transitive {i : ℕ} (hi : i < colorCount S)
    (x y : colorClass S i) : ∃ σ ∈ hS.colorGroup hi, σ x = y :=
  (hS.phi_group i hi).choose_spec.2.2 x y

/-- `|Γ_i| = |A_i|`. -/
theorem card_colorGroup {i : ℕ} (hi : i < colorCount S) :
    Fintype.card (hS.colorGroup hi) = Fintype.card (colorClass S i) := by
  classical
  let : CommGroup (hS.colorGroup hi) :=
    { (inferInstance : Group (hS.colorGroup hi)) with
      mul_comm := fun ⟨σ, hσ⟩ ⟨τ, hτ⟩ => Subtype.ext (hS.colorGroup_comm hi hσ hτ) }
  let : MulAction (hS.colorGroup hi) (colorClass S i) :=
    { smul := fun g x => g.val x
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  have : FaithfulSMul (hS.colorGroup hi) (colorClass S i) :=
    ⟨fun {g₁ g₂} h => Subtype.ext (Equiv.ext fun x => h x)⟩
  have : MulAction.IsPretransitive (hS.colorGroup hi) (colorClass S i) :=
    ⟨fun x y => by
      obtain ⟨σ, hσ, hxy⟩ := hS.colorGroup_transitive hi x y
      exact ⟨⟨σ, hσ⟩, hxy⟩⟩
  have hne : Nonempty (colorClass S i) := by
    obtain ⟨a, ha⟩ := hS.colorClass_nonempty hi
    exact ⟨⟨a, ha⟩⟩
  exact card_eq_of_commGroup_faithful_transitive hne

/-- The map `j ↦ γ^i_j` is a bijection `Fin |A_i| ≃ Γ_i`. -/
theorem colorPerm_bijective {i : ℕ} (hi : i < colorCount S) :
    Function.Bijective (fun j : Fin (Fintype.card (colorClass S i)) =>
      (⟨hS.colorPerm hi j.isLt, hS.colorPerm_mem hi j.isLt⟩ : hS.colorGroup hi)) := by
  have hsurj : Function.Surjective (fun j : Fin (Fintype.card (colorClass S i)) =>
      (⟨hS.colorPerm hi j.isLt, hS.colorPerm_mem hi j.isLt⟩ : hS.colorGroup hi)) := by
    rintro ⟨σ, hσ⟩
    obtain ⟨j, hj, hslice⟩ := ((hS.phi_group i hi).choose_spec.1 σ).mp hσ
    refine ⟨⟨j, hj⟩, Subtype.ext ?_⟩
    have hperm := (hS.phi_perm i hi j hj).choose_spec
    have heq := hperm.symm.trans hslice
    ext ⟨x, hx⟩
    have hmem : (x, (σ ⟨x, hx⟩).val) ∈
        {p : S.A × S.A | ∃ (ha : p.1 ∈ colorClass S i) (hb : p.2 ∈ colorClass S i),
          σ ⟨p.1, ha⟩ = ⟨p.2, hb⟩} := ⟨hx, (σ ⟨x, hx⟩).property, rfl⟩
    rw [← heq] at hmem
    obtain ⟨_, _, h⟩ := hmem
    exact congrArg Subtype.val h
  have hcard : Fintype.card (Fin (Fintype.card (colorClass S i))) =
      Fintype.card (hS.colorGroup hi) := by
    rw [Fintype.card_fin, hS.card_colorGroup hi]
  exact ⟨(Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, hcard⟩ |>.1, hsurj⟩

/-- Offset `∑_{k < i} |A_k|` giving the starting index of `A_i^<` inside `Fin |A|`. -/
@[expose] noncomputable def colorOffset (_ : HasAbelianColors S) (i : ℕ) : ℕ :=
  (Finset.range i).sum (fun k => Fintype.card (colorClass S k))

/-- Sum of all color-class cardinalities equals `|A|`. -/
theorem sum_card_colorClass :
    (Finset.range (colorCount S)).sum (fun k => Fintype.card (colorClass S k)) =
      Fintype.card S.A := by
  classical
  have h := Fintype.card_sigma (α := fun k : Fin (colorCount S) => colorClass S k.val)
  rw [Finset.sum_range]
  have heq : (Σ k : Fin (colorCount S), colorClass S k.val) ≃ S.A :=
    { toFun := fun p => p.2.val
      invFun := fun a => ⟨⟨rawColorIdx S a, hS.rawColorIdx_lt a⟩, ⟨a, rfl⟩⟩
      left_inv := fun ⟨⟨k, hk⟩, ⟨a, ha⟩⟩ => by
        dsimp only
        have hka : (⟨rawColorIdx S a, hS.rawColorIdx_lt a⟩ : Fin (colorCount S)) = ⟨k, hk⟩ :=
          Fin.ext ha
        refine Sigma.ext hka ?_
        cases ha; exact HEq.rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_congr heq, h]

/-- `colorOffset S i + |A_i| ≤ |A|` for `i < colorCount S`. -/
theorem colorOffset_add_card_le {i : ℕ} (hi : i < colorCount S) :
    hS.colorOffset i + Fintype.card (colorClass S i) ≤ Fintype.card S.A := by
  rw [← hS.sum_card_colorClass]
  simp only [colorOffset]
  have hsub : insert i (Finset.range i) ⊆ Finset.range (colorCount S) := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact Finset.mem_range.mpr hi
    · exact Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans hi)
  have hdisj : i ∉ Finset.range i := by simp
  have := Finset.sum_le_sum_of_subset (f := fun k => Fintype.card (colorClass S k)) hsub
  rw [Finset.sum_insert hdisj, Nat.add_comm] at this
  exact this

/-- The local canonical ordering `map^i_a : A_i ≃ Fin |A_i|` sending `γ^i_j(a)` to `j`. -/
noncomputable def localIndexMap {i : ℕ} (hi : i < colorCount S) (a : colorClass S i) :
    colorClass S i ≃ Fin (Fintype.card (colorClass S i)) := by
  classical
  let _ : CommGroup (hS.colorGroup hi) :=
    { (inferInstance : Group (hS.colorGroup hi)) with
      mul_comm := fun ⟨σ, hσ⟩ ⟨τ, hτ⟩ => Subtype.ext (hS.colorGroup_comm hi hσ hτ) }
  let _ : MulAction (hS.colorGroup hi) (colorClass S i) :=
    { smul := fun g x => g.val x
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  have _ : FaithfulSMul (hS.colorGroup hi) (colorClass S i) :=
    ⟨fun {g₁ g₂} h => Subtype.ext (Equiv.ext fun x => h x)⟩
  have _ : MulAction.IsPretransitive (hS.colorGroup hi) (colorClass S i) :=
    ⟨fun x y => by
      obtain ⟨σ, hσ, hxy⟩ := hS.colorGroup_transitive hi x y
      exact ⟨⟨σ, hσ⟩, hxy⟩⟩
  exact (orbitEquivOfCommGroup (G := hS.colorGroup hi) a).symm.trans
    (Equiv.ofBijective _ (hS.colorPerm_bijective hi)).symm

/-- Defining property of `localIndexMap`: `localIndexMap a b = j ↔ γ^i_j a = b`. -/
theorem localIndexMap_eq_iff {i : ℕ} (hi : i < colorCount S)
    (a b : colorClass S i) (j : Fin (Fintype.card (colorClass S i))) :
    hS.localIndexMap hi a b = j ↔ hS.colorPerm hi j.isLt a = b := by
  simp only [localIndexMap, Equiv.trans_apply]
  constructor
  · intro h
    have h1 := (Equiv.ofBijective _ (hS.colorPerm_bijective hi)).symm_apply_eq.mp h
    exact (Equiv.symm_apply_eq _).mp h1 |> fun h2 => h2.symm
  · intro h
    apply (Equiv.ofBijective _ (hS.colorPerm_bijective hi)).symm_apply_eq.mpr
    exact (Equiv.symm_apply_eq _).mpr h.symm

/-- The local ordering `map^i_a : A_i → Fin |A|` taking values in
`[colorOffset i, colorOffset i + |A_i|)`. -/
@[expose] noncomputable def localMap {i : ℕ} (hi : i < colorCount S) (a : colorClass S i)
    (b : colorClass S i) : Fin (Fintype.card S.A) :=
  ⟨hS.colorOffset i + (hS.localIndexMap hi a b).val,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hS.localIndexMap hi a b).isLt _)
      (hS.colorOffset_add_card_le hi)⟩

/-- Value formula for `localMap`. -/
theorem localMap_val {i : ℕ} (hi : i < colorCount S) (a b : colorClass S i) :
    (hS.localMap hi a b).val = hS.colorOffset i + (hS.localIndexMap hi a b).val := rfl

/-- `colorOffset 0 = 0`. -/
@[simp] theorem colorOffset_zero : hS.colorOffset 0 = 0 := rfl

/-- Sum formula for `colorOffset`. -/
theorem colorOffset_eq_sum (i : ℕ) :
    hS.colorOffset i = ∑ k ∈ Finset.range i, Fintype.card (colorClass S k) := rfl

/-- Lemma `lem:OAi_coset`: precomposing `localMap a` by `γ ∈ Γ_i` yields `localMap (γ⁻¹ a)`. -/
theorem localMap_comp_colorGroup {i : ℕ} (hi : i < colorCount S) (a : colorClass S i)
    (γ : Equiv.Perm (colorClass S i)) (hγ : γ ∈ hS.colorGroup hi) (b : colorClass S i) :
    hS.localMap hi a (γ b) = hS.localMap hi (γ⁻¹ a) b := by
  simp only [localMap, Fin.mk.injEq, Nat.add_left_cancel_iff]
  apply congrArg Fin.val
  rw [localIndexMap_eq_iff]
  have h1 : hS.colorPerm hi (hS.localIndexMap hi (γ⁻¹ a) b).isLt (γ⁻¹ a) = b :=
    (hS.localIndexMap_eq_iff hi (γ⁻¹ a) b _).mp rfl
  have hcomm := hS.colorGroup_comm hi hγ (hS.colorPerm_mem hi
    (hS.localIndexMap hi (γ⁻¹ a) b).isLt)
  calc hS.colorPerm hi (hS.localIndexMap hi (γ⁻¹ a) b).isLt a
      = (hS.colorPerm hi (hS.localIndexMap hi (γ⁻¹ a) b).isLt * γ) (γ⁻¹ a) := by simp
    _ = (γ * hS.colorPerm hi (hS.localIndexMap hi (γ⁻¹ a) b).isLt) (γ⁻¹ a) := by rw [← hcomm]
    _ = γ b := by simp only [Equiv.Perm.mul_apply, h1]

/-- Lemma `lem:OAi_can_Phi`: for any `a, b ∈ A_i`, `localMap a` and `localMap b` induce the same
conjugation action on `Γ_i`, hence canonize `Φ(S, i, ·)`. -/
theorem localMap_canonizes_phi {i : ℕ} (hi : i < colorCount S) (a b : colorClass S i)
    (γ : Equiv.Perm (colorClass S i)) (hγ : γ ∈ hS.colorGroup hi) (x : colorClass S i) :
    hS.localMap hi a (γ ((hS.localIndexMap hi a).symm (hS.localIndexMap hi b x))) =
      hS.localMap hi b (γ x) := by
  -- Both sides equal `localMap b (γ x)` because `(localIndexMap a)⁻¹ ∘ localIndexMap b ∈ Γ_i`
  -- commutes with `γ`.
  obtain ⟨δ, hδ, hba⟩ := hS.colorGroup_transitive hi b a
  have hswap : ∀ y, hS.localIndexMap hi a y = hS.localIndexMap hi b (δ⁻¹ y) := by
    intro y
    have h2 := hS.localMap_comp_colorGroup hi a δ hδ (δ⁻¹ y)
    simp only [localMap, Fin.mk.injEq, Nat.add_left_cancel_iff] at h2
    have hδy : δ (δ⁻¹ y) = y := Equiv.apply_symm_apply δ y
    rw [hδy] at h2
    have hinv : δ⁻¹ a = b := by rw [← hba]; exact Equiv.symm_apply_apply δ b
    rw [hinv] at h2
    exact Fin.ext h2
  have hsym : (hS.localIndexMap hi a).symm (hS.localIndexMap hi b x) = δ x := by
    apply (hS.localIndexMap hi a).injective
    rw [Equiv.apply_symm_apply, hswap]
    simp
  rw [hsym]
  have hcomm := hS.colorGroup_comm hi hγ hδ
  change hS.localMap hi a ((γ * δ) x) = _
  rw [hcomm]
  change hS.localMap hi a (δ (γ x)) = _
  rw [hS.localMap_comp_colorGroup hi a δ hδ (γ x)]
  have hinv : δ⁻¹ a = b := by rw [← hba]; simp
  rw [hinv]

end HasAbelianColors

/-! ### 4. Relative Encodings and Labeling Cosets -/

/-- The relative encoding `R^σ` of a binary relation `E ⊆ A × A` along a bijection
`σ : A ≃ Fin |A|`. -/
@[expose] def relEncoding {A : Type u} [Fintype A] (E : Set (A × A)) (σ : A ≃ Fin (Fintype.card A))
  :
    Set (Fin (Fintype.card A) × Fin (Fintype.card A)) :=
  {p | (σ.symm p.1, σ.symm p.2) ∈ E}

/-- A set `C` of orderings canonizes `E` if all `σ, τ ∈ C` produce the same encoding `E^σ`. -/
@[expose] def CanonizesRel {A : Type u} [Fintype A] (C : Set (A ≃ Fin (Fintype.card A)))
    (E : Set (A × A)) : Prop :=
  ∀ σ ∈ C, ∀ τ ∈ C, relEncoding E σ = relEncoding E τ

/-- A labeling coset `σ Λ = {σ ∘ γ | γ ∈ Λ}` for a bijection `σ : A ≃ Fin |A|` and a subgroup
`Λ ≤ Sym(A)`. -/
@[expose] def LabelingCoset {A : Type u} [Fintype A] (σ : A ≃ Fin (Fintype.card A))
    (Λ : Subgroup (Equiv.Perm A)) : Set (A ≃ Fin (Fintype.card A)) :=
  {τ | ∃ γ ∈ Λ, τ = γ.trans σ}

/-- Two orderings lie in the same labeling coset `σ Λ` iff `τ ∘ σ⁻¹` (Wait: `σ⁻¹ ∘ τ ∈ Λ`). -/
theorem mem_labelingCoset_iff {A : Type u} [Fintype A] (σ τ : A ≃ Fin (Fintype.card A))
    (Λ : Subgroup (Equiv.Perm A)) :
    τ ∈ LabelingCoset σ Λ ↔ τ.trans σ.symm ∈ Λ := by
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    have heq : (γ.trans σ).trans σ.symm = γ := by ext x; simp
    rwa [heq]
  · intro h
    refine ⟨τ.trans σ.symm, h, ?_⟩
    ext x; simp

/-- Lemma (L998): the intersection of two labeling cosets `σ Λ` and `τ Λ'` is either empty or
equals `ρ (Λ ∩ Λ')` for any `ρ ∈ σ Λ ∩ τ Λ'`. -/
theorem labelingCoset_inter {A : Type u} [Fintype A]
    (σ τ : A ≃ Fin (Fintype.card A)) (Λ Λ' : Subgroup (Equiv.Perm A))
    {ρ : A ≃ Fin (Fintype.card A)} (hρ : ρ ∈ LabelingCoset σ Λ ∩ LabelingCoset τ Λ') :
    LabelingCoset σ Λ ∩ LabelingCoset τ Λ' = LabelingCoset ρ (Λ ⊓ Λ') := by
  have h1 : LabelingCoset σ Λ = LabelingCoset ρ Λ := by
    ext π
    simp only [mem_labelingCoset_iff]
    have hρ1 : ρ.trans σ.symm ∈ Λ := (mem_labelingCoset_iff σ ρ Λ).mp hρ.1
    constructor
    · intro hπ
      have : π.trans ρ.symm = (ρ.trans σ.symm)⁻¹ * (π.trans σ.symm) := by
        ext x; simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
      rw [this]; exact Λ.mul_mem (Λ.inv_mem hρ1) hπ
    · intro hπ
      have : π.trans σ.symm = (ρ.trans σ.symm) * (π.trans ρ.symm) := by
        ext x; simp [Equiv.Perm.mul_apply]
      rw [this]; exact Λ.mul_mem hρ1 hπ
  have h2 : LabelingCoset τ Λ' = LabelingCoset ρ Λ' := by
    ext π
    simp only [mem_labelingCoset_iff]
    have hρ2 : ρ.trans τ.symm ∈ Λ' := (mem_labelingCoset_iff τ ρ Λ').mp hρ.2
    constructor
    · intro hπ
      have : π.trans ρ.symm = (ρ.trans τ.symm)⁻¹ * (π.trans τ.symm) := by
        ext x; simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
      rw [this]; exact Λ'.mul_mem (Λ'.inv_mem hρ2) hπ
    · intro hπ
      have : π.trans τ.symm = (ρ.trans τ.symm) * (π.trans ρ.symm) := by
        ext x; simp [Equiv.Perm.mul_apply]
      rw [this]; exact Λ'.mul_mem hρ2 hπ
  rw [h1, h2]
  ext π
  simp only [Set.mem_inter_iff, mem_labelingCoset_iff, Subgroup.mem_inf]

end PaperLib.FiniteModelTheory
