/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.UpperLower.NoetherianPoset

/-!
# Complete Lattice Structure, Disjointness, Meets, and Functoriality on Birkhoff Poset Ideals

This module extends the join-semilattice and order-theoretic foundations of `Order.PosetIdeal`
from `PaperLib.Order.UpperLower.NoetherianPoset` to a complete lattice when the underlying
preorder has a least element `⊥`, establishes principal-ideal characterizations of disjointness and
greatest lower bounds, constructs the covariant pushforward `Order.PosetIdeal.mapMonotone` along
monotone maps, and records separating witnesses on `Bool × Bool`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `Order.PosetIdeal.instMin`, `Order.PosetIdeal.instSemilatticeInf`,
  `Order.PosetIdeal.instInfSet`: binary and arbitrary intersections on `Order.PosetIdeal P` when
  `P` has a least element `⊥`.
* `Order.PosetIdeal.instSupSet`, `Order.PosetIdeal.instCompleteLattice`: arbitrary suprema
  `Set.Iic ⊥ ∪ ⋃ I ∈ S, (I : Set P)` and the resulting complete lattice structure extending
  `instSemilatticeSup`, `instOrderTop`, and `instOrderBot` without typeclass diamonds.
* `Order.PosetIdeal.mapMonotone`: covariant pushforward `PosetIdeal P →o PosetIdeal Q` along a
  monotone map `f : P → Q`, sending `I` to `⋃ i ∈ I, Set.Iic (f i)`.

## Main results

* `Order.PosetIdeal.bot_mem`, `Order.PosetIdeal.coe_inf`, `Order.PosetIdeal.coe_sInf`,
  `Order.PosetIdeal.coe_iInf`, `Order.PosetIdeal.coe_sSup`,
  `Order.PosetIdeal.coe_sSup_of_nonempty`, `Order.PosetIdeal.iSup_eq_posetIdeal_iSup`,
  `Order.PosetIdeal.coe_iSup_lattice`: carrier, membership, and `LowerSet` formulas for binary
  and arbitrary meets and joins on bounded-below preorders, identifying nonempty indexed joins
  with `Order.PosetIdeal.iSup`.
* `Order.PosetIdeal.disjoint_principal_iff`, `Order.PosetIdeal.principal_inf`,
  `Order.PosetIdeal.isGLB_iff_coe_principal_eq_biInter`,
  `Order.PosetIdeal.isGLB_iff_principal_eq_sInf`,
  `Order.PosetIdeal.isGLB_range_iff_principal_eq_iInf`: principal-ideal characterizations of
  order-theoretic disjointness, binary meets, and arbitrary greatest lower bounds.
* `Order.PosetIdeal.mapMonotone_principal`, `Order.PosetIdeal.mapMonotone_id`,
  `Order.PosetIdeal.mapMonotone_comp`, `Order.PosetIdeal.mapMonotone_sup`,
  `Order.PosetIdeal.mapMonotone_iSup`, `Order.PosetIdeal.mapMonotone_mono`: functoriality,
  principal-ideal preservation, join preservation, and pointwise monotonicity of `mapMonotone`.
* `Order.PosetIdeal.nonempty_completeLattice_boolProd`,
  `Order.PosetIdeal.disjoint_principal_boolProd`, `Order.PosetIdeal.principal_inf_boolProd`,
  `Order.PosetIdeal.not_mem_sup_principal_boolProd`,
  `Order.PosetIdeal.principal_sup_ne_boolProd`: positive and negative witnesses on `Bool × Bool`
  illustrating disjointness, meet preservation, and failure of binary join preservation for
  principal ideals.

## References

* G. Birkhoff, *Rings of sets*, Duke Math. J. **3** (1937), 443–454,
  `doi:10.1215/s0012-7094-37-00334-x`.
* G. Birkhoff, *Lattice Theory*, Amer. Math. Soc. Colloq. Publ., vol. **25**, American
  Mathematical Society, 1940.
* G. Higman, *Ordering by divisibility in abstract algebras*, Proc. London Math. Soc. (3) **2**
  (1952), 326–336, `doi:10.1112/plms/s3-2.1.326`.
* B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, 2002, `doi:10.1017/cbo9780511809088`, ISBN 0-521-78451-4.
* G. Grätzer, *Lattice Theory: Foundation*, Springer, Basel, 2011,
  `doi:10.1007/978-3-0348-0018-1`, ISBN 978-3-0348-0018-1.
* Michal Botur, Ivan Chajda, Helmut Länger, *Orthogonal adjointness in posets with $0$*,
  arXiv:2608.29732 (2026) (source licensed under CC BY 4.0).
-/

public section

open Set

namespace Order.PosetIdeal

/-! ### Meet-semilattice and arbitrary infima on bounded-below preorders -/

section LEOrderBot

variable {P : Type*} [LE P] [OrderBot P]

/-- Every Birkhoff poset ideal `I : Order.PosetIdeal P` contains `⊥` whenever `P` has a least
element `⊥`. -/
@[simp] lemma bot_mem (I : PosetIdeal P) : ⊥ ∈ I :=
  let ⟨_, hx⟩ := I.nonempty
  I.mem_of_le bot_le hx

/-- Binary intersection equips `Order.PosetIdeal P` with a meet operation when `P` has `⊥`. -/
instance instMin : Min (PosetIdeal P) where
  min I J := ⟨I.toLowerSet ⊓ J.toLowerSet, ⟨⊥, I.bot_mem, J.bot_mem⟩⟩

/-- Definitional unfolding of binary meet on `Order.PosetIdeal P`. -/
lemma inf_def (I J : PosetIdeal P) :
    I ⊓ J = ⟨I.toLowerSet ⊓ J.toLowerSet, ⟨⊥, I.bot_mem, J.bot_mem⟩⟩ := rfl

@[simp, norm_cast, grind =] lemma coe_inf (I J : PosetIdeal P) :
    (↑(I ⊓ J) : Set P) = (I : Set P) ∩ J := rfl

@[simp, grind =] lemma mem_inf_iff {I J : PosetIdeal P} {x : P} :
    x ∈ I ⊓ J ↔ x ∈ I ∧ x ∈ J := Iff.rfl

@[simp] lemma toLowerSet_inf (I J : PosetIdeal P) :
    (I ⊓ J).toLowerSet = I.toLowerSet ⊓ J.toLowerSet := rfl

/-- `Order.PosetIdeal P` forms a meet-semilattice under subset inclusion and binary intersection
whenever `P` has a least element `⊥`. -/
instance instSemilatticeInf : SemilatticeInf (PosetIdeal P) where
  __ := instPartialOrder
  inf := Min.min
  inf_le_left _ _ := inter_subset_left
  inf_le_right _ _ := inter_subset_right
  le_inf _ _ _ h₁ h₂ := subset_inter h₁ h₂

/-- Arbitrary intersection equips `Order.PosetIdeal P` with an `InfSet` operation when `P` has
a least element `⊥`. -/
instance instInfSet : InfSet (PosetIdeal P) where
  sInf S :=
    ⟨⟨⋂ I ∈ S, (I : Set P), isLowerSet_iInter₂ fun I _ ↦ I.isLowerSet⟩,
      ⟨⊥, mem_iInter₂.mpr fun I _ ↦ I.bot_mem⟩⟩

/-- Definitional unfolding of `sInf` on `Order.PosetIdeal P`. -/
lemma sInf_def (S : Set (PosetIdeal P)) :
    sInf S =
      ⟨⟨⋂ I ∈ S, (I : Set P), isLowerSet_iInter₂ fun I _ ↦ I.isLowerSet⟩,
        ⟨⊥, mem_iInter₂.mpr fun I _ ↦ I.bot_mem⟩⟩ := rfl

@[simp, norm_cast, grind =] lemma coe_sInf (S : Set (PosetIdeal P)) :
    (↑(sInf S) : Set P) = ⋂ I ∈ S, (I : Set P) := rfl

@[simp, grind =] lemma mem_sInf_iff {S : Set (PosetIdeal P)} {x : P} :
    x ∈ sInf S ↔ ∀ I ∈ S, x ∈ I := mem_iInter₂

@[simp] lemma toLowerSet_sInf (S : Set (PosetIdeal P)) :
    (sInf S).toLowerSet = ⨅ I ∈ S, I.toLowerSet :=
  SetLike.coe_injective <| by
    rw [coe_toLowerSet, coe_sInf, LowerSet.coe_iInf₂]
    rfl

end LEOrderBot

/-! ### Arbitrary suprema and complete lattice structure on bounded-below preorders -/

section PreorderOrderBot

variable {P : Type*} [Preorder P] [OrderBot P]

/-- Arbitrary supremum on `Order.PosetIdeal P` for a preorder with `⊥`, defined as
`Set.Iic ⊥ ∪ ⋃ I ∈ S, (I : Set P)` so that the empty supremum equals `principal ⊥ = ⊥`. -/
instance instSupSet : SupSet (PosetIdeal P) where
  sSup S :=
    ⟨⟨Set.Iic (⊥ : P) ∪ ⋃ I ∈ S, (I : Set P),
        (IsLowerSet.Iic (⊥ : P)).union (isLowerSet_iUnion₂ fun I _ ↦ I.isLowerSet)⟩,
      ⟨⊥, Or.inl le_rfl⟩⟩

/-- Definitional unfolding of `sSup` on `Order.PosetIdeal P`. -/
lemma sSup_def (S : Set (PosetIdeal P)) :
    sSup S =
      ⟨⟨Set.Iic (⊥ : P) ∪ ⋃ I ∈ S, (I : Set P),
          (IsLowerSet.Iic (⊥ : P)).union (isLowerSet_iUnion₂ fun I _ ↦ I.isLowerSet)⟩,
        ⟨⊥, Or.inl le_rfl⟩⟩ := rfl

@[simp, norm_cast] lemma coe_sSup (S : Set (PosetIdeal P)) :
    (↑(sSup S) : Set P) = Set.Iic (⊥ : P) ∪ ⋃ I ∈ S, (I : Set P) := rfl

@[simp, grind =] lemma mem_sSup_iff {S : Set (PosetIdeal P)} {x : P} :
    x ∈ sSup S ↔ x ≤ ⊥ ∨ ∃ I ∈ S, x ∈ I := by
  rw [← SetLike.mem_coe, coe_sSup]
  simp only [mem_union, mem_Iic, mem_iUnion₂, exists_prop, SetLike.mem_coe]

/-- For any nonempty set `S : Set (Order.PosetIdeal P)`, the bottom cone `Set.Iic ⊥` is already
contained in every member of `S`, so `(sSup S : Set P)` reduces to `⋃ I ∈ S, (I : Set P)`. -/
theorem coe_sSup_of_nonempty {S : Set (PosetIdeal P)} (hS : S.Nonempty) :
    (↑(sSup S) : Set P) = ⋃ I ∈ S, (I : Set P) := by
  rw [coe_sSup, union_eq_right]
  obtain ⟨I, hI⟩ := hS
  intro x hx
  exact mem_biUnion hI (I.mem_of_le hx I.bot_mem)

/-- Membership in `sSup S` for a nonempty family `S : Set (Order.PosetIdeal P)`. -/
theorem mem_sSup_iff_of_nonempty {S : Set (PosetIdeal P)} (hS : S.Nonempty) {x : P} :
    x ∈ sSup S ↔ ∃ I ∈ S, x ∈ I := by
  rw [← SetLike.mem_coe, coe_sSup_of_nonempty hS]
  simp only [mem_iUnion₂, exists_prop, SetLike.mem_coe]

@[simp] lemma toLowerSet_sSup (S : Set (PosetIdeal P)) :
    (sSup S).toLowerSet = LowerSet.Iic (⊥ : P) ⊔ ⨆ I ∈ S, I.toLowerSet :=
  SetLike.coe_injective <| by
    rw [coe_toLowerSet, coe_sSup, LowerSet.coe_sup, LowerSet.coe_Iic, LowerSet.coe_iSup₂]
    rfl

/-- Complete lattice structure on `Order.PosetIdeal P` for any preorder `P` with `⊥`, extending
`instSemilatticeSup`, `instSemilatticeInf`, `instOrderTop`, and `instOrderBot` without
typeclass diamonds. -/
instance instCompleteLattice : CompleteLattice (PosetIdeal P) where
  __ := instSemilatticeSup
  __ := instSemilatticeInf
  __ := instOrderTop
  __ := instOrderBot
  __ := instSupSet
  __ := instInfSet
  isLUB_sSup S :=
    ⟨fun _ hI _ hx ↦ Or.inr (mem_biUnion hI hx),
      fun J hJ _ hx ↦ by
        rcases mem_sSup_iff.mp hx with hxbot | ⟨I, hI, hxI⟩
        · exact J.mem_of_le hxbot J.bot_mem
        · exact hJ hI hxI⟩
  isGLB_sInf S :=
    ⟨fun I hI _ hx ↦ mem_sInf_iff.mp hx I hI,
      fun _ hJ _ hx ↦ mem_sInf_iff.mpr fun I hI ↦ hJ hI hx⟩

private example : (instCompleteLattice (P := P)).toSemilatticeSup = instSemilatticeSup := rfl

private example : (instCompleteLattice (P := P)).toSemilatticeInf = instSemilatticeInf := rfl

private example : (instCompleteLattice (P := P)).toOrderTop = instOrderTop := rfl

private example : (instCompleteLattice (P := P)).toOrderBot = instOrderBot := rfl

@[simp, norm_cast, grind =] lemma coe_iInf {ι : Sort*} (f : ι → PosetIdeal P) :
    (↑(⨅ i, f i) : Set P) = ⋂ i, (f i : Set P) := by
  rw [iInf, coe_sInf, biInter_range]

@[simp, grind =] lemma mem_iInf_iff {ι : Sort*} {f : ι → PosetIdeal P} {x : P} :
    x ∈ ⨅ i, f i ↔ ∀ i, x ∈ f i := by
  rw [← SetLike.mem_coe, coe_iInf, mem_iInter]
  rfl

@[simp] lemma toLowerSet_iInf {ι : Sort*} (f : ι → PosetIdeal P) :
    (⨅ i, f i).toLowerSet = ⨅ i, (f i).toLowerSet :=
  SetLike.coe_injective <| by
    rw [coe_toLowerSet, coe_iInf, LowerSet.coe_iInf]
    rfl

/-- On a preorder with `⊥`, the complete-lattice indexed supremum `⨆ i, f i` agrees with
`Order.PosetIdeal.iSup f` whenever the index type `ι` is nonempty. -/
theorem iSup_eq_posetIdeal_iSup {ι : Sort*} [Nonempty ι] (f : ι → PosetIdeal P) :
    (⨆ i, f i) = PosetIdeal.iSup f :=
  le_antisymm (iSup_le fun i ↦ PosetIdeal.le_iSup f i)
    (PosetIdeal.iSup_le_iff.mpr fun i ↦ _root_.le_iSup f i)

/-- Underlying set of the complete-lattice indexed supremum `⨆ i, f i` on `Order.PosetIdeal P`. -/
theorem coe_iSup_lattice {ι : Sort*} (f : ι → PosetIdeal P) :
    (↑(⨆ i, f i) : Set P) = Set.Iic (⊥ : P) ∪ ⋃ i, (f i : Set P) := by
  by_cases hne : Nonempty ι
  · rw [iSup_eq_posetIdeal_iSup, PosetIdeal.coe_iSup, eq_comm, union_eq_right]
    obtain ⟨i⟩ := hne
    exact fun x hx ↦ mem_iUnion.mpr ⟨i, (f i).mem_of_le hx (f i).bot_mem⟩
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    rw [iSup_of_empty', sSup_empty, iUnion_of_empty, union_empty, bot_eq_principal_bot,
      coe_principal]

/-- Membership criterion for the complete-lattice indexed supremum `⨆ i, f i` on
`Order.PosetIdeal P`. -/
theorem mem_iSup_lattice_iff {ι : Sort*} {f : ι → PosetIdeal P} {x : P} :
    x ∈ (⨆ i, f i) ↔ x ≤ ⊥ ∨ ∃ i, x ∈ f i := by
  rw [← SetLike.mem_coe, coe_iSup_lattice]
  simp only [mem_union, mem_Iic, mem_iUnion, SetLike.mem_coe]

end PreorderOrderBot

/-! ### Principal ideals, disjointness, and greatest lower bounds -/

section PrincipalDisjoint

variable {P : Type*} [PartialOrder P] [OrderBot P]

/-- Two principal poset ideals `principal a` and `principal b` are disjoint in `Order.PosetIdeal P`
if and only if `a` and `b` are disjoint in `P`. -/
theorem disjoint_principal_iff {a b : P} :
    Disjoint (principal a) (principal b) ↔ Disjoint a b := by
  constructor
  · intro h x hxa hxb
    have hle : principal x ≤ ⊥ := h (principal_mono hxa) (principal_mono hxb)
    exact mem_principal_iff.mp (hle (mem_principal_self x))
  · intro h I hIa hIb x hx
    exact h (hIa hx) (hIb hx)

end PrincipalDisjoint

section PrincipalMeet

variable {P : Type*} [SemilatticeInf P] [OrderBot P]

/-- Principal ideals preserve binary meets on any meet-semilattice with `⊥`. -/
@[simp] theorem principal_inf (a b : P) :
    principal (a ⊓ b) = principal a ⊓ principal b := by
  ext x
  simp only [mem_principal_iff, mem_inf_iff, le_inf_iff]

end PrincipalMeet

section PrincipalGLB

variable {P : Type*} [Preorder P]

/-- An element `a : P` is a greatest lower bound of `S : Set P` if and only if the carrier of
`principal a` equals the intersection `⋂ b ∈ S, (principal b : Set P)`. -/
theorem isGLB_iff_coe_principal_eq_biInter {S : Set P} {a : P} :
    IsGLB S a ↔ (principal a : Set P) = ⋂ b ∈ S, (principal b : Set P) := by
  rw [isGLB_iff_le_iff, Set.ext_iff]
  simp only [coe_principal, mem_Iic, mem_iInter, lowerBounds, mem_ofPred_eq]

section OrderBotGLB

variable [OrderBot P]

/-- In a preorder with `⊥`, `a : P` is a greatest lower bound of `S : Set P` if and only if
`principal a = sInf (principal '' S)`. -/
theorem isGLB_iff_principal_eq_sInf {S : Set P} {a : P} :
    IsGLB S a ↔ principal a = sInf (principal '' S) := by
  rw [← SetLike.coe_set_eq (p := principal a) (q := sInf (principal '' S)), coe_sInf,
    biInter_image, isGLB_iff_coe_principal_eq_biInter]

/-- In a preorder with `⊥`, `a : P` is a greatest lower bound of `Set.range f` if and only if
`principal a = ⨅ i, principal (f i)`. -/
theorem isGLB_range_iff_principal_eq_iInf {ι : Sort*} {f : ι → P} {a : P} :
    IsGLB (Set.range f) a ↔ principal a = ⨅ i, principal (f i) := by
  rw [← SetLike.coe_set_eq (p := principal a) (q := ⨅ i, principal (f i)), coe_iInf,
    isGLB_iff_coe_principal_eq_biInter, biInter_range]

end OrderBotGLB

end PrincipalGLB

/-! ### Functorial pushforward along monotone maps -/

section MapMonotone

variable {P Q R : Type*} [Preorder P] [Preorder Q] [Preorder R]

/-- Covariant pushforward of Birkhoff poset ideals along a monotone map `f : P → Q`, sending `I`
to the lower closure `⋃ i ∈ I, Set.Iic (f i)`. -/
def mapMonotone {f : P → Q} (_hf : Monotone f) : PosetIdeal P →o PosetIdeal Q where
  toFun I :=
    ofSet (⋃ i ∈ I, Set.Iic (f i)) (isLowerSet_iUnion₂ fun i _ ↦ IsLowerSet.Iic (f i))
      (let ⟨i, hi⟩ := I.nonempty; ⟨f i, mem_biUnion hi le_rfl⟩)
  monotone' _ _ h _ hx := by
    rcases mem_iUnion₂.mp hx with ⟨i, hi, hxi⟩
    exact mem_biUnion (h hi) hxi

/-- Definitional unfolding of `Order.PosetIdeal.mapMonotone`. -/
lemma mapMonotone_def {f : P → Q} (hf : Monotone f) :
    mapMonotone hf =
      ⟨fun I ↦ ofSet (⋃ i ∈ I, Set.Iic (f i))
          (isLowerSet_iUnion₂ fun i _ ↦ IsLowerSet.Iic (f i))
          (let ⟨i, hi⟩ := I.nonempty; ⟨f i, mem_biUnion hi le_rfl⟩),
        fun _ _ h _ hx ↦ by
          rcases mem_iUnion₂.mp hx with ⟨i, hi, hxi⟩
          exact mem_biUnion (h hi) hxi⟩ := by rfl

@[simp, norm_cast, grind =] lemma coe_mapMonotone {f : P → Q} (hf : Monotone f)
    (I : PosetIdeal P) : (mapMonotone hf I : Set Q) = ⋃ i ∈ I, Set.Iic (f i) := by rfl

@[simp, grind =] lemma mem_mapMonotone_iff {f : P → Q} (hf : Monotone f) {I : PosetIdeal P}
    {y : Q} : y ∈ mapMonotone hf I ↔ ∃ i ∈ I, y ≤ f i := by
  rw [← SetLike.mem_coe, coe_mapMonotone]
  simp only [mem_iUnion₂, mem_Iic, exists_prop]

/-- Underlying `LowerSet` of `Order.PosetIdeal.mapMonotone hf I` is `lowerClosure (f '' I)`. -/
lemma toLowerSet_mapMonotone {f : P → Q} (hf : Monotone f) (I : PosetIdeal P) :
    (mapMonotone hf I).toLowerSet = lowerClosure (f '' (I : Set P)) :=
  SetLike.coe_injective <| by
    ext y
    simp only [coe_toLowerSet, SetLike.mem_coe, mem_mapMonotone_iff, mem_lowerClosure,
      mem_image, exists_exists_and_eq_and]

/-- `Order.PosetIdeal.mapMonotone` sends principal ideals to principal ideals. -/
@[simp, grind =] theorem mapMonotone_principal {f : P → Q} (hf : Monotone f) (a : P) :
    mapMonotone hf (principal a) = principal (f a) := by
  ext y
  simp only [mem_mapMonotone_iff, mem_principal_iff]
  exact ⟨fun ⟨_, hia, hyi⟩ ↦ hyi.trans (hf hia), fun hya ↦ ⟨a, le_rfl, hya⟩⟩

/-- Pushing forward along the identity map is the identity order homomorphism on
`Order.PosetIdeal P`. -/
theorem mapMonotone_id : mapMonotone (monotone_id : Monotone (id : P → P)) = OrderHom.id := by
  ext I x
  change x ∈ mapMonotone (monotone_id : Monotone (id : P → P)) I ↔ x ∈ I
  simp only [mem_mapMonotone_iff, id_eq]
  exact ⟨fun ⟨_, hi, hxi⟩ ↦ I.mem_of_le hxi hi, fun hx ↦ ⟨x, hx, le_rfl⟩⟩

/-- Pointwise identity law for `Order.PosetIdeal.mapMonotone`. -/
@[simp] theorem mapMonotone_id_apply (I : PosetIdeal P) :
    mapMonotone (monotone_id : Monotone (id : P → P)) I = I := by
  rw [mapMonotone_id]
  rfl

/-- Pushforward along a composition of monotone maps agrees with composition of pushforwards. -/
theorem mapMonotone_comp {g : Q → R} (hg : Monotone g) {f : P → Q} (hf : Monotone f) :
    mapMonotone (hg.comp hf) = (mapMonotone hg).comp (mapMonotone hf) := by
  ext I z
  change z ∈ mapMonotone (hg.comp hf) I ↔ z ∈ mapMonotone hg (mapMonotone hf I)
  simp only [mem_mapMonotone_iff, Function.comp_apply]
  constructor
  · rintro ⟨i, hi, hzi⟩
    exact ⟨f i, ⟨i, hi, le_rfl⟩, hzi⟩
  · rintro ⟨_, ⟨i, hi, hyf⟩, hzy⟩
    exact ⟨i, hi, hzy.trans (hg hyf)⟩

/-- Pointwise composition law for `Order.PosetIdeal.mapMonotone`. -/
@[simp] theorem mapMonotone_comp_apply {g : Q → R} (hg : Monotone g) {f : P → Q} (hf : Monotone f)
    (I : PosetIdeal P) :
    mapMonotone (hg.comp hf) I = mapMonotone hg (mapMonotone hf I) := by
  rw [mapMonotone_comp hg hf]
  rfl

/-- `Order.PosetIdeal.mapMonotone` preserves binary joins. -/
@[simp] theorem mapMonotone_sup {f : P → Q} (hf : Monotone f) (I J : PosetIdeal P) :
    mapMonotone hf (I ⊔ J) = mapMonotone hf I ⊔ mapMonotone hf J := by
  ext y
  simp only [mem_mapMonotone_iff, mem_sup_iff]
  constructor
  · rintro ⟨i, hi | hi, hyi⟩
    · exact Or.inl ⟨i, hi, hyi⟩
    · exact Or.inr ⟨i, hi, hyi⟩
  · rintro (⟨i, hi, hyi⟩ | ⟨i, hi, hyi⟩)
    · exact ⟨i, Or.inl hi, hyi⟩
    · exact ⟨i, Or.inr hi, hyi⟩

/-- `Order.PosetIdeal.mapMonotone` preserves nonempty indexed joins. -/
theorem mapMonotone_iSup {ι : Sort*} [Nonempty ι] {f : P → Q} (hf : Monotone f)
    (g : ι → PosetIdeal P) :
    mapMonotone hf (PosetIdeal.iSup g) = PosetIdeal.iSup fun i ↦ mapMonotone hf (g i) := by
  ext y
  simp only [mem_mapMonotone_iff, mem_iSup_iff]
  exact ⟨fun ⟨a, ⟨i, hai⟩, hya⟩ ↦ ⟨i, a, hai, hya⟩, fun ⟨i, a, hai, hya⟩ ↦ ⟨a, ⟨i, hai⟩, hya⟩⟩

/-- Pointwise comparison `f ≤ g` induces pointwise dominance `mapMonotone hf ≤ mapMonotone hg`. -/
theorem mapMonotone_mono {f g : P → Q} (hf : Monotone f) (hg : Monotone g) (hfg : f ≤ g) :
    mapMonotone hf ≤ mapMonotone hg := fun _ _ hy ↦
  let ⟨i, hi, hyf⟩ := (mem_mapMonotone_iff hf).mp hy
  (mem_mapMonotone_iff hg).mpr ⟨i, hi, hyf.trans (hfg i)⟩

end MapMonotone

/-! ### Positive and negative witnesses on `Bool × Bool` -/

section Witnesses

/-- Positive witness: `Order.PosetIdeal (Bool × Bool)` is a `CompleteLattice`. -/
theorem nonempty_completeLattice_boolProd :
    Nonempty (CompleteLattice (PosetIdeal (Bool × Bool))) := ⟨inferInstance⟩

/-- Positive witness: `principal (true, false)` and `principal (false, true)` are disjoint in
`Order.PosetIdeal (Bool × Bool)`. -/
theorem disjoint_principal_boolProd :
    Disjoint (principal (true, false)) (principal (false, true)) := by
  rw [disjoint_principal_iff, Prod.disjoint_iff]
  exact ⟨disjoint_bot_right, disjoint_bot_left⟩

/-- Positive witness: the meet of `principal (true, false)` and `principal (false, true)` in
`Order.PosetIdeal (Bool × Bool)` is `principal (false, false)`. -/
theorem principal_inf_boolProd :
    principal (false, false) = principal (true, false) ⊓ principal (false, true) := by
  rw [← principal_inf]
  rfl

/-- Negative witness: `(true, true)` does not belong to `principal (true, false) ⊔
principal (false, true)` in `Order.PosetIdeal (Bool × Bool)`. -/
theorem not_mem_sup_principal_boolProd :
    (true, true) ∉ principal (true, false) ⊔ principal (false, true) := by
  rw [mem_sup_iff, mem_principal_iff, mem_principal_iff]
  rintro (h | h)
  · exact absurd (top_le_iff.mp h.2) (by decide)
  · exact absurd (top_le_iff.mp h.1) (by decide)

/-- Negative witness: `principal` does not preserve binary joins on `Bool × Bool`. -/
theorem principal_sup_ne_boolProd :
    principal (true, true) ≠ principal (true, false) ⊔ principal (false, true) := fun h ↦
  not_mem_sup_principal_boolProd (h ▸ mem_principal_self (true, true))

end Witnesses

end Order.PosetIdeal
