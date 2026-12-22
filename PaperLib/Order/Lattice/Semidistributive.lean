/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.FreeLattice.Canonical
public import PaperLib.Order.Lattice.AntichainBirkhoff
public import PaperLib.Order.Lattice.ForbiddenSublattice
public import Mathlib.Order.LatticeIntervals
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Semidistributive Lattices, Canonical Decompositions, and Day–Jónsson–Nation Duality

This module develops join-semidistributive (`SD_∨`), meet-semidistributive (`SD_∧`), and
semidistributive (`SD`) lattices, their closure properties, finite join–meet identities,
canonical join and meet decomposition characterizations, the Day–Jónsson–Nation duality
`κ` / `κ_σ` between join- and meet-irreducible elements in finite lattices, and separation
witnesses on `PentagonN5` and `ModularM (Fin 3)`. All results are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Lattice.IsJoinSemidistributive`, `Lattice.IsMeetSemidistributive`,
  `Lattice.IsSemidistributive`: typeclasses for join-semidistributive, meet-semidistributive, and
  semidistributive lattices.
- `Lattice.KSet`, `Lattice.KSigmaSet`: the Day–Jónsson–Nation dependency sets
  `K(j) = {u | j_* ≤ u ∧ ¬ j ≤ u}` and `K_σ(m) = {v | v ≤ m^* ∧ ¬ v ≤ m}`.
- `Lattice.kappa`, `Lattice.kappaSigma`, `Lattice.kappaEquiv`: the Day–Jónsson–Nation duality maps
  between `{j : L // SupIrred j}` and `{m : L // InfIrred m}` in finite semidistributive
  lattices.

## Main results

- Closure under order duality, sublattices, closed intervals `Set.Icc`, binary and indexed
  products, distributive lattices, injective lattice homomorphisms
  (`Lattice.IsJoinSemidistributive.of_injective`, `Lattice.IsMeetSemidistributive.of_injective`,
  `Lattice.IsSemidistributive.of_injective`), and order isomorphisms
  (`OrderIso.isJoinSemidistributive_iff`, `OrderIso.isMeetSemidistributive_iff`,
  `OrderIso.isSemidistributive_iff`).
- Finite join–meet and meet–join identities:
  `Lattice.IsJoinSemidistributive.sup'_inf_eq_of_sup'_eq`,
  `Lattice.IsMeetSemidistributive.inf'_sup_eq_of_inf'_eq`.
- Canonical decomposition characterizations:
  `Lattice.IsJoinSemidistributive.of_forall_exists_isCanonicalJoin`,
  `Lattice.isJoinSemidistributive_iff_forall_exists_isCanonicalJoin`,
  `Lattice.IsMeetSemidistributive.of_forall_exists_isCanonicalMeet`,
  `Lattice.isMeetSemidistributive_iff_forall_exists_isCanonicalMeet`.
- Day–Jónsson–Nation duality and cardinality criteria:
  `Lattice.isMeetSemidistributive_iff_forall_isGreatest_kSet`,
  `Lattice.isJoinSemidistributive_iff_forall_isLeast_kSigmaSet`,
  `Lattice.kappa_surjective`, `Lattice.kappaSigma_surjective`,
  `Lattice.kappaSigma_kappa`, `Lattice.kappa_kappaSigma`,
  `Lattice.card_supIrred_eq_card_infIrred`,
  `Lattice.isSemidistributive_iff_card_supIrred_eq_infIrred_of_meet`,
  `Lattice.isSemidistributive_iff_card_supIrred_eq_infIrred_of_join`.
- Separation witnesses: `PentagonN5.instIsSemidistributive`,
  `ModularM.not_isJoinSemidistributive_fin_three`,
  `ModularM.not_isMeetSemidistributive_fin_three`.

## References

- B. Jónsson, *Sublattices of a Free Lattice*, Canad. J. Math. 13 (1961), 256–264,
  `doi:10.4153/cjm-1961-021-0`.
- A. Day, *Characterizations of Finite Lattices that are Bounded-Homomorphic Images or
  Sublattices of Free Lattices*, Canad. J. Math. 31 (1979), 69–78,
  `doi:10.4153/cjm-1979-008-x`.
- R. S. Freese, J. Ježek, and J. B. Nation, *Free Lattices*, Mathematical Surveys and Monographs
  42, American Mathematical Society (1995), `doi:10.1090/surv/042`.
- G. Grätzer, *Lattice Theory: Foundation*, Springer Basel (2011),
  `doi:10.1007/978-3-0348-0018-1`, `ISBN 978-3-0348-0018-1`.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press (2002), `doi:10.1017/cbo9780511809088`, `ISBN 0-521-78451-4`.
* K. Adaricheva, A. Mata, S. Silberger, A. Zamojska-Dzienio, *Conjecture on Maximal Sublattices
  of Finite Semidistributive Lattices and Beyond*, arXiv:2507.22682 (2026) (source licensed
  under CC BY 4.0).
-/

public section

namespace Lattice

/-! ### 1. Definitions and Closure Properties -/

/-- A lattice `L` is join-semidistributive (`SD_∨`) if `x ⊔ y = x ⊔ z` implies
`x ⊔ (y ⊓ z) = x ⊔ y` for all `x, y, z : L`. -/
class IsJoinSemidistributive (L : Type*) [Lattice L] : Prop where
  /-- Join distributes over common-join meets: `x ⊔ y = x ⊔ z → x ⊔ (y ⊓ z) = x ⊔ y`. -/
  sup_inf_eq_of_sup_eq : ∀ ⦃x y z : L⦄, x ⊔ y = x ⊔ z → x ⊔ (y ⊓ z) = x ⊔ y

/-- A lattice `L` is meet-semidistributive (`SD_∧`) if `x ⊓ y = x ⊓ z` implies
`x ⊓ (y ⊔ z) = x ⊓ y` for all `x, y, z : L`. -/
class IsMeetSemidistributive (L : Type*) [Lattice L] : Prop where
  /-- Meet distributes over common-meet joins: `x ⊓ y = x ⊓ z → x ⊓ (y ⊔ z) = x ⊓ y`. -/
  inf_sup_eq_of_inf_eq : ∀ ⦃x y z : L⦄, x ⊓ y = x ⊓ z → x ⊓ (y ⊔ z) = x ⊓ y

/-- A lattice `L` is semidistributive (`SD`) if it is join- and meet-semidistributive. -/
class IsSemidistributive (L : Type*) [Lattice L] : Prop extends
    IsJoinSemidistributive L, IsMeetSemidistributive L

section BasicAPI
variable {L : Type*} [Lattice L]

/-- Elementwise characterization of `IsJoinSemidistributive L`. -/
theorem isJoinSemidistributive_iff :
    IsJoinSemidistributive L ↔ ∀ x y z : L, x ⊔ y = x ⊔ z → x ⊔ (y ⊓ z) = x ⊔ y :=
  ⟨fun h _ _ _ hxy ↦ h.sup_inf_eq_of_sup_eq hxy, fun h ↦ ⟨fun _ _ _ hxy ↦ h _ _ _ hxy⟩⟩

/-- Elementwise characterization of `IsMeetSemidistributive L`. -/
theorem isMeetSemidistributive_iff :
    IsMeetSemidistributive L ↔ ∀ x y z : L, x ⊓ y = x ⊓ z → x ⊓ (y ⊔ z) = x ⊓ y :=
  ⟨fun h _ _ _ hxy ↦ h.inf_sup_eq_of_inf_eq hxy, fun h ↦ ⟨fun _ _ _ hxy ↦ h _ _ _ hxy⟩⟩

/-- A lattice `L` is semidistributive iff it is both join- and meet-semidistributive. -/
theorem isSemidistributive_iff :
    IsSemidistributive L ↔ IsJoinSemidistributive L ∧ IsMeetSemidistributive L :=
  ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩, fun ⟨_, _⟩ ↦ ⟨⟩⟩

/-- Common-join form: if `x ⊔ y = w` and `x ⊔ z = w`, then `x ⊔ (y ⊓ z) = w`. -/
theorem IsJoinSemidistributive.sup_inf_eq [IsJoinSemidistributive L]
    {x y z w : L} (h₁ : x ⊔ y = w) (h₂ : x ⊔ z = w) : x ⊔ (y ⊓ z) = w :=
  (IsJoinSemidistributive.sup_inf_eq_of_sup_eq (h₁.trans h₂.symm)).trans h₁

/-- Common-meet form: if `x ⊓ y = w` and `x ⊓ z = w`, then `x ⊓ (y ⊔ z) = w`. -/
theorem IsMeetSemidistributive.inf_sup_eq [IsMeetSemidistributive L]
    {x y z w : L} (h₁ : x ⊓ y = w) (h₂ : x ⊓ z = w) : x ⊓ (y ⊔ z) = w :=
  (IsMeetSemidistributive.inf_sup_eq_of_inf_eq (h₁.trans h₂.symm)).trans h₁

/-- `Lᵒᵈ` is join-semidistributive iff `L` is meet-semidistributive. -/
theorem isJoinSemidistributive_toDual_iff :
    IsJoinSemidistributive Lᵒᵈ ↔ IsMeetSemidistributive L :=
  ⟨fun _ ↦ ⟨fun x y z h ↦ congrArg OrderDual.ofDual <|
      IsJoinSemidistributive.sup_inf_eq_of_sup_eq (x := OrderDual.toDual x)
        (y := OrderDual.toDual y) (z := OrderDual.toDual z) (congrArg OrderDual.toDual h)⟩,
   fun _ ↦ ⟨fun x y z h ↦ congrArg OrderDual.toDual <|
      IsMeetSemidistributive.inf_sup_eq_of_inf_eq (x := OrderDual.ofDual x)
        (y := OrderDual.ofDual y) (z := OrderDual.ofDual z) (congrArg OrderDual.ofDual h)⟩⟩

/-- `Lᵒᵈ` is meet-semidistributive iff `L` is join-semidistributive. -/
theorem isMeetSemidistributive_toDual_iff :
    IsMeetSemidistributive Lᵒᵈ ↔ IsJoinSemidistributive L :=
  ⟨fun _ ↦ ⟨fun x y z h ↦ congrArg OrderDual.ofDual <|
      IsMeetSemidistributive.inf_sup_eq_of_inf_eq (x := OrderDual.toDual x)
        (y := OrderDual.toDual y) (z := OrderDual.toDual z) (congrArg OrderDual.toDual h)⟩,
   fun _ ↦ ⟨fun x y z h ↦ congrArg OrderDual.toDual <|
      IsJoinSemidistributive.sup_inf_eq_of_sup_eq (x := OrderDual.ofDual x)
        (y := OrderDual.ofDual y) (z := OrderDual.ofDual z) (congrArg OrderDual.ofDual h)⟩⟩

/-- `Lᵒᵈ` is semidistributive iff `L` is semidistributive. -/
theorem isSemidistributive_toDual_iff : IsSemidistributive Lᵒᵈ ↔ IsSemidistributive L := by
  simp only [isSemidistributive_iff, isJoinSemidistributive_toDual_iff,
    isMeetSemidistributive_toDual_iff, and_comm]

/-- The order dual of a meet-semidistributive lattice is join-semidistributive. -/
instance instIsJoinSemidistributiveOrderDual [IsMeetSemidistributive L] :
    IsJoinSemidistributive Lᵒᵈ := isJoinSemidistributive_toDual_iff.mpr inferInstance

/-- The order dual of a join-semidistributive lattice is meet-semidistributive. -/
instance instIsMeetSemidistributiveOrderDual [IsJoinSemidistributive L] :
    IsMeetSemidistributive Lᵒᵈ := isMeetSemidistributive_toDual_iff.mpr inferInstance

/-- The order dual of a semidistributive lattice is semidistributive. -/
instance instIsSemidistributiveOrderDual [IsSemidistributive L] :
    IsSemidistributive Lᵒᵈ where

/-- Sublattices inherit `IsJoinSemidistributive`. -/
instance instIsJoinSemidistributiveSublattice [IsJoinSemidistributive L] (S : Sublattice L) :
    IsJoinSemidistributive S where
  sup_inf_eq_of_sup_eq _ _ _ h :=
    Subtype.ext <| IsJoinSemidistributive.sup_inf_eq_of_sup_eq (congrArg Subtype.val h)

/-- Sublattices inherit `IsMeetSemidistributive`. -/
instance instIsMeetSemidistributiveSublattice [IsMeetSemidistributive L] (S : Sublattice L) :
    IsMeetSemidistributive S where
  inf_sup_eq_of_inf_eq _ _ _ h :=
    Subtype.ext <| IsMeetSemidistributive.inf_sup_eq_of_inf_eq (congrArg Subtype.val h)

/-- Sublattices inherit `IsSemidistributive`. -/
instance instIsSemidistributiveSublattice [IsSemidistributive L] (S : Sublattice L) :
    IsSemidistributive S where

/-- Closed intervals `Set.Icc a b` inherit `IsJoinSemidistributive`. -/
instance instIsJoinSemidistributiveSetIcc [IsJoinSemidistributive L] (a b : L) :
    IsJoinSemidistributive (Set.Icc a b) where
  sup_inf_eq_of_sup_eq _ _ _ h :=
    Subtype.ext <| IsJoinSemidistributive.sup_inf_eq_of_sup_eq (congrArg Subtype.val h)

/-- Closed intervals `Set.Icc a b` inherit `IsMeetSemidistributive`. -/
instance instIsMeetSemidistributiveSetIcc [IsMeetSemidistributive L] (a b : L) :
    IsMeetSemidistributive (Set.Icc a b) where
  inf_sup_eq_of_inf_eq _ _ _ h :=
    Subtype.ext <| IsMeetSemidistributive.inf_sup_eq_of_inf_eq (congrArg Subtype.val h)

/-- Closed intervals `Set.Icc a b` inherit `IsSemidistributive`. -/
instance instIsSemidistributiveSetIcc [IsSemidistributive L] (a b : L) :
    IsSemidistributive (Set.Icc a b) where

end BasicAPI

/-- Every distributive lattice is join-semidistributive. -/
instance instIsJoinSemidistributiveDistribLattice {L : Type*} [DistribLattice L] :
    IsJoinSemidistributive L where
  sup_inf_eq_of_sup_eq x y z h := by rw [sup_inf_left, ← h, inf_idem]

/-- Every distributive lattice is meet-semidistributive. -/
instance instIsMeetSemidistributiveDistribLattice {L : Type*} [DistribLattice L] :
    IsMeetSemidistributive L where
  inf_sup_eq_of_inf_eq x y z h := by rw [inf_sup_left, ← h, sup_idem]

/-- Every distributive lattice is semidistributive. -/
instance instIsSemidistributiveDistribLattice {L : Type*} [DistribLattice L] :
    IsSemidistributive L where

/-- Binary products of join-semidistributive lattices are join-semidistributive. -/
instance instIsJoinSemidistributiveProd {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂]
    [IsJoinSemidistributive L₁] [IsJoinSemidistributive L₂] :
    IsJoinSemidistributive (L₁ × L₂) where
  sup_inf_eq_of_sup_eq _ _ _ h := Prod.ext
    (IsJoinSemidistributive.sup_inf_eq_of_sup_eq (congrArg Prod.fst h))
    (IsJoinSemidistributive.sup_inf_eq_of_sup_eq (congrArg Prod.snd h))

/-- Binary products of meet-semidistributive lattices are meet-semidistributive. -/
instance instIsMeetSemidistributiveProd {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂]
    [IsMeetSemidistributive L₁] [IsMeetSemidistributive L₂] :
    IsMeetSemidistributive (L₁ × L₂) where
  inf_sup_eq_of_inf_eq _ _ _ h := Prod.ext
    (IsMeetSemidistributive.inf_sup_eq_of_inf_eq (congrArg Prod.fst h))
    (IsMeetSemidistributive.inf_sup_eq_of_inf_eq (congrArg Prod.snd h))

/-- Binary products of semidistributive lattices are semidistributive. -/
instance instIsSemidistributiveProd {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂]
    [IsSemidistributive L₁] [IsSemidistributive L₂] : IsSemidistributive (L₁ × L₂) where

/-- Indexed products of join-semidistributive lattices are join-semidistributive. -/
instance instIsJoinSemidistributivePi {ι : Type*} {L : ι → Type*} [∀ i, Lattice (L i)]
    [∀ i, IsJoinSemidistributive (L i)] : IsJoinSemidistributive (∀ i, L i) where
  sup_inf_eq_of_sup_eq _ _ _ h := funext fun i ↦
    IsJoinSemidistributive.sup_inf_eq_of_sup_eq (congrFun h i)

/-- Indexed products of meet-semidistributive lattices are meet-semidistributive. -/
instance instIsMeetSemidistributivePi {ι : Type*} {L : ι → Type*} [∀ i, Lattice (L i)]
    [∀ i, IsMeetSemidistributive (L i)] : IsMeetSemidistributive (∀ i, L i) where
  inf_sup_eq_of_inf_eq _ _ _ h := funext fun i ↦
    IsMeetSemidistributive.inf_sup_eq_of_inf_eq (congrFun h i)

/-- Indexed products of semidistributive lattices are semidistributive. -/
instance instIsSemidistributivePi {ι : Type*} {L : ι → Type*} [∀ i, Lattice (L i)]
    [∀ i, IsSemidistributive (L i)] : IsSemidistributive (∀ i, L i) where

/-- Pullback of `IsJoinSemidistributive` along an injective lattice homomorphism. -/
theorem IsJoinSemidistributive.of_injective {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂]
    [IsJoinSemidistributive L₂] (f : LatticeHom L₁ L₂) (hf : Function.Injective f) :
    IsJoinSemidistributive L₁ where
  sup_inf_eq_of_sup_eq x y z h := hf <| by
    simpa only [map_sup, map_inf] using
      IsJoinSemidistributive.sup_inf_eq_of_sup_eq (by simpa only [map_sup] using congrArg f h)

/-- Pullback of `IsMeetSemidistributive` along an injective lattice homomorphism. -/
theorem IsMeetSemidistributive.of_injective {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂]
    [IsMeetSemidistributive L₂] (f : LatticeHom L₁ L₂) (hf : Function.Injective f) :
    IsMeetSemidistributive L₁ where
  inf_sup_eq_of_inf_eq x y z h := hf <| by
    simpa only [map_inf, map_sup] using
      IsMeetSemidistributive.inf_sup_eq_of_inf_eq (by simpa only [map_inf] using congrArg f h)

/-- Pullback of `IsSemidistributive` along an injective lattice homomorphism. -/
theorem IsSemidistributive.of_injective {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂]
    [IsSemidistributive L₂] (f : LatticeHom L₁ L₂) (hf : Function.Injective f) :
    IsSemidistributive L₁ :=
  { toIsJoinSemidistributive := .of_injective f hf
    toIsMeetSemidistributive := .of_injective f hf }

end Lattice

namespace OrderIso

/-- Order isomorphisms preserve and reflect `Lattice.IsJoinSemidistributive`. -/
theorem isJoinSemidistributive_iff {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂] (e : L₁ ≃o L₂) :
    Lattice.IsJoinSemidistributive L₁ ↔ Lattice.IsJoinSemidistributive L₂ :=
  ⟨fun _ ↦ .of_injective ⟨⟨e.symm, e.symm.map_sup⟩, e.symm.map_inf⟩ e.symm.injective,
   fun _ ↦ .of_injective ⟨⟨e, e.map_sup⟩, e.map_inf⟩ e.injective⟩

/-- Order isomorphisms preserve and reflect `Lattice.IsMeetSemidistributive`. -/
theorem isMeetSemidistributive_iff {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂] (e : L₁ ≃o L₂) :
    Lattice.IsMeetSemidistributive L₁ ↔ Lattice.IsMeetSemidistributive L₂ := by
  rw [← Lattice.isJoinSemidistributive_toDual_iff, ← Lattice.isJoinSemidistributive_toDual_iff]
  exact e.dual.isJoinSemidistributive_iff

/-- Order isomorphisms preserve and reflect `Lattice.IsSemidistributive`. -/
theorem isSemidistributive_iff {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂] (e : L₁ ≃o L₂) :
    Lattice.IsSemidistributive L₁ ↔ Lattice.IsSemidistributive L₂ := by
  simp only [Lattice.isSemidistributive_iff, e.isJoinSemidistributive_iff,
    e.isMeetSemidistributive_iff]

end OrderIso

namespace Lattice

variable {L : Type*} [Lattice L]

/-! ### 2. Finite Join-Meet Characterization (`SD_∨` and `SD_∧`) -/

private lemma toDual_inf' {α : Type*} {A : Finset α} (hA : A.Nonempty) (f : α → L) :
    OrderDual.toDual (A.inf' hA f) = A.sup' hA (fun x ↦ OrderDual.toDual (f x)) := by
  induction hA using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s _ hs ih => rw [Finset.inf'_cons hs, Finset.sup'_cons hs]; exact congrArg (_ ⊔ ·) ih

private lemma sup_sup'_inf_eq [IsJoinSemidistributive L] {c w : L} (B : Finset L)
    (hB : B.Nonempty) : ∀ a : L, a ⊔ c = w → a ⊔ B.sup' hB id = w →
      a ⊔ B.sup' hB (fun b ↦ c ⊓ b) = w := by
  induction hB using Finset.Nonempty.cons_induction with
  | singleton b =>
    intro a h1 h2; simpa using IsJoinSemidistributive.sup_inf_eq h1 (by simpa using h2)
  | cons b s _ hs ih =>
    intro a h1 h2; rw [Finset.sup'_cons hs] at h2
    have hb_le : b ≤ w := (le_sup_left.trans le_sup_right).trans h2.le
    have h1' := ih (a ⊔ b) (by rw [sup_right_comm, h1, sup_eq_left.mpr hb_le])
      (by rw [sup_assoc]; exact h2)
    set S := s.sup' hs (fun b' ↦ c ⊓ b')
    have hS : S ≤ c := Finset.sup'_le hs _ fun _ _ ↦ inf_le_left
    rw [Finset.sup'_cons hs, sup_comm (c ⊓ b), ← sup_assoc]
    exact IsJoinSemidistributive.sup_inf_eq
      (by rw [sup_assoc, sup_eq_right.mpr hS, h1]) (by rw [sup_right_comm]; exact h1')

private lemma sup_sup'_product_inf_eq [IsJoinSemidistributive L] {B : Finset L}
    (hB : B.Nonempty) {w : L} (A : Finset L) (hA : A.Nonempty) : ∀ x : L,
      x ⊔ A.sup' hA id = w → x ⊔ B.sup' hB id = w →
        x ⊔ (A ×ˢ B).sup' (hA.product hB) (fun p ↦ p.1 ⊓ p.2) = w := by
  induction hA using Finset.Nonempty.cons_induction with
  | singleton a =>
    intro x hxa hxB; rw [Finset.sup'_product_left]
    simp only [Finset.sup'_singleton, id_eq] at hxa ⊢; exact sup_sup'_inf_eq B hB x hxa hxB
  | cons a s ha hs ih =>
    intro x hxs hxB; rw [Finset.sup'_cons hs] at hxs
    have ha_le : a ≤ w := (le_sup_left.trans le_sup_right).trans hxs.le
    have h1 := ih (x ⊔ a) (by rw [sup_assoc]; exact hxs)
      (by rw [sup_right_comm, hxB, sup_eq_left.mpr ha_le])
    set S₂ := (s ×ˢ B).sup' (hs.product hB) (fun p ↦ p.1 ⊓ p.2)
    have hS₂ : S₂ ≤ B.sup' hB id := Finset.sup'_le (hs.product hB) _ fun p hp ↦
      inf_le_right.trans (Finset.le_sup' id (Finset.mem_product.mp hp).2)
    have h2 := sup_sup'_inf_eq B hB (x ⊔ S₂)
      (by rw [sup_right_comm]; exact h1 : (x ⊔ S₂) ⊔ a = w)
      (by rw [sup_assoc, sup_eq_right.mpr hS₂, hxB] : (x ⊔ S₂) ⊔ B.sup' hB id = w)
    have hne : (Finset.cons a s ha).Nonempty := ⟨a, Finset.mem_cons_self a s⟩
    have hprod : ((Finset.cons a s ha) ×ˢ B).sup' (hne.product hB) (fun p ↦ p.1 ⊓ p.2) =
        B.sup' hB (fun b ↦ a ⊓ b) ⊔ S₂ := by
      dsimp only [S₂]
      rw [Finset.sup'_product_left, Finset.sup'_product_left, Finset.sup'_cons hs]
    rw [hprod, sup_comm (B.sup' hB (fun b ↦ a ⊓ b)), ← sup_assoc]; exact h2

/-- Finite join-semidistributivity: if nonempty finite sets `A` and `B` satisfy `A.sup' hA id = w`
and `B.sup' hB id = w`, then `(A ×ˢ B).sup' (hA.product hB) (fun p ↦ p.1 ⊓ p.2) = w`. -/
theorem IsJoinSemidistributive.sup'_inf_eq_of_sup'_eq [IsJoinSemidistributive L]
    {A B : Finset L} (hA : A.Nonempty) (hB : B.Nonempty) {w : L}
    (hAw : A.sup' hA id = w) (hBw : B.sup' hB id = w) :
    (A ×ˢ B).sup' (hA.product hB) (fun p ↦ p.1 ⊓ p.2) = w := by
  have hle : (A ×ˢ B).sup' (hA.product hB) (fun p ↦ p.1 ⊓ p.2) ≤ w :=
    Finset.sup'_le (hA.product hB) _ fun p hp ↦
      inf_le_left.trans (hAw ▸ Finset.le_sup' id (Finset.mem_product.mp hp).1)
  simpa only [sup_idem] using
    sup_sup'_product_inf_eq hB A hA ((A ×ˢ B).sup' (hA.product hB) (fun p ↦ p.1 ⊓ p.2))
      (by rw [hAw, sup_eq_right.mpr hle]) (by rw [hBw, sup_eq_right.mpr hle])

/-- Finite meet-semidistributivity: if nonempty finite sets `A` and `B` satisfy `A.inf' hA id = w`
and `B.inf' hB id = w`, then `(A ×ˢ B).inf' (hA.product hB) (fun p ↦ p.1 ⊔ p.2) = w`. -/
theorem IsMeetSemidistributive.inf'_sup_eq_of_inf'_eq [IsMeetSemidistributive L]
    {A B : Finset L} (hA : A.Nonempty) (hB : B.Nonempty) {w : L}
    (hAw : A.inf' hA id = w) (hBw : B.inf' hB id = w) :
    (A ×ˢ B).inf' (hA.product hB) (fun p ↦ p.1 ⊔ p.2) = w := by
  let A' := A.map OrderDual.toDual.toEmbedding
  let B' := B.map OrderDual.toDual.toEmbedding
  have hA' : A'.sup' hA.map id = OrderDual.toDual w := by
    rw [Finset.sup'_map]; exact (toDual_inf' hA id).symm.trans (congrArg OrderDual.toDual hAw)
  have hB' : B'.sup' hB.map id = OrderDual.toDual w := by
    rw [Finset.sup'_map]; exact (toDual_inf' hB id).symm.trans (congrArg OrderDual.toDual hBw)
  have hdual := IsJoinSemidistributive.sup'_inf_eq_of_sup'_eq hA.map hB.map hA' hB'
  apply OrderDual.toDual.injective; rw [toDual_inf']
  have hlhs : (A ×ˢ B).sup' (hA.product hB) (fun p ↦ OrderDual.toDual (p.1 ⊔ p.2)) =
      (A' ×ˢ B').sup' (hA.map.product hB.map) (fun p ↦ p.1 ⊓ p.2) := by
    rw [Finset.sup'_product_left, Finset.sup'_product_left]
    simp only [A', B', Finset.sup'_map, Function.comp_def, Equiv.toEmbedding_apply]; rfl
  exact hlhs.trans hdual

/-! ### 3. Canonical Join and Meet Decompositions -/

/-- Any lattice in which every element has a canonical join decomposition is join-semidistributive
(without requiring finiteness). -/
theorem IsJoinSemidistributive.of_forall_exists_isCanonicalJoin
    (h : ∀ w : L, ∃ J : Finset L, IsCanonicalJoin w J) : IsJoinSemidistributive L := by
  classical
  refine ⟨fun x y z hxyz ↦ ?_⟩
  set w := x ⊔ y
  obtain ⟨J, hJne, hJsup, -, hJref⟩ := h w
  refine le_antisymm (sup_le le_sup_left (inf_le_left.trans le_sup_right)) ?_
  rw [← hJsup]; refine Finset.sup'_le hJne id fun p hp ↦ ?_
  obtain ⟨a, ha, hpa⟩ := hJref {x, y} (Finset.insert_nonempty x {y}) (by simp [w]) p hp
  obtain ⟨b, hb, hpb⟩ := hJref {x, z} (Finset.insert_nonempty x {z}) (by simp [w, hxyz]) p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first
    | exact hpa.trans le_sup_left
    | exact hpb.trans le_sup_left
    | exact (le_inf hpa hpb).trans le_sup_right

/-- In a finite join-semidistributive lattice, every element admits a canonical join
decomposition. -/
theorem IsJoinSemidistributive.exists_isCanonicalJoin [Finite L] [IsJoinSemidistributive L]
    (w : L) : ∃ J : Finset L, IsCanonicalJoin w J := by
  classical
  -- Step 1: Combine any nonempty finite family of join decompositions of `w` into a common
  -- refinement using finite join-semidistributivity.
  let _ : Fintype L := Fintype.ofFinite L
  let S : Finset (Finset L) := Finset.univ.filter fun A ↦ ∃ hA : A.Nonempty, A.sup' hA id = w
  have hcomb : ∀ T : Finset (Finset L), T.Nonempty → (∀ B ∈ T, B ∈ S) →
      ∃ C : Finset L, ∃ hC : C.Nonempty, C.sup' hC id = w ∧ ∀ B ∈ T, JoinCoverRefines C B := by
    intro T hT
    induction hT using Finset.Nonempty.cons_induction with
    | singleton B =>
      intro hB; obtain ⟨hBne, hBsup⟩ := (Finset.mem_filter.mp (hB B (by simp))).2
      exact ⟨B, hBne, hBsup, fun D hD ↦ (Finset.mem_singleton.mp hD) ▸ JoinCoverRefines.refl B⟩
    | cons B T' _ _ ih =>
      intro hmem
      obtain ⟨hBne, hBsup⟩ := (Finset.mem_filter.mp (hmem B (Finset.mem_cons_self B T'))).2
      obtain ⟨C', hC'ne, hC'sup, hC'ref⟩ := ih fun D hD ↦ hmem D (Finset.mem_cons_of_mem hD)
      refine ⟨(C' ×ˢ B).image (fun p ↦ p.1 ⊓ p.2), (hC'ne.product hBne).image _,
        by simpa [Finset.sup'_image] using
          IsJoinSemidistributive.sup'_inf_eq_of_sup'_eq hC'ne hBne hC'sup hBsup, fun D hD ↦ ?_⟩
      rcases Finset.mem_cons.mp hD with rfl | hDT'
      · intro c hc; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc
        exact ⟨p.2, (Finset.mem_product.mp hp).2, inf_le_right⟩
      · exact JoinCoverRefines.trans (fun c hc ↦ let ⟨p, hp, hpeq⟩ := Finset.mem_image.mp hc
          ⟨p.1, (Finset.mem_product.mp hp).1, hpeq ▸ inf_le_left⟩) (hC'ref D hDT')
  obtain ⟨C, hCne, hCsup, hCref⟩ := hcomb S
    ⟨{w}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.singleton_nonempty w, by simp⟩⟩
    fun _ h ↦ h
  -- Step 2: Filter `C` to its maximal elements to form a nonempty antichain with join `w`.
  let J : Finset L := C.filter fun x ↦ ∀ y ∈ C, x ≤ y → x = y
  have hex_max : ∀ c ∈ C, ∃ j ∈ J, c ≤ j := fun c hc ↦ by
    obtain ⟨j, hcj, hj_max⟩ := exists_maximal_ge_of_wellFoundedGT (· ∈ C) c hc
    exact ⟨j, Finset.mem_filter.mpr ⟨hj_max.prop, fun y hy hjy ↦
      le_antisymm hjy (hj_max.le_of_ge hy hjy)⟩, hcj⟩
  obtain ⟨j₀, hj₀, -⟩ := hex_max hCne.choose hCne.choose_spec
  have hJne : J.Nonempty := ⟨j₀, hj₀⟩
  have hJsup : J.sup' hJne id = w := le_antisymm
    (hCsup ▸ Finset.sup'_le hJne id fun j hj ↦ Finset.le_sup' id (Finset.mem_filter.mp hj).1)
    (hCsup ▸ Finset.sup'_le hCne id fun c hc ↦
      let ⟨j, hj, hcj⟩ := hex_max c hc; hcj.trans (Finset.le_sup' id hj))
  exact ⟨J, hJne, hJsup, fun x hx y hy hne hxy ↦
      hne ((Finset.mem_filter.mp hx).2 y (Finset.mem_filter.mp hy).1 hxy),
    fun B hB hBsup ↦ (JoinCoverRefines.of_subset (Finset.filter_subset _ C)).trans
      (hCref B (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB, hBsup⟩))⟩

/-- A finite lattice is join-semidistributive iff every element admits a canonical join
decomposition. -/
theorem isJoinSemidistributive_iff_forall_exists_isCanonicalJoin [Finite L] :
    IsJoinSemidistributive L ↔ ∀ w : L, ∃ J : Finset L, IsCanonicalJoin w J :=
  ⟨fun _ ↦ IsJoinSemidistributive.exists_isCanonicalJoin,
   IsJoinSemidistributive.of_forall_exists_isCanonicalJoin⟩

private lemma isCanonicalMeet_iff_dual (w : L) (M : Finset L) :
    IsCanonicalMeet w M ↔
      IsCanonicalJoin (OrderDual.toDual w) (M.map OrderDual.toDual.toEmbedding) := by
  refine ⟨fun ⟨hMne, hMinf, hManti, hMref⟩ ↦ ⟨hMne.map, by
        rw [Finset.sup'_map]
        exact (toDual_inf' hMne id).symm.trans (congrArg OrderDual.toDual hMinf),
      fun x hx y hy hne hxy ↦ ?_, fun B hB hBsup x hx ↦ ?_⟩,
    fun ⟨hMne, hMsup, hManti, hMref⟩ ↦ ⟨?_, ?_, ?_, fun B hB hBinf x hx ↦ ?_⟩⟩
  · obtain ⟨mx, hmx, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
    obtain ⟨my, hmy, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
    exact hManti hmy hmx (fun h ↦ hne (congrArg OrderDual.toDual h.symm)) hxy
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hx
    have hB'inf : (B.map OrderDual.ofDual.toEmbedding).inf' hB.map id = w := by
      apply OrderDual.toDual.injective; rw [toDual_inf', Finset.sup'_map]; simpa using hBsup
    obtain ⟨b, hb, hbm⟩ := hMref _ hB.map hB'inf m hm
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb; exact ⟨b', hb', hbm⟩
  · obtain ⟨x, hx⟩ := hMne; obtain ⟨y, hy, -⟩ := Finset.mem_map.mp hx; exact ⟨y, hy⟩
  · apply OrderDual.toDual.injective; rw [toDual_inf']; simpa [Finset.sup'_map] using hMsup
  · exact fun x hx y hy hne hxy ↦ hManti (Finset.mem_coe.mpr (Finset.mem_map_of_mem _ hy))
      (Finset.mem_coe.mpr (Finset.mem_map_of_mem _ hx))
      (fun h ↦ hne (OrderDual.toDual.injective h.symm)) hxy
  · have hB'sup : (B.map OrderDual.toDual.toEmbedding).sup' hB.map id = OrderDual.toDual w := by
      rw [Finset.sup'_map]; exact (toDual_inf' hB id).symm.trans (congrArg OrderDual.toDual hBinf)
    obtain ⟨b, hb, hxb⟩ := hMref _ hB.map hB'sup _ (Finset.mem_map_of_mem _ hx)
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb; exact ⟨b', hb', hxb⟩

/-- Any lattice in which every element has a canonical meet decomposition is meet-semidistributive
(without requiring finiteness). -/
theorem IsMeetSemidistributive.of_forall_exists_isCanonicalMeet
    (h : ∀ w : L, ∃ M : Finset L, IsCanonicalMeet w M) : IsMeetSemidistributive L :=
  isJoinSemidistributive_toDual_iff.mp <|
    IsJoinSemidistributive.of_forall_exists_isCanonicalJoin fun w ↦
      let ⟨M, hM⟩ := h (OrderDual.ofDual w)
      ⟨M.map OrderDual.toDual.toEmbedding, (isCanonicalMeet_iff_dual _ M).mp hM⟩

/-- In a finite meet-semidistributive lattice, every element admits a canonical meet
decomposition. -/
theorem IsMeetSemidistributive.exists_isCanonicalMeet [Finite L] [IsMeetSemidistributive L]
    (w : L) : ∃ M : Finset L, IsCanonicalMeet w M := by
  obtain ⟨J, hJ⟩ := IsJoinSemidistributive.exists_isCanonicalJoin (L := Lᵒᵈ) (OrderDual.toDual w)
  have hmap : (J.map OrderDual.ofDual.toEmbedding).map OrderDual.toDual.toEmbedding = J := by
    ext; simp
  exact ⟨J.map OrderDual.ofDual.toEmbedding,
    (isCanonicalMeet_iff_dual w _).mpr (by simpa only [hmap] using hJ)⟩

/-- A finite lattice is meet-semidistributive iff every element admits a canonical meet
decomposition. -/
theorem isMeetSemidistributive_iff_forall_exists_isCanonicalMeet [Finite L] :
    IsMeetSemidistributive L ↔ ∀ w : L, ∃ M : Finset L, IsCanonicalMeet w M :=
  ⟨fun _ ↦ IsMeetSemidistributive.exists_isCanonicalMeet,
   IsMeetSemidistributive.of_forall_exists_isCanonicalMeet⟩

/-! ### 4. `KSet`, `KSigmaSet`, `kappa`, `kappaSigma`, and Cardinality Criteria -/

section KappaDuality

variable [Finite L]

/-- For a join-irreducible `j` in finite `L`, `KSet hj` is
`{u : L | hj.uniqueCover ≤ u ∧ ¬ j ≤ u}`. -/
def KSet {j : L} (hj : SupIrred j) : Set L := {u : L | hj.uniqueCover ≤ u ∧ ¬ j ≤ u}

/-- Definitional unfolding of `KSet`. -/
lemma kSet_def {j : L} (hj : SupIrred j) :
    KSet hj = {u : L | hj.uniqueCover ≤ u ∧ ¬ j ≤ u} := by rfl

/-- Membership characterization of `KSet hj`. -/
@[simp, grind =] lemma mem_kSet_iff {j : L} (hj : SupIrred j) (u : L) :
    u ∈ KSet hj ↔ hj.uniqueCover ≤ u ∧ ¬ j ≤ u := by rfl

/-- The unique lower cover `hj.uniqueCover` belongs to `KSet hj`. -/
theorem uniqueCover_mem_kSet {j : L} (hj : SupIrred j) : hj.uniqueCover ∈ KSet hj :=
  ⟨le_rfl, hj.uniqueCover_covBy.lt.not_ge⟩

/-- `KSet hj` is nonempty. -/
theorem kSet_nonempty {j : L} (hj : SupIrred j) : (KSet hj).Nonempty :=
  ⟨hj.uniqueCover, uniqueCover_mem_kSet hj⟩

/-- Equivalence `u ∈ KSet hj ↔ u ⊓ j = hj.uniqueCover`. -/
theorem mem_kSet_iff_inf_eq {j : L} (hj : SupIrred j) {u : L} :
    u ∈ KSet hj ↔ u ⊓ j = hj.uniqueCover := by
  refine ⟨fun ⟨hcov, hnj⟩ ↦ le_antisymm ?_ (le_inf hcov hj.uniqueCover_covBy.le),
    fun h ↦ ⟨h ▸ inf_le_left, fun hju ↦
      hj.uniqueCover_covBy.lt.ne' ((inf_eq_right.mpr hju).symm.trans h)⟩⟩
  exact hj.lt_iff_le_uniqueCover.mp
    (lt_of_le_of_ne inf_le_right fun heq ↦ hnj (heq ▸ inf_le_left))

/-- For a meet-irreducible `m` in finite `L`, `KSigmaSet hm` is
`{v : L | v ≤ hm.uniqueCover ∧ ¬ v ≤ m}`. -/
def KSigmaSet {m : L} (hm : InfIrred m) : Set L := {v : L | v ≤ hm.uniqueCover ∧ ¬ v ≤ m}

/-- Definitional unfolding of `KSigmaSet`. -/
lemma kSigmaSet_def {m : L} (hm : InfIrred m) :
    KSigmaSet hm = {v : L | v ≤ hm.uniqueCover ∧ ¬ v ≤ m} := by rfl

/-- Membership characterization of `KSigmaSet hm`. -/
@[simp, grind =] lemma mem_kSigmaSet_iff {m : L} (hm : InfIrred m) (v : L) :
    v ∈ KSigmaSet hm ↔ v ≤ hm.uniqueCover ∧ ¬ v ≤ m := by rfl

/-- The unique upper cover `hm.uniqueCover` belongs to `KSigmaSet hm`. -/
theorem uniqueCover_mem_kSigmaSet {m : L} (hm : InfIrred m) : hm.uniqueCover ∈ KSigmaSet hm :=
  ⟨le_rfl, hm.covBy_uniqueCover.lt.not_ge⟩

/-- `KSigmaSet hm` is nonempty. -/
theorem kSigmaSet_nonempty {m : L} (hm : InfIrred m) : (KSigmaSet hm).Nonempty :=
  ⟨hm.uniqueCover, uniqueCover_mem_kSigmaSet hm⟩

/-- Equivalence `v ∈ KSigmaSet hm ↔ v ⊔ m = hm.uniqueCover`. -/
theorem mem_kSigmaSet_iff_sup_eq {m : L} (hm : InfIrred m) {v : L} :
    v ∈ KSigmaSet hm ↔ v ⊔ m = hm.uniqueCover := by
  refine ⟨fun ⟨hcov, hnm⟩ ↦ le_antisymm (sup_le hcov hm.covBy_uniqueCover.le) ?_,
    fun h ↦ ⟨h ▸ le_sup_left, fun hvm ↦
      hm.covBy_uniqueCover.lt.ne ((sup_eq_right.mpr hvm).symm.trans h)⟩⟩
  exact hm.lt_iff_uniqueCover_le.mp
    (lt_of_le_of_ne le_sup_right fun heq ↦ hnm (heq ▸ le_sup_left))

private lemma uniqueCover_toDual_of_infIrred {m : L} (hm : InfIrred m) :
    (supIrred_toDual.mpr hm).uniqueCover = OrderDual.toDual hm.uniqueCover :=
  ((supIrred_toDual.mpr hm).eq_uniqueCover_of_covBy
    (toDual_covBy_toDual_iff.mpr hm.covBy_uniqueCover)).symm

private lemma toDual_mem_kSet_iff {m : L} (hm : InfIrred m) (v : L) :
    OrderDual.toDual v ∈ KSet (supIrred_toDual.mpr hm) ↔ v ∈ KSigmaSet hm := by
  simp [uniqueCover_toDual_of_infIrred hm]

private lemma isGreatest_kSet_toDual_iff {m : L} (hm : InfIrred m) (j : L) :
    IsGreatest (KSet (supIrred_toDual.mpr hm)) (OrderDual.toDual j) ↔
      IsLeast (KSigmaSet hm) j :=
  ⟨fun h ↦ ⟨(toDual_mem_kSet_iff hm j).mp h.1, fun v hv ↦
      h.2 ((toDual_mem_kSet_iff hm v).mpr hv)⟩,
   fun h ↦ ⟨(toDual_mem_kSet_iff hm j).mpr h.1, fun u hu ↦
      h.2 ((toDual_mem_kSet_iff hm (OrderDual.ofDual u)).mp hu)⟩⟩

/-- Any greatest element `m` of `KSet hj` is meet-irreducible (`InfIrred m`). -/
theorem infIrred_of_isGreatest_kSet {j m : L} (hj : SupIrred j)
    (hm : IsGreatest (KSet hj) m) : InfIrred m := by
  refine ⟨not_isMax_iff.mpr ⟨j ⊔ m, lt_of_le_of_ne le_sup_right fun h ↦
    hm.1.2 (h ▸ le_sup_left)⟩, fun a b hab ↦ ?_⟩
  by_contra! hne
  have hle : ∀ {c : L}, m ≤ c → c ≠ m → j ≤ c := fun hmc hcm ↦ by
    by_contra hnj; exact hcm (le_antisymm (hm.2 ⟨hm.1.1.trans hmc, hnj⟩) hmc)
  exact hm.1.2 (hab ▸ le_inf (hle (hab ▸ inf_le_left) hne.1) (hle (hab ▸ inf_le_right) hne.2))

/-- Any least element `j` of `KSigmaSet hm` is join-irreducible (`SupIrred j`). -/
theorem supIrred_of_isLeast_kSigmaSet {m j : L} (hm : InfIrred m)
    (hj : IsLeast (KSigmaSet hm) j) : SupIrred j :=
  infIrred_toDual.mp <| infIrred_of_isGreatest_kSet (supIrred_toDual.mpr hm)
    ((isGreatest_kSet_toDual_iff hm j).mpr hj)

/-- If `IsGreatest (KSet hj) m`, then `j ⊔ m` is the unique upper cover of `m`. -/
theorem uniqueCover_eq_sup_of_isGreatest_kSet {j m : L} (hj : SupIrred j)
    (hm_gt : IsGreatest (KSet hj) m) (hm : InfIrred m) : hm.uniqueCover = j ⊔ m := by
  refine (hm.eq_uniqueCover_of_covBy ⟨lt_of_le_of_ne le_sup_right fun h ↦
    hm_gt.1.2 (h ▸ le_sup_left), fun x hmx hxm ↦ hxm.not_ge (sup_le ?_ hmx.le)⟩).symm
  by_contra hnjx; exact hmx.not_ge (hm_gt.2 ⟨hm_gt.1.1.trans hmx.le, hnjx⟩)

/-- If `IsLeast (KSigmaSet hm) j`, then `j ⊓ m` is the unique lower cover of `j`. -/
theorem uniqueCover_eq_inf_of_isLeast_kSigmaSet {m j : L} (hm : InfIrred m)
    (hj_lt : IsLeast (KSigmaSet hm) j) (hj : SupIrred j) : hj.uniqueCover = j ⊓ m := by
  refine (hj.eq_uniqueCover_of_covBy ⟨lt_of_le_of_ne inf_le_left fun h ↦
    hj_lt.1.2 (h ▸ inf_le_right), fun x hx_gt hx_lt ↦ hx_gt.not_ge (le_inf hx_lt.le ?_)⟩).symm
  by_contra hnxm; exact hx_lt.not_ge (hj_lt.2 ⟨hx_lt.le.trans hj_lt.1.1, hnxm⟩)

private lemma exists_supIrred_le_of_not_le {a b : L} (hab : ¬ a ≤ b) :
    ∃ (j : L) (hj : SupIrred j), j ≤ a ∧ ¬ j ≤ b ∧ hj.uniqueCover ≤ b := by
  obtain ⟨j, hjS, hjmin⟩ :=
    (Set.toFinite {u : L | u ≤ a ∧ ¬ u ≤ b}).exists_minimal ⟨a, le_rfl, hab⟩
  have hj : SupIrred j := by
    refine ⟨fun hmin ↦ hjS.2 ((hmin inf_le_left).trans inf_le_right), fun u v huv ↦ ?_⟩
    have hbr : ∀ {w : L}, w ≤ j → ¬ w ≤ b → w = j := fun hwj hwb ↦
      le_antisymm hwj (hjmin ⟨hwj.trans hjS.1, hwb⟩ hwj)
    by_cases hub : u ≤ b
    · by_cases hvb : v ≤ b
      · exact (hjS.2 (huv ▸ sup_le hub hvb)).elim
      · exact Or.inr (hbr (huv ▸ le_sup_right) hvb)
    · exact Or.inl (hbr (huv ▸ le_sup_left) hub)
  exact ⟨j, hj, hjS.1, hjS.2, by_contra fun hnb ↦ hj.uniqueCover_covBy.lt.not_ge
    (hjmin ⟨hj.uniqueCover_covBy.le.trans hjS.1, hnb⟩ hj.uniqueCover_covBy.le)⟩

/-- **Day–Jónsson–Nation characterization of `SD_∧`**: a finite lattice `L` is
meet-semidistributive iff `KSet hj` has a greatest element for every join-irreducible `j`. -/
theorem isMeetSemidistributive_iff_forall_isGreatest_kSet :
    IsMeetSemidistributive L ↔ ∀ (j : L) (hj : SupIrred j), ∃ m : L, IsGreatest (KSet hj) m := by
  constructor
  · -- Step 1: Under `SD_∧`, the join of all elements of `KSet hj` stays in `KSet hj`.
    intro _ j hj
    let S : Finset L := (KSet hj).toFinite.toFinset
    have hS : S.Nonempty :=
      ⟨hj.uniqueCover, (Set.Finite.mem_toFinset _).mpr (uniqueCover_mem_kSet hj)⟩
    have hinf_eq : ∀ T : Finset L, (hT : T.Nonempty) → (∀ u ∈ T, u ∈ KSet hj) →
        j ⊓ T.sup' hT id = hj.uniqueCover := by
      intro T hT
      induction hT using Finset.Nonempty.cons_induction with
      | singleton u =>
        intro hu; simpa only [Finset.sup'_singleton, id_eq, inf_comm j u] using
          (mem_kSet_iff_inf_eq hj).mp (hu u (Finset.mem_singleton_self u))
      | cons u s _ hs ih =>
        intro hu; rw [Finset.sup'_cons hs]
        exact IsMeetSemidistributive.inf_sup_eq
          ((inf_comm j u).trans ((mem_kSet_iff_inf_eq hj).mp (hu u (Finset.mem_cons_self u s))))
          (ih fun v hv ↦ hu v (Finset.mem_cons_of_mem hv))
    exact ⟨S.sup' hS id, (mem_kSet_iff_inf_eq hj).mpr (by
        rw [inf_comm]; exact hinf_eq S hS fun u hu ↦ (Set.Finite.mem_toFinset _).mp hu),
      fun u hu ↦ Finset.le_sup' id ((Set.Finite.mem_toFinset _).mpr hu)⟩
  · -- Step 2: Conversely, a failure of `SD_∧` yields a minimal `j ≤ x ⊓ (y ⊔ z)` separating
    -- `x ⊓ y` from `x ⊓ (y ⊔ z)`, contradicting `y, z ∈ KSet hj`.
    intro h; refine ⟨fun x y z hxyz ↦ le_antisymm ?_ (inf_le_inf_left x le_sup_left)⟩
    by_contra hnot
    obtain ⟨j, hj, hja, hnjw, hcov⟩ := exists_supIrred_le_of_not_le hnot
    obtain ⟨m, hm⟩ := h j hj
    exact hm.1.2 ((hja.trans inf_le_right).trans (sup_le
      (hm.2 ⟨hcov.trans inf_le_right, fun hle ↦ hnjw (le_inf (hja.trans inf_le_left) hle)⟩)
      (hm.2 ⟨hcov.trans (hxyz ▸ inf_le_right),
        fun hle ↦ hnjw (hxyz ▸ le_inf (hja.trans inf_le_left) hle)⟩)))

/-- **Dual Day–Jónsson–Nation characterization of `SD_∨`**: a finite lattice `L` is
join-semidistributive iff `KSigmaSet hm` has a least element for every meet-irreducible `m`. -/
theorem isJoinSemidistributive_iff_forall_isLeast_kSigmaSet :
    IsJoinSemidistributive L ↔
      ∀ (m : L) (hm : InfIrred m), ∃ j : L, IsLeast (KSigmaSet hm) j := by
  rw [← isMeetSemidistributive_toDual_iff, isMeetSemidistributive_iff_forall_isGreatest_kSet]
  refine ⟨fun h m hm ↦ ?_, fun h j hj ↦ ?_⟩
  · obtain ⟨u, hu⟩ := h (OrderDual.toDual m) (supIrred_toDual.mpr hm)
    exact ⟨OrderDual.ofDual u, (isGreatest_kSet_toDual_iff hm (OrderDual.ofDual u)).mp hu⟩
  · have hm : InfIrred (OrderDual.ofDual j) := (supIrred_toDual (a := OrderDual.ofDual j)).mp hj
    obtain ⟨u, hu⟩ := h (OrderDual.ofDual j) hm
    exact ⟨OrderDual.toDual u, (isGreatest_kSet_toDual_iff hm u).mpr hu⟩

/-- In a finite meet-semidistributive lattice, `kappa x` is the greatest element of `KSet x.2`. -/
noncomputable def kappa [IsMeetSemidistributive L]
    (x : {j : L // SupIrred j}) : {m : L // InfIrred m} :=
  let h := isMeetSemidistributive_iff_forall_isGreatest_kSet.mp ‹_› x.val x.property
  ⟨h.choose, infIrred_of_isGreatest_kSet x.property h.choose_spec⟩

/-- `kappa x` is the greatest element of `KSet x.2`. -/
theorem isGreatest_kSet_kappa [IsMeetSemidistributive L]
    (x : {j : L // SupIrred j}) : IsGreatest (KSet x.property) (kappa x).val :=
  (isMeetSemidistributive_iff_forall_isGreatest_kSet.mp ‹_› x.val x.property).choose_spec

/-- The underlying element `(kappa x).1` lies in `KSet x.2`. -/
theorem coe_kappa_mem_kSet [IsMeetSemidistributive L]
    (x : {j : L // SupIrred j}) : (kappa x).val ∈ KSet x.property := (isGreatest_kSet_kappa x).1

/-- Meet identity `x.1 ⊓ (kappa x).1 = x.2.uniqueCover`. -/
theorem kappa_inf_eq_uniqueCover [IsMeetSemidistributive L]
    (x : {j : L // SupIrred j}) : x.val ⊓ (kappa x).val = x.property.uniqueCover :=
  inf_comm (kappa x).val x.val ▸ (mem_kSet_iff_inf_eq x.property).mp (coe_kappa_mem_kSet x)

/-- Join identity `x.1 ⊔ (kappa x).1 = (kappa x).2.uniqueCover`. -/
theorem kappa_sup_eq_uniqueCover [IsMeetSemidistributive L]
    (x : {j : L // SupIrred j}) : x.val ⊔ (kappa x).val = (kappa x).property.uniqueCover :=
  (uniqueCover_eq_sup_of_isGreatest_kSet x.property (isGreatest_kSet_kappa x)
      (kappa x).property).symm

private lemma exists_supIrred_kappa_eq [IsMeetSemidistributive L] {a m : L} (hm : InfIrred m)
    (ha_cov : a ≤ hm.uniqueCover) (ha : ¬ a ≤ m) :
    ∃ (j : L) (hj : SupIrred j), j ≤ a ∧ kappa ⟨j, hj⟩ = ⟨m, hm⟩ := by
  obtain ⟨j, hj, hja, hnjm, hjcov⟩ := exists_supIrred_le_of_not_le ha
  have hm_le : m ≤ (kappa ⟨j, hj⟩).val := (isGreatest_kSet_kappa ⟨j, hj⟩).2 ⟨hjcov, hnjm⟩
  have hm_eq : m = (kappa ⟨j, hj⟩).val := by_contra fun hne ↦ (coe_kappa_mem_kSet ⟨j, hj⟩).2
    (hja.trans (ha_cov.trans (hm.lt_iff_uniqueCover_le.mp (lt_of_le_of_ne hm_le hne))))
  exact ⟨j, hj, hja, Subtype.ext hm_eq.symm⟩

/-- In a finite meet-semidistributive lattice, `kappa` is surjective. -/
theorem kappa_surjective [IsMeetSemidistributive L] : Function.Surjective (kappa (L := L)) := by
  rintro ⟨m, hm⟩
  obtain ⟨j, hj, -, hkap⟩ := exists_supIrred_kappa_eq hm le_rfl hm.covBy_uniqueCover.lt.not_ge
  exact ⟨⟨j, hj⟩, hkap⟩

/-- In a finite join-semidistributive lattice, `kappaSigma y` is the least element of
`KSigmaSet y.2`. -/
noncomputable def kappaSigma [IsJoinSemidistributive L]
    (y : {m : L // InfIrred m}) : {j : L // SupIrred j} :=
  let h := isJoinSemidistributive_iff_forall_isLeast_kSigmaSet.mp ‹_› y.val y.property
  ⟨h.choose, supIrred_of_isLeast_kSigmaSet y.property h.choose_spec⟩

/-- `kappaSigma y` is the least element of `KSigmaSet y.2`. -/
theorem isLeast_kSigmaSet_kappaSigma [IsJoinSemidistributive L]
    (y : {m : L // InfIrred m}) : IsLeast (KSigmaSet y.property) (kappaSigma y).val :=
  (isJoinSemidistributive_iff_forall_isLeast_kSigmaSet.mp ‹_› y.val y.property).choose_spec

/-- The underlying element `(kappaSigma y).1` lies in `KSigmaSet y.2`. -/
theorem coe_kappaSigma_mem_kSigmaSet [IsJoinSemidistributive L]
    (y : {m : L // InfIrred m}) : (kappaSigma y).val ∈ KSigmaSet y.property :=
  (isLeast_kSigmaSet_kappaSigma y).1

/-- Join identity `(kappaSigma y).1 ⊔ y.1 = y.2.uniqueCover`. -/
theorem kappaSigma_sup_eq_uniqueCover [IsJoinSemidistributive L]
    (y : {m : L // InfIrred m}) : (kappaSigma y).val ⊔ y.val = y.property.uniqueCover :=
  (mem_kSigmaSet_iff_sup_eq y.property).mp (coe_kappaSigma_mem_kSigmaSet y)

/-- Meet identity `(kappaSigma y).1 ⊓ y.1 = (kappaSigma y).2.uniqueCover`. -/
theorem kappaSigma_inf_eq_uniqueCover [IsJoinSemidistributive L]
    (y : {m : L // InfIrred m}) : (kappaSigma y).val ⊓ y.val =
        (kappaSigma y).property.uniqueCover :=
  (uniqueCover_eq_inf_of_isLeast_kSigmaSet y.property
    (isLeast_kSigmaSet_kappaSigma y) (kappaSigma y).property).symm

/-- In a finite join-semidistributive lattice, `kappaSigma` is surjective. -/
theorem kappaSigma_surjective [IsJoinSemidistributive L] :
    Function.Surjective (kappaSigma (L := L)) := by
  rintro ⟨j, hj⟩
  obtain ⟨z', hz'⟩ := kappa_surjective (L := Lᵒᵈ) ⟨OrderDual.toDual j, infIrred_toDual.mpr hj⟩
  have hm : InfIrred (OrderDual.ofDual z'.val) := supIrred_toDual.mp z'.property
  have hgt := isGreatest_kSet_kappa z'; rw [hz'] at hgt
  exact ⟨⟨OrderDual.ofDual z'.val, hm⟩, Subtype.ext (((isGreatest_kSet_toDual_iff hm j).mp
    hgt).unique (isLeast_kSigmaSet_kappaSigma ⟨OrderDual.ofDual z'.val, hm⟩)).symm⟩

/-- Under `[IsSemidistributive L]`, `kappaSigma` is a left inverse to `kappa`. -/
theorem kappaSigma_kappa [IsSemidistributive L] (x : {j : L // SupIrred j}) :
    kappaSigma (kappa x) = x := by
  have hle : (kappaSigma (kappa x)).val ≤ x.val := (isLeast_kSigmaSet_kappaSigma (kappa x)).2
    ⟨(kappa_sup_eq_uniqueCover x).symm ▸ le_sup_left, (coe_kappa_mem_kSet x).2⟩
  apply Subtype.ext; by_contra hne
  exact (coe_kappaSigma_mem_kSigmaSet (kappa x)).2
    ((x.property.lt_iff_le_uniqueCover.mp (lt_of_le_of_ne hle hne)).trans (coe_kappa_mem_kSet x).1)

/-- Under `[IsSemidistributive L]`, `kappa` is a left inverse to `kappaSigma`. -/
theorem kappa_kappaSigma [IsSemidistributive L] (y : {m : L // InfIrred m}) :
    kappa (kappaSigma y) = y := by
  have hle : y.val ≤ (kappa (kappaSigma y)).val := (isGreatest_kSet_kappa (kappaSigma y)).2
    ⟨(kappaSigma_inf_eq_uniqueCover y).symm ▸ inf_le_right, (coe_kappaSigma_mem_kSigmaSet y).2⟩
  apply Subtype.ext; by_contra hne
  exact (coe_kappa_mem_kSet (kappaSigma y)).2 ((coe_kappaSigma_mem_kSigmaSet y).1.trans
    (y.property.lt_iff_uniqueCover_le.mp (lt_of_le_of_ne hle (Ne.symm hne))))

/-- Canonical bijection `{j : L // SupIrred j} ≃ {m : L // InfIrred m}` in a finite
semidistributive lattice. -/
noncomputable def kappaEquiv [IsSemidistributive L] :
    {j : L // SupIrred j} ≃ {m : L // InfIrred m} where
  toFun := kappa
  invFun := kappaSigma
  left_inv := kappaSigma_kappa
  right_inv := kappa_kappaSigma

/-- Definitional unfolding of `kappaEquiv`. -/
lemma kappaEquiv_def [IsSemidistributive L] :
    (kappaEquiv : {j : L // SupIrred j} ≃ {m : L // InfIrred m}) =
      ⟨kappa, kappaSigma, kappaSigma_kappa, kappa_kappaSigma⟩ := by rfl

/-- Forward application of `kappaEquiv` is `kappa`. -/
@[simp, grind =] theorem kappaEquiv_apply [IsSemidistributive L] (x : {j : L // SupIrred j}) :
    kappaEquiv x = kappa x := by rfl

/-- Inverse application of `kappaEquiv` is `kappaSigma`. -/
@[simp, grind =] theorem kappaEquiv_symm_apply [IsSemidistributive L]
    (y : {m : L // InfIrred m}) : kappaEquiv.symm y = kappaSigma y := by rfl

/-- In any finite semidistributive lattice, `SupIrred` and `InfIrred` have equal cardinality. -/
theorem card_supIrred_eq_card_infIrred [IsSemidistributive L] :
    Nat.card {j : L // SupIrred j} = Nat.card {m : L // InfIrred m} := Nat.card_congr kappaEquiv

/-- **Meet-semidistributive cardinality criterion**: a finite meet-semidistributive lattice `L` is
semidistributive iff it has equally many join-irreducible and meet-irreducible elements. -/
theorem isSemidistributive_iff_card_supIrred_eq_infIrred_of_meet [IsMeetSemidistributive L] :
    IsSemidistributive L ↔ Nat.card {j : L // SupIrred j} = Nat.card {m : L // InfIrred m} := by
  refine ⟨fun _ ↦ card_supIrred_eq_card_infIrred, fun hcard ↦ ?_⟩
  -- Step 1: Equal cardinality turns the surjection `kappa` into a bijection.
  let _ : Fintype {j : L // SupIrred j} := Fintype.ofFinite _
  let _ : Fintype {m : L // InfIrred m} := Fintype.ofFinite _
  have hbij : Function.Bijective (kappa (L := L)) :=
    (Fintype.bijective_iff_surjective_and_card (kappa (L := L))).mpr
      ⟨kappa_surjective, by simpa only [Nat.card_eq_fintype_card] using hcard⟩
  -- Step 2: For each meet-irreducible `m`, its unique `kappa`-preimage `j` is least in
  -- `KSigmaSet hm`, establishing `SD_∨`.
  have _ : IsJoinSemidistributive L := by
    rw [isJoinSemidistributive_iff_forall_isLeast_kSigmaSet]; intro m hm
    obtain ⟨⟨j, hj⟩, hj_eq⟩ := kappa_surjective (L := L) ⟨m, hm⟩
    have hm_gt := isGreatest_kSet_kappa ⟨j, hj⟩; rw [hj_eq] at hm_gt
    refine ⟨j, ⟨(uniqueCover_eq_sup_of_isGreatest_kSet hj hm_gt hm).symm ▸ le_sup_left,
      hm_gt.1.2⟩, fun v hv ↦ ?_⟩
    obtain ⟨j', hj', hj'v, hkap_eq⟩ := exists_supIrred_kappa_eq hm hv.1 hv.2
    have hj'_eq : j' = j := congrArg Subtype.val (hbij.1 (hkap_eq.trans hj_eq.symm))
    exact hj'_eq ▸ hj'v
  exact ⟨⟩

/-- **Join-semidistributive cardinality criterion**: a finite join-semidistributive lattice `L` is
semidistributive iff it has equally many join-irreducible and meet-irreducible elements. -/
theorem isSemidistributive_iff_card_supIrred_eq_infIrred_of_join [IsJoinSemidistributive L] :
    IsSemidistributive L ↔ Nat.card {j : L // SupIrred j} = Nat.card {m : L // InfIrred m} := by
  have e₁ : {j : Lᵒᵈ // SupIrred j} ≃ {m : L // InfIrred m} :=
    ⟨fun x ↦ ⟨OrderDual.ofDual x.val, supIrred_toDual.mp x.property⟩,
     fun y ↦ ⟨OrderDual.toDual y.val, supIrred_toDual.mpr y.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have e₂ : {m : Lᵒᵈ // InfIrred m} ≃ {j : L // SupIrred j} :=
    ⟨fun x ↦ ⟨OrderDual.ofDual x.val, infIrred_toDual.mp x.property⟩,
     fun y ↦ ⟨OrderDual.toDual y.val, infIrred_toDual.mpr y.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← isSemidistributive_toDual_iff, isSemidistributive_iff_card_supIrred_eq_infIrred_of_meet,
    Nat.card_congr e₁, Nat.card_congr e₂, eq_comm]

end KappaDuality

end Lattice

section

open Lattice

namespace PaperLib.Lattice

variable {L : Type*} [Lattice L] [Finite L]

/-- Uniqueness characterization of `kappa`: `(kappa x).1 = m ↔ IsGreatest (KSet x.2) m`. -/
theorem kappa_eq_iff [IsMeetSemidistributive L]
    {x : {j : L // SupIrred j}} {m : L} : (kappa x).val = m ↔ IsGreatest (KSet x.property) m :=
  ⟨fun h ↦ h ▸ isGreatest_kSet_kappa x, fun hm ↦ (isGreatest_kSet_kappa x).unique hm⟩

/-- Uniqueness characterization of `kappaSigma`:
`(kappaSigma y).1 = j ↔ IsLeast (KSigmaSet y.2) j`. -/
theorem kappaSigma_eq_iff [IsJoinSemidistributive L]
    {y : {m : L // InfIrred m}} {j : L} : (kappaSigma y).val = j ↔
        IsLeast (KSigmaSet y.property) j :=
  ⟨fun h ↦ h ▸ isLeast_kSigmaSet_kappaSigma y,
    fun hj ↦ (isLeast_kSigmaSet_kappaSigma y).unique hj⟩

end PaperLib.Lattice

end

/-! ### 5. Non-Vacuity and Sharpness Witnesses (`PentagonN5` and `ModularM (Fin 3)`) -/

namespace PentagonN5

/-- The five-element pentagon lattice `PentagonN5` ($\mathcal{N}_5$) is semidistributive
(witnessing that semidistributivity does not imply modularity or distributivity). -/
instance instIsSemidistributive : Lattice.IsSemidistributive PentagonN5 where
  sup_inf_eq_of_sup_eq x y z h := by cases x <;> cases y <;> cases z <;> cases h <;> rfl
  inf_sup_eq_of_inf_eq x y z h := by cases x <;> cases y <;> cases z <;> cases h <;> rfl

end PentagonN5

namespace ModularM

/-- The five-element diamond `ModularM (Fin 3)` ($\mathcal{M}_3$) is not join-semidistributive. -/
theorem not_isJoinSemidistributive_fin_three :
    ¬ Lattice.IsJoinSemidistributive (ModularM (Fin 3)) := fun h ↦ by
  have hsd := h.sup_inf_eq_of_sup_eq (x := atom 0) (y := atom 1) (z := atom 2)
    (by rw [atom_sup_atom_of_ne (by decide), atom_sup_atom_of_ne (by decide)])
  rw [atom_inf_atom_of_ne (by decide), atom_sup_atom_of_ne (by decide), sup_bot] at hsd
  cases hsd

/-- The five-element diamond `ModularM (Fin 3)` ($\mathcal{M}_3$) is not meet-semidistributive. -/
theorem not_isMeetSemidistributive_fin_three :
    ¬ Lattice.IsMeetSemidistributive (ModularM (Fin 3)) := fun h ↦ by
  have hsd := h.inf_sup_eq_of_inf_eq (x := atom 0) (y := atom 1) (z := atom 2)
    (by rw [atom_inf_atom_of_ne (by decide), atom_inf_atom_of_ne (by decide)])
  rw [atom_sup_atom_of_ne (by decide), atom_inf_atom_of_ne (by decide), inf_top] at hsd
  cases hsd

end ModularM
