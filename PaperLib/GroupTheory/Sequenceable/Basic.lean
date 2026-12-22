module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

/-!
# Sequenceable, Binary, R-Sequenceable, and Terraced Groups

Foundational definitions and structural API for combinatorial group sequencings: consecutive
quotients/differences and partial products/sums, sequenceable groups, binary groups,
R-sequenceable groups, terraced groups, and canonical open conjecture predicates.

## Main declarations

- `consecutiveQuotient`, `addConsecutiveDiff`, `partialProd`, `partialSum`,
  `consecutiveQuotient_partialProd`, `partialProd_consecutiveQuotient`, `prod_consecutiveQuotient`.
- `IsSequencing`, `IsPartialProductSequencing`, `IsSequenceable`, `isSequenceable_of_subsingleton`,
  `IsSequenceable.prod_univ_ne_one` (with additive counterparts).
- `IsBinaryGroup`, `isBinaryGroup_iff_existsUnique_sq_eq_one`, `sq_eq_one_iff_eq_one_of_odd_card`,
  `sq_eq_one_iff_eq_one_of_odd_natCard`, `isBinaryGroup_prod_of_odd_card`,
  `isBinaryGroup_prod_of_odd_natCard`, `isAddBinaryGroup_zmod_two_mul`,
  `isAddBinaryGroup_zmod_two_pow`, `isBinaryGroup_prod_zmod_two_pow_of_odd`,
  `isBinaryGroup_prod_zmod_two_pow_of_odd_natCard`, `isSolvable_prod_zmod_two_pow`,
  `not_nonempty_mulEquiv_quaternionGroup_of_odd_prod_zmod_two_pow`,
  `not_nonempty_mulEquiv_quaternionGroup_of_odd_natCard_prod_zmod_two_pow`.
- `rConsecutiveQuotient`, `addRConsecutiveDiff`, `IsRSequencing`, `IsRSequenceable`.
- `IsTerrace`, `IsNormalizedTerrace`, `IsTerraced`, `IsSequenceable.isTerraced`,
  `isTerraced_iff_isSequenceable_of_sq_eq_one`.
- `KeedwellConjectureFor`, `KeedwellConjecture`, `keedwellConjecture_iff_finite`,
  `BaileyConjectureFor`, `BaileyConjecture`, `baileyConjecture_iff_finite`.
-/

@[expose] public section

/-! ### 1. Consecutive Quotients and Partial Products -/

section ConsecutiveQuotient

variable {G H : Type*} [Group G] [Group H]

/-- Consecutive quotients of `g : Fin m → G`: `1` at `0` and `(g (i - 1))⁻¹ * g i` for `i > 0`. -/
@[to_additive addConsecutiveDiff /-- Consecutive differences of `g : Fin m → G`: `0` at `0` and
`-g (i - 1) + g i` for `i > 0`. -/]
def consecutiveQuotient {m : ℕ} (g : Fin m → G) (i : Fin m) : G :=
  if (i : ℕ) = 0 then 1 else (g ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩)⁻¹ * g i

/-- Partial products of `a : Fin m → G`: `a 0` at `0` and `partialProd a k * a (k + 1)` at `k+1`. -/
@[to_additive /-- Partial sums of `a : Fin m → G`: `a 0` at `0` and `partialSum a k + a (k+1)`. -/]
def partialProd {m : ℕ} (a : Fin m → G) (i : Fin m) : G :=
  Nat.rec (motive := fun k ↦ k < m → G) (fun hk ↦ a ⟨0, hk⟩)
    (fun k ih hk ↦ ih (Nat.lt_of_succ_lt hk) * a ⟨k + 1, hk⟩) i.val i.isLt

@[to_additive (attr := simp, grind =) addConsecutiveDiff_mk_zero]
lemma consecutiveQuotient_mk_zero {m : ℕ} (g : Fin m → G) (hm : 0 < m) :
    consecutiveQuotient g ⟨0, hm⟩ = 1 := rfl

@[to_additive (attr := simp, grind =) addConsecutiveDiff_zero]
lemma consecutiveQuotient_zero {m : ℕ} (g : Fin (m + 1) → G) : consecutiveQuotient g 0 = 1 := rfl

@[to_additive addConsecutiveDiff_of_pos]
lemma consecutiveQuotient_of_pos {m : ℕ} (g : Fin m → G) {i : Fin m} (hi : 0 < (i : ℕ)) :
    consecutiveQuotient g i =
      (g ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩)⁻¹ * g i := by
  simp [consecutiveQuotient, Nat.ne_of_gt hi]

@[to_additive (attr := simp, grind =) addConsecutiveDiff_mk_succ]
lemma consecutiveQuotient_mk_succ {m : ℕ} (g : Fin m → G) {k : ℕ} (hk : k + 1 < m) :
    consecutiveQuotient g ⟨k + 1, hk⟩ = (g ⟨k, Nat.lt_of_succ_lt hk⟩)⁻¹ * g ⟨k + 1, hk⟩ := rfl

@[to_additive (attr := simp, grind =) addConsecutiveDiff_succ]
lemma consecutiveQuotient_succ {m : ℕ} (g : Fin (m + 1) → G) (k : Fin m) :
    consecutiveQuotient g k.succ = (g k.castSucc)⁻¹ * g k.succ := rfl

@[to_additive (attr := simp, grind =)]
lemma partialProd_mk_zero {m : ℕ} (a : Fin m → G) (hm : 0 < m) :
    partialProd a ⟨0, hm⟩ = a ⟨0, hm⟩ := rfl

@[to_additive (attr := simp, grind =)]
lemma partialProd_zero {m : ℕ} (a : Fin (m + 1) → G) : partialProd a 0 = a 0 := rfl

@[to_additive (attr := simp, grind =)]
lemma partialProd_mk_succ {m : ℕ} (a : Fin m → G) {k : ℕ} (hk : k + 1 < m) :
    partialProd a ⟨k + 1, hk⟩ = partialProd a ⟨k, Nat.lt_of_succ_lt hk⟩ * a ⟨k + 1, hk⟩ := rfl

@[to_additive (attr := simp, grind =)]
lemma partialProd_succ {m : ℕ} (a : Fin (m + 1) → G) (k : Fin m) :
    partialProd a k.succ = partialProd a k.castSucc * a k.succ := rfl

/-- Left-translating a sequence by `c : G` leaves its consecutive quotients unchanged. -/
@[to_additive (attr := simp) addConsecutiveDiff_const_add]
theorem consecutiveQuotient_const_mul {m : ℕ} (c : G) (g : Fin m → G) (i : Fin m) :
    consecutiveQuotient (fun j ↦ c * g j) i = consecutiveQuotient g i := by
  rcases i with ⟨_ | k, hk⟩ <;> simp [mul_inv_rev, mul_assoc]

/-- Group homomorphisms commute with `consecutiveQuotient`. -/
@[to_additive (attr := simp, grind =) AddMonoidHom.addConsecutiveDiff_comp]
theorem MonoidHom.consecutiveQuotient_comp (f : G →* H) {m : ℕ} (g : Fin m → G) (i : Fin m) :
    consecutiveQuotient (f ∘ g) i = f (consecutiveQuotient g i) := by
  rcases i with ⟨_ | k, hk⟩ <;> simp

/-- Group isomorphisms commute with `consecutiveQuotient`. -/
@[to_additive (attr := simp, grind =) AddEquiv.addConsecutiveDiff_comp]
theorem MulEquiv.consecutiveQuotient_comp (e : G ≃* H) {m : ℕ} (g : Fin m → G) (i : Fin m) :
    consecutiveQuotient (e ∘ g) i = e (consecutiveQuotient g i) :=
  e.toMonoidHom.consecutiveQuotient_comp g i

/-- First projection commutes with `consecutiveQuotient`. -/
@[to_additive (attr := simp, grind =) Prod.fst_addConsecutiveDiff]
theorem Prod.fst_consecutiveQuotient {m : ℕ} (g : Fin m → G × H) (i : Fin m) :
    (consecutiveQuotient g i).1 = consecutiveQuotient (fun j ↦ (g j).1) i :=
  ((MonoidHom.fst G H).consecutiveQuotient_comp g i).symm

/-- Second projection commutes with `consecutiveQuotient`. -/
@[to_additive (attr := simp, grind =) Prod.snd_addConsecutiveDiff]
theorem Prod.snd_consecutiveQuotient {m : ℕ} (g : Fin m → G × H) (i : Fin m) :
    (consecutiveQuotient g i).2 = consecutiveQuotient (fun j ↦ (g j).2) i :=
  ((MonoidHom.snd G H).consecutiveQuotient_comp g i).symm

/-- Consecutive quotients of a paired sequence split coordinatewise. -/
@[to_additive (attr := simp) addConsecutiveDiff_prodMk]
theorem consecutiveQuotient_prodMk {m : ℕ} (g : Fin m → G) (h : Fin m → H) (i : Fin m) :
    consecutiveQuotient (fun j ↦ (g j, h j)) i =
      (consecutiveQuotient g i, consecutiveQuotient h i) :=
  Prod.ext (Prod.fst_consecutiveQuotient _ i) (Prod.snd_consecutiveQuotient _ i)

/-- `Multiplicative.toAdd` converts `consecutiveQuotient` into `addConsecutiveDiff`. -/
@[simp, grind =]
theorem toAdd_consecutiveQuotient {A : Type*} [AddGroup A] {m : ℕ}
    (g : Fin m → Multiplicative A) (i : Fin m) :
    Multiplicative.toAdd (consecutiveQuotient g i) =
      addConsecutiveDiff (Multiplicative.toAdd ∘ g) i := by rcases i with ⟨_ | k, hk⟩ <;> simp

/-- `Multiplicative.ofAdd` converts `addConsecutiveDiff` into `consecutiveQuotient`. -/
@[simp, grind =]
theorem ofAdd_addConsecutiveDiff {A : Type*} [AddGroup A] {m : ℕ} (g : Fin m → A) (i : Fin m) :
    Multiplicative.ofAdd (addConsecutiveDiff g i) =
      consecutiveQuotient (Multiplicative.ofAdd ∘ g) i := by rcases i with ⟨_ | k, hk⟩ <;> simp

/-- For `a : Fin m → G` with `a 0 = 1`, `consecutiveQuotient (partialProd a)` recovers `a`. -/
@[to_additive (attr := simp, grind =) addConsecutiveDiff_partialSum]
theorem consecutiveQuotient_partialProd {m : ℕ} {a : Fin m → G}
    (ha0 : ∀ hm : 0 < m, a ⟨0, hm⟩ = 1) (i : Fin m) :
    consecutiveQuotient (partialProd a) i = a i := by
  rcases i with ⟨_ | k, hk⟩
  · simp [ha0 hk]
  · rw [consecutiveQuotient_mk_succ, partialProd_mk_succ, inv_mul_cancel_left]

/-- Taking partial products of `consecutiveQuotient g` yields `(g 0)⁻¹ * g i`. -/
@[to_additive partialSum_addConsecutiveDiff_eq]
theorem partialProd_consecutiveQuotient_eq {m : ℕ} (g : Fin m → G) (hm : 0 < m) (i : Fin m) :
    partialProd (consecutiveQuotient g) i = (g ⟨0, hm⟩)⁻¹ * g i := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => rw [partialProd_mk_zero, consecutiveQuotient_mk_zero, inv_mul_cancel]
  | succ k ih =>
    rw [partialProd_mk_succ, ih (Nat.lt_of_succ_lt hk), consecutiveQuotient_mk_succ, mul_assoc,
      mul_inv_cancel_left]

/-- For `g : Fin m → G` with `g 0 = 1`, `partialProd (consecutiveQuotient g)` recovers `g`. -/
@[to_additive (attr := simp, grind =) partialSum_addConsecutiveDiff]
theorem partialProd_consecutiveQuotient {m : ℕ} {g : Fin m → G}
    (hg0 : ∀ hm : 0 < m, g ⟨0, hm⟩ = 1) (i : Fin m) :
    partialProd (consecutiveQuotient g) i = g i := by
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  rw [partialProd_consecutiveQuotient_eq g hm i, hg0 hm, inv_one, one_mul]

/-- In a commutative group, the product of all consecutive quotients telescopes. -/
@[to_additive sum_addConsecutiveDiff]
theorem prod_consecutiveQuotient {C : Type*} [CommGroup C] {m : ℕ} (hm : 0 < m) (g : Fin m → C) :
    ∏ i : Fin m, consecutiveQuotient g i =
      (g ⟨0, hm⟩)⁻¹ * g ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_castSucc]
    have hcast : ∀ i : Fin (k + 1),
        consecutiveQuotient g i.castSucc = consecutiveQuotient (g ∘ Fin.castSucc) i := by
      rintro ⟨_ | j, hj⟩ <;> simp
    simp_rw [hcast]
    rw [ih (Nat.succ_pos k) (g ∘ Fin.castSucc), show Fin.last (k + 1) = (Fin.last k).succ from rfl,
      consecutiveQuotient_succ]
    change ((g ⟨0, _⟩)⁻¹ * g ⟨k, _⟩) * ((g ⟨k, _⟩)⁻¹ * g ⟨k + 1, _⟩) = (g ⟨0, _⟩)⁻¹ * g ⟨k + 1, _⟩
    rw [mul_assoc, mul_inv_cancel_left]

end ConsecutiveQuotient

/-! ### 2. Sequenceable Groups -/

/-- A sequencing of `G`: `0 < n`, `g 0 = 1`, and both `g` and `consecutiveQuotient g` bijective. -/
@[to_additive IsAddSequencing /-- An additive sequencing of `G`: `0 < n`, `g 0 = 0`, and both `g`
and `addConsecutiveDiff g` bijective. -/]
def IsSequencing {G : Type*} [Group G] {n : ℕ} (g : Fin n → G) : Prop :=
  ∃ hn : 0 < n, g ⟨0, hn⟩ = 1 ∧ Function.Bijective g ∧ Function.Bijective (consecutiveQuotient g)

/-- A partial-product sequencing of `G`: `0 < n`, `a 0 = 1`, `a` and `partialProd a` bijective. -/
@[to_additive IsAddPartialProductSequencing /-- An additive partial-sum sequencing of `G`:
`0 < n`, `a 0 = 0`, and both `a` and `partialSum a` bijective. -/]
def IsPartialProductSequencing {G : Type*} [Group G] {n : ℕ} (a : Fin n → G) : Prop :=
  ∃ hn : 0 < n, a ⟨0, hn⟩ = 1 ∧ Function.Bijective a ∧ Function.Bijective (partialProd a)

/-- A group `G` is sequenceable (`IsSequenceable G`) if it admits a sequencing `g : Fin n → G`. -/
@[to_additive IsAddSequenceable /-- An additive group `G` is additively sequenceable if it admits
an additive sequencing `g : Fin n → G`. -/]
def IsSequenceable (G : Type*) [Group G] : Prop := ∃ (n : ℕ) (g : Fin n → G), IsSequencing g

section Sequenceable

variable {G H : Type*} [Group G] [Group H]

@[to_additive (attr := simp, grind =) isAddSequencing_iff]
lemma isSequencing_iff {n : ℕ} (g : Fin n → G) :
    IsSequencing g ↔ ∃ hn : 0 < n, g ⟨0, hn⟩ = 1 ∧
      Function.Bijective g ∧ Function.Bijective (consecutiveQuotient g) := Iff.rfl

@[to_additive] lemma IsSequencing.pos {n : ℕ} {g : Fin n → G} (hg : IsSequencing g) : 0 < n :=
  hg.choose

@[to_additive] lemma IsSequencing.apply_zero {n : ℕ} {g : Fin n → G} (hg : IsSequencing g) :
    g ⟨0, hg.pos⟩ = 1 := hg.choose_spec.1

@[to_additive] lemma IsSequencing.bijective {n : ℕ} {g : Fin n → G} (hg : IsSequencing g) :
    Function.Bijective g := hg.choose_spec.2.1

@[to_additive IsAddSequencing.addConsecutiveDiff_bijective]
lemma IsSequencing.consecutiveQuotient_bijective {n : ℕ} {g : Fin n → G} (hg : IsSequencing g) :
    Function.Bijective (consecutiveQuotient g) := hg.choose_spec.2.2

@[to_additive] lemma IsSequencing.finite {n : ℕ} {g : Fin n → G} (hg : IsSequencing g) :
    Finite G := Finite.of_surjective g hg.bijective.2

/-- Any sequencing `g : Fin n → G` of a finite group `G` has length `n = Fintype.card G`. -/
@[to_additive]
theorem IsSequencing.card_eq [Fintype G] {n : ℕ} {g : Fin n → G} (hg : IsSequencing g) :
    n = Fintype.card G := by simpa using Fintype.card_of_bijective hg.bijective

@[to_additive AddEquiv.isAddSequencing_comp]
lemma MulEquiv.isSequencing_comp {n : ℕ} (e : G ≃* H) {g : Fin n → G} (hg : IsSequencing g) :
    IsSequencing (e ∘ g) :=
  ⟨hg.pos, by simp [hg.apply_zero], e.bijective.comp hg.bijective,
    (funext (e.consecutiveQuotient_comp g)).symm ▸
      e.bijective.comp hg.consecutiveQuotient_bijective⟩

@[to_additive (attr := simp, grind =) isAddPartialProductSequencing_iff]
lemma isPartialProductSequencing_iff {n : ℕ} (a : Fin n → G) :
    IsPartialProductSequencing a ↔ ∃ hn : 0 < n, a ⟨0, hn⟩ = 1 ∧
      Function.Bijective a ∧ Function.Bijective (partialProd a) := Iff.rfl

/-- Taking consecutive quotients of a sequencing produces a partial-product sequencing. -/
@[to_additive IsAddSequencing.isAddPartialProductSequencing_addConsecutiveDiff]
theorem IsSequencing.isPartialProductSequencing_consecutiveQuotient {n : ℕ} {g : Fin n → G}
    (hg : IsSequencing g) : IsPartialProductSequencing (consecutiveQuotient g) :=
  ⟨hg.pos, consecutiveQuotient_mk_zero g hg.pos, hg.consecutiveQuotient_bijective,
    (funext (partialProd_consecutiveQuotient (fun _ ↦ hg.apply_zero))).symm ▸ hg.bijective⟩

/-- Taking partial products of a partial-product sequencing produces a sequencing. -/
@[to_additive IsAddPartialProductSequencing.isAddSequencing_partialSum]
theorem IsPartialProductSequencing.isSequencing_partialProd {n : ℕ} {a : Fin n → G}
    (ha : IsPartialProductSequencing a) : IsSequencing (partialProd a) := by
  obtain ⟨hn, ha0, ha_bij, hp_bij⟩ := ha
  exact ⟨hn, by rw [partialProd_mk_zero, ha0], hp_bij,
    (funext (consecutiveQuotient_partialProd (fun _ ↦ ha0))).symm ▸ ha_bij⟩

/-- Equivalence between `IsSequencing g` and `IsPartialProductSequencing (consecutiveQuotient g)`
when `g 0 = 1`. -/
@[to_additive isAddSequencing_iff_isAddPartialProductSequencing]
theorem isSequencing_iff_isPartialProductSequencing {n : ℕ} {g : Fin n → G}
    (hn : 0 < n) (hg0 : g ⟨0, hn⟩ = 1) :
    IsSequencing g ↔ IsPartialProductSequencing (consecutiveQuotient g) :=
  ⟨IsSequencing.isPartialProductSequencing_consecutiveQuotient, fun h ↦
    (funext (partialProd_consecutiveQuotient (fun _ ↦ hg0))) ▸ h.isSequencing_partialProd⟩

@[to_additive (attr := simp, grind =) isAddSequenceable_iff]
lemma isSequenceable_iff : IsSequenceable G ↔ ∃ (n : ℕ) (g : Fin n → G), IsSequencing g := Iff.rfl

@[to_additive] lemma IsSequenceable.finite (hG : IsSequenceable G) : Finite G :=
  let ⟨_, _, hg⟩ := hG; hg.finite

/-- A finite group `G` is sequenceable iff it admits a sequencing on `Fin (Fintype.card G)`. -/
@[to_additive isAddSequenceable_iff_exists_fin_card]
theorem isSequenceable_iff_exists_fin_card [Fintype G] :
    IsSequenceable G ↔ ∃ g : Fin (Fintype.card G) → G, IsSequencing g :=
  ⟨fun ⟨_, g, hg⟩ ↦ hg.card_eq ▸ ⟨g, hg⟩, fun ⟨g, hg⟩ ↦ ⟨Fintype.card G, g, hg⟩⟩

/-- A group `G` is sequenceable if and only if it admits a partial-product sequencing. -/
@[to_additive isAddSequenceable_iff_exists_isAddPartialProductSequencing]
theorem isSequenceable_iff_exists_isPartialProductSequencing :
    IsSequenceable G ↔ ∃ (n : ℕ) (a : Fin n → G), IsPartialProductSequencing a :=
  ⟨fun ⟨n, g, hg⟩ ↦ ⟨n, consecutiveQuotient g, hg.isPartialProductSequencing_consecutiveQuotient⟩,
   fun ⟨n, a, ha⟩ ↦ ⟨n, partialProd a, ha.isSequencing_partialProd⟩⟩

/-- Sequenceability is invariant under multiplicative group isomorphisms `G ≃* H`. -/
@[to_additive AddEquiv.isAddSequenceable_iff]
theorem MulEquiv.isSequenceable_iff (e : G ≃* H) : IsSequenceable G ↔ IsSequenceable H :=
  ⟨fun ⟨n, g, hg⟩ ↦ ⟨n, e ∘ g, e.isSequencing_comp hg⟩,
   fun ⟨n, h, hh⟩ ↦ ⟨n, e.symm ∘ h, e.symm.isSequencing_comp hh⟩⟩

private lemma isSequencing_toAdd_comp_iff {A : Type*} [AddGroup A] {n : ℕ}
    (g : Fin n → Multiplicative A) :
    IsAddSequencing (Multiplicative.toAdd ∘ g) ↔ IsSequencing g := by
  have hcomp : addConsecutiveDiff (Multiplicative.toAdd ∘ g) =
      Multiplicative.toAdd ∘ consecutiveQuotient g :=
    funext fun i ↦ (toAdd_consecutiveQuotient g i).symm
  exact ⟨fun ⟨hn, hg0, hbij, hq⟩ ↦ ⟨hn, Multiplicative.toAdd.injective (by simpa using hg0),
    (Multiplicative.toAdd.bijective.of_comp_iff' g).mp hbij,
    (Multiplicative.toAdd.bijective.of_comp_iff' (consecutiveQuotient g)).mp (hcomp ▸ hq)⟩,
    fun ⟨hn, hg0, hbij, hq⟩ ↦ ⟨hn, by simp [hg0], Multiplicative.toAdd.bijective.comp hbij,
      hcomp ▸ Multiplicative.toAdd.bijective.comp hq⟩⟩

/-- `Multiplicative A` is sequenceable if and only if `A` is additively sequenceable. -/
theorem isSequenceable_multiplicative_iff (A : Type*) [AddGroup A] :
    IsSequenceable (Multiplicative A) ↔ IsAddSequenceable A :=
  ⟨fun ⟨n, g, hg⟩ ↦ ⟨n, Multiplicative.toAdd ∘ g, (isSequencing_toAdd_comp_iff g).mpr hg⟩,
   fun ⟨n, g, hg⟩ ↦ ⟨n, Multiplicative.ofAdd ∘ g,
     (isSequencing_toAdd_comp_iff (Multiplicative.ofAdd ∘ g)).mp hg⟩⟩

/-- Every trivial (`Subsingleton`) group is sequenceable. -/
@[to_additive isAddSequenceable_of_subsingleton]
theorem isSequenceable_of_subsingleton [Subsingleton G] : IsSequenceable G :=
  ⟨1, fun _ ↦ 1, Nat.one_pos, rfl,
    ⟨fun i j _ ↦ Subsingleton.elim i j, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩,
    ⟨fun i j _ ↦ Subsingleton.elim i j, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩⟩

/-- In a nontrivial finite commutative group `C`, if `C` is sequenceable then `∏ x : C, x ≠ 1`. -/
@[to_additive]
theorem IsSequenceable.prod_univ_ne_one {C : Type*} [CommGroup C] [Fintype C] [Nontrivial C]
    (hC : IsSequenceable C) : ∏ x : C, x ≠ 1 := by
  obtain ⟨n, g, hg⟩ := hC
  have hprod : ∏ x : C, x = ∏ i : Fin n, consecutiveQuotient g i :=
    (Fintype.prod_bijective _ hg.consecutiveQuotient_bijective _ _ fun _ ↦ rfl).symm
  rw [hprod, prod_consecutiveQuotient hg.pos g, hg.apply_zero, inv_one, one_mul]
  have h1lt : 1 < n := hg.card_eq ▸ Fintype.one_lt_card
  intro hlast
  have hval : n - 1 = 0 := congr_arg Fin.val (hg.bijective.1 (hlast.trans hg.apply_zero.symm))
  omega

end Sequenceable

/-! ### 3. Binary Groups -/

/-- A group `G` is binary (`IsBinaryGroup G`) if it contains a unique element of order `2`. -/
@[to_additive IsAddBinaryGroup /-- An additive group `G` is additively binary if it contains a
unique element of additive order `2`. -/]
def IsBinaryGroup (G : Type*) [Group G] : Prop := ∃! g : G, orderOf g = 2

section BinaryGroup

variable {G H : Type*} [Group G] [Group H]

@[to_additive (attr := simp, grind =) isAddBinaryGroup_iff]
lemma isBinaryGroup_iff : IsBinaryGroup G ↔ ∃! g : G, orderOf g = 2 := Iff.rfl

/-- An element `g : G` has order `2` if and only if `g ≠ 1` and `g ^ 2 = 1`. -/
@[to_additive addOrderOf_eq_two_iff_ne_zero_and_two_nsmul_eq_zero]
theorem orderOf_eq_two_iff_ne_one_and_sq_eq_one (g : G) :
    orderOf g = 2 ↔ g ≠ 1 ∧ g ^ 2 = 1 := by
  refine ⟨fun h ↦ ⟨fun hg1 ↦ absurd (hg1 ▸ h : orderOf (1 : G) = 2) (by simp),
    h ▸ pow_orderOf_eq_one g⟩, fun ⟨hne, hsq⟩ ↦ ?_⟩
  have hdvd : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
  have hpos : 0 < orderOf g := Nat.pos_of_ne_zero fun h0 ↦ absurd (h0 ▸ hdvd) (by decide)
  have hne1 : orderOf g ≠ 1 := fun h1 ↦ hne (orderOf_eq_one_iff.mp h1)
  have hle : orderOf g ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- A group `G` is binary iff it has a unique non-identity element `g` satisfying `g ^ 2 = 1`. -/
@[to_additive isAddBinaryGroup_iff_existsUnique_two_nsmul_eq_zero]
theorem isBinaryGroup_iff_existsUnique_sq_eq_one :
    IsBinaryGroup G ↔ ∃! g : G, g ≠ 1 ∧ g ^ 2 = 1 := by
  simp only [isBinaryGroup_iff, orderOf_eq_two_iff_ne_one_and_sq_eq_one]

/-- Being a binary group is invariant under multiplicative group isomorphisms `G ≃* H`. -/
@[to_additive AddEquiv.isAddBinaryGroup_iff]
theorem MulEquiv.isBinaryGroup_iff (e : G ≃* H) : IsBinaryGroup G ↔ IsBinaryGroup H := by
  refine ⟨fun ⟨g, hg, huniq⟩ ↦ ⟨e g, (e.orderOf_eq g).trans hg, fun y hy ↦ ?_⟩,
    fun ⟨h, hh, huniq⟩ ↦ ⟨e.symm h, (e.symm.orderOf_eq h).trans hh, fun x hx ↦ ?_⟩⟩
  · rw [← huniq (e.symm y) ((e.symm.orderOf_eq y).trans hy), e.apply_symm_apply]
  · rw [← huniq (e x) ((e.orderOf_eq x).trans hx), e.symm_apply_apply]

/-- `Multiplicative A` is a binary group if and only if `A` is an additive binary group. -/
theorem isBinaryGroup_multiplicative_iff (A : Type*) [AddGroup A] :
    IsBinaryGroup (Multiplicative A) ↔ IsAddBinaryGroup A := by
  simp only [isBinaryGroup_iff, isAddBinaryGroup_iff]
  exact ⟨fun ⟨g, hg, huniq⟩ ↦ ⟨Multiplicative.toAdd g,
      (orderOf_ofAdd_eq_addOrderOf (Multiplicative.toAdd g)).symm.trans hg, fun b hb ↦
      congr_arg Multiplicative.toAdd
        (huniq (Multiplicative.ofAdd b) ((orderOf_ofAdd_eq_addOrderOf b).trans hb))⟩,
    fun ⟨a, ha, huniq⟩ ↦ ⟨Multiplicative.ofAdd a, (orderOf_ofAdd_eq_addOrderOf a).trans ha,
      fun g hg ↦ congr_arg Multiplicative.ofAdd (huniq (Multiplicative.toAdd g)
        ((orderOf_ofAdd_eq_addOrderOf (Multiplicative.toAdd g)).symm.trans hg))⟩⟩

/-- In a finite group of odd order, `x ^ 2 = 1` holds if and only if `x = 1`. -/
@[to_additive two_nsmul_eq_zero_iff_eq_zero_of_odd_card]
theorem sq_eq_one_iff_eq_one_of_odd_card [Fintype G] (hG : Odd (Fintype.card G)) (x : G) :
    x ^ 2 = 1 ↔ x = 1 := by
  refine ⟨fun hsq ↦ ?_, fun hx ↦ by simp [hx]⟩
  by_contra hx1
  obtain ⟨k, hk⟩ := hG
  obtain ⟨m, hm⟩ : 2 ∣ Fintype.card G :=
    ((orderOf_eq_two_iff_ne_one_and_sq_eq_one x).mpr ⟨hx1, hsq⟩) ▸ orderOf_dvd_card
  omega

/-- Taking a direct product with a finite group of odd order preserves `IsBinaryGroup`. -/
@[to_additive isAddBinaryGroup_prod_of_odd_card]
theorem isBinaryGroup_prod_of_odd_card {N K : Type*} [Group N] [Fintype N] [Group K]
    (hN : Odd (Fintype.card N)) : IsBinaryGroup (N × K) ↔ IsBinaryGroup K := by
  simp only [isBinaryGroup_iff_existsUnique_sq_eq_one]
  refine ⟨fun ⟨p, ⟨hpne, hpsq⟩, huniq⟩ ↦ ?_, fun ⟨k, ⟨hkne, hksq⟩, huniq⟩ ↦ ?_⟩
  · have hp1 : p.1 = 1 := (sq_eq_one_iff_eq_one_of_odd_card hN p.1).mp (congr_arg Prod.fst hpsq)
    exact ⟨p.2, ⟨fun h2 ↦ hpne (Prod.ext hp1 h2), congr_arg Prod.snd hpsq⟩, fun y ⟨hyne, hysq⟩ ↦
      congr_arg Prod.snd (huniq (1, y) ⟨fun h ↦ hyne (congr_arg Prod.snd h),
        Prod.ext (one_pow 2) hysq⟩)⟩
  · refine ⟨(1, k), ⟨fun h ↦ hkne (congr_arg Prod.snd h), Prod.ext (one_pow 2) hksq⟩, ?_⟩
    rintro ⟨x, y⟩ ⟨hxyne, hxysq⟩
    have hx : x = 1 := (sq_eq_one_iff_eq_one_of_odd_card hN x).mp (congr_arg Prod.fst hxysq)
    exact Prod.ext hx (huniq y ⟨fun hy ↦ hxyne (Prod.ext hx hy), congr_arg Prod.snd hxysq⟩)

/-- For every `k > 0`, `ZMod (2 * k)` is additively binary (with unique involution `k`). -/
theorem isAddBinaryGroup_zmod_two_mul {k : ℕ} (hk : 0 < k) : IsAddBinaryGroup (ZMod (2 * k)) := by
  have : NeZero (2 * k) := ⟨by omega⟩
  rw [isAddBinaryGroup_iff_existsUnique_two_nsmul_eq_zero]
  refine ⟨(k : ZMod (2 * k)), ⟨fun h0 ↦ ?_, by
    rw [two_nsmul, ← Nat.cast_add, ← two_mul, ZMod.natCast_self]⟩, fun y ⟨hyne, hy2⟩ ↦ ?_⟩
  · have := Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff k (2 * k)).mp h0); omega
  · have hyval : y.val < 2 * k := y.val_lt
    have hypos : 0 < y.val := Nat.pos_of_ne_zero fun hv0 ↦
      hyne (by rw [← ZMod.natCast_zmod_val y, hv0, Nat.cast_zero])
    have hdvd : 2 * k ∣ y.val + y.val := (ZMod.natCast_eq_zero_iff _ _).mp
      (by rw [Nat.cast_add, ZMod.natCast_zmod_val, ← two_nsmul]; exact hy2)
    rw [← two_mul] at hdvd
    obtain ⟨m, hm⟩ : k ∣ y.val := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdvd
    have hm1 : m = 1 := by nlinarith
    rw [← ZMod.natCast_zmod_val y, hm, hm1, mul_one]

/-- For every `l ≥ 1`, the cyclic $2$-group `ZMod (2 ^ l)` is additively binary. -/
theorem isAddBinaryGroup_zmod_two_pow {l : ℕ} (hl : 1 ≤ l) : IsAddBinaryGroup (ZMod (2 ^ l)) := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  rw [show 2 ^ (m + 1) = 2 * 2 ^ m by ring]
  exact isAddBinaryGroup_zmod_two_mul (Nat.two_pow_pos m)

/-- For finite `N` of odd order and `l ≥ 1`, `N × Multiplicative (ZMod (2 ^ l))` is binary. -/
theorem isBinaryGroup_prod_zmod_two_pow_of_odd {N : Type*} [Group N] [Fintype N]
    (hN : Odd (Fintype.card N)) {l : ℕ} (hl : 1 ≤ l) :
    IsBinaryGroup (N × Multiplicative (ZMod (2 ^ l))) :=
  (isBinaryGroup_prod_of_odd_card hN).mpr
    ((isBinaryGroup_multiplicative_iff _).mpr (isAddBinaryGroup_zmod_two_pow hl))

/-- If `N` is solvable, then `N × Multiplicative (ZMod (2 ^ l))` is solvable for every `l : ℕ`. -/
theorem isSolvable_prod_zmod_two_pow {N : Type*} [Group N] [Group.IsSolvable N] (l : ℕ) :
    Group.IsSolvable (N × Multiplicative (ZMod (2 ^ l))) := inferInstance

/-- For finite `N` of odd order and any `l`, `N × Multiplicative (ZMod (2 ^ l))` is not $Q_8$. -/
theorem not_nonempty_mulEquiv_quaternionGroup_of_odd_prod_zmod_two_pow
    {N : Type*} [Group N] [Fintype N] (hN : Odd (Fintype.card N)) (l : ℕ) :
    ¬ Nonempty ((N × Multiplicative (ZMod (2 ^ l))) ≃* QuaternionGroup 2) := by
  rintro ⟨e⟩
  have : NeZero (2 ^ l) := ⟨pow_ne_zero l two_ne_zero⟩
  have hcard : Fintype.card N * 2 ^ l = 8 := by
    have h1 := Fintype.card_congr e.toEquiv
    rwa [Fintype.card_prod, Fintype.card_congr Multiplicative.toAdd, ZMod.card,
      show Fintype.card (QuaternionGroup 2) = 8 by decide] at h1
  have hN1 : Fintype.card N = 1 :=
    (by decide : ∀ d, d ≤ 8 → Odd d → d ∣ 8 → d = 1) (Fintype.card N)
      (Nat.le_of_dvd (by decide) ⟨2 ^ l, hcard.symm⟩) hN ⟨2 ^ l, hcard.symm⟩
  have : Subsingleton N := Fintype.card_le_one_iff_subsingleton.mp hN1.le
  have hcomm : ∀ x y : QuaternionGroup 2, x * y = y * x := fun x y ↦ e.symm.injective <| by
    rw [map_mul, map_mul]
    exact Prod.ext (Subsingleton.elim _ _) (mul_comm (e.symm x).2 (e.symm y).2)
  exact (by decide : (QuaternionGroup.a (1 : ZMod 4) : QuaternionGroup 2) *
    QuaternionGroup.xa (0 : ZMod 4) ≠
    QuaternionGroup.xa (0 : ZMod 4) * QuaternionGroup.a (1 : ZMod 4)) (hcomm _ _)

/-- In a finite group `G` with `Odd (Nat.card G)`, `x ^ 2 = 1` holds if and only if `x = 1`. -/
@[to_additive two_nsmul_eq_zero_iff_eq_zero_of_odd_natCard]
theorem sq_eq_one_iff_eq_one_of_odd_natCard [Finite G] (hG : Odd (Nat.card G)) (x : G) :
    x ^ 2 = 1 ↔ x = 1 := by
  cases nonempty_fintype G
  rw [Nat.card_eq_fintype_card] at hG
  exact sq_eq_one_iff_eq_one_of_odd_card hG x

/-- Taking a direct product with a finite group `N` of odd `Nat.card N` preserves
`IsBinaryGroup`. -/
@[to_additive isAddBinaryGroup_prod_of_odd_natCard]
theorem isBinaryGroup_prod_of_odd_natCard {N K : Type*} [Group N] [Finite N] [Group K]
    (hN : Odd (Nat.card N)) : IsBinaryGroup (N × K) ↔ IsBinaryGroup K := by
  cases nonempty_fintype N
  rw [Nat.card_eq_fintype_card] at hN
  exact isBinaryGroup_prod_of_odd_card hN

/-- For finite `N` with `Odd (Nat.card N)` and `l ≥ 1`, `N × Multiplicative (ZMod (2 ^ l))` is
binary. -/
theorem isBinaryGroup_prod_zmod_two_pow_of_odd_natCard {N : Type*} [Group N] [Finite N]
    (hN : Odd (Nat.card N)) {l : ℕ} (hl : 1 ≤ l) :
    IsBinaryGroup (N × Multiplicative (ZMod (2 ^ l))) := by
  cases nonempty_fintype N
  rw [Nat.card_eq_fintype_card] at hN
  exact isBinaryGroup_prod_zmod_two_pow_of_odd hN hl

/-- For finite `N` with `Odd (Nat.card N)` and any `l`, `N × Multiplicative (ZMod (2 ^ l))` is not
isomorphic to $Q_8$. -/
theorem not_nonempty_mulEquiv_quaternionGroup_of_odd_natCard_prod_zmod_two_pow
    {N : Type*} [Group N] [Finite N] (hN : Odd (Nat.card N)) (l : ℕ) :
    ¬ Nonempty ((N × Multiplicative (ZMod (2 ^ l))) ≃* QuaternionGroup 2) := by
  cases nonempty_fintype N
  rw [Nat.card_eq_fintype_card] at hN
  exact not_nonempty_mulEquiv_quaternionGroup_of_odd_prod_zmod_two_pow hN l

end BinaryGroup

/-! ### 4. R-Sequenceable Groups -/

/-- The cyclic consecutive quotients `(g i)⁻¹ * g ((i + 1) % m)` of `g : Fin m → G`. -/
@[to_additive addRConsecutiveDiff
  /-- The cyclic consecutive differences `-g i + g ((i + 1) % m)`. -/]
def rConsecutiveQuotient {G : Type*} [Group G] {m : ℕ} (g : Fin m → G) (i : Fin m) : G :=
  (g i)⁻¹ * g ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- An R-sequencing of `G`: `g` and `rConsecutiveQuotient g` are injective with range `{a ≠ 1}`. -/
@[to_additive IsAddRSequencing /-- An additive R-sequencing of `G`: `g` and `addRConsecutiveDiff g`
are injective with range `{a ≠ 0}`. -/]
def IsRSequencing {G : Type*} [Group G] {m : ℕ} (g : Fin m → G) : Prop :=
  Function.Injective g ∧ Set.range g = {a : G | a ≠ 1} ∧
    Function.Injective (rConsecutiveQuotient g) ∧
    Set.range (rConsecutiveQuotient g) = {a : G | a ≠ 1}

/-- A group `G` is R-sequenceable (`IsRSequenceable G`) if it admits an R-sequencing. -/
@[to_additive IsAddRSequenceable /-- An additive group `G` is additively R-sequenceable if it
admits an additive R-sequencing. -/]
def IsRSequenceable (G : Type*) [Group G] : Prop := ∃ (m : ℕ) (g : Fin m → G), IsRSequencing g

section RSequenceable

variable {G H : Type*} [Group G] [Group H]

@[to_additive (attr := simp, grind =) addRConsecutiveDiff_apply]
lemma rConsecutiveQuotient_apply {m : ℕ} (g : Fin m → G) (i : Fin m) :
    rConsecutiveQuotient g i =
      (g i)⁻¹ * g ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := rfl

/-- Group homomorphisms commute with `rConsecutiveQuotient`. -/
@[to_additive (attr := simp, grind =) AddMonoidHom.addRConsecutiveDiff_comp]
theorem MonoidHom.rConsecutiveQuotient_comp (f : G →* H) {m : ℕ} (g : Fin m → G) (i : Fin m) :
    rConsecutiveQuotient (f ∘ g) i = f (rConsecutiveQuotient g i) := by simp [rConsecutiveQuotient]

/-- Group isomorphisms commute with `rConsecutiveQuotient`. -/
@[to_additive (attr := simp, grind =) AddEquiv.addRConsecutiveDiff_comp]
theorem MulEquiv.rConsecutiveQuotient_comp (e : G ≃* H) {m : ℕ} (g : Fin m → G) (i : Fin m) :
    rConsecutiveQuotient (e ∘ g) i = e (rConsecutiveQuotient g i) :=
  e.toMonoidHom.rConsecutiveQuotient_comp g i

/-- `Multiplicative.toAdd` converts `rConsecutiveQuotient` into `addRConsecutiveDiff`. -/
@[simp, grind =]
theorem toAdd_rConsecutiveQuotient {A : Type*} [AddGroup A] {m : ℕ}
    (g : Fin m → Multiplicative A) (i : Fin m) :
    Multiplicative.toAdd (rConsecutiveQuotient g i) =
      addRConsecutiveDiff (Multiplicative.toAdd ∘ g) i := by
  simp [rConsecutiveQuotient, addRConsecutiveDiff]

/-- `Multiplicative.ofAdd` converts `addRConsecutiveDiff` into `rConsecutiveQuotient`. -/
@[simp, grind =]
theorem ofAdd_addRConsecutiveDiff {A : Type*} [AddGroup A] {m : ℕ} (g : Fin m → A) (i : Fin m) :
    Multiplicative.ofAdd (addRConsecutiveDiff g i) =
      rConsecutiveQuotient (Multiplicative.ofAdd ∘ g) i := by
  simp [rConsecutiveQuotient, addRConsecutiveDiff]

@[to_additive (attr := simp, grind =) isAddRSequencing_iff]
lemma isRSequencing_iff {m : ℕ} (g : Fin m → G) :
    IsRSequencing g ↔ Function.Injective g ∧ Set.range g = {a : G | a ≠ 1} ∧
      Function.Injective (rConsecutiveQuotient g) ∧
      Set.range (rConsecutiveQuotient g) = {a : G | a ≠ 1} := Iff.rfl

@[to_additive] lemma IsRSequencing.injective {m : ℕ} {g : Fin m → G} (hg : IsRSequencing g) :
    Function.Injective g := hg.1

@[to_additive] lemma IsRSequencing.range_eq {m : ℕ} {g : Fin m → G} (hg : IsRSequencing g) :
    Set.range g = {a : G | a ≠ 1} := hg.2.1

@[to_additive IsAddRSequencing.addRConsecutiveDiff_injective]
lemma IsRSequencing.rConsecutiveQuotient_injective {m : ℕ} {g : Fin m → G}
    (hg : IsRSequencing g) : Function.Injective (rConsecutiveQuotient g) := hg.2.2.1

@[to_additive IsAddRSequencing.range_addRConsecutiveDiff_eq]
lemma IsRSequencing.range_rConsecutiveQuotient_eq {m : ℕ} {g : Fin m → G}
    (hg : IsRSequencing g) : Set.range (rConsecutiveQuotient g) = {a : G | a ≠ 1} := hg.2.2.2

@[to_additive] lemma IsRSequencing.ne_one {m : ℕ} {g : Fin m → G} (hg : IsRSequencing g)
    (i : Fin m) : g i ≠ 1 := by
  have hmem : g i ∈ Set.range g := ⟨i, rfl⟩; rwa [hg.range_eq] at hmem

@[to_additive IsAddRSequencing.addRConsecutiveDiff_ne_zero]
lemma IsRSequencing.rConsecutiveQuotient_ne_one {m : ℕ} {g : Fin m → G} (hg : IsRSequencing g)
    (i : Fin m) : rConsecutiveQuotient g i ≠ 1 := by
  have hmem : rConsecutiveQuotient g i ∈ Set.range (rConsecutiveQuotient g) := ⟨i, rfl⟩
  rwa [hg.range_rConsecutiveQuotient_eq] at hmem

@[to_additive] lemma IsRSequencing.finite {m : ℕ} {g : Fin m → G} (hg : IsRSequencing g) :
    Finite G := Set.finite_univ_iff.mp
  (((hg.range_eq ▸ Set.finite_range g).insert 1).subset fun x _ ↦ em (x = 1))

/-- Any R-sequencing `g : Fin m → G` of a finite group `G` satisfies `m + 1 = Fintype.card G`. -/
@[to_additive]
theorem IsRSequencing.card_eq [Fintype G] {m : ℕ} {g : Fin m → G} (hg : IsRSequencing g) :
    m + 1 = Fintype.card G := by
  classical
  have h1 : (Set.range g).ncard = m := by
    rw [Set.ncard_range_of_injective hg.injective, Nat.card_fin]
  have hcompl : ({a : G | a ≠ 1} : Set G) = (Finset.univ.erase (1 : G) : Set G) := by ext; simp
  rw [← h1, hg.range_eq, hcompl, Set.ncard_coe_finset,
    Finset.card_erase_of_mem (Finset.mem_univ (1 : G)), Finset.card_univ,
    Nat.sub_add_cancel Fintype.card_pos]

/-- Characterization of `IsRSequencing g` when `m + 1 = Fintype.card G`. -/
@[to_additive isAddRSequencing_iff_of_card_eq]
theorem isRSequencing_iff_of_card_eq [Fintype G] {m : ℕ} (hm : m + 1 = Fintype.card G)
    (g : Fin m → G) :
    IsRSequencing g ↔ Function.Injective g ∧ (∀ i, g i ≠ 1) ∧
      Function.Injective (rConsecutiveQuotient g) ∧ (∀ i, rConsecutiveQuotient g i ≠ 1) := by
  classical
  refine ⟨fun hg ↦ ⟨hg.injective, hg.ne_one, hg.rConsecutiveQuotient_injective,
      hg.rConsecutiveQuotient_ne_one⟩, fun ⟨hinj, hne, hqinj, hqne⟩ ↦ ?_⟩
  have hrange : ∀ f : Fin m → G, Function.Injective f → (∀ i, f i ≠ 1) →
      Set.range f = {a : G | a ≠ 1} := fun f hfinj hfne ↦ by
    have hsub : Finset.univ.image f ⊆ Finset.univ.erase (1 : G) := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact Finset.mem_erase.mpr ⟨hfne i, Finset.mem_univ _⟩
    have hcard : (Finset.univ.image f).card = (Finset.univ.erase (1 : G)).card := by
      rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin,
        Finset.card_erase_of_mem (Finset.mem_univ (1 : G)), Finset.card_univ]; omega
    have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
    ext a
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ hfne i, fun ha ↦ by
      rcases Finset.mem_image.mp (heq ▸ Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩) with
        ⟨i, _, rfl⟩
      exact ⟨i, rfl⟩⟩
  exact ⟨hinj, hrange g hinj hne, hqinj, hrange (rConsecutiveQuotient g) hqinj hqne⟩

@[to_additive]
private lemma range_comp_mulEquiv_eq_ne_one (e : G ≃* H) {m : ℕ} {f : Fin m → G}
    (hf : Set.range f = {a : G | a ≠ 1}) : Set.range (e ∘ f) = {b : H | b ≠ 1} := by
  ext b
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hb ↦ ?_⟩
  · have hmem : f i ∈ Set.range f := ⟨i, rfl⟩
    rw [hf] at hmem; exact fun h0 ↦ hmem (e.injective (hi.trans h0 |>.trans (map_one e).symm))
  · have hmem : e.symm b ∈ {a : G | a ≠ 1} :=
      fun h0 ↦ hb (by rw [← e.apply_symm_apply b, h0, map_one])
    rw [← hf] at hmem; rcases hmem with ⟨i, hi⟩; exact ⟨i, by simp [hi]⟩

@[to_additive AddEquiv.isAddRSequencing_comp]
lemma MulEquiv.isRSequencing_comp {m : ℕ} (e : G ≃* H) {g : Fin m → G} (hg : IsRSequencing g) :
    IsRSequencing (e ∘ g) := by
  have hq : rConsecutiveQuotient (e ∘ g) = e ∘ rConsecutiveQuotient g :=
    funext (e.rConsecutiveQuotient_comp g)
  exact ⟨e.injective.comp hg.injective, range_comp_mulEquiv_eq_ne_one e hg.range_eq,
    hq ▸ e.injective.comp hg.rConsecutiveQuotient_injective,
    hq ▸ range_comp_mulEquiv_eq_ne_one e hg.range_rConsecutiveQuotient_eq⟩

@[to_additive (attr := simp, grind =) isAddRSequenceable_iff]
lemma isRSequenceable_iff :
    IsRSequenceable G ↔ ∃ (m : ℕ) (g : Fin m → G), IsRSequencing g := Iff.rfl

@[to_additive] lemma IsRSequenceable.finite (hG : IsRSequenceable G) : Finite G :=
  let ⟨_, _, hg⟩ := hG; hg.finite

/-- R-sequenceability is invariant under multiplicative group isomorphisms `G ≃* H`. -/
@[to_additive AddEquiv.isAddRSequenceable_iff]
theorem MulEquiv.isRSequenceable_iff (e : G ≃* H) : IsRSequenceable G ↔ IsRSequenceable H :=
  ⟨fun ⟨m, g, hg⟩ ↦ ⟨m, e ∘ g, e.isRSequencing_comp hg⟩,
   fun ⟨m, h, hh⟩ ↦ ⟨m, e.symm ∘ h, e.symm.isRSequencing_comp hh⟩⟩

private lemma isRSequencing_toAdd_comp_iff {A : Type*} [AddGroup A] {m : ℕ}
    (g : Fin m → Multiplicative A) :
    IsAddRSequencing (Multiplicative.toAdd ∘ g) ↔ IsRSequencing g := by
  have hcomp : addRConsecutiveDiff (Multiplicative.toAdd ∘ g) =
      Multiplicative.toAdd ∘ rConsecutiveQuotient g :=
    funext fun i ↦ (toAdd_rConsecutiveQuotient g i).symm
  have hrange : ∀ f : Fin m → Multiplicative A,
      Set.range (Multiplicative.toAdd ∘ f) = {a : A | a ≠ 0} ↔
        Set.range f = {a : Multiplicative A | a ≠ 1} := fun f ↦ by
    simp only [Set.ext_iff, Set.mem_range, Function.comp_apply, Set.mem_ofPred_eq]
    refine ⟨fun hf x ↦ ⟨fun ⟨i, hi⟩ ↦ by
        simpa [← hi] using (hf (Multiplicative.toAdd x)).mp ⟨i, congr_arg Multiplicative.toAdd hi⟩,
      fun hx ↦ ?_⟩, fun hf a ↦ ⟨fun ⟨i, hi⟩ h0 ↦ (hf (f i)).mp ⟨i, rfl⟩
        (Multiplicative.toAdd.injective (hi.trans h0)), fun ha ↦ ?_⟩⟩
    · obtain ⟨i, hi⟩ := (hf (Multiplicative.toAdd x)).mpr fun h0 ↦
        hx (Multiplicative.toAdd.injective h0)
      exact ⟨i, Multiplicative.toAdd.injective hi⟩
    · obtain ⟨i, hi⟩ := (hf (Multiplicative.ofAdd a)).mpr fun h1 ↦
        ha (by simpa using congr_arg Multiplicative.toAdd h1)
      exact ⟨i, by simp [hi]⟩
  simp only [isAddRSequencing_iff, isRSequencing_iff, hcomp,
    Multiplicative.toAdd.injective.of_comp_iff, hrange]

/-- `Multiplicative A` is R-sequenceable if and only if `A` is additively R-sequenceable. -/
theorem isRSequenceable_multiplicative_iff (A : Type*) [AddGroup A] :
    IsRSequenceable (Multiplicative A) ↔ IsAddRSequenceable A :=
  ⟨fun ⟨m, g, hg⟩ ↦ ⟨m, Multiplicative.toAdd ∘ g, (isRSequencing_toAdd_comp_iff g).mpr hg⟩,
   fun ⟨m, g, hg⟩ ↦ ⟨m, Multiplicative.ofAdd ∘ g,
     (isRSequencing_toAdd_comp_iff (Multiplicative.ofAdd ∘ g)).mp hg⟩⟩

end RSequenceable

/-! ### 5. Terraced Groups -/

/-- A bijective sequence `g : Fin n → G` is a terrace of `G` if `|{i | q_i ∈ {a, a⁻¹}}| = 2` for
`a ^ 2 ≠ 1` and `|{i | q_i = a}| = 1` for `a ^ 2 = 1`, where `q_i = consecutiveQuotient g i`. -/
@[to_additive IsAddTerrace /-- A bijective sequence `g : Fin n → G` is an additive terrace of `G`
if `|{i | d_i ∈ {a, -a}}| = 2` for `2 • a ≠ 0` and `|{i | d_i = a}| = 1` for `2 • a = 0`. -/]
def IsTerrace {G : Type*} [Group G] {n : ℕ} (g : Fin n → G) : Prop :=
  Function.Bijective g ∧
    (∀ a : G, a ^ 2 ≠ 1 →
      {i : Fin n | consecutiveQuotient g i = a ∨ consecutiveQuotient g i = a⁻¹}.ncard = 2) ∧
    (∀ a : G, a ^ 2 = 1 → {i : Fin n | consecutiveQuotient g i = a}.ncard = 1)

/-- A normalized terrace of `G`: `0 < n`, `g 0 = 1`, and `IsTerrace g`. -/
@[to_additive IsAddNormalizedTerrace /-- A normalized additive terrace: `0 < n`, `g 0 = 0`, and
`IsAddTerrace g`. -/]
def IsNormalizedTerrace {G : Type*} [Group G] {n : ℕ} (g : Fin n → G) : Prop :=
  ∃ hn : 0 < n, g ⟨0, hn⟩ = 1 ∧ IsTerrace g

/-- A group `G` is terraced (`IsTerraced G`) if it admits a terrace `g : Fin n → G`. -/
@[to_additive IsAddTerraced /-- An additive group `G` is additively terraced if it admits an
additive terrace `g : Fin n → G`. -/]
def IsTerraced (G : Type*) [Group G] : Prop := ∃ (n : ℕ) (g : Fin n → G), IsTerrace g

section Terraced

variable {G H : Type*} [Group G] [Group H]

@[to_additive (attr := simp, grind =) isAddTerrace_iff]
lemma isTerrace_iff {n : ℕ} (g : Fin n → G) :
    IsTerrace g ↔ Function.Bijective g ∧
      (∀ a : G, a ^ 2 ≠ 1 →
        {i : Fin n | consecutiveQuotient g i = a ∨ consecutiveQuotient g i = a⁻¹}.ncard = 2) ∧
      (∀ a : G, a ^ 2 = 1 → {i : Fin n | consecutiveQuotient g i = a}.ncard = 1) := Iff.rfl

@[to_additive] lemma IsTerrace.bijective {n : ℕ} {g : Fin n → G} (hg : IsTerrace g) :
    Function.Bijective g := hg.1

@[to_additive IsAddTerrace.ncard_eq_two_of_two_nsmul_ne_zero]
lemma IsTerrace.ncard_eq_two_of_sq_ne_one {n : ℕ} {g : Fin n → G} (hg : IsTerrace g)
    {a : G} (ha : a ^ 2 ≠ 1) :
    {i : Fin n | consecutiveQuotient g i = a ∨ consecutiveQuotient g i = a⁻¹}.ncard = 2 :=
  hg.2.1 a ha

@[to_additive IsAddTerrace.ncard_eq_one_of_two_nsmul_eq_zero]
lemma IsTerrace.ncard_eq_one_of_sq_eq_one {n : ℕ} {g : Fin n → G} (hg : IsTerrace g)
    {a : G} (ha : a ^ 2 = 1) : {i : Fin n | consecutiveQuotient g i = a}.ncard = 1 := hg.2.2 a ha

@[to_additive] lemma IsTerrace.pos {n : ℕ} {g : Fin n → G} (hg : IsTerrace g) : 0 < n :=
  let ⟨i, _⟩ := hg.bijective.2 1; Nat.zero_lt_of_lt i.isLt

@[to_additive] lemma IsTerrace.finite {n : ℕ} {g : Fin n → G} (hg : IsTerrace g) : Finite G :=
  Finite.of_surjective g hg.bijective.2

/-- Any terrace `g : Fin n → G` of a finite group `G` has length `n = Fintype.card G`. -/
@[to_additive]
theorem IsTerrace.card_eq [Fintype G] {n : ℕ} {g : Fin n → G} (hg : IsTerrace g) :
    n = Fintype.card G := by simpa using Fintype.card_of_bijective hg.bijective

/-- Decidable `Finset.univ.filter` characterization of `IsTerrace`. -/
@[to_additive isAddTerrace_iff_card_filter]
theorem isTerrace_iff_card_filter [DecidableEq G] {n : ℕ} (g : Fin n → G) :
    IsTerrace g ↔ Function.Bijective g ∧
      (∀ a : G, a ^ 2 ≠ 1 → (Finset.univ.filter
        (fun i : Fin n ↦ consecutiveQuotient g i = a ∨ consecutiveQuotient g i = a⁻¹)).card = 2) ∧
      (∀ a : G, a ^ 2 = 1 →
        (Finset.univ.filter (fun i : Fin n ↦ consecutiveQuotient g i = a)).card = 1) := by
  have hcard : ∀ (p : Fin n → Prop) [DecidablePred p],
      {i : Fin n | p i}.ncard = (Finset.univ.filter p).card := fun p _ ↦ by
    rw [← Set.ncard_coe_finset]; congr 1; ext; simp
  simp [IsTerrace, hcard]

/-- Left-translating a terrace `g : Fin n → G` by any `c : G` yields a terrace. -/
@[to_additive]
theorem IsTerrace.const_mul {n : ℕ} {g : Fin n → G} (hg : IsTerrace g) (c : G) :
    IsTerrace (fun i ↦ c * g i) :=
  ⟨(Equiv.mulLeft c).bijective.comp hg.bijective,
   fun _ ha ↦ by simpa [consecutiveQuotient_const_mul] using hg.ncard_eq_two_of_sq_ne_one ha,
   fun _ ha ↦ by simpa [consecutiveQuotient_const_mul] using hg.ncard_eq_one_of_sq_eq_one ha⟩

@[to_additive (attr := simp, grind =) isAddNormalizedTerrace_iff]
lemma isNormalizedTerrace_iff {n : ℕ} (g : Fin n → G) :
    IsNormalizedTerrace g ↔ ∃ hn : 0 < n, g ⟨0, hn⟩ = 1 ∧ IsTerrace g := Iff.rfl

@[to_additive] lemma IsNormalizedTerrace.pos {n : ℕ} {g : Fin n → G} (hg : IsNormalizedTerrace g) :
    0 < n := hg.choose

@[to_additive] lemma IsNormalizedTerrace.apply_zero {n : ℕ} {g : Fin n → G}
    (hg : IsNormalizedTerrace g) : g ⟨0, hg.pos⟩ = 1 := hg.choose_spec.1

/-- Every normalized terrace is a terrace. -/
@[to_additive IsAddNormalizedTerrace.isAddTerrace
  /-- Every normalized additive terrace is an additive terrace. -/]
lemma IsNormalizedTerrace.isTerrace {n : ℕ} {g : Fin n → G} (hg : IsNormalizedTerrace g) :
    IsTerrace g := hg.choose_spec.2

/-- Left-translating any terrace `g` by `(g 0)⁻¹` produces a normalized terrace. -/
@[to_additive IsAddTerrace.isAddNormalizedTerrace_const_add]
theorem IsTerrace.isNormalizedTerrace_const_mul {n : ℕ} {g : Fin n → G} (hg : IsTerrace g) :
    IsNormalizedTerrace (fun i ↦ (g ⟨0, hg.pos⟩)⁻¹ * g i) :=
  ⟨hg.pos, inv_mul_cancel (g ⟨0, hg.pos⟩), hg.const_mul (g ⟨0, hg.pos⟩)⁻¹⟩

@[to_additive (attr := simp, grind =) isAddTerraced_iff]
lemma isTerraced_iff : IsTerraced G ↔ ∃ (n : ℕ) (g : Fin n → G), IsTerrace g := Iff.rfl

@[to_additive] lemma IsTerraced.finite (hG : IsTerraced G) : Finite G :=
  let ⟨_, _, hg⟩ := hG; hg.finite

/-- A group `G` is terraced if and only if it admits a normalized terrace. -/
@[to_additive isAddTerraced_iff_exists_isAddNormalizedTerrace]
theorem isTerraced_iff_exists_isNormalizedTerrace :
    IsTerraced G ↔ ∃ (n : ℕ) (g : Fin n → G), IsNormalizedTerrace g :=
  ⟨fun ⟨n, g, hg⟩ ↦ ⟨n, fun i ↦ (g ⟨0, hg.pos⟩)⁻¹ * g i, hg.isNormalizedTerrace_const_mul⟩,
   fun ⟨n, g, hg⟩ ↦ ⟨n, g, hg.isTerrace⟩⟩

@[to_additive AddEquiv.isAddTerrace_comp]
lemma MulEquiv.isTerrace_comp {n : ℕ} (e : G ≃* H) {g : Fin n → G} (hg : IsTerrace g) :
    IsTerrace (e ∘ g) := by
  refine ⟨e.bijective.comp hg.bijective, fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · have hpre : (e.symm b) ^ 2 ≠ 1 := fun hsq ↦ hb (by simpa using congr_arg e hsq)
    have hset : {i : Fin n | consecutiveQuotient (e ∘ g) i = b ∨
          consecutiveQuotient (e ∘ g) i = b⁻¹} =
        {i : Fin n | consecutiveQuotient g i = e.symm b ∨
          consecutiveQuotient g i = (e.symm b)⁻¹} := by
      ext i
      simp only [Set.mem_ofPred_eq, e.consecutiveQuotient_comp, ← map_inv e.symm, e.eq_symm_apply]
    rw [hset]; exact hg.ncard_eq_two_of_sq_ne_one hpre
  · have hset : {i : Fin n | consecutiveQuotient (e ∘ g) i = b} =
        {i : Fin n | consecutiveQuotient g i = e.symm b} := by
      ext i; simp [e.consecutiveQuotient_comp, e.eq_symm_apply]
    rw [hset]; exact hg.ncard_eq_one_of_sq_eq_one (by rw [← map_pow, hb, map_one])

/-- Being terraced is invariant under multiplicative group isomorphisms `G ≃* H`. -/
@[to_additive AddEquiv.isAddTerraced_iff]
theorem MulEquiv.isTerraced_iff (e : G ≃* H) : IsTerraced G ↔ IsTerraced H :=
  ⟨fun ⟨n, g, hg⟩ ↦ ⟨n, e ∘ g, e.isTerrace_comp hg⟩,
   fun ⟨n, h, hh⟩ ↦ ⟨n, e.symm ∘ h, e.symm.isTerrace_comp hh⟩⟩

private lemma isTerrace_toAdd_comp_iff {A : Type*} [AddGroup A] {n : ℕ}
    (g : Fin n → Multiplicative A) :
    IsAddTerrace (Multiplicative.toAdd ∘ g) ↔ IsTerrace g := by
  have hsq : ∀ x : Multiplicative A, x ^ 2 = 1 ↔ 2 • Multiplicative.toAdd x = 0 := fun x ↦
    ⟨fun h ↦ by simpa using congr_arg Multiplicative.toAdd h,
     fun h ↦ Multiplicative.toAdd.injective (by simpa using h)⟩
  have h1set : ∀ a : Multiplicative A, {i : Fin n | consecutiveQuotient g i = a} =
      {i : Fin n | addConsecutiveDiff (Multiplicative.toAdd ∘ g) i = Multiplicative.toAdd a} :=
    fun a ↦ by ext i; simp [← toAdd_consecutiveQuotient]
  have h2set : ∀ a : Multiplicative A,
      {i : Fin n | consecutiveQuotient g i = a ∨ consecutiveQuotient g i = a⁻¹} =
        {i : Fin n | addConsecutiveDiff (Multiplicative.toAdd ∘ g) i = Multiplicative.toAdd a ∨
          addConsecutiveDiff (Multiplicative.toAdd ∘ g) i = -(Multiplicative.toAdd a)} := fun a ↦ by
    ext i; simp only [Set.mem_ofPred_eq, ← toAdd_consecutiveQuotient, ← toAdd_inv]
    exact or_congr Multiplicative.toAdd.injective.eq_iff.symm
      Multiplicative.toAdd.injective.eq_iff.symm
  refine ⟨fun ⟨hbij, h2, h1⟩ ↦ ⟨(Multiplicative.toAdd.bijective.of_comp_iff' g).mp hbij,
      fun a ha ↦ h2set a ▸ h2 _ (mt (hsq a).mpr ha), fun a ha ↦ h1set a ▸ h1 _ ((hsq a).mp ha)⟩,
    fun ⟨hbij, h2, h1⟩ ↦ ⟨Multiplicative.toAdd.bijective.comp hbij,
      fun a ha ↦ (h2set (Multiplicative.ofAdd a)).symm ▸
        h2 _ (mt (hsq (Multiplicative.ofAdd a)).mp ha),
      fun a ha ↦ (h1set (Multiplicative.ofAdd a)).symm ▸
        h1 _ ((hsq (Multiplicative.ofAdd a)).mpr ha)⟩⟩

/-- `Multiplicative A` is terraced if and only if `A` is additively terraced. -/
theorem isTerraced_multiplicative_iff (A : Type*) [AddGroup A] :
    IsTerraced (Multiplicative A) ↔ IsAddTerraced A :=
  ⟨fun ⟨n, g, hg⟩ ↦ ⟨n, Multiplicative.toAdd ∘ g, (isTerrace_toAdd_comp_iff g).mpr hg⟩,
   fun ⟨n, g, hg⟩ ↦ ⟨n, Multiplicative.ofAdd ∘ g,
     (isTerrace_toAdd_comp_iff (Multiplicative.ofAdd ∘ g)).mp hg⟩⟩

/-- Every sequencing of `G` is a normalized terrace of `G`. -/
@[to_additive IsAddSequencing.isAddNormalizedTerrace]
theorem IsSequencing.isNormalizedTerrace {n : ℕ} {g : Fin n → G} (hg : IsSequencing g) :
    IsNormalizedTerrace g := by
  refine ⟨hg.pos, hg.apply_zero, hg.bijective, fun a ha ↦ ?_, fun a _ ↦ ?_⟩
  · obtain ⟨i₁, hi₁⟩ := hg.consecutiveQuotient_bijective.2 a
    obtain ⟨i₂, hi₂⟩ := hg.consecutiveQuotient_bijective.2 a⁻¹
    have hne : i₁ ≠ i₂ := fun heq ↦ ha <| by
      have hinv : a = a⁻¹ := hi₁.symm.trans (heq ▸ hi₂)
      rw [sq]; nth_rw 2 [hinv]; exact mul_inv_cancel a
    have hset : {i : Fin n | consecutiveQuotient g i = a ∨ consecutiveQuotient g i = a⁻¹} =
        {i₁, i₂} := by
      ext i; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.elim
          (fun h0 ↦ Or.inl (hg.consecutiveQuotient_bijective.1 (h0.trans hi₁.symm)))
          (fun h0 ↦ Or.inr (hg.consecutiveQuotient_bijective.1 (h0.trans hi₂.symm))),
        fun h ↦ h.elim (fun h0 ↦ Or.inl (h0 ▸ hi₁)) (fun h0 ↦ Or.inr (h0 ▸ hi₂))⟩
    rw [hset, Set.ncard_pair hne]
  · obtain ⟨i₀, hi₀⟩ := hg.consecutiveQuotient_bijective.2 a
    have hset : {i : Fin n | consecutiveQuotient g i = a} = {i₀} := by
      ext i; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun h ↦ hg.consecutiveQuotient_bijective.1 (h.trans hi₀.symm), fun h ↦ h ▸ hi₀⟩
    rw [hset, Set.ncard_singleton]

/-- Every sequencing of `G` is a terrace of `G`. -/
@[to_additive IsAddSequencing.isAddTerrace]
theorem IsSequencing.isTerrace {n : ℕ} {g : Fin n → G} (hg : IsSequencing g) : IsTerrace g :=
  hg.isNormalizedTerrace.isTerrace

/-- Every sequenceable group is terraced. -/
@[to_additive IsAddSequenceable.isAddTerraced]
theorem IsSequenceable.isTerraced (hG : IsSequenceable G) : IsTerraced G :=
  let ⟨n, g, hg⟩ := hG; ⟨n, g, hg.isTerrace⟩

/-- In a group where `x ^ 2 = 1` for all `x`, normalized terraces coincide with sequencings. -/
@[to_additive isAddNormalizedTerrace_iff_isAddSequencing_of_two_nsmul_eq_zero]
theorem isNormalizedTerrace_iff_isSequencing_of_sq_eq_one (hsq : ∀ x : G, x ^ 2 = 1)
    {n : ℕ} (g : Fin n → G) : IsNormalizedTerrace g ↔ IsSequencing g := by
  refine ⟨fun ⟨hn, hg0, hgT⟩ ↦ ⟨hn, hg0, hgT.bijective, fun i j hij ↦ ?_, fun a ↦ ?_⟩,
    IsSequencing.isNormalizedTerrace⟩
  · have h1 := hgT.ncard_eq_one_of_sq_eq_one (hsq (consecutiveQuotient g i))
    have hsub : ({i, j} : Set (Fin n)) ⊆ {k : Fin n | consecutiveQuotient g k =
        consecutiveQuotient g i} := by rintro k (rfl | rfl) <;> [rfl; exact hij.symm]
    by_contra hne
    have hle := Set.ncard_le_ncard hsub; rw [Set.ncard_pair hne, h1] at hle; omega
  · exact Set.nonempty_of_ncard_ne_zero (by rw [hgT.ncard_eq_one_of_sq_eq_one (hsq a)]; decide)

/-- In a group where `x ^ 2 = 1` for all `x`, `G` is terraced iff `G` is sequenceable. -/
@[to_additive isAddTerraced_iff_isAddSequenceable_of_two_nsmul_eq_zero]
theorem isTerraced_iff_isSequenceable_of_sq_eq_one (hsq : ∀ x : G, x ^ 2 = 1) :
    IsTerraced G ↔ IsSequenceable G := by
  rw [isTerraced_iff_exists_isNormalizedTerrace, isSequenceable_iff]
  simp_rw [isNormalizedTerrace_iff_isSequencing_of_sq_eq_one hsq]

end Terraced

/-! ### 6. Open Conjectures on Sequenceability and Terraces -/

section Conjectures

universe u

/-- Per-group Keedwell conjecture: if `G` is nonabelian and not $D_6, D_8, Q_8$, then `G` is
sequenceable. -/
def KeedwellConjectureFor (G : Type u) [Group G] : Prop :=
  (¬ ∀ a b : G, a * b = b * a) → ¬ Nonempty (G ≃* DihedralGroup 3) →
    ¬ Nonempty (G ≃* DihedralGroup 4) → ¬ Nonempty (G ≃* QuaternionGroup 2) → IsSequenceable G

@[simp, grind =] lemma keedwellConjectureFor_iff (G : Type u) [Group G] :
    KeedwellConjectureFor G ↔ ((¬ ∀ a b : G, a * b = b * a) → ¬ Nonempty (G ≃* DihedralGroup 3) →
      ¬ Nonempty (G ≃* DihedralGroup 4) → ¬ Nonempty (G ≃* QuaternionGroup 2) → IsSequenceable G) :=
  Iff.rfl

/-- Keedwell's conjecture: every finite nonabelian group not $D_6, D_8, Q_8$ is sequenceable. -/
def KeedwellConjecture : Prop := ∀ (G : Type u) [Group G] [Fintype G], KeedwellConjectureFor G

@[simp, grind =] lemma keedwellConjecture_iff :
    KeedwellConjecture.{u} ↔ ∀ (G : Type u) [Group G] [Fintype G], KeedwellConjectureFor G :=
  Iff.rfl

/-- Equivalence of `KeedwellConjecture` with universal quantification over `[Finite G]`. -/
theorem keedwellConjecture_iff_finite :
    KeedwellConjecture.{u} ↔ ∀ (G : Type u) [Group G] [Finite G], KeedwellConjectureFor G :=
  ⟨fun h G _ _ ↦ by cases nonempty_fintype G; exact h G, fun h G _ _ ↦ h G⟩

/-- Per-group Bailey conjecture: if finite `G` is not an elementary abelian $2$-group of order
$\ge 4$, then `G` is terraced. -/
def BaileyConjectureFor (G : Type u) [Group G] [Fintype G] : Prop :=
  ¬ ((∀ x : G, x ^ 2 = 1) ∧ 4 ≤ Fintype.card G) → IsTerraced G

@[simp, grind =] lemma baileyConjectureFor_iff (G : Type u) [Group G] [Fintype G] :
    BaileyConjectureFor G ↔ (¬ ((∀ x : G, x ^ 2 = 1) ∧ 4 ≤ Fintype.card G) → IsTerraced G) :=
  Iff.rfl

/-- Bailey's conjecture: every finite group other than an elementary abelian $2$-group of order
$\ge 4$ is terraced. -/
def BaileyConjecture : Prop := ∀ (G : Type u) [Group G] [Fintype G], BaileyConjectureFor G

@[simp, grind =] lemma baileyConjecture_iff :
    BaileyConjecture.{u} ↔ ∀ (G : Type u) [Group G] [Fintype G], BaileyConjectureFor G := Iff.rfl

/-- Equivalence of `BaileyConjecture` with `[Finite G]` / `Nat.card` quantification. -/
theorem baileyConjecture_iff_finite :
    BaileyConjecture.{u} ↔ ∀ (G : Type u) [Group G] [Finite G],
      ¬ ((∀ x : G, x ^ 2 = 1) ∧ 4 ≤ Nat.card G) → IsTerraced G :=
  ⟨fun h G _ _ hE ↦ by
    cases nonempty_fintype G
    exact h G (by rwa [← Nat.card_eq_fintype_card]),
   fun h G _ _ hE ↦ h G (by rwa [Nat.card_eq_fintype_card])⟩

end Conjectures
