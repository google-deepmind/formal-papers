module

public import PaperLib.Combinatorics.BlockDesign.Packing
public import Mathlib.Algebra.Group.Action.Faithful
public import Mathlib.Algebra.Group.Action.TypeTags
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Linarith
import TauCeti.GroupTheory.GroupAction.Free

/-!
# Involution Counts and Semiregular Non-Free Subset Bounds

Involution counts (`Group.involutionCount`) for general, product, and cyclic groups, scoped
cancellative/faithful multiplicative action instances on `Multiplicative α`, divisibility and
cardinality bounds for semiregular (`IsCancelSMul`) actions, exact non-free `2`-subset census and
`v ^ (t - 1)` upper bounds for `3 ≤ t`, and concrete realizations on `ZMod 4` and
`Fin 2 → ZMod 2`.

## Main declarations

- `Group.involutionCount`, `Group.orderOf_eq_two_iff_mul_self`,
  `Group.involutionCount_eq_card_filter`, `Group.involutionCount_le_card`,
  `Group.involutionCount_eq_zero_of_subsingleton`, `MulEquiv.involutionCount_eq`,
  `Group.one_add_involutionCount_prod`, `Group.involutionCount_le_one_of_isCyclic`,
  `Group.involutionCount_zmod_le_one`, `Group.involutionCount_zmod_prod_le_three`.
- `Multiplicative.instIsCancelSMul`, `Multiplicative.instFaithfulSMul`,
  `MulAction.natCard_dvd_card_of_isCancelSMul`, `MulAction.natCard_le_card_of_isCancelSMul`,
  `MulAction.two_mul_nonFreeSubsetCount_two_eq`, `MulAction.nonFreeSubsetCount_two_eq`,
  `MulAction.nonFreeSubsetCount_two_cast_eq`, `MulAction.nonFreeSubsetCount_le_pow`.
- `Finset.isFreeInvariantTPacking_zmod_four`, `MulAction.nonFreeSubsetCount_zmod_four_two`,
  `MulAction.nonFreeSubsetCount_fin_two_zmod_two_two`,
  `Finset.freeInvariantPackingNum_zmod_four_two_two`,
  `Finset.freeInvariantPackingNum_fin_two_zmod_two_eq_zero`,
  `Finset.not_isFreeInvariantTPacking_fin_two_zmod_two_singleton`,
  `MulAction.pow_lt_nonFreeSubsetCount_fin_two_zmod_two`.

## References

* Yeow Meng Chee, *A $G$-Invariant Erdős--Hanani Theorem with Applications to Optical Orthogonal
  and Constant-Weight Codes*, arXiv:2610.10973 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

namespace Group

section InvolutionCount

open Finset

/-- The number `Group.involutionCount G` (written $\iota(G)$) of order-`2` elements in `G`. -/
noncomputable def involutionCount (G : Type*) [Group G] : ℕ := Set.ncard {g : G | orderOf g = 2}

/-- Definitional unfolding of `Group.involutionCount`. -/
lemma involutionCount_def (G : Type*) [Group G] :
    involutionCount G = Set.ncard {g : G | orderOf g = 2} := rfl

/-- An element `g : G` has order `2` if and only if `g ≠ 1` and `g * g = 1`. -/
theorem orderOf_eq_two_iff_mul_self {G : Type*} [Group G] {g : G} :
    orderOf g = 2 ↔ g ≠ 1 ∧ g * g = 1 :=
  ⟨fun h ↦ ⟨fun h1 ↦ by simp [h1] at h, (pow_two g).symm ▸ h ▸ pow_orderOf_eq_one g⟩,
    fun ⟨hne, hsq⟩ ↦ orderOf_eq_prime (pow_two g ▸ hsq) hne⟩

/-- In a finite group `G`, `Group.involutionCount G` equals
`#(Finset.univ.filter (fun g : G ↦ g ≠ 1 ∧ g * g = 1))`. -/
theorem involutionCount_eq_card_filter (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    involutionCount G = #(Finset.univ.filter (fun g : G ↦ g ≠ 1 ∧ g * g = 1)) := by
  rw [involutionCount_def, ← Set.ncard_coe_finset]
  congr 1; ext g; simp [orderOf_eq_two_iff_mul_self]

/-- In a finite group `G`, `Group.involutionCount G ≤ Fintype.card G`. -/
theorem involutionCount_le_card (G : Type*) [Group G] [Fintype G] :
    involutionCount G ≤ Fintype.card G := by
  classical
  rw [involutionCount_eq_card_filter]; exact Finset.card_filter_le _ _

/-- A subsingleton group has zero involutions. -/
theorem involutionCount_eq_zero_of_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    involutionCount G = 0 := by
  rw [involutionCount_def]
  have hempty : {g : G | orderOf g = 2} = ∅ := by ext g; simp [Subsingleton.elim g 1]
  rw [hempty, Set.ncard_empty]

end InvolutionCount

end Group

namespace MulEquiv

/-- Group isomorphisms preserve `Group.involutionCount`. -/
theorem involutionCount_eq {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.involutionCount G = Group.involutionCount H := by
  rw [Group.involutionCount_def, Group.involutionCount_def]
  refine Set.ncard_congr (fun g _ ↦ e g) (fun g hg ↦ by simpa [e.orderOf_eq] using hg)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun h hh ↦ ⟨e.symm h, by simpa [e.symm.orderOf_eq] using hh, e.apply_symm_apply h⟩)

end MulEquiv

namespace Group

section InvolutionBounds

open Finset

private lemma card_filter_mul_self_eq_one_add_involutionCount (G : Type*) [Group G] [Fintype G]
    [DecidableEq G] : #(Finset.univ.filter (fun g : G ↦ g * g = 1)) = 1 + involutionCount G := by
  rw [involutionCount_eq_card_filter, add_comm]
  have heq : Finset.univ.filter (fun g : G ↦ g * g = 1) =
      insert (1 : G) (Finset.univ.filter (fun g : G ↦ g ≠ 1 ∧ g * g = 1)) := by
    ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rcases eq_or_ne g 1 with rfl | hne <;> simp [*]
  rw [heq, Finset.card_insert_of_notMem]; simp

/-- Exact product formula for involution counts in finite groups:
`1 + involutionCount (G × H) = (1 + involutionCount G) * (1 + involutionCount H)`. -/
theorem one_add_involutionCount_prod (G H : Type*) [Group G] [Group H] [Finite G] [Finite H] :
    1 + involutionCount (G × H) = (1 + involutionCount G) * (1 + involutionCount H) := by
  classical
  cases nonempty_fintype G; cases nonempty_fintype H
  rw [← card_filter_mul_self_eq_one_add_involutionCount (G × H),
    ← card_filter_mul_self_eq_one_add_involutionCount G,
    ← card_filter_mul_self_eq_one_add_involutionCount H, ← Finset.card_product]
  congr 1; ext ⟨g, h⟩; simp [Prod.mul_def]

private lemma involutionCount_le_one_of_isCyclic_finite {G : Type*} [Group G] [Finite G]
    [IsCyclic G] : involutionCount G ≤ 1 := by
  classical
  cases nonempty_fintype G; rw [involutionCount_eq_card_filter]
  have hle2 := IsCyclic.card_pow_eq_one_le (α := G) (n := 2) (by decide)
  have hsub : Finset.univ.filter (fun g : G ↦ g ≠ 1 ∧ g * g = 1) ⊆
      (Finset.univ.filter (fun g : G ↦ g ^ 2 = 1)).erase 1 := fun g hg ↦ by
    rw [Finset.mem_filter] at hg
    exact Finset.mem_erase.mpr ⟨hg.2.1, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [pow_two, hg.2.2]⟩⟩
  have h1 : (1 : G) ∈ Finset.univ.filter (fun g : G ↦ g ^ 2 = 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_pow 2⟩
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_erase_of_mem h1).le
  omega

/-- Every cyclic group has at most one involution. -/
theorem involutionCount_le_one_of_isCyclic (G : Type*) [Group G] [IsCyclic G] :
    involutionCount G ≤ 1 := by
  rcases finite_or_infinite G with hfin | hinf
  · exact involutionCount_le_one_of_isCyclic_finite
  · have hempty : {g : G | orderOf g = 2} = ∅ := by
      ext g; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hg; obtain ⟨hne, hsq⟩ := orderOf_eq_two_iff_mul_self.mp hg
      obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := G)
      obtain ⟨k, hk⟩ := ha g; change a ^ k = g at hk
      have hk0 : k ≠ 0 := fun hk0 ↦ hne (by simpa [hk0] using hk.symm)
      have hpowz : a ^ (2 * k) = 1 := by
        calc a ^ (2 * k) = (a ^ k) ^ (2 : ℤ) := by rw [mul_comm, zpow_mul]
          _ = g ^ 2 := by rw [hk]; norm_cast
          _ = 1 := by rw [pow_two, hsq]
      have hapow : a ^ ((2 * k).natAbs) = 1 := by
        rcases Int.natAbs_eq (2 * k) with hpos | hneg
        · rw [← zpow_natCast, ← hpos, hpowz]
        · have hz : (a ^ ((2 * k).natAbs : ℤ))⁻¹ = 1 := by rw [← zpow_neg, ← hneg, hpowz]
          rwa [inv_eq_one, zpow_natCast] at hz
      have hfin_a : IsOfFinOrder a :=
        isOfFinOrder_iff_pow_eq_one.mpr ⟨(2 * k).natAbs, Nat.pos_of_ne_zero (by omega), hapow⟩
      have hfin_z : Finite (Subgroup.zpowers a) := Nat.finite_of_card_ne_zero
        (by rw [Nat.card_zpowers]; exact hfin_a.orderOf_pos.ne')
      have hfin_top : Finite ↥(⊤ : Subgroup G) := ((Subgroup.eq_top_iff' _).mpr ha) ▸ hfin_z
      have hfinG : Finite G := Finite.of_equiv _ Subgroup.topEquiv.toEquiv
      exact not_finite G
    rw [involutionCount_def, hempty, Set.ncard_empty]; omega

/-- The cyclic group `Multiplicative (ZMod n)` (`[NeZero n]`) has at most one involution. -/
theorem involutionCount_zmod_le_one (n : ℕ) [NeZero n] :
    involutionCount (Multiplicative (ZMod n)) ≤ 1 := involutionCount_le_one_of_isCyclic_finite

/-- The group `Multiplicative (ZMod m × ZMod n)` (`[NeZero m] [NeZero n]`) has `≤ 3` involutions.
-/
theorem involutionCount_zmod_prod_le_three (m n : ℕ) [NeZero m] [NeZero n] :
    involutionCount (Multiplicative (ZMod m × ZMod n)) ≤ 3 := by
  let e : Multiplicative (ZMod m × ZMod n) ≃*
      Multiplicative (ZMod m) × Multiplicative (ZMod n) :=
    { toFun := fun x ↦ (Multiplicative.ofAdd x.toAdd.1, Multiplicative.ofAdd x.toAdd.2)
      invFun := fun p ↦ Multiplicative.ofAdd (p.1.toAdd, p.2.toAdd)
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
  rw [e.involutionCount_eq]
  have h := one_add_involutionCount_prod (Multiplicative (ZMod m)) (Multiplicative (ZMod n))
  have hm := involutionCount_zmod_le_one m; have hn := involutionCount_zmod_le_one n
  nlinarith

end InvolutionBounds

end Group

namespace Multiplicative

/-- Scoped instance: a cancellative additive action induces a cancellative multiplicative action of
`Multiplicative α`. -/
scoped instance instIsCancelSMul {α β : Type*} [VAdd α β] [IsCancelVAdd α β] :
    IsCancelSMul (Multiplicative α) β where
  left_cancel' a _ _ h := IsCancelVAdd.left_cancel a.toAdd _ _ h
  right_cancel' _ _ c h := Multiplicative.toAdd.injective (IsCancelVAdd.right_cancel _ _ c h)

/-- Scoped instance: a faithful additive action induces a faithful multiplicative action of
`Multiplicative α`. -/
scoped instance instFaithfulSMul {α β : Type*} [VAdd α β] [FaithfulVAdd α β] :
    FaithfulSMul (Multiplicative α) β where
  eq_of_smul_eq_smul h := Multiplicative.toAdd.injective (FaithfulVAdd.eq_of_vadd_eq_vadd h)

end Multiplicative

namespace MulAction

section SemiregularBounds

/-- For a semiregular (`IsCancelSMul`) action on a finite type `V`,
`Nat.card G ∣ Fintype.card V`. -/
theorem natCard_dvd_card_of_isCancelSMul (G V : Type*) [Group G] [Fintype V] [MulAction G V]
    [IsCancelSMul G V] : Nat.card G ∣ Fintype.card V := by
  rw [← Nat.card_eq_fintype_card]; exact natCard_dvd_natCard_of_isCancelSMul

/-- For a semiregular (`IsCancelSMul`) action on a nonempty finite type `V`,
`Nat.card G ≤ Fintype.card V`. -/
theorem natCard_le_card_of_isCancelSMul (G V : Type*) [Group G] [Fintype V] [MulAction G V]
    [IsCancelSMul G V] (hV : Nonempty V) : Nat.card G ≤ Fintype.card V :=
  Nat.le_of_dvd Fintype.card_pos (natCard_dvd_card_of_isCancelSMul G V)

open Finset

private lemma nonFreeSubsetCount_of_isEmpty (G V : Type*) [Group G] [Fintype V] [DecidableEq V]
    [MulAction G V] [IsEmpty V] {t : ℕ} (ht : 0 < t) : nonFreeSubsetCount G V t = 0 := by
  classical
  have hemp : (univ : Finset V).powersetCard t = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro T hT
    have hne : T.Nonempty := card_pos.mp (by rw [(mem_powersetCard.mp hT).2]; exact ht)
    exact IsEmpty.false hne.choose
  rw [nonFreeSubsetCount_def, hemp]
  simp

/-- Exact census of non-free `2`-subsets under a semiregular action:
`2 * MulAction.nonFreeSubsetCount G V 2 = Group.involutionCount G * Fintype.card V`. -/
theorem two_mul_nonFreeSubsetCount_two_eq (G V : Type*) [Group G] [Fintype V] [DecidableEq V]
    [MulAction G V] [IsCancelSMul G V] :
    2 * nonFreeSubsetCount G V 2 = Group.involutionCount G * Fintype.card V := by
  classical
  rcases isEmpty_or_nonempty V with hV | ⟨⟨x₀⟩⟩
  · rw [nonFreeSubsetCount_of_isEmpty G V (by decide), Fintype.card_eq_zero]; simp
  · have hfinG : Finite G := Finite.of_injective _ (fun _ _ h ↦ IsCancelSMul.right_cancel _ _ x₀ h)
    cases nonempty_fintype G
    let I : Finset G := univ.filter (fun g : G ↦ g ≠ 1 ∧ g * g = 1)
    let P : Finset (Finset V) :=
      ((univ : Finset V).powersetCard 2).filter (fun T ↦ stabilizer G T ≠ ⊥)
    let f : G × V → Finset V := fun p ↦ {p.2, p.1 • p.2}
    have hf_mem : ∀ p ∈ I ×ˢ (univ : Finset V), f p ∈ P := by
      rintro ⟨g, x⟩ hp
      rcases (mem_filter.mp (mem_product.mp hp).1).2 with ⟨hg1, hgsq⟩
      have hne : x ≠ g • x := fun h ↦ hg1 (IsCancelSMul.eq_one_of_smul h.symm)
      have hstab : g ∈ stabilizer G (f (g, x)) := by
        rw [mem_stabilizer_iff]; ext y; simp only [f, mem_smul_finset, mem_insert, mem_singleton]
        refine ⟨?_, ?_⟩
        · rintro ⟨z, hzx | hzx, rfl⟩
          · exact Or.inr (by rw [hzx])
          · exact Or.inl (by rw [hzx, ← mul_smul, hgsq, one_smul])
        · rintro (hy | hy)
          · exact ⟨g • x, Or.inr rfl, by rw [hy, ← mul_smul, hgsq, one_smul]⟩
          · exact ⟨x, Or.inl rfl, hy.symm⟩
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, card_pair hne⟩,
        fun hbot ↦ hg1 (Subgroup.mem_bot.mp (hbot ▸ hstab))⟩
    have hfib : ∀ T ∈ P, #((I ×ˢ (univ : Finset V)).filter (fun p ↦ f p = T)) = 2 := by
      intro T hT; rw [mem_filter, mem_powersetCard] at hT
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hT.1.2
      obtain ⟨g, hgmem, hg1⟩ : ∃ g ∈ stabilizer G ({a, b} : Finset V), g ≠ 1 := by
        by_contra! hall; exact hT.2 ((Subgroup.eq_bot_iff_forall _).mpr hall)
      rw [mem_stabilizer_iff] at hgmem
      have hga_ne : g • a ≠ a := fun h ↦ hg1 (IsCancelSMul.eq_one_of_smul h)
      have hgb_ne : g • b ≠ b := fun h ↦ hg1 (IsCancelSMul.eq_one_of_smul h)
      have hga : g • a = b := (mem_insert.mp (hgmem ▸ smul_mem_smul_finset
        (mem_insert_self a {b}))).resolve_left hga_ne |> mem_singleton.mp
      have hgb : g • b = a := (mem_insert.mp (hgmem ▸ smul_mem_smul_finset
        (mem_insert_of_mem (mem_singleton_self b)))).resolve_right (by simp [hgb_ne])
      have hgI : g ∈ I := mem_filter.mpr ⟨mem_univ _, hg1,
        IsCancelSMul.eq_one_of_smul (x := a) (by rw [mul_smul, hga, hgb])⟩
      have hfilt : (I ×ˢ (univ : Finset V)).filter (fun p ↦ f p = {a, b}) = {(g, a), (g, b)} := by
        ext ⟨h, x⟩; simp only [mem_filter, mem_product, mem_univ, and_true, mem_insert,
          mem_singleton, Prod.mk.injEq]
        refine ⟨fun ⟨hh, hfx⟩ ↦ ?_, fun hor ↦ ?_⟩
        · have hh1 : h ≠ 1 := (mem_filter.mp hh).2.1
          have hxab : x ∈ ({a, b} : Finset V) := hfx ▸ mem_insert_self x {h • x}
          have hhxab : h • x ∈ ({a, b} : Finset V) :=
            hfx ▸ mem_insert_of_mem (mem_singleton_self (h • x))
          have hhx_ne : h • x ≠ x := fun heq ↦ hh1 (IsCancelSMul.eq_one_of_smul heq)
          rcases mem_insert.mp hxab with hxa | hxb
          · have hha := (mem_insert.mp hhxab).resolve_left (hxa ▸ hhx_ne) |> mem_singleton.mp
            exact Or.inl ⟨IsCancelSMul.right_cancel h g x (hha.trans (hxa ▸ hga).symm), hxa⟩
          · have hxb' : x = b := mem_singleton.mp hxb
            have hhb := (mem_insert.mp hhxab).resolve_right
              (by rw [mem_singleton, ← hxb']; exact hhx_ne)
            exact Or.inr ⟨IsCancelSMul.right_cancel h g x (hhb.trans (hxb' ▸ hgb).symm), hxb'⟩
        · rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hgI, by simp [f, hga]⟩
          · exact ⟨hgI, by simp [f, hgb, pair_comm]⟩
      rw [hfilt, card_pair (fun h ↦ hab (congrArg Prod.snd h))]
    have hsum := card_eq_sum_card_fiberwise (f := f) (s := I ×ˢ (univ : Finset V)) (t := P) hf_mem
    rw [sum_congr rfl hfib, sum_const, smul_eq_mul, card_product, card_univ] at hsum
    have hI : #I = Group.involutionCount G := (Group.involutionCount_eq_card_filter G).symm
    have hP : #P = nonFreeSubsetCount G V 2 := (nonFreeSubsetCount_def G V 2).symm
    rw [hI, hP] at hsum; linarith

/-- Exact count of non-free `2`-subsets under a semiregular action:
`MulAction.nonFreeSubsetCount G V 2 = Group.involutionCount G * Fintype.card V / 2`. -/
theorem nonFreeSubsetCount_two_eq (G V : Type*) [Group G] [Fintype V] [DecidableEq V]
    [MulAction G V] [IsCancelSMul G V] :
    nonFreeSubsetCount G V 2 = Group.involutionCount G * Fintype.card V / 2 := by
  rw [← two_mul_nonFreeSubsetCount_two_eq G V, Nat.mul_div_right _ (by decide)]

/-- Real quotient form of the non-free `2`-subset census under a semiregular action. -/
theorem nonFreeSubsetCount_two_cast_eq (G V : Type*) [Group G] [Fintype V] [DecidableEq V]
    [MulAction G V] [IsCancelSMul G V] :
    (nonFreeSubsetCount G V 2 : ℝ) =
      (Group.involutionCount G : ℝ) * (Fintype.card V : ℝ) / 2 := by
  have h : (2 : ℝ) * (nonFreeSubsetCount G V 2 : ℝ) =
      (Group.involutionCount G : ℝ) * (Fintype.card V : ℝ) := by
    exact_mod_cast two_mul_nonFreeSubsetCount_two_eq G V
  linarith

private noncomputable def zpowOrbit {G V : Type*} [Group G] [DecidableEq V] [MulAction G V]
    (g : G) (x : V) : Finset V :=
  (Finset.range (orderOf g)).image (fun k ↦ (g ^ k) • x)

private lemma mem_zpowOrbit_self {G V : Type*} [Group G] [Finite G] [DecidableEq V]
    [MulAction G V] (g : G) (x : V) : x ∈ zpowOrbit g x :=
  Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (orderOf_pos g), by simp⟩

private lemma zpowOrbit_subset_of_smul_eq {G V : Type*} [Group G] [DecidableEq V] [MulAction G V]
    {g : G} {T : Finset V} (hg : g • T = T) {x : V} (hx : x ∈ T) : zpowOrbit g x ⊆ T := by
  have hpow : ∀ k : ℕ, (g ^ k) • x ∈ T := fun k ↦ by
    induction k with
    | zero => simpa using hx
    | succ k ih => rw [pow_succ', mul_smul, ← hg]; exact Finset.smul_mem_smul_finset ih
  intro y hy; rcases Finset.mem_image.mp hy with ⟨k, -, rfl⟩; exact hpow k

private lemma card_zpowOrbit {G V : Type*} [Group G] [DecidableEq V] [MulAction G V]
    [IsCancelSMul G V] (g : G) (x : V) : #(zpowOrbit g x) = orderOf g := by
  rw [zpowOrbit, Finset.card_image_of_injOn (fun k₁ hk₁ k₂ hk₂ h ↦ by
    rw [Finset.coe_range, Set.mem_Iio] at hk₁ hk₂
    exact pow_injOn_Iio_orderOf hk₁ hk₂ (IsCancelSMul.right_cancel (g ^ k₁) (g ^ k₂) x h))]
  exact Finset.card_range _

private lemma zpowOrbit_eq_of_mem {G V : Type*} [Group G] [Finite G] [DecidableEq V]
    [MulAction G V] [IsCancelSMul G V] {g : G} {x y : V} (hy : y ∈ zpowOrbit g x) :
    zpowOrbit g y = zpowOrbit g x := by
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [card_zpowOrbit, card_zpowOrbit])
  rcases Finset.mem_image.mp hy with ⟨k, -, rfl⟩
  intro z hz; rcases Finset.mem_image.mp hz with ⟨j, -, rfl⟩
  rw [← mul_smul, ← pow_add, ← pow_mod_orderOf]
  exact Finset.mem_image.mpr ⟨(j + k) % orderOf g,
    Finset.mem_range.mpr (Nat.mod_lt _ (orderOf_pos g)), rfl⟩

/-- Upper bound on non-free `t`-subsets under a semiregular action for `3 ≤ t`:
`MulAction.nonFreeSubsetCount G V t ≤ (Fintype.card V) ^ (t - 1)`. -/
theorem nonFreeSubsetCount_le_pow (G V : Type*) [Group G] [Fintype V] [DecidableEq V]
    [MulAction G V] [IsCancelSMul G V] {t : ℕ} (ht : 3 ≤ t) :
    nonFreeSubsetCount G V t ≤ (Fintype.card V) ^ (t - 1) := by
  classical
  rcases isEmpty_or_nonempty V with hV | ⟨⟨x₀⟩⟩
  · rw [nonFreeSubsetCount_of_isEmpty G V (by omega)]; exact Nat.zero_le _
  · have hfinG : Finite G := Finite.of_injective _ (fun _ _ h ↦ IsCancelSMul.right_cancel _ _ x₀ h)
    cases nonempty_fintype G
    let P : Finset (Finset V) :=
      ((univ : Finset V).powersetCard t).filter (fun T ↦ stabilizer G T ≠ ⊥)
    let decode : G × (Fin (t / 2) → V) → Finset V := fun p ↦
      (univ : Finset (Fin (t / 2))).biUnion (fun i ↦ zpowOrbit p.1 (p.2 i))
    have hsurj : P ⊆ (univ : Finset (G × (Fin (t / 2) → V))).image decode := by
      intro T hT; rw [mem_filter, mem_powersetCard] at hT
      obtain ⟨⟨_, hTcard⟩, hTstab⟩ := hT
      obtain ⟨g, hgmem, hg1⟩ : ∃ g ∈ stabilizer G T, g ≠ 1 := by
        by_contra! hall; exact hTstab ((Subgroup.eq_bot_iff_forall _).mpr hall)
      rw [mem_stabilizer_iff] at hgmem
      have hord : 2 ≤ orderOf g := by
        have hpos := orderOf_pos g
        have hne1 : orderOf g ≠ 1 := fun h1 ↦ hg1 (orderOf_eq_one_iff.mp h1)
        omega
      let C : Finset (Finset V) := T.image (zpowOrbit g)
      have hC_disj : (C : Set (Finset V)).PairwiseDisjoint id := by
        intro O₁ hO₁ O₂ hO₂ hne; change Disjoint O₁ O₂; rw [Finset.disjoint_left]
        intro z hz₁ hz₂
        rcases mem_image.mp hO₁ with ⟨x₁, -, rfl⟩; rcases mem_image.mp hO₂ with ⟨x₂, -, rfl⟩
        exact hne ((zpowOrbit_eq_of_mem hz₁).symm.trans (zpowOrbit_eq_of_mem hz₂))
      have hC_union : C.biUnion id = T := by
        ext z; simp only [mem_biUnion, id_eq, mem_image, C]
        exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hz⟩ ↦ zpowOrbit_subset_of_smul_eq hgmem hx hz,
          fun hz ↦ ⟨zpowOrbit g z, ⟨z, hz, rfl⟩, mem_zpowOrbit_self g z⟩⟩
      have hC_card : #C * orderOf g = t := by
        calc #C * orderOf g = ∑ _O ∈ C, orderOf g := by simp
          _ = ∑ O ∈ C, #(id O) := sum_congr rfl fun O hO ↦ by
              rcases mem_image.mp hO with ⟨x, -, rfl⟩; exact (card_zpowOrbit g x).symm
          _ = #(C.biUnion id) := (card_biUnion hC_disj).symm
          _ = t := by rw [hC_union, hTcard]
      have hC_le : #C ≤ t / 2 := by
        have h2 : 2 * #C ≤ t :=
          (mul_comm 2 #C).trans_le ((Nat.mul_le_mul_left _ hord).trans_eq hC_card)
        omega
      have hCne : C.Nonempty := (card_pos.mp (by omega : 0 < #T)).image _
      have hC_mem_ne : ∀ O ∈ C, O.Nonempty := fun O hO ↦ by
        rcases mem_image.mp hO with ⟨x, -, rfl⟩; exact ⟨x, mem_zpowOrbit_self g x⟩
      let eC : Fin #C ≃ C := C.equivFin.symm
      let rep : C → V := fun O ↦ (hC_mem_ne O.val O.property).choose
      have hrep_orbit : ∀ O : C, zpowOrbit g (rep O) = O.val := fun O ↦ by
        rcases mem_image.mp O.property with ⟨x, -, hx⟩
        exact (zpowOrbit_eq_of_mem (hx ▸ (hC_mem_ne O.val O.property).choose_spec)).trans hx
      let f : Fin (t / 2) → V := fun i ↦
        if h : i.val < #C then rep (eC ⟨i.val, h⟩) else rep (eC ⟨0, card_pos.mpr hCne⟩)
      refine mem_image.mpr ⟨(g, f), mem_univ _, ?_⟩
      dsimp only [decode]; rw [← hC_union]; ext z
      simp only [mem_biUnion, mem_univ, true_and, id_eq]
      constructor
      · rintro ⟨i, hi⟩; dsimp only [f] at hi; split_ifs at hi with hlt
        · exact ⟨(eC ⟨i.val, hlt⟩).val, (eC ⟨i.val, hlt⟩).property, by rwa [← hrep_orbit]⟩
        · exact ⟨(eC ⟨0, card_pos.mpr hCne⟩).val, (eC ⟨0, card_pos.mpr hCne⟩).property,
            by rwa [← hrep_orbit]⟩
      · rintro ⟨O, hO, hz⟩
        let j : Fin #C := C.equivFin ⟨O, hO⟩
        refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hC_le⟩, ?_⟩
        have hfval : f ⟨j.val, lt_of_lt_of_le j.isLt hC_le⟩ = rep (eC j) := by
          dsimp only [f]; split_ifs with hlt; · rfl
          · exact False.elim (hlt j.isLt)
        rw [hfval, hrep_orbit]; simpa [eC, j] using hz
    have hcardG : Fintype.card G ≤ Fintype.card V :=
      (Nat.card_eq_fintype_card (α := G)) ▸ natCard_le_card_of_isCancelSMul G V ⟨x₀⟩
    have hVpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨x₀⟩
    calc nonFreeSubsetCount G V t = #P := (nonFreeSubsetCount_def G V t).symm
      _ ≤ #((univ : Finset (G × (Fin (t / 2) → V))).image decode) := card_le_card hsurj
      _ ≤ #(univ : Finset (G × (Fin (t / 2) → V))) := card_image_le
      _ = Fintype.card G * (Fintype.card V) ^ (t / 2) := by
          rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      _ ≤ Fintype.card V * (Fintype.card V) ^ (t / 2) := Nat.mul_le_mul_right _ hcardG
      _ = (Fintype.card V) ^ (1 + t / 2) := by rw [add_comm, pow_succ']
      _ ≤ (Fintype.card V) ^ (t - 1) := Nat.pow_le_pow_right hVpos (by omega)

end SemiregularBounds

end MulAction

section ConcreteWitnesses

open scoped Multiplicative

namespace Finset

private lemma zmod4_cases (x : ZMod 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  have h : (x : Fin 4).val < 4 := (x : Fin 4).isLt
  rcases (by omega : (x : Fin 4).val = 0 ∨ (x : Fin 4).val = 1 ∨
      (x : Fin 4).val = 2 ∨ (x : Fin 4).val = 3) with h0 | h1 | h2 | h3
  · left; exact Fin.ext h0
  · right; left; exact Fin.ext h1
  · right; right; left; exact Fin.ext h2
  · right; right; right; exact Fin.ext h3

/-- On `ZMod 4` acted upon by `Multiplicative (ZMod 4)`, the `G`-orbit of `{0, 1}` is a free
`G`-invariant `2`-`(4, 2, 1)`-packing with `4` blocks. -/
theorem isFreeInvariantTPacking_zmod_four :
    let B : Finset (Finset (ZMod 4)) :=
      Finset.univ.image (fun g : Multiplicative (ZMod 4) ↦ g • ({0, 1} : Finset (ZMod 4)))
    B.IsFreeInvariantTPacking (Multiplicative (ZMod 4)) 2 4 2 ∧ #B = 4 := by
  intro B
  have hstab₀ : MulAction.stabilizer (Multiplicative (ZMod 4)) ({0, 1} : Finset (ZMod 4)) = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall _).mpr fun g hg ↦ ?_
    rw [MulAction.mem_stabilizer_iff] at hg
    obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective g
    have h0 : x + 0 ∈ ({0, 1} : Finset (ZMod 4)) :=
      hg ▸ smul_mem_smul_finset (a := Multiplicative.ofAdd x) (by simp)
    have h1 : x + 1 ∈ ({0, 1} : Finset (ZMod 4)) :=
      hg ▸ smul_mem_smul_finset (a := Multiplicative.ofAdd x) (by simp)
    simp only [mem_insert, mem_singleton, add_zero] at h0 h1
    rcases zmod4_cases x with rfl | rfl | rfl | rfl
    · rfl
    · exfalso; revert h1; decide
    · exfalso; revert h0; decide
    · exfalso; revert h0; decide
  have hinj : Function.Injective
      (fun g : Multiplicative (ZMod 4) ↦ g • ({0, 1} : Finset (ZMod 4))) := by
    intro g₁ g₂ h; dsimp only at h
    have hmem : g₂⁻¹ * g₁ ∈
        MulAction.stabilizer (Multiplicative (ZMod 4)) ({0, 1} : Finset (ZMod 4)) := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, h, inv_smul_smul]
    rw [hstab₀, Subgroup.mem_bot, inv_mul_eq_one] at hmem; exact hmem.symm
  refine ⟨?_, ?_⟩
  · rw [isFreeInvariantTPacking_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [isTPacking_iff_pairwise_inter_card_lt]
      refine ⟨ZMod.card 4, fun β hβ ↦ ?_, fun β₁ h₁ β₂ h₂ hne ↦ ?_⟩
      · rcases mem_image.mp hβ with ⟨g, -, rfl⟩; rw [card_smul_finset]; decide
      · rcases mem_image.mp h₁ with ⟨g₁, -, rfl⟩; rcases mem_image.mp h₂ with ⟨g₂, -, rfl⟩
        have hlt : #(g₁ • ({0, 1} : Finset (ZMod 4)) ∩ g₂ • {0, 1}) ≤ 2 :=
          (card_le_card inter_subset_left).trans (by rw [card_smul_finset]; decide)
        by_contra! hge
        have heq2 : #(g₁ • ({0, 1} : Finset (ZMod 4)) ∩ g₂ • {0, 1}) = 2 := by omega
        have heq1 := eq_of_subset_of_card_le inter_subset_left
          (by rw [heq2, card_smul_finset]; decide : #(g₁ • ({0, 1} : Finset (ZMod 4))) ≤ _)
        have heq2' := eq_of_subset_of_card_le inter_subset_right
          (by rw [heq2, card_smul_finset]; decide : #(g₂ • ({0, 1} : Finset (ZMod 4))) ≤ _)
        exact hne (heq1.symm.trans heq2')
    · intro g β hβ; rcases mem_image.mp hβ with ⟨g₀, -, rfl⟩
      rw [← mul_smul]; exact mem_image_of_mem _ (mem_univ _)
    · intro β hβ; rcases mem_image.mp hβ with ⟨g, -, rfl⟩
      refine (Subgroup.eq_bot_iff_forall _).mpr fun h hh ↦ ?_
      rw [MulAction.mem_stabilizer_iff] at hh
      have hconj : g⁻¹ * h * g ∈
          MulAction.stabilizer (Multiplicative (ZMod 4)) ({0, 1} : Finset (ZMod 4)) := by
        rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hh, inv_smul_smul]
      rw [hstab₀, Subgroup.mem_bot] at hconj
      have hinv : g⁻¹ * (h * g) = 1 := by rw [← mul_assoc, hconj]
      exact (mul_right_cancel ((one_mul g).trans (inv_mul_eq_one.mp hinv))).symm
  · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_multiplicative, ZMod.card]

end Finset

namespace MulAction

/-- On `ZMod 4` under translation by `Multiplicative (ZMod 4)`, `involutionCount = 1` and
`nonFreeSubsetCount = 2`. -/
theorem nonFreeSubsetCount_zmod_four_two :
    Group.involutionCount (Multiplicative (ZMod 4)) = 1 ∧
      nonFreeSubsetCount (Multiplicative (ZMod 4)) (ZMod 4) 2 = 2 := by
  have hi : Group.involutionCount (Multiplicative (ZMod 4)) = 1 := by
    rw [Group.involutionCount_eq_card_filter]
    have heq : Finset.univ.filter
        (fun g : Multiplicative (ZMod 4) ↦ g ≠ 1 ∧ g * g = 1) =
        {Multiplicative.ofAdd (2 : ZMod 4)} := by
      ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective g
      have hne : Multiplicative.ofAdd x ≠ 1 ↔ x ≠ 0 :=
        Multiplicative.ofAdd.injective.ne_iff
      have hsq : Multiplicative.ofAdd x * Multiplicative.ofAdd x = 1 ↔ x + x = 0 := by
        rw [← ofAdd_add, ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff]
      have heq2 : Multiplicative.ofAdd x = Multiplicative.ofAdd (2 : ZMod 4) ↔ x = 2 :=
        Multiplicative.ofAdd.injective.eq_iff
      rw [hne, hsq, heq2]
      rcases Finset.zmod4_cases x with rfl | rfl | rfl | rfl <;> decide
    rw [heq, Finset.card_singleton]
  exact ⟨hi, by rw [nonFreeSubsetCount_two_eq, hi, ZMod.card]⟩

/-- On `Fin 2 → ZMod 2` under translation by `Multiplicative (Fin 2 → ZMod 2)`,
`Group.involutionCount = 3` and `nonFreeSubsetCount = 6`. -/
theorem nonFreeSubsetCount_fin_two_zmod_two_two :
    Group.involutionCount (Multiplicative (Fin 2 → ZMod 2)) = 3 ∧
      nonFreeSubsetCount (Multiplicative (Fin 2 → ZMod 2)) (Fin 2 → ZMod 2) 2 = 6 := by
  have hi : Group.involutionCount (Multiplicative (Fin 2 → ZMod 2)) = 3 := by
    rw [Group.involutionCount_eq_card_filter]
    have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
    have hsq : ∀ g : Multiplicative (Fin 2 → ZMod 2), g * g = 1 := fun g ↦
      Multiplicative.toAdd.injective (funext fun i ↦ h2 (g.toAdd i))
    have heq : Finset.univ.filter
        (fun g : Multiplicative (Fin 2 → ZMod 2) ↦ g ≠ 1 ∧ g * g = 1) =
        (Finset.univ : Finset (Multiplicative (Fin 2 → ZMod 2))).erase 1 := by
      ext g; simp [hsq g]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_multiplicative, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    norm_num
  refine ⟨hi, ?_⟩
  rw [nonFreeSubsetCount_two_eq, hi, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  norm_num

/-- Sharpness witness for `3 ≤ t` in `MulAction.nonFreeSubsetCount_le_pow`: at `t = 2` on
`Fin 2 → ZMod 2`, `(Fintype.card (Fin 2 → ZMod 2)) ^ (2 - 1) = 4 < 6 = nonFreeSubsetCount`. -/
theorem pow_lt_nonFreeSubsetCount_fin_two_zmod_two :
    (Fintype.card (Fin 2 → ZMod 2)) ^ (2 - 1) <
      nonFreeSubsetCount (Multiplicative (Fin 2 → ZMod 2)) (Fin 2 → ZMod 2) 2 := by
  rw [nonFreeSubsetCount_fin_two_zmod_two_two.2, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  decide

end MulAction

namespace Finset

/-- Exact free `ZMod 4`-invariant `2`-`(4, 2, 1)` packing number `freeInvariantPackingNum = 4`
(strictly below `packingNum = 6` and attaining the non-free subset bound sharply). -/
theorem freeInvariantPackingNum_zmod_four_two_two :
    freeInvariantPackingNum (Multiplicative (ZMod 4)) (ZMod 4) 2 2 = 4 ∧
      packingNum (ZMod 4) 2 2 = 6 := by
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · have h := freeInvariantPackingNum_mul_choose_le_sub_nonFree
      (Multiplicative (ZMod 4)) (ZMod 4) 2 2
    rw [MulAction.nonFreeSubsetCount_zmod_four_two.2, ZMod.card] at h
    norm_num at h; exact h
  · obtain ⟨hB, hcard⟩ := isFreeInvariantTPacking_zmod_four
    calc 4 = #(Finset.univ.image (fun g : Multiplicative (ZMod 4) ↦
          g • ({0, 1} : Finset (ZMod 4)))) := hcard.symm
      _ ≤ freeInvariantPackingNum (Multiplicative (ZMod 4)) (ZMod 4) 2 2 :=
          (hB.of_card_ground_eq (ZMod.card 4).symm).card_le_freeInvariantPackingNum
  · rw [packingNum_self_eq_choose, ZMod.card]; decide

/-- On `Fin 2 → ZMod 2` under translation, the non-free subset bound forces
`freeInvariantPackingNum (Multiplicative (Fin 2 → ZMod 2)) (Fin 2 → ZMod 2) k 2 = 0` for `2 ≤ k`.
-/
theorem freeInvariantPackingNum_fin_two_zmod_two_eq_zero {k : ℕ} (hk : 2 ≤ k) :
    freeInvariantPackingNum (Multiplicative (Fin 2 → ZMod 2)) (Fin 2 → ZMod 2) k 2 = 0 := by
  have h := freeInvariantPackingNum_mul_choose_le_sub_nonFree
    (Multiplicative (Fin 2 → ZMod 2)) (Fin 2 → ZMod 2) k 2
  have hc : (Fintype.card (Fin 2 → ZMod 2)).choose 2 = 6 := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]; decide
  rw [MulAction.nonFreeSubsetCount_fin_two_zmod_two_two.2, hc, Nat.sub_self, Nat.le_zero,
    mul_eq_zero] at h
  exact h.resolve_right (Nat.choose_pos hk).ne'

/-- Negative witness for `IsFreeInvariantTPacking` on `Fin 2 → ZMod 2`. -/
theorem not_isFreeInvariantTPacking_fin_two_zmod_two_singleton :
    ¬ ({({0, fun _ ↦ 1} : Finset (Fin 2 → ZMod 2))} :
        Finset (Finset (Fin 2 → ZMod 2))).IsFreeInvariantTPacking
          (Multiplicative (Fin 2 → ZMod 2)) 2 4 2 := by
  intro h
  have hcard : Fintype.card (Fin 2 → ZMod 2) = 4 := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]; norm_num
  have h' : ({({0, fun _ ↦ 1} : Finset (Fin 2 → ZMod 2))} :
      Finset (Finset (Fin 2 → ZMod 2))).IsFreeInvariantTPacking
        (Multiplicative (Fin 2 → ZMod 2)) 2 (Fintype.card (Fin 2 → ZMod 2)) 2 := by
    rwa [hcard]
  have hle := h'.card_le_freeInvariantPackingNum
  rw [freeInvariantPackingNum_fin_two_zmod_two_eq_zero (le_refl 2), card_singleton] at hle
  omega

end Finset

end ConcreteWitnesses
