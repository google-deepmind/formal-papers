module

public import Mathlib.Order.Circular.ZMod
public import Mathlib.SetTheory.Cardinal.Finite

import PaperLib.Order.Circular.MonotoneCircleMap

/-!
# Huntington--Novák Cyclic Orders, Disjoint Unions, and Linear-to-Cyclic Representations

This module develops Huntington--Novák reflexive partial and total cyclic orders on arbitrary
types, their canonical equivalence with Mathlib's `CircularOrder`, maximality and small-cardinality
uniqueness of total cyclic orders, induced circular order structures on subtypes, injective
pullbacks and binary and indexed disjoint unions of partial cyclic orders, the ternary cyclic
relation represented by a binary relation, and concrete finite-circle witnesses.

## Main declarations

- `Order.Circular.IsPartialCyclicOrder`, `Order.Circular.IsPartialCyclicOrder.rev`,
  `Order.Circular.IsTotalCyclicOrder`, `Order.Circular.IsTotalCyclicOrder.rev`: Huntington--Novák
  axioms for reflexive ternary partial and total cyclic orders and their orientation reversals.
- `Order.Circular.btw_isTotalCyclicOrder`, `Order.Circular.IsTotalCyclicOrder.toCircularOrder`,
  `Order.Circular.IsTotalCyclicOrder.eq_of_imp`,
  `Order.Circular.isTotalCyclicOrder_true_of_natCard_le_two`: bidirectional equivalence between
  `IsTotalCyclicOrder` and `CircularOrder`, maximality under implication, and uniqueness on types
  of cardinality at most $2$.
- `Order.Circular.instSubtypeBtw`, `Order.Circular.instSubtypeSBtw`,
  `Order.Circular.instSubtypeCircularPreorder`, `Order.Circular.instSubtypeCircularPartialOrder`,
  `Order.Circular.instSubtypeCircularOrder`: scoped circular order hierarchy instances on subtypes.
- `Order.Circular.comapRel`, `Order.Circular.sumRel`, `Order.Circular.sigmaRel`: injective
  pullbacks and binary and indexed disjoint unions of ternary cyclic relations.
- `Order.Circular.linearToCyclicRel`,
  `Order.Circular.linearToCyclicRel_isTotalCyclicOrder`: ternary cyclic relation represented by a
  binary relation $\le$ and proof that it forms a total cyclic order on any linear order.

## References

* Sanjay Ramassamy, Benjamin Terlat, *Wall-crossing phenomenon for the liquid bin model*,
  arXiv:2504.00301 (2025) (source licensed under CC BY 4.0).
-/

namespace Order.Circular

@[expose] public section

section CyclicOrderAxioms

variable {C : Type*}

/-- A ternary relation $r : C \to C \to C \to \mathrm{Prop}$ is a *partial cyclic order* in the
sense of Huntington and Novák if:
1. $r(c, c, c)$ holds for every $c \in C$;
2. if $r(a, b, c)$ and $r(b, a, c)$ both hold, then $a = b \vee b = c \vee c = a$;
3. for pairwise distinct $a, b, c, d \in C$, $r(a, b, c)$ and $r(a, c, d)$ imply $r(a, b, d)$ and
   $r(b, c, d)$;
4. $r(a, b, c)$ implies $r(b, c, a)$;
5. $r(a, b, c)$ implies $r(a, a, c)$. -/
def IsPartialCyclicOrder (r : C → C → C → Prop) : Prop :=
  (∀ c : C, r c c c) ∧
  (∀ ⦃a b c : C⦄, r a b c → r b a c → a = b ∨ b = c ∨ c = a) ∧
  (∀ ⦃a b c d : C⦄, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    r a b c → r a c d → r a b d ∧ r b c d) ∧
  (∀ ⦃a b c : C⦄, r a b c → r b c a) ∧
  (∀ ⦃a b c : C⦄, r a b c → r a a c)

/-- Definitional formula for `IsPartialCyclicOrder`. -/
lemma isPartialCyclicOrder_def (r : C → C → C → Prop) :
    IsPartialCyclicOrder r =
      ((∀ c : C, r c c c) ∧
      (∀ ⦃a b c : C⦄, r a b c → r b a c → a = b ∨ b = c ∨ c = a) ∧
      (∀ ⦃a b c d : C⦄, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        r a b c → r a c d → r a b d ∧ r b c d) ∧
      (∀ ⦃a b c : C⦄, r a b c → r b c a) ∧
      (∀ ⦃a b c : C⦄, r a b c → r a a c)) := rfl

/-- Unfolding characterization of `IsPartialCyclicOrder`. -/
@[simp, grind =]
lemma isPartialCyclicOrder_iff {r : C → C → C → Prop} :
    IsPartialCyclicOrder r ↔
      (∀ c : C, r c c c) ∧
      (∀ ⦃a b c : C⦄, r a b c → r b a c → a = b ∨ b = c ∨ c = a) ∧
      (∀ ⦃a b c d : C⦄, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        r a b c → r a c d → r a b d ∧ r b c d) ∧
      (∀ ⦃a b c : C⦄, r a b c → r b c a) ∧
      (∀ ⦃a b c : C⦄, r a b c → r a a c) := Iff.rfl

/-- Reflexivity $(c, c, c) \in r$ of a partial cyclic order. -/
lemma IsPartialCyclicOrder.refl {r : C → C → C → Prop} (hr : IsPartialCyclicOrder r) (c : C) :
    r c c c :=
  hr.1 c

/-- Three-point antisymmetry of a partial cyclic order: $r(a, b, c)$ and $r(b, a, c)$ force at
least two of $a, b, c$ to coincide. -/
lemma IsPartialCyclicOrder.antisymm {r : C → C → C → Prop} (hr : IsPartialCyclicOrder r)
    {a b c : C} (h₁ : r a b c) (h₂ : r b a c) : a = b ∨ b = c ∨ c = a :=
  hr.2.1 h₁ h₂

/-- Four-point transitivity of a partial cyclic order on pairwise distinct elements $a, b, c, d$. -/
lemma IsPartialCyclicOrder.trans_distinct {r : C → C → C → Prop} (hr : IsPartialCyclicOrder r)
    {a b c d : C} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (h₁ : r a b c) (h₂ : r a c d) : r a b d ∧ r b c d :=
  hr.2.2.1 hab hac had hbc hbd hcd h₁ h₂

/-- Left cyclic shift $r(a, b, c) \implies r(b, c, a)$ of a partial cyclic order. -/
lemma IsPartialCyclicOrder.cyclic_left {r : C → C → C → Prop} (hr : IsPartialCyclicOrder r)
    {a b c : C} (h : r a b c) : r b c a :=
  hr.2.2.2.1 h

/-- Right cyclic shift $r(a, b, c) \implies r(c, a, b)$ of a partial cyclic order. -/
lemma IsPartialCyclicOrder.cyclic_right {r : C → C → C → Prop} (hr : IsPartialCyclicOrder r)
    {a b c : C} (h : r a b c) : r c a b :=
  hr.cyclic_left (hr.cyclic_left h)

/-- Left diagonal implication $r(a, b, c) \implies r(a, a, c)$ of a partial cyclic order. -/
lemma IsPartialCyclicOrder.diag_left_of_rel {r : C → C → C → Prop} (hr : IsPartialCyclicOrder r)
    {a b c : C} (h : r a b c) : r a a c :=
  hr.2.2.2.2 h

/-- Right diagonal implication $r(a, b, c) \implies r(a, c, c)$ of a partial cyclic order. -/
lemma IsPartialCyclicOrder.diag_right_of_rel {r : C → C → C → Prop} (hr : IsPartialCyclicOrder r)
    {a b c : C} (h : r a b c) : r a c c :=
  hr.cyclic_right (hr.diag_left_of_rel (hr.cyclic_right (hr.diag_left_of_rel h)))

/-- Outer diagonal implication $r(a, b, c) \implies r(a, c, a)$ of a partial cyclic order. -/
lemma IsPartialCyclicOrder.diag_mid_of_rel {r : C → C → C → Prop} (hr : IsPartialCyclicOrder r)
    {a b c : C} (h : r a b c) : r a c a :=
  hr.cyclic_left (hr.diag_left_of_rel h)

/-- Reversing the orientation $(a, b, c) \mapsto r(c, b, a)$ preserves `IsPartialCyclicOrder`. -/
theorem IsPartialCyclicOrder.rev {r : C → C → C → Prop} (hr : IsPartialCyclicOrder r) :
    IsPartialCyclicOrder (fun a b c ↦ r c b a) := by
  refine ⟨hr.refl, ?_, ?_, fun _ _ _ h ↦ hr.cyclic_right h,
    fun _ _ _ h ↦ hr.diag_right_of_rel h⟩
  · intro a b c h₁ h₂
    rcases hr.antisymm (hr.cyclic_left h₂) (hr.cyclic_left h₁) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · intro a b c d hab hac had hbc hbd hcd h₁ h₂
    obtain ⟨p, q⟩ := hr.trans_distinct hbc.symm hac.symm hcd hab.symm hbd had
      h₁ (hr.cyclic_left h₂)
    exact ⟨hr.cyclic_right q, hr.cyclic_right p⟩

/-- A ternary relation $r : C \to C \to C \to \mathrm{Prop}$ is a *total cyclic order* if it is a
partial cyclic order and for all $a, b, c \in C$, either $r(a, b, c)$ or $r(b, a, c)$ holds. -/
def IsTotalCyclicOrder (r : C → C → C → Prop) : Prop :=
  IsPartialCyclicOrder r ∧ ∀ a b c : C, r a b c ∨ r b a c

/-- Definitional formula for `IsTotalCyclicOrder`. -/
lemma isTotalCyclicOrder_def (r : C → C → C → Prop) :
    IsTotalCyclicOrder r = (IsPartialCyclicOrder r ∧ ∀ a b c : C, r a b c ∨ r b a c) := rfl

/-- Unfolding characterization of `IsTotalCyclicOrder`. -/
@[simp, grind =]
lemma isTotalCyclicOrder_iff {r : C → C → C → Prop} :
    IsTotalCyclicOrder r ↔ IsPartialCyclicOrder r ∧ ∀ a b c : C, r a b c ∨ r b a c := Iff.rfl

/-- Every total cyclic order is a partial cyclic order. -/
lemma IsTotalCyclicOrder.isPartialCyclicOrder {r : C → C → C → Prop}
    (hr : IsTotalCyclicOrder r) : IsPartialCyclicOrder r :=
  hr.1

/-- Totality $r(a, b, c) \vee r(b, a, c)$ of a total cyclic order. -/
lemma IsTotalCyclicOrder.total {r : C → C → C → Prop} (hr : IsTotalCyclicOrder r)
    (a b c : C) : r a b c ∨ r b a c :=
  hr.2 a b c

/-- Endpoint-swapped totality $r(a, b, c) \vee r(c, b, a)$ of a total cyclic order. -/
lemma IsTotalCyclicOrder.total_swap_ends {r : C → C → C → Prop} (hr : IsTotalCyclicOrder r)
    (a b c : C) : r a b c ∨ r c b a := by
  rcases hr.total b c a with h | h
  · exact Or.inl (hr.1.cyclic_right h)
  · exact Or.inr h

/-- Left two-point reflexivity $r(a, a, b)$ in a total cyclic order. -/
lemma IsTotalCyclicOrder.refl_left {r : C → C → C → Prop} (hr : IsTotalCyclicOrder r)
    (a b : C) : r a a b :=
  or_self_iff.mp (hr.total a a b)

/-- Right two-point reflexivity $r(a, b, b)$ in a total cyclic order. -/
lemma IsTotalCyclicOrder.refl_right {r : C → C → C → Prop} (hr : IsTotalCyclicOrder r)
    (a b : C) : r a b b :=
  hr.1.cyclic_right (hr.refl_left b a)

/-- Outer two-point reflexivity $r(a, b, a)$ in a total cyclic order. -/
lemma IsTotalCyclicOrder.refl_left_right {r : C → C → C → Prop} (hr : IsTotalCyclicOrder r)
    (a b : C) : r a b a :=
  hr.1.cyclic_left (hr.refl_left a b)

/-- Endpoint-swapped antisymmetry of a total cyclic order: $r(a, b, c)$ and $r(c, b, a)$ force at
least two of $a, b, c$ to coincide. -/
lemma IsTotalCyclicOrder.antisymm_ends {r : C → C → C → Prop} (hr : IsTotalCyclicOrder r)
    {a b c : C} (h₁ : r a b c) (h₂ : r c b a) : a = b ∨ b = c ∨ c = a := by
  rcases hr.1.antisymm (hr.1.cyclic_left h₁) h₂ with hbc | hba | hab
  · exact Or.inr (Or.inl hbc)
  · exact Or.inr (Or.inr hba)
  · exact Or.inl hab

/-- Reversing the orientation $(a, b, c) \mapsto r(c, b, a)$ preserves `IsTotalCyclicOrder`. -/
theorem IsTotalCyclicOrder.rev {r : C → C → C → Prop} (hr : IsTotalCyclicOrder r) :
    IsTotalCyclicOrder (fun a b c ↦ r c b a) :=
  ⟨hr.1.rev, fun a b c ↦ (hr.total b a c).imp (fun h ↦ hr.1.cyclic_right h)
    (fun h ↦ hr.1.cyclic_right h)⟩

variable (C) in
/-- On any `CircularOrder`, the non-strict betweenness relation `Btw.btw` satisfies the
Huntington--Novák axioms `IsTotalCyclicOrder`. -/
theorem btw_isTotalCyclicOrder [CircularOrder C] :
    IsTotalCyclicOrder (Btw.btw (α := C)) := by
  refine ⟨⟨btw_refl, ?_, ?_, fun _ _ _ h ↦ h.cyclic_left, fun a _ c _ ↦ btw_refl_left a c⟩, ?_⟩
  · intro a b c h₁ h₂
    rcases btw_antisymm h₁ h₂.cyclic_right with hab | hbc | hca
    · exact Or.inl hab
    · exact Or.inr (Or.inl hbc)
    · exact Or.inr (Or.inr hca)
  · intro a b c d hab hac had hbc hbd hcd h₁ h₂
    have hs₁ : sbtw a b c := sbtw_iff_btw_and_ne.mpr ⟨h₁, hab, hbc, hac.symm⟩
    have hs₂ : sbtw a c d := sbtw_iff_btw_and_ne.mpr ⟨h₂, hac, hcd, had.symm⟩
    exact ⟨(hs₁.trans_right hs₂).btw, (hs₂.cyclic_right.trans_left hs₁).cyclic_left.btw⟩
  · intro a b c
    rcases btw_total a b c with h | h
    · exact Or.inl h
    · exact Or.inr h.cyclic_left

end CyclicOrderAxioms

section CircularOrderEquivalence

variable {C : Type*}

/-- Any ternary relation $r : C \to C \to C \to \mathrm{Prop}$ satisfying `IsTotalCyclicOrder`
canonically equips $C$ with a `CircularOrder` structure whose `Btw.btw` equals $r$. -/
@[instance_reducible]
def IsTotalCyclicOrder.toCircularOrder {r : C → C → C → Prop}
    (hr : IsTotalCyclicOrder r) : CircularOrder C where
  btw := r
  sbtw a b c := r a b c ∧ ¬ r c b a
  btw_refl := hr.1.refl
  btw_cyclic_left := @hr.1.cyclic_left
  sbtw_iff_btw_not_btw := Iff.rfl
  sbtw_trans_left {a b c d} hs₁ hs₂ := by
    have hab : a ≠ b := fun h ↦ hs₁.2 (h ▸ hr.refl_right c a)
    have hbc : b ≠ c := fun h ↦ hs₁.2 (h ▸ hr.refl_left c a)
    have hca : c ≠ a := fun h ↦ hs₁.2 (h ▸ hr.refl_left_right a b)
    have hbd : b ≠ d := fun h ↦ hs₂.2 (h ▸ hr.refl_right c b)
    have hdc : d ≠ c := fun h ↦ hs₂.2 (h ▸ hr.refl_left c b)
    rcases eq_or_ne a d with rfl | had
    · exfalso
      have h_acb : r a c b := hr.1.cyclic_left hs₂.1
      rcases hr.antisymm_ends hs₁.1 (hr.1.cyclic_left h_acb) with h | h | h
      · exact hab h
      · exact hbc h
      · exact hca h
    · have h_cab : r c a b := hr.1.cyclic_right hs₁.1
      have h_cbd : r c b d := hr.1.cyclic_right hs₂.1
      have h_cad : r c a d :=
        (hr.1.trans_distinct hca hbc.symm hdc.symm hab had hbd h_cab h_cbd).1
      refine ⟨hr.1.cyclic_left h_cad, fun hcda ↦ ?_⟩
      rcases hr.antisymm_ends (hr.1.cyclic_left h_cad) hcda with h | h | h
      · exact had h
      · exact hdc h
      · exact hca h
  btw_antisymm {a b c} h₁ h₂ := hr.antisymm_ends h₁ h₂
  btw_total := hr.total_swap_ends

/-- Definitional formula for the `Btw` structure of `IsTotalCyclicOrder.toCircularOrder`. -/
lemma IsTotalCyclicOrder.toCircularOrder_def {r : C → C → C → Prop}
    (hr : IsTotalCyclicOrder r) :
    hr.toCircularOrder.toBtw = ⟨r⟩ := rfl

/-- Characterization of `Btw.btw` in `IsTotalCyclicOrder.toCircularOrder` (untagged so `simp` does
not match uninstantiated `IsTotalCyclicOrder.toCircularOrder` projections against general `Btw.btw`
goals). -/
lemma IsTotalCyclicOrder.toCircularOrder_btw_iff {r : C → C → C → Prop}
    (hr : IsTotalCyclicOrder r) {a b c : C} :
    @Btw.btw C hr.toCircularOrder.toBtw a b c ↔ r a b c := Iff.rfl

/-- Characterization of `SBtw.sbtw` in `IsTotalCyclicOrder.toCircularOrder`. -/
lemma IsTotalCyclicOrder.toCircularOrder_sbtw_iff {r : C → C → C → Prop}
    (hr : IsTotalCyclicOrder r) {a b c : C} :
    @SBtw.sbtw C hr.toCircularOrder.toSBtw a b c ↔ r a b c ∧ a ≠ b ∧ b ≠ c ∧ c ≠ a := by
  let : CircularOrder C := hr.toCircularOrder
  exact sbtw_iff_btw_and_ne

/-- Maximality of total cyclic orders: if a total cyclic order $r_1$ implies another total cyclic
order $r_2$ pointwise, then $r_1 = r_2$. -/
theorem IsTotalCyclicOrder.eq_of_imp {r₁ r₂ : C → C → C → Prop}
    (hr₁ : IsTotalCyclicOrder r₁) (hr₂ : IsTotalCyclicOrder r₂)
    (himp : ∀ ⦃a b c : C⦄, r₁ a b c → r₂ a b c) : r₁ = r₂ := by
  ext a b c
  refine ⟨fun h ↦ himp h, fun h₂ ↦ ?_⟩
  rcases eq_or_ne a b with rfl | hab
  · exact hr₁.refl_left a c
  rcases eq_or_ne b c with rfl | hbc
  · exact hr₁.refl_right a b
  rcases eq_or_ne c a with rfl | hca
  · exact hr₁.refl_left_right c b
  rcases hr₁.total_swap_ends a b c with h₁ | h₁
  · exact h₁
  · exfalso
    rcases hr₂.antisymm_ends h₂ (himp h₁) with h | h | h
    · exact hab h
    · exact hbc h
    · exact hca h

/-- On any `Subsingleton` type $C$, the universal relation $C^3$ satisfies `IsTotalCyclicOrder`. -/
theorem isTotalCyclicOrder_true_of_subsingleton [Subsingleton C] :
    IsTotalCyclicOrder (fun _ _ _ ↦ True : C → C → C → Prop) :=
  ⟨⟨fun _ ↦ trivial,
    fun a b _ _ _ ↦ Or.inl (Subsingleton.elim a b),
    fun _ _ _ _ _ _ _ _ _ _ _ _ ↦ ⟨trivial, trivial⟩,
    fun _ _ _ _ ↦ trivial,
    fun _ _ _ _ ↦ trivial⟩,
   fun _ _ _ ↦ Or.inl trivial⟩

/-- On any `Subsingleton` type $C$, every total cyclic order equals the universal relation $C^3$. -/
theorem IsTotalCyclicOrder.eq_true_of_subsingleton [Subsingleton C] {r : C → C → C → Prop}
    (hr : IsTotalCyclicOrder r) : r = fun _ _ _ ↦ True :=
  hr.eq_of_imp isTotalCyclicOrder_true_of_subsingleton fun _ _ _ _ ↦ trivial

/-- On any finite type $C$ with `Fintype.card C ≤ 2`, the universal relation $C^3$ satisfies
`IsTotalCyclicOrder`. -/
theorem isTotalCyclicOrder_true_of_card_le_two [Fintype C] (hcard : Fintype.card C ≤ 2) :
    IsTotalCyclicOrder (fun _ _ _ ↦ True : C → C → C → Prop) := by
  refine ⟨⟨fun _ ↦ trivial, fun a b c _ _ ↦ ?_,
    fun _ _ _ _ _ _ _ _ _ _ _ _ ↦ ⟨trivial, trivial⟩,
    fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩,
    fun _ _ _ ↦ Or.inl trivial⟩
  rcases eq_or_ne a b with hab | hab
  · exact Or.inl hab
  rcases eq_or_ne b c with hbc | hbc
  · exact Or.inr (Or.inl hbc)
  rcases eq_or_ne c a with hca | hca
  · exact Or.inr (Or.inr hca)
  exfalso
  classical
  have h3 : 3 ≤ ({a, b, c} : Finset C).card := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbc]
    · simp [hab, hca.symm]
  exact absurd (h3.trans (Finset.card_le_univ _)) (by omega)

/-- On any finite type $C$ with `Fintype.card C ≤ 2`, every total cyclic order equals the universal
relation $C^3$. -/
theorem IsTotalCyclicOrder.eq_true_of_card_le_two [Fintype C] (hcard : Fintype.card C ≤ 2)
    {r : C → C → C → Prop} (hr : IsTotalCyclicOrder r) : r = fun _ _ _ ↦ True :=
  hr.eq_of_imp (isTotalCyclicOrder_true_of_card_le_two hcard) fun _ _ _ _ ↦ trivial

/-- On any `Finite` type $C$ with `Nat.card C ≤ 2`, the universal relation $C^3$ satisfies
`IsTotalCyclicOrder`. -/
theorem isTotalCyclicOrder_true_of_natCard_le_two [Finite C] (hcard : Nat.card C ≤ 2) :
    IsTotalCyclicOrder (fun _ _ _ ↦ True : C → C → C → Prop) := by
  let : Fintype C := Fintype.ofFinite C
  exact isTotalCyclicOrder_true_of_card_le_two (Nat.card_eq_fintype_card (α := C) ▸ hcard)

/-- On any `Finite` type $C$ with `Nat.card C ≤ 2`, every total cyclic order equals the universal
relation $C^3$. -/
theorem IsTotalCyclicOrder.eq_true_of_natCard_le_two [Finite C] (hcard : Nat.card C ≤ 2)
    {r : C → C → C → Prop} (hr : IsTotalCyclicOrder r) : r = fun _ _ _ ↦ True :=
  hr.eq_of_imp (isTotalCyclicOrder_true_of_natCard_le_two hcard) fun _ _ _ _ ↦ trivial

end CircularOrderEquivalence

section SubtypePullback

/-- Induced ternary betweenness `Btw` on any subtype $\{x \in C \mid p(x)\}$. -/
scoped instance instSubtypeBtw {C : Type*} [Btw C] {p : C → Prop} :
    Btw {x : C // p x} where
  btw a b c := btw a.val b.val c.val

/-- Induced strict ternary betweenness `SBtw` on any subtype $\{x \in C \mid p(x)\}$. -/
scoped instance instSubtypeSBtw {C : Type*} [SBtw C] {p : C → Prop} :
    SBtw {x : C // p x} where
  sbtw a b c := sbtw a.val b.val c.val

/-- Induced `CircularPreorder` on any subtype $\{x \in C \mid p(x)\}$ of a `CircularPreorder`
$C$. -/
scoped instance instSubtypeCircularPreorder {C : Type*} [CircularPreorder C] {p : C → Prop} :
    CircularPreorder {x : C // p x} where
  btw_refl a := btw_refl a.val
  btw_cyclic_left h := h.cyclic_left
  sbtw_iff_btw_not_btw := sbtw_iff_btw_not_btw
  sbtw_trans_left h₁ h₂ := h₁.trans_left h₂

/-- Induced `CircularPartialOrder` on any subtype $\{x \in C \mid p(x)\}$ of a
`CircularPartialOrder` $C$. -/
scoped instance instSubtypeCircularPartialOrder {C : Type*} [CircularPartialOrder C]
    {p : C → Prop} : CircularPartialOrder {x : C // p x} where
  btw_antisymm h₁ h₂ :=
    (btw_antisymm h₁ h₂).imp Subtype.ext fun h ↦ h.imp Subtype.ext Subtype.ext

/-- Induced `CircularOrder` on any subtype $\{x \in C \mid p(x)\}$ of a `CircularOrder` $C$. -/
scoped instance instSubtypeCircularOrder {C : Type*} [CircularOrder C] {p : C → Prop} :
    CircularOrder {x : C // p x} where
  btw_total a b c := btw_total a.val b.val c.val

/-- Coercing subtype elements preserves and reflects non-strict cyclic betweenness `btw`. -/
@[scoped simp, grind =]
lemma _root_.Subtype.coe_btw_coe {C : Type*} [Btw C] {p : C → Prop}
    {a b c : {x : C // p x}} :
    btw (a : C) b c ↔ btw a b c := Iff.rfl

/-- Constructing subtype elements preserves and reflects non-strict cyclic betweenness `btw`. -/
@[simp, grind =]
lemma _root_.Subtype.mk_btw_mk {C : Type*} [Btw C] {p : C → Prop}
    {a b c : C} {ha : p a} {hb : p b} {hc : p c} :
    btw (⟨a, ha⟩ : {x : C // p x}) ⟨b, hb⟩ ⟨c, hc⟩ ↔ btw a b c := Iff.rfl

/-- Coercing subtype elements preserves and reflects strict cyclic betweenness `sbtw`. -/
@[scoped simp, grind =]
lemma _root_.Subtype.coe_sbtw_coe {C : Type*} [SBtw C] {p : C → Prop}
    {a b c : {x : C // p x}} :
    sbtw (a : C) b c ↔ sbtw a b c := Iff.rfl

/-- Constructing subtype elements preserves and reflects strict cyclic betweenness `sbtw`. -/
@[simp, grind =]
lemma _root_.Subtype.mk_sbtw_mk {C : Type*} [SBtw C] {p : C → Prop}
    {a b c : C} {ha : p a} {hb : p b} {hc : p c} :
    sbtw (⟨a, ha⟩ : {x : C // p x}) ⟨b, hb⟩ ⟨c, hc⟩ ↔ sbtw a b c := Iff.rfl

/-- Pullback of a ternary relation $r : C \to C \to C \to \mathrm{Prop}$ along a map
$f : T \to C$. -/
def comapRel {T C : Type*} (f : T → C) (r : C → C → C → Prop) (a b c : T) : Prop :=
  r (f a) (f b) (f c)

/-- Definitional formula for `comapRel`. -/
lemma comapRel_def {T C : Type*} (f : T → C) (r : C → C → C → Prop) :
    comapRel f r = fun a b c ↦ r (f a) (f b) (f c) := rfl

/-- Unfolding characterization of `comapRel`. -/
@[simp, grind =]
lemma comapRel_iff {T C : Type*} {f : T → C} {r : C → C → C → Prop} {a b c : T} :
    comapRel f r a b c ↔ r (f a) (f b) (f c) := Iff.rfl

/-- Pulling back a partial cyclic order along an injective map yields a partial cyclic order. -/
theorem IsPartialCyclicOrder.comap {T C : Type*} {f : T → C} (hf : Function.Injective f)
    {r : C → C → C → Prop} (hr : IsPartialCyclicOrder r) :
    IsPartialCyclicOrder (comapRel f r) := by
  refine ⟨fun c ↦ hr.refl (f c), ?_, ?_, fun _ _ _ h ↦ hr.cyclic_left h,
    fun _ _ _ h ↦ hr.diag_left_of_rel h⟩
  · intro a b c h₁ h₂
    rcases hr.antisymm h₁ h₂ with h | h | h
    · exact Or.inl (hf h)
    · exact Or.inr (Or.inl (hf h))
    · exact Or.inr (Or.inr (hf h))
  · intro a b c d hab hac had hbc hbd hcd h₁ h₂
    exact hr.trans_distinct (hf.ne hab) (hf.ne hac) (hf.ne had) (hf.ne hbc) (hf.ne hbd)
      (hf.ne hcd) h₁ h₂

/-- Pulling back a total cyclic order along an injective map yields a total cyclic order. -/
theorem IsTotalCyclicOrder.comap {T C : Type*} {f : T → C} (hf : Function.Injective f)
    {r : C → C → C → Prop} (hr : IsTotalCyclicOrder r) :
    IsTotalCyclicOrder (comapRel f r) :=
  ⟨hr.1.comap hf, fun a b c ↦ hr.total (f a) (f b) (f c)⟩

end SubtypePullback

section DisjointUnionCyclicOrders

/-- Binary disjoint union of ternary relations on $C_1 \oplus C_2$: a triple holds if and only if
all three entries lie in $C_1$ and satisfy $r_1$, or all three entries lie in $C_2$ and satisfy
$r_2$. -/
def sumRel {C₁ C₂ : Type*} (r₁ : C₁ → C₁ → C₁ → Prop) (r₂ : C₂ → C₂ → C₂ → Prop) :
    C₁ ⊕ C₂ → C₁ ⊕ C₂ → C₁ ⊕ C₂ → Prop
  | .inl a, .inl b, .inl c => r₁ a b c
  | .inr a, .inr b, .inr c => r₂ a b c
  | _, _, _ => False

/-- Definitional formula for `sumRel`. -/
lemma sumRel_def {C₁ C₂ : Type*} (r₁ : C₁ → C₁ → C₁ → Prop) (r₂ : C₂ → C₂ → C₂ → Prop) :
    sumRel r₁ r₂ = fun x y z ↦ match x, y, z with
      | .inl a, .inl b, .inl c => r₁ a b c
      | .inr a, .inr b, .inr c => r₂ a b c
      | _, _, _ => False := rfl

/-- Evaluation of `sumRel` on three left-summand elements. -/
@[simp, grind =]
lemma sumRel_inl_inl_inl {C₁ C₂ : Type*} {r₁ : C₁ → C₁ → C₁ → Prop}
    {r₂ : C₂ → C₂ → C₂ → Prop} {a b c : C₁} :
    sumRel r₁ r₂ (.inl a) (.inl b) (.inl c) ↔ r₁ a b c := Iff.rfl

/-- Evaluation of `sumRel` on three right-summand elements. -/
@[simp, grind =]
lemma sumRel_inr_inr_inr {C₁ C₂ : Type*} {r₁ : C₁ → C₁ → C₁ → Prop}
    {r₂ : C₂ → C₂ → C₂ → Prop} {a b c : C₂} :
    sumRel r₁ r₂ (.inr a) (.inr b) (.inr c) ↔ r₂ a b c := Iff.rfl

/-- `sumRel` never relates a mixed triple `(.inl a, .inl b, .inr c)`. -/
@[simp]
lemma sumRel_inl_inl_inr {C₁ C₂ : Type*} {r₁ : C₁ → C₁ → C₁ → Prop}
    {r₂ : C₂ → C₂ → C₂ → Prop} {a b : C₁} {c : C₂} :
    ¬ sumRel r₁ r₂ (.inl a) (.inl b) (.inr c) := id

/-- `sumRel` never relates a mixed triple `(.inl a, .inr b, .inl c)`. -/
@[simp]
lemma sumRel_inl_inr_inl {C₁ C₂ : Type*} {r₁ : C₁ → C₁ → C₁ → Prop}
    {r₂ : C₂ → C₂ → C₂ → Prop} {a c : C₁} {b : C₂} :
    ¬ sumRel r₁ r₂ (.inl a) (.inr b) (.inl c) := id

/-- `sumRel` never relates a mixed triple `(.inr a, .inl b, .inl c)`. -/
@[simp]
lemma sumRel_inr_inl_inl {C₁ C₂ : Type*} {r₁ : C₁ → C₁ → C₁ → Prop}
    {r₂ : C₂ → C₂ → C₂ → Prop} {a : C₂} {b c : C₁} :
    ¬ sumRel r₁ r₂ (.inr a) (.inl b) (.inl c) := id

/-- `sumRel` never relates a mixed triple `(.inl a, .inr b, .inr c)`. -/
@[simp]
lemma sumRel_inl_inr_inr {C₁ C₂ : Type*} {r₁ : C₁ → C₁ → C₁ → Prop}
    {r₂ : C₂ → C₂ → C₂ → Prop} {a : C₁} {b c : C₂} :
    ¬ sumRel r₁ r₂ (.inl a) (.inr b) (.inr c) := id

/-- `sumRel` never relates a mixed triple `(.inr a, .inl b, .inr c)`. -/
@[simp]
lemma sumRel_inr_inl_inr {C₁ C₂ : Type*} {r₁ : C₁ → C₁ → C₁ → Prop}
    {r₂ : C₂ → C₂ → C₂ → Prop} {a c : C₂} {b : C₁} :
    ¬ sumRel r₁ r₂ (.inr a) (.inl b) (.inr c) := id

/-- `sumRel` never relates a mixed triple `(.inr a, .inr b, .inl c)`. -/
@[simp]
lemma sumRel_inr_inr_inl {C₁ C₂ : Type*} {r₁ : C₁ → C₁ → C₁ → Prop}
    {r₂ : C₂ → C₂ → C₂ → Prop} {a b : C₂} {c : C₁} :
    ¬ sumRel r₁ r₂ (.inr a) (.inr b) (.inl c) := id

/-- A triple $(x, y, z)$ in $C_1 \oplus C_2$ satisfies `sumRel` if and only if all three entries
lie in $C_1$ and satisfy $r_1$, or all three entries lie in $C_2$ and satisfy $r_2$. -/
lemma sumRel_iff {C₁ C₂ : Type*} {r₁ : C₁ → C₁ → C₁ → Prop}
    {r₂ : C₂ → C₂ → C₂ → Prop} {x y z : C₁ ⊕ C₂} :
    sumRel r₁ r₂ x y z ↔
      (∃ a b c : C₁, x = .inl a ∧ y = .inl b ∧ z = .inl c ∧ r₁ a b c) ∨
      (∃ a b c : C₂, x = .inr a ∧ y = .inr b ∧ z = .inr c ∧ r₂ a b c) := by
  cases x <;> cases y <;> cases z <;> simp

/-- The binary disjoint union `sumRel r₁ r₂` of two partial cyclic orders is a partial cyclic
order. -/
theorem IsPartialCyclicOrder.sum {C₁ C₂ : Type*} {r₁ : C₁ → C₁ → C₁ → Prop}
    {r₂ : C₂ → C₂ → C₂ → Prop} (hr₁ : IsPartialCyclicOrder r₁)
    (hr₂ : IsPartialCyclicOrder r₂) :
    IsPartialCyclicOrder (sumRel r₁ r₂) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro (c | c)
    · exact hr₁.refl c
    · exact hr₂.refl c
  · rintro (a | a) (b | b) (c | c) h₁ h₂ <;> simp_all only [sumRel_inl_inl_inl, sumRel_inr_inr_inr,
      sumRel_inl_inl_inr, sumRel_inl_inr_inl, sumRel_inr_inl_inl, sumRel_inl_inr_inr,
      sumRel_inr_inl_inr, sumRel_inr_inr_inl, Sum.inl.injEq, Sum.inr.injEq]
    · exact hr₁.antisymm h₁ h₂
    · exact hr₂.antisymm h₁ h₂
  · rintro (a | a) (b | b) (c | c) (d | d) hab hac had hbc hbd hcd h₁ h₂ <;>
      simp_all only [ne_eq, Sum.inl.injEq, Sum.inr.injEq, sumRel_inl_inl_inl, sumRel_inr_inr_inr,
        sumRel_inl_inl_inr, sumRel_inl_inr_inl, sumRel_inr_inl_inl, sumRel_inl_inr_inr,
        sumRel_inr_inl_inr, sumRel_inr_inr_inl]
    · exact hr₁.trans_distinct hab hac had hbc hbd hcd h₁ h₂
    · exact hr₂.trans_distinct hab hac had hbc hbd hcd h₁ h₂
  · intro x y z h
    rcases sumRel_iff.mp h with ⟨a, b, c, rfl, rfl, rfl, h₁⟩ | ⟨a, b, c, rfl, rfl, rfl, h₂⟩
    · exact hr₁.cyclic_left h₁
    · exact hr₂.cyclic_left h₂
  · intro x y z h
    rcases sumRel_iff.mp h with ⟨a, b, c, rfl, rfl, rfl, h₁⟩ | ⟨a, b, c, rfl, rfl, rfl, h₂⟩
    · exact hr₁.diag_left_of_rel h₁
    · exact hr₂.diag_left_of_rel h₂

/-- Indexed disjoint union of ternary relations on $\sum_{i : \iota} C_i$: a triple $(x, y, z)$
satisfies `sigmaRel` if and only if all three entries lie in the same summand $C_i$ and satisfy
$r_i$. -/
def sigmaRel {ι : Type*} {C : ι → Type*} (r : ∀ i : ι, C i → C i → C i → Prop)
    (x y z : Σ i : ι, C i) : Prop :=
  ∃ (i : ι) (a b c : C i), x = ⟨i, a⟩ ∧ y = ⟨i, b⟩ ∧ z = ⟨i, c⟩ ∧ r i a b c

/-- Definitional formula for `sigmaRel`. -/
lemma sigmaRel_def {ι : Type*} {C : ι → Type*} (r : ∀ i : ι, C i → C i → C i → Prop) :
    sigmaRel r = fun x y z ↦
      ∃ (i : ι) (a b c : C i), x = ⟨i, a⟩ ∧ y = ⟨i, b⟩ ∧ z = ⟨i, c⟩ ∧ r i a b c := rfl

/-- A triple $(x, y, z)$ in $\sum_{i : \iota} C_i$ satisfies `sigmaRel` if and only if all three
entries belong to a common summand $C_i$ and satisfy $r_i$. -/
lemma sigmaRel_iff {ι : Type*} {C : ι → Type*} {r : ∀ i : ι, C i → C i → C i → Prop}
    {x y z : Σ i : ι, C i} :
    sigmaRel r x y z ↔
      ∃ (i : ι) (a b c : C i), x = ⟨i, a⟩ ∧ y = ⟨i, b⟩ ∧ z = ⟨i, c⟩ ∧ r i a b c := Iff.rfl

/-- Evaluation of `sigmaRel` on three elements belonging to the same summand $C_i$. -/
@[simp, grind =]
lemma sigmaRel_mk_same {ι : Type*} {C : ι → Type*} {r : ∀ i : ι, C i → C i → C i → Prop}
    {i : ι} {a b c : C i} :
    sigmaRel r ⟨i, a⟩ ⟨i, b⟩ ⟨i, c⟩ ↔ r i a b c := by
  refine ⟨fun ⟨j, a', b', c', hx, hy, hz, hrj⟩ ↦ ?_, fun h ↦ ⟨i, a, b, c, rfl, rfl, rfl, h⟩⟩
  cases hx; cases hy; cases hz; exact hrj

/-- The indexed disjoint union `sigmaRel r` of any family of partial cyclic orders is a partial
cyclic order. -/
theorem IsPartialCyclicOrder.sigma {ι : Type*} {C : ι → Type*}
    {r : ∀ i : ι, C i → C i → C i → Prop} (hr : ∀ i : ι, IsPartialCyclicOrder (r i)) :
    IsPartialCyclicOrder (sigmaRel r) := by
  refine ⟨fun ⟨i, c⟩ ↦ sigmaRel_mk_same.mpr ((hr i).refl c), ?_, ?_, ?_, ?_⟩
  · rintro _ _ _ ⟨i, a, b, c, rfl, rfl, rfl, h₁⟩ h₂
    have h₂' : r i b a c := sigmaRel_mk_same.mp h₂
    rcases (hr i).antisymm h₁ h₂' with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro _ _ _ d hab hac had hbc hbd hcd ⟨i, a, b, c, rfl, rfl, rfl, h₁⟩
      ⟨j, a', c', d', hja, hjc, rfl, h₂⟩
    cases hja
    cases hjc
    have hab' : a ≠ b := fun h ↦ hab (congrArg (Sigma.mk i) h)
    have hac' : a ≠ c := fun h ↦ hac (congrArg (Sigma.mk i) h)
    have had' : a ≠ d' := fun h ↦ had (congrArg (Sigma.mk i) h)
    have hbc' : b ≠ c := fun h ↦ hbc (congrArg (Sigma.mk i) h)
    have hbd' : b ≠ d' := fun h ↦ hbd (congrArg (Sigma.mk i) h)
    have hcd' : c ≠ d' := fun h ↦ hcd (congrArg (Sigma.mk i) h)
    obtain ⟨h_abd, h_bcd⟩ := (hr i).trans_distinct hab' hac' had' hbc' hbd' hcd' h₁ h₂
    exact ⟨sigmaRel_mk_same.mpr h_abd, sigmaRel_mk_same.mpr h_bcd⟩
  · rintro _ _ _ ⟨i, a, b, c, rfl, rfl, rfl, h⟩
    exact sigmaRel_mk_same.mpr ((hr i).cyclic_left h)
  · rintro _ _ _ ⟨i, a, b, c, rfl, rfl, rfl, h⟩
    exact sigmaRel_mk_same.mpr ((hr i).diag_left_of_rel h)

end DisjointUnionCyclicOrders

section LinearCyclicRepresentation

/-- The ternary cyclic relation $[A]$ represented by a binary relation $\le$ on $A$:
$(a \le b \wedge b \le c) \vee (b \le c \wedge c \le a) \vee (c \le a \wedge a \le b)$. -/
def linearToCyclicRel {A : Type*} [LE A] (a b c : A) : Prop :=
  (a ≤ b ∧ b ≤ c) ∨ (b ≤ c ∧ c ≤ a) ∨ (c ≤ a ∧ a ≤ b)

/-- Definitional formula for `linearToCyclicRel`. -/
lemma linearToCyclicRel_def (A : Type*) [LE A] :
    linearToCyclicRel (A := A) =
      fun a b c ↦ (a ≤ b ∧ b ≤ c) ∨ (b ≤ c ∧ c ≤ a) ∨ (c ≤ a ∧ a ≤ b) := rfl

/-- Unfolding characterization of `linearToCyclicRel`. -/
@[simp, grind =]
lemma linearToCyclicRel_iff {A : Type*} [LE A] {a b c : A} :
    linearToCyclicRel a b c ↔
      (a ≤ b ∧ b ≤ c) ∨ (b ≤ c ∧ c ≤ a) ∨ (c ≤ a ∧ a ≤ b) := Iff.rfl

/-- On any `LinearOrder` $A$, `linearToCyclicRel` agrees with `Btw.btw` of
`LinearOrder.toCircularOrder` and satisfies `IsTotalCyclicOrder`. -/
theorem linearToCyclicRel_isTotalCyclicOrder (A : Type*) [LinearOrder A] :
    IsTotalCyclicOrder (linearToCyclicRel (A := A)) := by
  let : CircularOrder A := LinearOrder.toCircularOrder A
  exact btw_isTotalCyclicOrder A

end LinearCyclicRepresentation

section NonVacuityWitnesses

/-- Positive witness on `Fin 3`: the standard circular betweenness on `Fin 3` satisfies
`IsTotalCyclicOrder`. -/
theorem isTotalCyclicOrder_finThree :
    IsTotalCyclicOrder (Btw.btw (α := Fin 3)) :=
  btw_isTotalCyclicOrder (Fin 3)

/-- Positive witness on `Fin 3`: standard circular betweenness on `Fin 3` satisfies
`IsPartialCyclicOrder`. -/
theorem isPartialCyclicOrder_finThree :
    IsPartialCyclicOrder (Btw.btw (α := Fin 3)) :=
  (btw_isTotalCyclicOrder (Fin 3)).1

/-- Negative witness on `Fin 3`: the universal relation on `Fin 3` fails antisymmetry and is not a
partial cyclic order. -/
theorem not_isPartialCyclicOrder_true_finThree :
    ¬ IsPartialCyclicOrder (fun _ _ _ ↦ True : Fin 3 → Fin 3 → Fin 3 → Prop) := by
  intro hr
  have h := hr.antisymm (a := (0 : Fin 3)) (b := 1) (c := 2) trivial trivial
  omega

/-- Positive witness on `Fin 3 ⊕ Fin 3`: the binary disjoint union `sumRel` of standard circular
betweenness on `Fin 3` with itself satisfies `IsPartialCyclicOrder`. -/
theorem isPartialCyclicOrder_sumRel_finThree :
    IsPartialCyclicOrder (sumRel (Btw.btw (α := Fin 3)) (Btw.btw (α := Fin 3))) :=
  isPartialCyclicOrder_finThree.sum isPartialCyclicOrder_finThree

/-- Negative witness on `Fin 3 ⊕ Fin 3`: the binary disjoint union `sumRel` of standard circular
betweenness on `Fin 3` with itself is a partial cyclic order that is not a total cyclic order. -/
theorem not_isTotalCyclicOrder_sumRel_finThree :
    ¬ IsTotalCyclicOrder (sumRel (Btw.btw (α := Fin 3)) (Btw.btw (α := Fin 3))) := by
  intro hr
  rcases hr.total (.inl 0) (.inl 1) (.inr 0) with h | h
  · exact sumRel_inl_inl_inr h
  · exact sumRel_inl_inl_inr h

end NonVacuityWitnesses

end

end Order.Circular
